# ShrimpTrace ERP / MES — Plataforma de Trazabilidad Acumulativa QR e Integración Acosux

Plataforma web operativa para plantas procesadoras y exportadoras de camarón, diseñada alrededor de un **Pasaporte Digital Vivo (QR Acumulativo)** que hereda automáticamente la trazabilidad desde la piscina de cosecha hasta el contenedor reefer y la facturación contable en **Acosux ERP**.

## Acceso Directo en Vivo (GitHub Pages)

- **Abrir plataforma funcionando:** https://ezamora88-dotcom.github.io/shrimptrace-erp-mes/
- **Repositorio de código (GitHub):** https://github.com/ezamora88-dotcom/shrimptrace-erp-mes

## Estructura del Proyecto

```text
ShrimpTrace-ERP-MES/
├── index.html          # Estructura principal de la aplicación (6 módulos + modales)
├── css/
│   └── styles.css      # Estilos empresariales, paleta claro/oscuro y formato térmico 100x70 mm
├── js/
│   └── app.js          # Motor MES/ERP, Generador QR ISO/IEC 18004, Exportador CSV/XLSX, IndexedDB/LocalStorage y UI
└── README.md           # Esta guía de uso y publicación
```

## Cómo Abrir el Sistema Localmente (Sin Instalar Nada)

1. Descarga la carpeta completa `ShrimpTrace-ERP-MES/` (o descomprime `ShrimpTrace-ERP-MES.zip`).
2. Abre el archivo **`index.html`** haciendo doble clic en Google Chrome o Microsoft Edge.
3. Haz clic en el botón superior **"Cargar Datos de Operación"** si deseas restablecer el escenario completo precargado (`OP-2026-201` de 50,000 lbs con 5 lotes escalonados + `OP-2026-202` embarcada lista para Acosux).

> Todos los cambios que registres se guardan automáticamente en **IndexedDB / LocalStorage** del navegador.

## Cómo Publicar un Enlace Web Directo (`https://...`) para Compartir

Google Drive no ejecuta aplicaciones web interactivas al hacer clic sobre un `.html`. Para obtener un enlace directo en 15 segundos:

### Opción 1: Netlify Drop (Sin cuenta de GitHub)
1. Ingresa a https://app.netlify.com/drop
2. Arrastra la carpeta `ShrimpTrace-ERP-MES/` (o el archivo `ShrimpTrace-ERP-MES.zip`) al recuadro de carga.
3. En segundos obtendrás un enlace público (`https://....netlify.app`) listo para compartir y abrir directamente desde cualquier computadora o celular.

### Opción 2: GitHub Pages (Enlace permanente)
1. Sube esta carpeta a un repositorio en GitHub.
2. En **Settings → Pages**, selecciona la rama `main` y carpeta `/ (root)`.
3. Tu plataforma quedará publicada de forma permanente en `https://<tu-usuario>.github.io/<nombre-del-repositorio>/`.

## Módulos Incluidos

1. **Dashboard de Planta:** KPIs en tiempo real (Recepción/Lab, Proceso, Congelación Túneles vs. Salmuera, Cámara de Frío, Rendimiento/Merma global y avance % de OPs).
2. **Órdenes y Recepción/Laboratorio:** Creación de OPs (2 lbs / 4 lbs), ingreso de pesca (guía, piscina, gramaje, metabisulfito PPM, vigencia de certificación) y aprobación de laboratorio con nacimiento automático de Bines QR (o bloqueo automático si es rechazado).
3. **Proceso, Reproceso y Empaque:** Consolidación multi-bin / multi-pesca con control estricto de saldos, líneas (Entero, Descabezado, Cola, IQF, Bloque), reproceso con merma exacta, generación de QR de Cajetas/Masters con herencia completa e impresión de etiqueta térmica (100 × 70 mm).
4. **Terminal Móvil / Escáner QR:** 5 estaciones de planta (`Estación 1` a `Estación 4`), lectura con cámara web o escaneo rápido y **Tarjeta de Trazabilidad Completa Acumulada**.
5. **Cámara de Frío y Embarques:** Inventario en vivo con 4 filtros simultáneos, alerta visual al completar el 100% de una OP y despacho a contenedor reefer con escaneo de salida y cierre de OP.
6. **Integración Acosux y Auditoría:** Conciliación de masa por OP (`Δ = 0.00 lb`), Buscador/Inspector QR con árbol genealógico completo, bitácora inmutable encadenada por hash, modal de envío a facturación Acosux y descarga de importación contable en **`.CSV` y `.XLSX`**.
