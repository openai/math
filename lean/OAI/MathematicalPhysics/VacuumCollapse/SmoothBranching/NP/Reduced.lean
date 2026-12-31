module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.NewsGYMDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Cartan wave reduction for the incoming radiation theorem

The unknown consists of coefficients `w` of the Cartan connection against
a fixed reference coframe `b`. Impose a Lorenz-type gauge for the connection
in these variables, with freely specified right hand side `h`. Adding the
gradient (covariant derivative) of the gauge violation to Yang–Mills
gives a wave equation.

This file contains the definitions and contract: coordinate covariance,
scaling, isolated principal part with smooth lower order profile, and
triangularity at a flat background.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Cartan
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

abbrev BField := V 4 → Mat 4 4
abbrev WField := V 4 → WVal
abbrev HField := V 4 → HVal

def cx (b : BField) (w : WField) : Conn :=
  fun x => decode (b x) (w x)

/-- Principal tensor. -/
def inverse (b : Mat 4 4) (w : WVal) : Mat 4 4 :=
  (metric (decode b w))⁻¹

def RegularPair (b : Mat 4 4) (w : WVal) : Prop :=
  b.det ≠ 0 ∧ (metric (decode b w)).det ≠ 0

/-- Gauging by the trace of the coefficient derivative. -/
def driver (b : Mat 4 4) (w : WVal) (dw : Fin 4 → WVal) : HVal :=
  ∑ i, ∑ j, inverse b w i j • ∑ k, b k j • wRow (dw i) k

def drive (b : BField) (w : WField) : HField :=
  fun x => driver (b x) (w x) (grad w x)

def gauge (b : BField) (w : WField) (h : HField) (x : V 4) : Mat 6 6 :=
  lower (drive b w x - h x)

def residual (b : BField) (w : WField) (h : HField) : WField :=
  fun x => encode (b x) (reduced (cx b w) (gauge b w h) x)

structure FieldsAt (b : BField) (w : WField) (h : HField) (x : V 4) : Prop where
  reg : RegularPair (b x) (w x)
  cdB : ContDiffAt ℝ ∞ b x
  cdW : ContDiffAt ℝ ∞ w x
  cdH : ContDiffAt ℝ ∞ h x

/-- Coordinate change for b; w and h just compose. -/
def pullB (b : BField) (f : V 4 → V 4) : BField :=
  fun x => b (f x) * jacmat f x

def zoom {E : Type*} (d : ℝ) (f : V 4 → E) (x : V 4) : E :=
  f (d • x)

def zoomW (d : ℝ) (w : WField) : WField :=
  fun x => scaleW d (zoom d w x)

def zoomH (d : ℝ) (h : HField) : HField :=
  fun x => scaleH d (zoom d h x)

class ReducedAPI : Prop where
  isOpen_reg : IsOpen {p : Mat 4 4 × WVal | RegularPair p.1 p.2}
  cd_inverse {p : Mat 4 4 × WVal} (hp : RegularPair p.1 p.2) :
    ContDiffAt ℝ ∞ (fun p : _ × _ => inverse p.1 p.2) p
  cd_driver {p : Mat 4 4 × WVal × (Fin 4 → WVal)} (hp : RegularPair p.1 p.2.1) :
    ContDiffAt ℝ ∞ (fun p : _ × _ × _ => driver p.1 p.2.1 p.2.2) p

  regular_cx {b w h x} (H : FieldsAt b w h x) :
    Regular (cx b w) ∞ x
  cd_drive {b w h x} (H : FieldsAt b w h x) :
    ContDiffAt ℝ ∞ (drive b w) x
  cd_gauge {b w h x} (H : FieldsAt b w h x) :
    ContDiffAt ℝ ∞ (gauge b w h) x
  cd_residual {b w h x} (H : FieldsAt b w h x) :
    ContDiffAt ℝ ∞ (residual b w h) x
  reduced_eq {b w h x} (H : FieldsAt b w h x) :
    reduced (cx b w) (gauge b w h) x = decode (b x) (residual b w h x)

  cx_pull (b w f) : cx (pullB b f) (w ∘ f) = pullback (cx b w) f
  pull {b w h x} {f : V 4 → V 4} (H : FieldsAt b w h (f x))
      (hf : ContDiffAt ℝ ∞ f x) (hd : (jacmat f x).det ≠ 0) :
    FieldsAt (pullB b f) (w ∘ f) (h ∘ f) x ∧
    drive (pullB b f) (w ∘ f) x = drive b w (f x) ∧
    residual (pullB b f) (w ∘ f) (h ∘ f) x = residual b w h (f x)

  cx_zoom {d : ℝ} (hd : 0 < d) (b w x) :
    cx (zoom d b) (zoomW d w) x = boostA d (cx b w (d • x))
  scaling {b w h x} {d : ℝ} (hd : 0 < d) (H : FieldsAt b w h (d • x)) :
    FieldsAt (zoom d b) (zoomW d w) (zoomH d h) x ∧
    drive (zoom d b) (zoomW d w) x = zoomH d (drive b w) x ∧
    residual (zoom d b) (zoomW d w) (zoomH d h) x =
      d ^ 2 • zoomW d (residual b w h) x

/-! ### Wave profile -/

abbrev BJet := Mat 4 4 × (Fin 4 → Mat 4 4) × (Fin 4 → Fin 4 → Mat 4 4)
abbrev WJet := WVal × (Fin 4 → WVal)
abbrev HJet := HVal × (Fin 4 → HVal)
abbrev Pack := (BJet × HJet) × WJet

def bJet (b : BField) (x : V 4) : BJet :=
  (b x, grad b x, fun i j => pd i (pd j b) x)

def pack (b : BField) (w : WField) (h : HField) (x : V 4) : Pack :=
  ((bJet b x, (h x, grad h x)), (w x, grad w x))

/-- The lower order term with sign as in `Box w + low = 0`. -/
class Profile where
  low : Pack → WVal

export Profile (low)

def constantPack (b : Mat 4 4) (w : WVal) : Pack :=
  (((b, 0), 0), (w, 0))

class ProfileAPI [Profile] : Prop where
  cd_low {p : Pack} (hp : RegularPair p.1.1.1 p.2.1) :
    ContDiffAt ℝ ∞ low p
  wave {b w h x} (H : FieldsAt b w h x) :
    residual b w h x =
      wavePrincipal (inverse (b x) (w x)) w x + low (pack b w h x)
  /-- At a homogeneous degree-zero background the derivative in (w, ∂w)
  couples an output grade only to strictly higher input grades. -/
  triangular {b w} (hr : RegularPair b w) (hw : ∀ d : ℝ, 0 < d → scaleW d w = w)
      (i : Slot) (v : WJet)
      (hv : ∀ k : Slot, grade i < grade k → v.1 k = 0 ∧ ∀ j, v.2 j k = 0) :
    fderiv ℝ low (constantPack b w) (0, v) i = 0

/-! ### Indicial calculation for improving a residual along a characteristic -/

open Filter Topology

class IndicialAPI : Prop where
  /-- Leading change in residual for a correction of order `m`. -/
  correction {m : ℕ} (hm : 2 ≤ m)
      {x} {b w h} {f q : V 4 → ℝ}
      (H : ∀ᶠ y in 𝓝 x, FieldsAt b w h y)
      (h0 : f x = 0) (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
      (hq : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ q y)
      (he : ∀ᶠ y in 𝓝 x,
        bil (inverse (b y) (w y)) (grad f y) (grad f y) = f y * q y) :
    ∃ L : WVal →ₗ[ℝ] WVal, ∀ ψ : WField, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ψ y) →
      ∃ k : WField, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ k y) ∧
        (∀ᶠ y in 𝓝 x, residual b (fun z => w z + f z ^ m • ψ z) h y - residual b w h y =
          f y ^ (m - 1) • k y) ∧
        k x = (2 * (m : ℝ)) •
          fderiv ℝ ψ x (inverse (b x) (w x) *ᵥ grad f x) + L (ψ x)

  /-- The coefficient needed in the second-jet estimate at a flat model. -/
  flat {b w} (hr : RegularPair b w) (hb : inverse b w = eta 4)
      (hw : ∀ d : ℝ, 0 < d → scaleW d w = w)
      {x} (hx : bil (eta 4) x x = 0)
      {r : V 4 → ℝ} (hrx : r x = 1) (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y)
      (σ : ℝ) (s i : Slot) (hi : grade s ≤ grade i) (v : V 4) :
    let f (y) := σ * bil (eta 4) y y / 2
    let e : WVal := Pi.single s 1
    let m := 4 + (grade s).val
    let B : BField := fun _ => b
    let W : WField := fun y => w + (f y ^ 2 / r y ^ m) • e
    fderiv ℝ (residual B W 0 - residual B (fun _ => w) 0) x v i =
      4 * σ * (3 - (m : ℝ) * fderiv ℝ r x x) * e i * fderiv ℝ f x v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
