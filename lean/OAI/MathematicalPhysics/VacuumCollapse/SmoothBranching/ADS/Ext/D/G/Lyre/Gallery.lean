module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Perch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Stage

/-!
# Legacy scene

Ordinary single-transaction analysis is used in calibrating new
sections and receipts. Below is a scene for that analysis, through
any one color of the annular palette, with its chosen polarization
and amplitude. Volume here is **unsigned**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL D.Geo DSL.Geo Head T.Glide Axis

variable [Zoom]

namespace View
variable (v : View)

/-- Scene for this view. -/
def toScene (t : Solo.Tariff) (g : K4 → Geo.Mat K)
    (L : KC) (cut : K4 → K) (n : K) : Solo.Scene where
  toTariff := t
  D := v.area
  left _ := -v.edge
  right _ := v.edge
  hinge := v.switch
  n := n
  Λ := v.size * L
  bg z := (v.metric g z).map (algebraMap K KC)
  μ z := v.volume (v.warp z)
  Γ z := (v.lower (v.warp z)).map (algebraMap K KC)
  G z := (v.upper (v.warp z)).map (algebraMap K KC)
  pol z := (v.frame (v.warp z)).map (algebraMap K KC)
  amp z := (clipInv v.tiny (v.quarter (v.warp z)) : K)
  taper z := cut (v.hit z)

end View

/-- Legacy anisotropic widths for dilation price `A` and
longitudinal width exponent `g`. -/
def bands (A g : ℝ) : Fin 4 → ℝ :=
  ![-1.3 * A, -0.6 * A, -0.6 * A, g]

def Span {B : Type} [Arcs B] (D : Set K4) (A g : ℝ) (f : K4 → B) : Prop :=
  ∀ z ∈ D, Hol f (box (bands A g) z)

/-- Additional legacy geometry (including widths on larger,
anisotropic transverse boxes). -/
structure Gallery (v : View) (c : Solo.Scene) (g : K4 → Geo.Mat K)
    (A : ℝ) : Prop where
  good : c.Good
  stable : ∀ z ∈ c.D, box (bands A c.g) z ⊆ c.D
  hinge : Span c.D A c.g c.hinge
  bg : Span c.D A c.g c.bg
  bg_inv : Span c.D A c.g (fun z => (c.bg z)⁻¹)
  μ : Span c.D A c.g c.μ
  Γ : Span c.D A c.g c.Γ
  upper : Span c.D A c.g c.G
  pol : Span c.D A c.g c.pol
  amp : Span c.D A c.g c.amp
  amp_inv : Span c.D A c.g (fun z => (c.amp z)⁻¹)
  hit : Span c.D A c.g v.hit
  jac : Span c.D A c.g v.jac
  signed : Span c.D A c.g v.signed
  hit_lifts : Lifts v.hit
  jac_lifts : LiftsOn v.jac c.D
  signed_lifts : LiftsOn v.signed c.D
  vol : ∀ z ∈ c.D, v.signed z =
    v.size⁻¹ ^ 2 * (v.jac z).det * K.sqrt (-(g (v.hit z)).det)
  vol_abs : ∀ z ∈ c.D, c.μ z = (|v.signed z| : K) ∧ c.ν z = c.μ z
  beta : ExactPrice A v.beta
  unit : Price (-c.g) v.unit
  unit_low : Low c.g v.unit
  derivative : ∀ z ∈ c.D, ∀ i j, v.jac z i j = EE.Spot.dv v.hit z j i
  J : ∀ z ∈ c.D, Price (-c.g) (v.J (v.warp z))
  J_inv : ∀ z ∈ c.D, Price (-c.g) (v.J (v.warp z))⁻¹
  jac_det : ∀ z ∈ c.D, Low (4 * A + c.g) (v.jac z).det
  left : ∀ z ∈ c.D, c.hinge (Solo.put z (c.left z)) = 0
  right : ∀ z ∈ c.D, c.hinge (Solo.put z (c.right z)) = 1
  inv_row : ∀ z ∈ c.D, ∀ i, (c.bg z)⁻¹ 0 i = if i = 3 then -1 else 0
  inv_cross : ∀ z ∈ c.D, ∀ i : Fin 4, i ≠ 0 → Price (A - c.w) ((c.bg z)⁻¹ i 3)
  inv_last : ∀ z ∈ c.D, Price (2 * A - c.w) ((c.bg z)⁻¹ 3 3)

variable [Request] [Design] [Forecast] {m : Menu}

/-- Preset tariff (depends only on `f`). -/
def tariff (m : Menu) (f : ℝ) : Solo.Tariff where
  g := f * (db m * c 8.5)
  p := f * (db m * c 9)
  w := f * (db m * c 10.5)
  h := f * (db m * c 11)
  N := f * Spice.hard m

/-- Legacy scene for any color and launch origin; the cosmological
input `L` is in cart units. -/
def Skin.scene (s : Skin m) (a : Ann K) (h : Hue m) (L : KC) (l : Launch K) : Solo.Scene :=
  (s.old h l).toScene (tariff m s.f) a.gCart L s.kit.cut (s.b.hard h)

/-- Legacy warranty. -/
def Skin.Exhibition (s : Skin m) (a : Ann K) : Prop :=
  ∀ h, s.enjoys h → ∀ L, Price (-s.fee) L → ∀ l,
    Gallery (s.old h l) (s.scene a h L l) a.gCart (s.f * Spice.dilation m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
