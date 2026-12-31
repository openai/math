module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMOpticTests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNPolygonDance

/-!
# Geometry after placement

Here we do the part of transferring header properties that uses the optical
output of the placement. Cf. Xk–Xm of Smooth branching.

* Both placements: transfer of the header and a precision test for the pin.
  In particular we use corrected first derivatives on the fake and
  an **uncorrected** flight precision to transport the detuning.
* Inertia of the red ray for both placements, and of screen turns
  on red for the strong placement.
* `Recut`: a finite-window test to allow passage from fixed repetitions
  to the long repeated-period regime in gate design.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Cal Geometry Cyl Bichar Ultra Set Filter
open scoped Matrix.Norms.Elementwise Topology

/-! ## Internal tests -/

/-- Screen transport along the red ray from the seam. -/
def carryRed (s : Shell) (τ : ℝ) (e : Spin.Pair) : Spin.Pair :=
  Spin.moved s.i 0 (s.red 0) τ e

def redMetric (s : Shell) (τ : ℝ) : Mat 4 4 := s.i (tx τ (s.red τ).1)

def redScreen (s : Shell) : Spin.Pair → Prop :=
  Spin.Screen (redMetric s 0) (s.red 0).2

/-- Comparisons to high precision for strong placement. -/
structure Ballist (s₀ t : Shell) (b : ℝ) : Prop where
  metric_physical (x) : x ∈ X → dist (met t.f x) (met s₀.f x) < b ^ 900000
  metric (z) : rad (sp z) ≤ 0.14 → dist (t.fi z) (s₀.fi z) < b ^ 900000
  ray (τ e u) :
    rad e.2 = 1 → |u - τ| ≤ 1 → Through s₀.fi (shell 0 0.112) τ e u →
      Lives t.fi τ e u ∧ dist (pRay t.fi τ e u) (pRay s₀.fi τ e u) < b ^ 900000
  red (τ) : dist (t.red τ) (s₀.red τ) ≤ b ^ 7000
  red_metric (τ) : dist (redMetric t τ) (redMetric s₀ τ) ≤ b ^ 7000
  moved (e E) : redScreen s₀ e → redScreen t E → dist E e ≤ b ^ 6900 →
    ∀ τ ∈ Icc 0 t.P, dist (carryRed t τ E) (carryRed s₀ τ e) ≤ b ^ 6500

@[simp] lemma ballist_rep (s₀ t : Shell) (n : ℕ) (b : ℝ) :
    Ballist (s₀.rep n) t b ↔ Ballist s₀ t b := by
  constructor <;> intro h <;> exact ⟨h.metric_physical, h.metric, h.ray, h.red, h.red_metric,
    h.moved⟩

namespace Telescope

/-- Testing domain from an elementary compact exhaustion. -/
def box {E : Type*} [NormedAddCommGroup E] (T : ℝ) (U : Set E) : Set E :=
  {x | ‖x‖ ≤ T ∧ Metric.ball x T⁻¹ ⊆ U}

structure BaseTest (T : ℝ) (g f : Met) (U : Set (V 4)) : Prop where
  regular : ∀ z ∈ box T U, Regular f z
  metric : ∀ z ∈ box T U, dist (f z) (g z) ≤ T⁻¹

structure WeakTest (T : ℝ) (g f : Met) (c : Corr) (U : Set (V 4)) : Prop
    extends BaseTest T g f U where
  correction : ∀ z ∈ box T U, c.Regular 1 z
  fibers : ∀ v ∈ box T (U ×ˢ {p : V 3 | p ≠ 0}),
    dist (c.fwd v.1 v.2) v.2 ≤ T⁻¹ ∧
    dist (fderiv ℝ (c.fwd v.1) v.2) (.id ℝ _) ≤ T⁻¹
  flow : ∀ a ∈ box T (throughSet g U),
    a ∈ (rays f).flowSet ∧ dist (inputs (ray f) a) (inputs (ray g) a) ≤ T⁻¹
  proj : ∀ a ∈ box T (throughSet g U),
    ContDiffAt ℝ 1 (inputs (pcRay f c)) a ∧
    Optic.First T⁻¹ (pcRay f c) (pRay g) a.1 a.2.1 a.2.2

end Telescope

/-- Comparison tests for passages over possibly unbounded repetitions.
`s₀` is the center **before** repetition. -/
def Recut (s₀ t : Shell) (T : ℝ) : Prop :=
  let U := {z : V 4 | rad (sp z) < 0.14}
  (∃ n : ℕ, n * s₀.P = t.P) ∧
  ∃ c : Corr, c.shift t.P = c ∧ (∀ z ∈ shell 0 Sector.R, c.Regular 5 z) ∧
    ∀ n : ℤ, Telescope.BaseTest T s₀.i (Bichar.shift (n * s₀.P) t.i) U ∧
      Telescope.WeakTest T s₀.fi (Bichar.shift (n * s₀.P) t.fi) (c.shift (n * s₀.P)) U

class RecutAPI [SiteCore] : Prop where
  pack {φ : Farm} {R : ℝ} {s₀ : Shell} {n : ℕ} (hn : 0 < n)
    {t : Hy Shell} {c ci ce : Hy Corr} (h₀ : Header φ R s₀)
    (h : HeaderLimit φ R t c ci ce (s₀.rep n)) {T : ℝ} (hT : 1 ≤ T) :
    Ev (Recut s₀ t T)
  unpack {φ : Farm} {R : ℝ} {s₀ : Shell} {t : Hy Shell} {T : Hy ℝ}
    (h₀ : Header φ R s₀) (hT : Near atTop T) (h : Ev (Recut s₀ t T)) :
    (∃ c : Hy Corr, ICycle t c s₀ Sector.R) ∧
    ∀ n : Hy ℤ, BaseLimit uf (fun _ => Bichar.shift (n * s₀.P) t.i) s₀.i
      {z | rad (sp z) < 0.14}

namespace Recut
export RecutAPI (pack unpack)
end Recut

/-! ## Fixed-placement API -/

variable [SiteCore]

/-- If the placed shell has a tangency, the background pin reading is
small on scale `δ`. -/
def PinPrecision (φ : Farm) (s₀ : Shell) (e₀ : Phase) (s t : Hy Shell) (δ : Hy ℝ) : Prop :=
  φ.pinned = true →
  Ev (∃ e, Pin.Tangency t.e t.P φ.K e) →
    ∀ D : Pin.Device, D.Centered s₀.e s₀.P (Pin.cage φ.K) e₀ →
      Near (𝓝 0) (D.read s.e s.P / δ)

/-- The background lies on a pin-dial disk within a narrow range. -/
def OnDisk (s₀ : Shell) (s : Hy Shell) (b : Hy ℝ) : Prop :=
  ∃ g : ℝ → Fabric, Dance.SmoothDisk g ∧ g 0 = s₀.g ∧
    Ev (∃ x : ℝ, |x| ≤ b ^ 950000 ∧ g x = s.g)

section

variable (φ : Farm) (R : ℝ) (s₀ : Shell) (e₀ : Phase) (s t : Hy Shell)
  (b r L : Hy ℝ) (d : Hy Kit)

/-- Common setup. Period already fixed in `s₀`; strong variation `s`
is the background of placement; `t` is the result.
The cap for optical tests is a little larger than the one needed. -/
structure Trial : Prop where
  seed : Header φ R s₀
  tangent : φ.pinned = true → Pin.Tangency s₀.e s₀.P φ.K e₀
  bg : StrongShell φ uf (@s) s₀
  same : Ev (t.p = s₀.p)
  coated : Ev (Coated φ t)
  ma : Ev (Damping.Ma (1.01 / φ.θ.S) t.g)
  kit : Ev (d.period = s₀.p ∧ d.g = s.g ∧ d.f = s.f)
  tube : Ev (∀ i, d.big i → (d.vertex i).x ∈ domI ∧ rad (sp (toI (d.vertex i).x)) ≤ 0.01)
  margin : ∃ a : ℝ, cut R < a ∧ Ev (a ≤ d.cap)
  b_small : Near (𝓝[>] 0) b
  r_small : Near (𝓝[>] 0) r
  wide : Near atTop L

structure PowerTrial : Prop extends Trial φ R s₀ e₀ s t b r L d where
  clean₀ : s₀.g = s₀.f
  clean : Ev (s.g = s.f)
  tends : TendsCOn 0 uf (fun _ => t.g) s₀.g X
  w14 : W14 t.g s₀.g
  power : Ev (∃ J ≥ φ.θ.G + 5, ∃ Ph H, Optic.Power J Ph L b r d t.g t.f H)

structure LensTrial : Prop extends Trial φ R s₀ e₀ s t b r L d where
  lens : Ev (∃ J H, Optic.LensOps J L b r d t.g t.f H)

/-- Conclusions for strong placement. -/
structure PowerPayload : Prop where
  limit : ∃ c : Hy Corr, HeaderLimit φ R t c (iCorr t c s₀) (eCorr t c s₀) s₀
  pin : PinPrecision φ s₀ e₀ s t (b ^ 950000)
  ballist : OnDisk s₀ s b → Ev (Ballist s₀ t b)

/-- Conclusions for weak placement. -/
structure LensPayload : Prop where
  limit : HeaderLimit φ R t Corr.unit (iCorr t Corr.unit s₀) (eCorr t Corr.unit s₀) s₀
  lite : Lite uf (fun _ => t.i) s₀.i {z | rad (sp z) < 0.14}
  tends : TendsCOn 1 uf (fun _ => t.i) s₀.i {z | φ.rho < rad (sp z)}
  pin : PinPrecision φ s₀ e₀ s t r
  red (τ : Hy ℝ) : Near (𝓝 0) (r⁻¹ • (t.red τ - s.red τ))

end

class PayloadAPI : Prop where
  strong {φ : Farm} {R : ℝ} {s₀ : Shell} {e₀ : Phase} {s t : Hy Shell}
    {b r L : Hy ℝ} {d : Hy Kit} :
    PowerTrial φ R s₀ e₀ s t b r L d → PowerPayload φ R s₀ e₀ s t b
  weak {φ : Farm} {R : ℝ} {s₀ : Shell} {e₀ : Phase} {s t : Hy Shell}
    {b r L : Hy ℝ} {d : Hy Kit} :
    LensTrial φ R s₀ e₀ s t b r L d → LensPayload φ R s₀ e₀ s t r

namespace PowerTrial
export PayloadAPI (strong)
end PowerTrial

namespace LensTrial
export PayloadAPI (weak)
end LensTrial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight
