module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.Apex

/-!
# The stationary unmodulated row

Part of the reflecting proof, ADS hmem. This is an internal interface
for the Hartree problem. It covers the unmodulated row (including the
stress calculation), the gap tests needed for linearization, and some
building blocks for general modulations. In particular:

* We obtain genuine stationarity; we also control certain linear problems
  even when they are cut off by Galerkin projection (at a very high level,
  much higher than the bands in the final conclusions).
* For the coupled transverse Hessian we ask here only for **point**
  spectrum exclusion on each single longitude mode, with pins.
* We include tests on other widths (leading up to harmonic detuning).
* The stress law is in **secant** form. This and liftability suffice;
  we won't need a general derivative theory for these unmodulated solvers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack

section

variable [Zoom]

/-- Leading state. -/
def Species.template : Species → Orbital
  | .narrow | .sat => squeezed
  | .broad => Point.ground
  | .outer o => Point.seed o.2

/-- Template control in every oscillator Sobolev norm. In particular,
this fixes phase up to an infinitesimal. -/
structure GoodShape (i : Species) (w : Orbital) : Prop where
  soft : SoftZ w
  unit : kip2 w w = 1
  centered : Centered i w
  approx (j) : sob j (w - i.template) ≺ₖ 1

structure ActiveShape (primary : Bool) (u : States) : Prop where
  good {i} : i ∈ active primary → ∀ ψ, GoodShape i (u i ψ)
  lifts {i} : i ∈ active primary → Lifts (Function.uncurry (u i))

/-- A full solution on active species, constant in longitude in an
unmodulated chamber. -/
structure Unmod (primary : Bool) (p : Pairing) (u : States) : Prop
    extends ActiveShape primary u where
  sound : p.Sound primary
  uniform : p.Uniform primary
  const {i} : i ∈ active primary → ∀ ψ, u i ψ = u i 0
  real {i} : i ∈ active primary → ∀ y, (u i 0 y).im = 0
  station {i} : i ∈ active primary → ∀ ψ,
    p.op primary u i ψ (u i ψ) = p.cost primary u i ψ • u i ψ

namespace Pairing

variable (p : Pairing) (primary : Bool) (u : States)

/-- Cost at the origin for the narrow ruling. -/
def center (ψ : K) : K :=
  ∑ j ∈ (active primary).filter (·.side ≠ false), ∫ᶻ t,
    (1 - K.cos t) * p.m j (ψ-t) *
      (qPot 1 (p.width j (ψ-t)) (-j.σ * t/2) (u j (ψ-t)) (u j (ψ-t)) 0).re
    ∂circleZ

/-- Trap for a tester of width `s` on the narrow side, centered and
rescaled; quadratic regime. -/
def smallTarget (s ψ : K) (v : Orbital) : Orbital :=
  ((s / p.screen)^2)⁻¹ •
    (p.potential primary u u false s ψ v - p.center primary u ψ • v)

/-- Similarly for a wide tester; point-trap regime. -/
def farTarget (b : Bool) (s ψ : K) (v : Orbital) : Orbital :=
  p.potential primary u u b s ψ v - K.log s • v

end Pairing

namespace Static

/-- Elliptic estimate. We consider the operator minus a spectral
parameter of bounded size, compressed to the Galerkin space. We
control order `j` by order zero and the residual in order `j`. Note
there is **no haze loss**. -/
def Ellipse (T : Orbital → Orbital) : Prop :=
  ∀ (j : ℕ) {e : K} {v}, e ≲ₖ 1 → Gal ceiling v →
    sob j v ≲ₖ knorm2 v + sob j (kProj ceiling (T v - e • v))

/-- A choice of the passive satellite at one longitude, for a distant
chamber. -/
structure SatelliteOK (p : Pairing) (u : States) (ψ : K) (w : Orbital) (e : K) : Prop where
  good : GoodShape .sat w
  phase : (kip2 squeezed w).im = 0
  station : p.op false u .sat ψ w = e • w
  cost : (e - p.center false u ψ) / ((p.width .sat ψ / p.screen)^2) - Point.gap ≺ₖ 1
  elevated (j) {v} : Gal ceiling v → kip2 w v = 0 →
    sob j v ≲ₖ p.f .sat ψ * sob j (kProj ceiling (p.op false u .sat ψ v - e • v))

/-- Tests at other widths. For instance `extract` lets us replace a
quasimode by a mode (Galerkin). -/
structure Mesh (primary : Bool) (p : Pairing) (u : States) : Prop where
  small {s} (ψ) : 0 < s → s ≺ₖ p.screen → Ellipse (p.smallTarget primary u s ψ)
  far {b s} (ψ) : p.Uniform primary → (∀ i ∈ active primary, ∀ θ, u i θ = u i 0) →
    0 < s → ((b = true ∧ s ≐ₖ p.screen) ∨ (primary = false ∧ s ≐ₖ halo)) →
    Ellipse (p.farTarget primary u b s ψ)
  extract (b) {s} (ψ e : K) {v} : 0 < s → Price 0 s → Gal ceiling v → knorm2 v = 1 →
    ∃ w, Gal ceiling w ∧ knorm2 w = 1 ∧ ∃ x : K,
      kProj ceiling (p.potential primary u u b s ψ w) = x • w ∧
      |x - e| ≤ knorm2 (kProj ceiling (p.potential primary u u b s ψ v - e • v))

def Trig (primary : Bool) (k : K) (v : States) : Prop :=
  ∀ i ∈ active primary, ∃ a b : Orbital, ∀ ψ, v i ψ = K.cos (k * ψ) • a + K.sin (k * ψ) • b

/-- Single-mode transverse eigenproblem. Note the equality for all
`ψ`; the variable in the pin slot is unrestricted. -/
structure Eigen (primary : Bool) (p : Pairing) (u : States)
    (k e : K) (v : States) (g : Pin) : Prop where
  int : IntK k
  trig : Trig primary k v
  half {i} : i ∈ active primary → ∀ ψ y,
    v i (ψ + K.pi) y = i.parity • v i ψ (arr2 (y 0) (-y 1))
  gal {i} : i ∈ active primary → ∀ ψ, Gal ceiling (v i ψ)
  tangent {i} : i ∈ active primary → ∀ ψ, kip2 (u i ψ) (v i ψ) = 0
  station {i} : i ∈ active primary → ∀ ψ,
    kProj ceiling (p.diagonal primary u i ψ (v i ψ) +
      perp (u i ψ) (p.exchange primary u v i ψ + p.pinOp i ψ g (u i ψ))) = e • v i ψ
  moment : p.moment u v = e • g

/-- The broader state's anisotropy tested by swapping axes. -/
def anis (u : States) : Orbital :=
  fun y => u .broad 0 y - u .broad 0 (arr2 (y 1) (y 0))

/-- Data for the stress test (on active species of a distant chamber).
Wellposedness will be handled by a more general linear solver. -/
structure Response (p : Pairing) (u v : States) : Prop where
  trig : Trig false 1 v
  exact_sol : ∃ g, p.Solves false u (p.oddForce u) 0 v g
  wave : ActiveWave false 1 v
  even {i} : i ∈ active false → ∀ ψ y,
    v i ψ (arr2 (-y 0) (y 1)) = v i ψ y

structure Builder (b : Bool → Pairing → States) : Prop where
  solves {p : Pairing} {primary} :
    p.Sound primary → p.Uniform primary → Unmod primary p (b primary p)
  joint {A X : Type} [Reps A X] {p : A → Pairing} {t : Set A} {primary} :
    Pairing.Joint p t primary → (∀ a ∈ t, (p a).Sound primary) →
    (∀ a ∈ t, (p a).Uniform primary) → ∀ i ∈ active primary,
      LiftsOn (fun x : A × Y => b primary (p x.1) i 0 x.2) (t ×ˢ Set.univ)

/-- Predicted leading stress (scaled), using the weights at tuning
coordinate zero. -/
def pressure (k : Kit) : K :=
  2 * ∑ o : Outer, k.α o * k.b o * Point.chi o.2

def pressureSlope (k : Kit) : K :=
  2 * k.α tunedOuter * Point.chi false

end Static
end

namespace Static

class API : Prop where
  mesh : ∀ [Zoom] {p : Pairing} {primary u},
    p.Sound primary → ActiveShape primary u → Mesh primary p u

  satellite : ∀ [Zoom] {p : Pairing} {u},
    p.Sound false → ActiveShape false u → ∀ ψ, ∃ w e, SatelliteOK p u ψ w e

  build : ∀ [Zoom], ∃ b, Builder b

  doublet : ∀ [Zoom] {p u}, Unmod true p u → DoubletOK u p.ratio

  broad : ∀ [Zoom] {p u}, Unmod false p u →
    SchwartzCap Ultra.Budget.base slipRoot (u .broad 0 - Point.ground)

  gap : ∀ [Zoom], ∃ c : ℝ, 0 < c ∧ ∀ {p u},
    Unmod false p u → Gap p u (K.real c)

  elevated : ∀ [Zoom] {p u primary}, Unmod primary p u →
    ∀ (j : ℕ) {i ψ v}, i ∈ active primary → Gal ceiling v → kip2 (u i ψ) v = 0 →
      sob j v ≲ₖ[haze] sob j (kProj ceiling (p.diagonal primary u i ψ v))

  exclude : ∀ [Zoom] {p u primary}, Unmod primary p u →
    ∀ {k e v g}, Eigen primary p u k e v g → e ≺ₖ[haze] 1 →
      (∀ i ∈ active primary, v i = 0) ∧ g = 0

  /-- Quantitative anisotropy estimate. Note uniformity in the kit;
  the bound tracks suppression by the width on the Cartesian species.
  Used for the satellite resonance test. -/
  anis_bound : ∀ [Zoom], ∃ C : ℝ, ∀ {k : Kit} {f z u},
    k.Plain → k.Tuned f → z ≺ₖ 1 → Unmod false (k.uniform f z) u →
      sob 8 (anis u) ≤ K.real C * (mu / halo ^ 2) * (k.b (false, true) / k.α (false, true)^2)

  stress : ∀ [Zoom] {k : Kit} {f z u v}, k.Plain → k.Tuned f → z ≺ₖ 1 →
    Unmod false (k.uniform f z) u → Response (k.uniform f z) u v →
      mu * (k.uniform f z).stress u v - pressure k ≺ₖ 1

  secant : ∀ [Zoom] {k : Kit} {f z z' u u' v v'},
    k.Plain → k.Tuned f → z ≺ₖ 1 → z' ≺ₖ 1 → z ≠ z' →
    Unmod false (k.uniform f z) u → Unmod false (k.uniform f z') u' →
    Response (k.uniform f z) u v → Response (k.uniform f z') u' v' →
      mu * ((k.uniform f z).stress u v - (k.uniform f z').stress u' v') -
        pressureSlope k * (z - z') ≺ₖ z - z'

end Static

/-! ## Basics on good shapes -/

variable [Zoom]

theorem gal_ceiling [ModeTheory] [RotateTheory] {w : Orbital} {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 10) (h : Band r w) : Gal ceiling w :=
  (gal_iff unitary_one _ h.softZ).mpr fun _ hne =>
    let hm := valid_kCoeff _ _ _ hne
    let hp := hm.price_deg_iff.mpr ((band_iff_kCoeff unitary_one h.softZ hr).mp h _ hne)
    (le_abs_self _).trans (hp.high (show -20 < _ by linarith)).abs_lt_mon.le

theorem band_ceiling [ModeTheory] [RotateTheory] {w : Orbital}
    (h : Gal ceiling w) : Band 10 w :=
  h.band (by norm_num) (by norm_num; exact ceiling_price.price)

variable [Point.Apex]

namespace Species

variable (i : Species)

theorem template_tame : SchwartzCap Ultra.Budget.base 1 i.template := by
  cases i with
  | narrow | sat => exact Point.Apex.peak.squeeze_tame
  | broad => exact Point.Apex.peak.tame false
  | outer o => exact Point.Apex.peak.tame o.2

theorem template_soft : SoftZ i.template := i.template_tame.band.softZ

theorem template_unit : kip2 i.template i.template = 1 := by
  cases i with
  | narrow | sat => exact Point.Apex.peak.squeeze_unit
  | broad => exact Point.Apex.peak.unit false
  | outer o => exact Point.Apex.peak.unit o.2

theorem template_mirror : Point.Mirror i.cart i.template := by
  cases i with
  | narrow | sat => exact Point.Apex.peak.squeeze_mirror
  | broad => exact Point.Apex.peak.mirror false
  | outer o => exact Point.Apex.peak.mirror o.2

theorem template_real (y) : (i.template y).im = 0 :=
  i.template_mirror.real _

theorem template_centered : Centered i i.template := by
  intro y
  refine ⟨i.template_mirror.horiz _, ?_⟩
  rw [i.template_mirror.vert]
  cases b : i.cart <;> simp [parity, b]

theorem template_good [SobTheory] : GoodShape i i.template := by
  refine ⟨i.template_soft, i.template_unit, i.template_centered, fun j => ?_⟩
  rw [sub_self, (sob_eq_zero (u := 0) SoftZ.zero j).mpr rfl, kstrict_one_iff, abs_zero]
  intro r hr
  simpa only [map_zero] using K.real_strictMono hr

theorem template_sob [SobTheory] (j) : sob j i.template ≲ₖ 1 :=
  (schwartzCap_iff_sob.mp i.template_tame).2 j

end Species

namespace GoodShape

variable [SobTheory] {i : Species} {w : Orbital}

theorem sob_bound (h : GoodShape i w) (j) : sob j w ≲ₖ 1 := by
  have le := sob_add_le (u := w - i.template) (h.soft.sub i.template_soft) i.template_soft j
  rw [sub_add_cancel] at le
  exact (KBound.of_le (sob_nonneg ..) le).trans
    ((h.approx j).bound.add (i.template_sob j))

theorem lowTame (h : GoodShape i w) : LowTame w :=
  lowTame_iff_sob.mpr ⟨h.soft, fun j => (h.sob_bound j).up⟩

theorem band (h : GoodShape i w) : Band 0 w := h.lowTame.band

theorem tame (h : GoodShape i w) : SchwartzCap Ultra.Budget.base 1 w :=
  schwartzCap_iff_sob.mpr ⟨h.band, h.sob_bound⟩

theorem gal [ModeTheory] [RotateTheory] (h : GoodShape i w) : Gal ceiling w :=
  gal_ceiling le_rfl (by norm_num) h.band

theorem close (h : GoodShape i w) : knorm2 (w - i.template) ≺ₖ 1 :=
  sob_zero (h.soft.sub i.template_soft) ▸ h.approx 0

end GoodShape

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart
