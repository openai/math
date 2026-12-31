module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Density
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Banked
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Density
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Transport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.BankAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstReductionGasIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveLawGas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointBound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymIter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.GasPack

-- end internal

/-!
# Density moment identity

Bridge to reduction-level gas estimates. Main result:
`Background.moment`, identifying the moment from aggregate density
with the gas moment plus linearization, up to quadratic error.
Also `Background.bright`, transferring brightness from the background
to the cylinder construction. The remaining public API is about
building the propagation input hypotheses.

* Radial projection to the reduction-level frequency convention
  (homogeneous brightness). It preserves the moment, intertwines
  transport, and gives exact gas launch data on projection of our
  aggregate density.
* Norm bridges between propagation and reduction.
* Conclude the moment estimate by invoking the reduction gas Taylor
  estimate (`gas_taylor`, using the gentleness regime for the
  propagation error, and the banked hypotheses for the gas estimates).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll

open scoped Dominance

open Set Filter
open scoped Topology Accelerate FastAdditive

set_option autoImplicit false

attribute [local instance] Run.curr

open Gauge MeasureTheory

-- begin internal

open scoped EstAuto

/-! ## Radial projection

To feed the aggregate density to the reduction-level gas stability estimate,
we project compact frequency profiles to homogeneous brightness by
radial integration (`project`, `fan`).
-/

def project (f : X 3 → ℝ) (ξ : X 3) :=
  ∫ r in Ioi (0 : ℝ), r^3 * f (r • ξ)

/-- Homogeneous degree -4. -/
def WeightFour (f : X 3 → ℝ) : Prop :=
  ∀ ξ (a : ℝ), 0 < a → f (a • ξ) = a⁻¹ ^ 4 * f ξ

lemma project_fourth (f : X 3 → ℝ) : WeightFour (project f) := by
  intro ξ a ha
  have e := integral_comp_mul_right_Ioi (fun r => r^3 * f (r • ξ)) 0 ha
  simp only [mul_pow, smul_eq_mul, zero_mul] at e
  rw [show a⁻¹ ^ 4 = a⁻¹ ^ 3 * a⁻¹ by ring, mul_assoc]
  unfold project
  rw [← e, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
  rw [smul_smul]
  field_simp

lemma WeightFour.zero {f : X 3 → ℝ} (h : WeightFour f) : f 0 = 0 := by
  have e := h 0 2 (by norm_num)
  rw [smul_zero] at e
  linarith

lemma WeightFour.ext {f g : X 3 → ℝ} (hf : WeightFour f) (hg : WeightFour g)
    (h : ∀ ξ, len ξ = 1 → f ξ = g ξ) : f = g := by
  funext ξ
  by_cases hx : ξ = 0
  · rw [hx, hf.zero, hg.zero]
  rw [← len_smul_ang ξ, hf _ _ (len_pos.mpr hx), hg _ _ (len_pos.mpr hx), h _ (len_ang hx)]

/-- Windowing a brightness and projecting back gives the identity. -/
lemma project_window {f : X 3 → ℝ} (hf : WeightFour f) :
    project (fun ξ => Red.shell ξ * f ξ) = f := by
  have w : ∫ r in Ioi (0 : ℝ), Red.window r ^ 2 / r = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, Red.window_spec.2.2]
    intro x hx
    have hz : Red.window x = 0 :=
      not_ne_iff.mp fun h => hx (zero_lt_one.trans (Red.window_spec.2.1 _ h).1)
    simp [hz]
  refine (project_fourth _).ext hf (fun ξ hξ => ?_)
  refine Eq.trans ?_ (one_mul _)
  rw [← w, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro r (hr : 0 < r)
  dsimp only
  rw [Red.shell, hf _ _ hr, len_smul, abs_of_pos hr, hξ, mul_one]
  field_simp

lemma kernel_dil (G : Mat 4) {a : ℝ} (ha : 0 < a) (ξ : X 3) :
    Red.kernel G (a • ξ) = a • Red.kernel G ξ := by
  have hd := Ray.vel_dil G 0 ha.le ξ
  rw [mul_zero] at hd
  funext i j
  simp only [Red.kernel, hd, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- Projection computes moments against the degree-one kernel. -/
lemma polar_project {G : Mat 4} (hg : Temporal G) {f : X 3 → ℝ}
    {s : Set (X 3)} (hs : IsCompact s) (hs0 : ∀ {ξ}, ξ ∈ s → ξ ≠ 0)
    (hc : ContinuousOn f s) (hf : Function.support f ⊆ s) :
    (∫ ξ, f ξ • Red.kernel G ξ) = ∫ ξ, project f ξ • Red.kernel G ξ ∂area 3 := by
  have ki : ContinuousOn (Red.kernel G) s := by
    intro ξ hξ
    exact ((Red.smoothKernel hg (hs0 hξ)).continuousAt.comp
      (f := fun r => (G, r)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hi : Integrable (fun ξ => f ξ • Red.kernel G ξ) :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_smul_subset_left ..).trans hf)).mp ((hc.smul ki).integrableOn_compact hs)
  rw [← integral_unpolar (by decide), integral_prod_symm _ ((integrable_unpolar (by decide) _).mpr hi)]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [integral_radVol, project, ← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  rw [kernel_dil G hr, smul_smul, smul_smul]
  congr 1; ring

lemma project_bd {f : X 3 → ℝ} {R K : ℝ} (hR : 0 < R) (hs : ∀ η, f η ≠ 0 → len η ≤ R)
    (hb : ∀ η, η ≠ 0 → |f η| ≤ K) {ξ : X 3} (hξ : len ξ = 1) :
    |project f ξ| ≤ R ^ 4 * K := by
  unfold project
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (s := Ioc 0 R) Ioc_subset_Ioi_self]
  · rw [show R ^ 4 * K = R ^ 3 * K * volume.real (Ioc 0 R) by
          rw [Real.volume_real_Ioc_of_le hR.le, sub_zero]; ring,
        ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr.1 _)]
    exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 _)
      (hb _ (smul_ne_zero hr.1.ne' (ne_zero_of_mem_shell hξ))) (abs_nonneg _) (pow_nonneg hR.le _)
  · intro r hr
    refine mul_eq_zero_of_right _ (not_ne_iff.mp fun h => hr.2 ⟨hr.1, ?_⟩)
    simpa only [len_smul, abs_of_pos (show 0 < r from hr.1), hξ, mul_one] using hs _ h

/-! ## Projected brightness -/

/-- Radially projected brightness. -/
def fan (D : Br) : Br := fun x => project (D x)

/-- Restoring actual frequencies, the weight multiplying the projected
brightness agrees with the gas equation. -/
lemma dark (D : Br) :
    (fun p : P => (len p.1)⁻¹ ^ 2 * fan D p.1 p.2) =
    (fun p : P => ∫ r in Ioi (0 : ℝ), r^3 * actual D (p.1, r • p.2)) := by
  funext ⟨x, ξ⟩
  dsimp only [actual]
  simp_rw [smul_comm (len x), mul_left_comm _ (len x ^ 2)]
  rw [integral_const_mul]
  by_cases hx : x = 0
  · simp [hx]
  have := len_pos.mpr hx
  change _ = _ * project (D x) (len x • ξ)
  rw [project_fourth _ _ _ this, fan]
  field_simp

lemma wind_dil {a : ℝ} (ha : 0 < a) (g : Met) (x : X 4) (ξ : X 3) :
    Red.wind g x (a • ξ) = ((Red.wind g x ξ).1, a • (Red.wind g x ξ).2) := by
  unfold Red.wind
  rw [show (x.tail, a • ξ) = Ray.dil a (x.tail, ξ) from rfl, Ray.rhs_dil g ha]
  rfl

section

variable [Trial]

lemma span_pos : 0 < span := zero_lt_one.trans_le span_one

/-- Hypotheses for projecting an aggregate density. -/
structure Record (D : Br) : Prop where
  band : ∀ {x ξ}, D x ξ ≠ 0 → Band ξ
  reg : ∀ {p : P}, p.1 ≠ 0 → CAt 1 (Function.uncurry D) p
  zero (ξ) : D 0 ξ = 0
  bd : ∃ K : ℝ, ∀ x ξ, |D x ξ| ≤ K

lemma band_ne {ξ : X 3} (h : Band ξ) : ξ ≠ 0 :=
  len_pos.mp ((inv_pos.mpr span_pos).trans_le h.1)

lemma band_compact : IsCompact {ξ | Band ξ} :=
  (isCompact_closedBall (0 : X 3) span).of_isClosed_subset band_closed fun ξ h => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_len _).trans h.2

namespace Record
open scoped Est Price

variable {D : Br} (h : Record D) {p : P}
include h

lemma sup {x : X 4} (ξ : X 3) (hn : D x ξ ≠ 0) : len ξ ≤ span := (h.band hn).2

lemma cont {x : X 4} (hx : x ≠ 0) : Continuous (D x) :=
  continuous_iff_continuousAt.mpr fun ξ =>
    (h.reg (p := (x, ξ)) hx).continuousAt.comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl

lemma compact (x : X 4) : HasCompactSupport (D x) :=
  .of_support_subset_isCompact band_compact fun _ => h.band

lemma fan_zero : fan D 0 = 0 := by funext ξ; simp [fan, project, h.zero]

lemma actual_reg (hx : p.1 ≠ 0) : CAt 1 (actual D) p := by
  have l : CAt 1 (fun q => len q.1) p := (contDiffAt_len hx).comp p contDiffAt_fst
  exact (l.pow 2).mul ((h.reg (p := (p.1, len p.1 • p.2)) hx).comp p
    (g := Function.uncurry D) (contDiffAt_fst.prodMk (l.smul contDiffAt_snd)))

lemma actual_band (hn : actual D p ≠ 0) : len p.1 * len p.2 ≤ span := by
  simpa only [len_smul, abs_of_nonneg (len_nonneg _)] using h.sup _ (right_ne_zero_of_mul hn)

lemma wind_band {g : Met} (hn : windD g (actual D) p ≠ 0) : len p.1 * len p.2 ≤ span := by
  have c : IsClosed {q : P | len q.1 * len q.2 ≤ span} :=
    isClosed_le (by fun_prop) continuous_const
  by_contra hp
  have e : actual D =ᶠ[𝓝 p] 0 :=
    (c.isOpen_compl.eventually_mem hp).mono fun _ hx => not_ne_iff.mp fun ne => hx (h.actual_band ne)
  exact hn (by simp [windD, e.fderiv_eq])

/-- To differentiate projected brightness (with the radius weight;
see `dark`), differentiate inside the integral using the lift. This
works by `actual_band`: locally the radial support is uniformly bounded. -/
lemma jet (hx : p.1 ≠ 0) (hp : p.2 ≠ 0) :
    IntJet 1 (volume.restrict (Ioi (0 : ℝ))) (fun q r => r^3 * actual D (q.1, r • q.2)) p := by
  let L := fun q : P => len q.1 * len q.2
  have hc : Continuous L := by unfold L; fun_prop
  have l : 0 < L p := mul_pos (len_pos.mpr hx) (len_pos.mpr hp)
  refine intJet_compact_support (isCompact_Icc (a := -(span/(L p/2))) (b := span/(L p/2))) ?_ ?_
  · intro r _
    unfold Function.uncurry
    est [h.actual_reg (p := (p.1, r • p.2)) hx]
  · filter_upwards [hc.continuousAt.eventually (le_mem_nhds (half_lt_self l))] with q hq
    intro r hr
    have b := h.actual_band (right_ne_zero_of_mul hr)
    rw [len_smul, mul_left_comm] at b
    exact abs_le.mp ((le_div_iff₀ (half_pos l)).mpr
      ((mul_le_mul_of_nonneg_left hq (abs_nonneg r)).trans b))

lemma reg_fan (hx : p.1 ≠ 0) (hp : p.2 ≠ 0) :
    CAt 1 (Function.uncurry (fan D)) p := by
  have c := (h.jet hx hp).reg
  rw [← dark] at c
  refine ((((contDiffAt_len hx).comp p contDiffAt_fst).pow 2).mul c).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually_ne hx] with q hq
  simp [Function.uncurry, (len_pos.mpr hq).ne']

lemma gas : Red.Gas 4 (fan D) := by
  obtain ⟨K, b⟩ := h.bd
  exact ⟨congrFun h.fan_zero, fun _ => (project_fourth _).zero,
    fun _ => project_fourth _, fun x ξ => h.reg_fan (p := (x, ξ)),
    _, fun _ _ => project_bd span_pos h.sup (fun _ _ => b ..)⟩

/-- Gas transport of brightness is radius cubed times the projection
of the derivative (punctured flow, actual frequencies) of the lift.
This follows from homogeneity of the flow. -/
lemma tr_fan (g : Met) (hx : p.1 ≠ 0) (hp : p.2 ≠ 0) :
    Red.tr g (fan D) p.1 p.2 =
      len p.1 ^ 3 * project (fun η => windD g (actual D) (p.1, η)) p.2 := by
  rw [Red.tr, ite_eq_right hp, dark, Prod.mk.eta, (h.jet hx hp).fderiv_apply le_rfl]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro r hr
  dsimp only
  rw [windD, wind_dil hr]
  have i := Moves.id p (Red.wind g p.1 p.2)
  have m := i.fst.pair ((Moves.const _ _ r).smul i.snd)
  have z := (Moves.const _ _ (r^3)).mul (m.trans (.of_diff (h.actual_reg (p := (p.1, r • p.2)) hx).diff1))
  simpa only [zero_smul, zero_mul, add_zero] using z.velocity

lemma tr_bd (g : Met) {K : ℝ} (hK : 0 ≤ K)
    (herr : ∀ p, p.1 ≠ 0 → p.2 ≠ 0 → |windD g (actual D) p| ≤ len p.1 * K)
    (x : X 4) (ξ : X 3) (hξ : len ξ = 1) :
    |Red.tr g (fan D) x ξ| ≤ span ^ 4 * K := by
  have hn := ne_zero_of_mem_shell hξ
  by_cases hx : x = 0
  · rw [Red.tr, ite_eq_right hn, hx, len_zero, zero_pow (by decide), zero_mul, abs_zero]
    positivity
  have l := len_pos.mpr hx
  rw [h.tr_fan (p := (x, ξ)) g hx hn]
  dsimp only
  have e := project_bd (K := len x * K) (f := fun η => windD g (actual D) (x, η)) (div_pos span_pos l)
    (fun η hη => (le_div_iff₀' l).mpr (h.wind_band (g := g) (p := (x, η)) hη))
    (fun η => herr (x, η) hx) hξ
  price +logs only [e, l, span_pos, hK]

open Red.Angular

/-- The projected brightness gives the right moment:
`Red.mom` of this brightness integrates it multiplied by `Red.shell`
against the kernel. After passing to polar coordinates, that is exactly
the integral with unprojected density. -/
lemma mom {g : Met} {x : X 4} (hx : x ≠ 0) (hg : Temporal (g x)) :
    Red.mom g (fan D) x = ∫ ξ, D x ξ • Red.kernel (g x) ξ := by
  have hc : ContinuousOn (fan D x) belt := fun ξ hξ =>
    ((h.reg_fan (p := (x, ξ)) hx (ne_zero hξ)).continuousAt.comp
      (f := fun η => (x, η)) (by fun_prop)).continuousWithinAt
  rw [polar_project hg band_compact band_ne (h.cont hx).continuousOn (fun _ => h.band),
    Red.mom, polar_project hg Red.Angular.compact ne_zero
      (shell_cont.continuousOn.mul hc) (f := fun ξ => Red.shell ξ * fan D x ξ),
    project_window (f := fan D x) (project_fourth _)]
  · rfl
  · exact fun _ hn => not_not.mp fun hz => hn (mul_eq_zero_of_left (shell_zero hz) _)

lemma initial {β δ : GasDir} (hb : Red.Gas 2 β) (hd : Red.Gas 2 δ)
    (hD : ∀ y, y ≠ 0 → ∀ ξ,
      D (X.cons 0 y) ξ = ((β y ξ + δ y ξ)*Red.window (len ξ))^2) :
    Red.initial (fan D) = (β+δ) * (β+δ) := by
  funext y
  by_cases hy : y = 0
  · ext; simp [hy, Red.initial, h.fan_zero, hb.zeroX, hd.zeroX]
  let f := fun ξ => (β y ξ + δ y ξ) * (β y ξ + δ y ξ)
  have hf : WeightFour f := by
    intro ξ t ht
    simp only [f, hb.hom _ _ _ ht, hd.hom _ _ _ ht]
    ring
  have e : D (X.cons 0 y) = (fun ξ => Red.shell ξ * f ξ) := by
    funext ξ
    rw [hD _ hy]
    unfold Red.shell f
    ring
  exact (congrArg project e).trans (project_window hf)

end Record
end

section

variable [Run] {b j : ℋ Cell} {r : ℋ ℝ} {e : ℝ}

lemma Low.record (h : Low b j r) : Ev (Record (density b j)) := by
  have hr : Ev (∀ p : P, p.1 ≠ 0 → CAt 1 (Function.uncurry (density b j)) p) :=
    Ev.forall_iff.mpr fun p => Ev.imp_iff.mpr fun hx =>
      (h.density_sym (x := p.1) hx p.2).uc 1 le_top
  obtain ⟨K, -, hb⟩ := Dom.uniform (G := N.g) (x := Function.uncurry (density b j))
    (a := fun _ => 1) (p := fun z : P => z.1 ≠ 0)
    (fun p hx => (h.density_sym (x := p.1) hx p.2).val)
  evt [h.focused, hr, hb] with f reg hb
  have hp : 0 ≤ K := zero_le_one.trans hb.1
  refine ⟨fun hn => by_contra fun h => hn (f.off _ h), reg _, density_zero b j,
    K, fun x ξ => ?_⟩
  by_cases hx : x = 0
  · simpa [hx, density_zero] using hp
  · simpa [Function.uncurry] using hb.2 (x, ξ) hx

lemma Low.fan_initial (h : Low b j r) :
    Ev (Red.initial (fan (density b j)) = (b+j : Cell).β * (b+j : Cell).β) := by
  evt [h.record, h.initial, h.bg.inputs.gas, Inputs.gas h.var] with r i b j
  exact r.initial b j i

lemma Pert.tr (pt : Pert b j r e) :
    ∃ δ : ℋ ℝ, N.g.Dom δ (r^2) ∧
      Ev (∀ x p, len p = 1 → |Red.tr (b.g+j.g) (fan (density b j)) x p| ≤ δ) := by
  obtain ⟨K, hK, hb⟩ := Dom.uniform (G := N.g)
    (x := windD (b.g+j.g) (actual (density b j))) (a := fun p => len p.1 * r^2)
    (p := fun p => p.1 ≠ 0 ∧ p.2 ≠ 0)
    (fun p hp => pt.actual_error (p := p) (hp.mono And.left) (hp.mono And.right))
  refine ⟨span ^ 4 * (K * r^2), by dominance [span_mag], ?_⟩
  evt [hb, pt.toLow.record] with h recd
  refine recd.tr_bd _ (mul_nonneg (zero_le_one.trans h.1) (sq_nonneg _)) (fun p hx hp => ?_)
  have := len_pos.mpr hx
  rw [mul_left_comm]
  simpa [abs_of_nonneg (show 0 ≤ len p.1 * r^2 by positivity)] using h.2 p ⟨hx, hp⟩

end

/-! ## Norm bridges

We now show how to build the input hypotheses. We also need the converse,
paying variation norms from symbol estimates, for invoking gas stability.
-/

-- end internal

section

variable [Run] {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : ℋ Type} [∀ [Cur], Nonempty A]
  {f : ℋ (A → E → F)} {c s : ℋ (E → ℝ)} {U : Set E}

/-- Symbol estimates uniform across a family, with pointwise continuity
in parameters, give joint regularity. -/
public theorem families [∀ [Cur], TopologicalSpace A] (hU : IsOpen U)
    (hs : ∀ (a : ℋ A) (x : ℋ E), Ev (x ∈ U) → N.g.Sym ⊤ (f a) x (fun _ => c x) (s x))
    (hcs : Ev (∀ x ∈ U, ContinuousAt c x ∧ ContinuousAt s x))
    (hc : Ev (∀ x ∈ U, Continuous (fun a => f a x))) :
    Family (fun _ => U) f := /-impl-/ by
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  intro n
  have hr : Ev (∀ a x, x ∈ U → CAt (n+1) (f a) x) :=
    Ev.forall_dep.mpr fun a => Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => by
      simpa only [Nat.cast_add, Nat.cast_one] using (hs a x hx).uc (n+1) le_top
  have hb : Ev (∀ m ≤ n, ∃ K, ∀ a x, x ∈ U →
      ‖iteratedFDeriv ℝ (m+1) (f a) x‖ ≤ K * |s x * c x ^ (m+1)|) := by
    refine (eventually_all_finite (finite_Iic n)).mpr fun m _ => ?_
    obtain ⟨K, -, hK⟩ := Dom.uniform (G := N.g)
      (x := fun z : A × E => iteratedFDeriv ℝ (m+1) (f z.1) z.2)
      (a := fun z => s z.2 * c z.2 ^ (m+1))
      (p := fun z => z.2 ∈ U)
      (fun z hz => (hs z.1 z.2 hz).iter_iso _ le_top)
    exact hK.mono fun h => ⟨K, fun a x => h.2 (a, x)⟩
  evt [hcs, hc, hr, hb]
  intro a x hx
  refine joint_of_bdd_on (hU.preimage continuous_snd) (fun z hz => (hc _ hz).continuousAt)
    (fun z => hr _ _) (fun z hz m hm => ?_) hx
  obtain ⟨K, hK⟩ := hb m (by exact_mod_cast hm)
  have ht := (continuousAt_const (y := K)).mul
    (((hcs _ hz).2.mul ((hcs _ hz).1.pow (m+1))).abs)
  obtain ⟨C, hC⟩ := ht.tendsto.isBoundedUnder_le
  refine ⟨C, ?_⟩
  filter_upwards [(hU.preimage continuous_snd).mem_nhds hz,
    continuousAt_snd.eventually hC] with w hw hw'
  exact (hK _ _ hw).trans hw'

end

section

variable [Run] {A : ℋ Type} [∀ [Cur], TopologicalSpace A] [∀ [Cur], Nonempty A]

/-- Joint regularity for a family of cells follows from continuity
in the parameter (pointwise), given the cell bounds. -/
public theorem jcell {B : ℋ (A → Cell)} {cost size : ℋ ℝ}
    (h : ∀ a : ℋ A, Inputs cost size (B a).g (B a).β)
    (hg : Ev (∀ x, x ≠ 0 → Continuous (fun a => (B a).g x)))
    (hβ : Ev (∀ x ξ, x ≠ 0 → ξ ≠ 0 → Continuous (fun a => (B a).β x ξ))) :
    JCell B := /-impl-/ by
  refine ⟨?_, ?_⟩
  · refine families (isOpen_ne_fun continuous_id continuous_const)
      (c := fun x => cost / len x) (s := fun _ => size) (fun a => (h a).metric) ?_ hg
    exact Ev.all (fun x hx =>
      ⟨continuousAt_const.div continuous_len.continuousAt (len_ne_zero.mpr hx), continuousAt_const⟩)
  · refine families ((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))
      (c := fun z => |cost / len z.1| + |cost / len z.2|)
      (s := fun z => size * (len z.2)⁻¹^2) (fun a z hz => ?_) ?_
      (hβ.mono fun h _ hz => h _ _ hz.1 hz.2)
    · refine ((h a).launch z.1 z.2 (hz.mono And.left) (hz.mono And.right)).cost ?_
      rintro (_|_) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> dominance
    · evt []
      intro z hz
      have := len_ne_zero.mpr hz.1
      have := len_ne_zero.mpr hz.2
      constructor <;> fun_prop

end

-- begin internal

open Red.Sheath

section

variable [Run] {g : ℋ Met} {β : ℋ GasDir} {r : ℋ ℝ}

lemma Inputs.paid_bd (h : Inputs 1 r g β) (n : ℕ) :
    ∃ d : ℋ ℝ, N.g.Dom d r ∧
      Ev (Gear.Bd per n g d ∧ Gear.Bd per n β d) := by
  have g' : Solid N.g n g r :=
    fun x hx => by simpa only [one_div] using (h.metric x hx).lower (l := n) le_top
  have β' : Raw N.g 2 n β r :=
    fun x ξ hx hp => by
      simpa only [fees, one_div] using (h.launch x ξ hx hp).lower (l := n) le_top
  obtain ⟨a, ha, g1⟩ := g'.ubDom
  obtain ⟨b, hb, g2⟩ := β'.pack.ubDom
  refine ⟨Real.sqrt per * a + Real.sqrt per * b, ?_, ?_⟩
  · dominance [N_per, show Ev (0 ≤ (per:ℝ)) from Ev.all (Nat.cast_nonneg _)]
  evt [g1, g2, h.per_g, h.per_β, h.zero, h.gas] with g1 g2 pg pb z f
  have x := Gear.Ub.bd (k := per) (show Gear.Ub n g a from ⟨z, g1⟩) (funext pg)
  have y := Gear.Ub.bd (k := per) (show Gear.Ub n β b from ⟨f.rep, g2⟩) (funext pb)
  exact ⟨x.mono (le_add_of_nonneg_right y.nonneg),
    y.mono (le_add_of_nonneg_left x.nonneg)⟩

end

/-! Conversely, recovering angular estimates from packed norms. -/

-- end internal

section

variable [Run]

/-- Launch bounds in the packed norms, through every fixed order. -/
@[expose] public def Launch (β : ℋ GasDir) (size : ℋ ℝ) : Prop :=
  ∀ s : ℝ, Ev (Gear.Has per s β) ∧ N.g.Dom (Gear.norm per s β) size

public theorem launch_zero (size : ℋ ℝ) : Launch 0 size := /-impl-/ by
  intro s
  exact ⟨Ev.all Gear.has_zero, by simp only [Gear.norm_zero]; dominance⟩

-- begin internal

variable {β : ℋ GasDir} {r : ℋ ℝ}

lemma solidAll {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {d : ℕ} {f : ℋ (X d → F)}
    (h : ∀ n : ℕ, ∃ K : ℋ ℝ, N.g.Dom K r ∧ Ev (DSS.Ub ((n:ℝ)+1) f K)) :
    Solid N.g ⊤ f r := by
  have b (n : ℕ) : Solid N.g n f r := by
    obtain ⟨K, hk, hu⟩ := h (n+d)
    exact fun x hx => (solid_of_ub (by push_cast; linarith) hu x hx).mono hk
  exact fun x hx => ⟨fun n _ => (b n x hx).uc n le_rfl, fun w _ _ => (b _ x hx).bound w le_rfl⟩

lemma Launch.raw (h : Launch β r) : Raw N.g 2 ⊤ β r := by
  refine (solidAll (fun n => ?_)).unpack ((h 0).1.mono fun a => a.1)
  obtain ⟨a, b⟩ := h (n+1)
  exact ⟨_, b, a.mono fun h => (h.bd.ub per_pos).2⟩

-- end internal

/-- Forming propagation inputs from packed launch estimates and
symbol estimates of the metric. -/
public theorem inputs {cost size : ℋ ℝ} {g : ℋ Met} {β : ℋ GasDir}
    (hβ : Launch β size) (hc : N.Lo 0 cost)
    (hg : ∀ x : ℋ (X 4), Ev (x ≠ 0) →
      N.g.Sym ⊤ g x (fun _ => cost / len x) size)
    (symm : Ev (∀ x, x ≠ 0 → (g x).Symm))
    (per_g : Ev (DSS.Per per g)) (zero : Ev (g 0 = 0)) :
    Inputs cost size g β := /-impl-/ by
  refine ⟨hg, symm, (hβ 6).1.mono (fun h => Red.launch_gas per_pos h),
    ?_, per_g, zero, ?_⟩
  · intro x ξ hx hξ
    refine (hβ.raw x ξ hx hξ).cost ?_
    rintro (_|_) <;> simp only [fees, Sum.elim_inl, Sum.elim_inr] <;> dominance
  · evt [(hβ 0).1] with h
    exact congrFun h.periodic

variable {b : ℋ Cell} {α : ℋ Red.Anchor}

-- begin internal

lemma bank_paid (ha : Red.Banked α b) : Launch b.β 1 := by
  intro s
  obtain ⟨n, hn⟩ := exists_nat_gt s
  refine ⟨(ha.launch n).mono (fun h => h.1.lower hn.le), ?_⟩
  have : Ev (0 ≤ (per:ℝ)) := Ev.all (Nat.cast_nonneg _)
  refine (Dom.of_le (a := Real.sqrt per * bank) ?_).trans (by dominance [N_bank, N_per])
  evt [ha.launch n] with h
  rw [Real.norm_of_nonneg (Gear.norm_nonneg ..)]
  exact ((h.2.bd h.1.periodic).lower hn.le).le.trans (le_abs_self _)

-- end internal

/-- Backgrounds in the gas stability theorem give backgrounds
here, with the quantitative gentleness and temporality hypotheses. -/
public theorem background (ha : Red.Banked α b)
    (ht : Ev (∀ x, x ≠ 0 → temporalSize (b.g x) ≤ bank ^ (0.01 : ℝ)))
    (hg : Ev (Red.GentleBound b.g (((depth : ℝ)^2)⁻¹) bank)) :
    Background b := /-impl-/ by
  have mg (x : ℋ (X 4)) (hx : Ev (x ≠ 0)) : N.g.Sym ⊤ b.g x (fun _ => 1 / len x) 1 := by
    simp only [one_div]
    exact solidAll (fun n => ⟨bank, by dominance [N_bank], (ha.room n).mono fun r => r.ub.2⟩) x hx
  refine ⟨inputs (bank_paid ha) (by dominance) mg ?_ ?_ ?_, mg, ?_, hg⟩
  · exact (ha.room 0).mono fun r x hx => (r.temp x hx).lorentz.symm
  · exact (ha.room 0).mono fun r => congrFun r.has.periodic
  · exact (ha.room 0).mono fun r => r.has.1
  · evt [ha.room 0, ht] with r h
    exact fun x hx => ⟨r.temp x hx, h x hx⟩

end

/-! ## Stability identifies the moment -/

section
open scoped VDom

variable [Run] {b j : ℋ Cell} {r : ℋ ℝ} {e : ℝ} {α : ℋ Red.Anchor}

-- begin internal

lemma Variation.symmetric (hj : Variation j 1 r) : Ev (j.g.Symm) := by
  evt [Inputs.symm hj, Inputs.zero hj] with s z
  intro x
  by_cases h : x = 0
  · rw [h, z]; exact fun _ _ => rfl
  · exact s x h

lemma Pert.taylor (pt : Pert b j r e) (ha : Red.Banked α b) :
    ∃ E : ℋ ℝ, N.g.Dom E (r^2) ∧
      Ev ((∀ x p, len p = 1 →
        |fan (density b j) x p - Red.bright b x p - Red.dbright b j x p| ≤ E) ∧
        ∀ x, ‖Red.mom (b.g+j.g) (fan (density b j)) x - (Red.G b x + Red.dG b j x)‖ ≤ E) := by
  obtain ⟨K, k, t⟩ := ha.gas_taylor
  obtain ⟨d, hd, hj⟩ := Inputs.paid_bd pt.var 30
  obtain ⟨δ, f, tr⟩ := pt.tr
  refine ⟨K * (δ + d^2), by dominance, ?_⟩
  have kd : Ev (K*d ≤ 1) := by dominance [pt.neg, pt.mag]
  evt [t, hj, tr, kd, pt.var.symmetric, pt.toLow.record, pt.toLow.fan_initial]
    with t hj tr kd s recd init
  norm_num only [Nat.cast_ofNat] at hj
  exact t.2 j d δ kd s hj.1 hj.2 _ recd.gas init tr

-- end internal

/-- **Moment identity with quadratic error**. This identifies
the polarization trace source from our cylinders with the gas moment
plus its linearization. -/
public theorem Background.moment (hb : Background b) (ha : Red.Banked α b)
    (hj : Variation j 1 r) {e : ℝ} (hr : N.Mag e r) (he : e < 0)
    {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) :
    N.g.Dom
      ((∫ ξ, density b j x ξ • Red.kernel (b.g x + j.g x) ξ) - (Red.G b x + Red.dG b j x))
      (r^2) := /-impl-/ by
  have pt : Pert b j r e := ⟨⟨hb, hj, by dominance⟩, hr, he⟩
  obtain ⟨E, a, t⟩ := pt.taylor ha
  refine (Dom.of_le ?_).trans a
  evt [hx, t, pt.toLow.record, pt.temporal] with hx t recd ht
  have m := recd.mom hx (ht _ hx)
  simp only [Pi.add_apply] at m
  rw [← m]
  exact (t.2 x).trans (le_abs_self _)

-- begin internal

lemma basePert (hb : Background b) : Pert b 0 N.val⁻¹ (-1) :=
  ⟨⟨hb, variation_zero .., by dominance⟩, by dominance, by norm_num⟩

lemma fan_lo (hb : Background b) (ha : Red.Banked α b) (x : ℋ (X 4))
    {ξ : ℋ (X 3)} (hξ : Ev (len ξ = 1)) (h : N.Lo 0 (Red.bright b x ξ)) :
    N.Lo 0 (fan (density b 0) x ξ) := by
  obtain ⟨E, a, t⟩ := (basePert hb).taylor ha
  have d : Ev (|fan (density b 0) x ξ - Red.bright b x ξ| ≤ E) := by
    evt [t, hξ]
    simpa only [Red.dbright_zero, Pi.zero_apply, sub_zero] using t.1 x ξ hξ
  vdom [d, h, show N.Bd (-2) E by dominance]

lemma bright_unit (ha : Red.Banked α b) (x : ℋ (X 4)) {ξ : ℋ (X 3)} (hξ : N.Mag 0 ξ)
    (h : N.Lo 0 (Red.bright b x ξ)) :
    N.Lo 0 (Red.bright b x (ang ξ)) := by
  have e : Ev (Red.bright b x (ang ξ) = len ξ ^ 4 * Red.bright b x ξ) := by
    evt [ha.gas 6, hξ.lo.ne_zero] with g hp
    norm_num only [Nat.cast_ofNat] at g
    rw [ang, (Red.br_gas per_pos g.1).hom x ξ _ (inv_pos.mpr (len_pos.mpr hp)), inv_inv]
  dominance [hξ.len]

-- end internal

/-- Brightness transfer: a lower bound on background brightness
implies a lower bound on the unprojected aggregate density somewhere
in frequency. -/
public theorem Background.bright (hb : Background b) (ha : Red.Banked α b)
    {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) {ξ : ℋ (X 3)} (hξ : N.Mag 0 ξ)
    (h : N.Lo 0 (Red.bright b x ξ)) :
    ∃ η : ℋ (X 3), N.Lo 0 (density b 0 x η) := /-impl-/ by
  have hp := hξ.lo.ne_zero.mono len_ang
  have l := fan_lo hb ha x hp (bright_unit ha x hξ h)
  have a : Ev (∃ η, |fan (density b 0) x (ang ξ)| ≤ span ^ 4 * |density b 0 x η|) := by
    evt [hp, hx, (basePert hb).toLow.record] with hp hx r
    obtain ⟨η, m⟩ := (r.cont hx).abs.exists_forall_ge_of_hasCompactSupport (r.compact x).abs
    exact ⟨η, project_bd span_pos r.sup (fun _ _ => m _) hp⟩
  obtain ⟨η, m⟩ := Ev.exists_iff.mp a
  refine ⟨η, ?_⟩
  dominance [span_mag]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll
