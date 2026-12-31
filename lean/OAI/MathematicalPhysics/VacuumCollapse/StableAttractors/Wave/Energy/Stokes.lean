module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Semicontinuity.Basic

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# One-sided Stokes inequality by slicing

For V A5.3, we use a version with no boundary regularity. The exterior
escape hypothesis says that at each lateral exterior boundary point,
every oriented straight timelike direction leads outside. This is
enough for a good-sign Stokes inequality for a causal current.

Here is a sketch. Write the balance on currents as the oriented bulk
divergence minus the change in time-section flux.

* For a nonnegative density moving in a constant direction,
  integrate along the lines. The indicator of the domain times
  this density can only jump downwards (in the evolution direction).
  More precisely this product is lower semicontinuous, and has one-sided
  time derivative along the line given by the indicator times the divergence.
  We obtain that the balance is nonnegative.
* If the current is strictly timelike, a partition of unity writes
  the current as a sum of such constant-direction currents satisfying
  the escape condition locally on their support.
* Use a limit to allow null currents.

For periodic fields we also provide a Stokes *equality*.
Then we derive abstract weighted bulk estimates for currents.
See `Estimate` for the application to the wave stress current.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Stokes

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Price
open Set Filter
open scoped Topology

open MeasureTheory

/-! ## Bounded measurable sets in a slab -/

variable {a b t : ℝ} {s : Set (X 4)} {f h : X 4 → ℝ}

/-- A sign (even in a degenerate window). -/
def sg (a b : ℝ) : ℝ := if a ≤ b then 1 else -1

lemma sg_choice (a b : ℝ) : (a ≤ b ∧ sg a b = 1) ∨ (b < a ∧ sg a b = -1) :=
  (le_or_gt a b).imp (fun h => ⟨h, ite_eq_left h⟩) fun h => ⟨h, ite_eq_right h.not_ge⟩

lemma abs_sg (a b : ℝ) : |sg a b| = 1 := by unfold sg; split <;> simp

lemma closed (a b : ℝ) : IsClosed (slab (uIcc a b)) :=
  isClosed_Icc.preimage (continuous_apply 0)

/-- Bounded measurable set in the time slab. -/
structure Zone (a b : ℝ) (s : Set (X 4)) : Prop where
  sub : s ⊆ slab (uIcc a b)
  bounded : Bornology.IsBounded s
  meas : MeasurableSet s

namespace Zone

variable (hs : Zone a b s)
include hs

lemma compact : IsCompact (closure s) := hs.bounded.isCompact_closure

lemma int (hf : ContinuousOn f (closure s)) : IntegrableOn f s :=
  (hf.integrableOn_compact hs.compact).mono_set subset_closure

lemma cut_meas (t : ℝ) : MeasurableSet (cut s t) :=
  hs.meas.preimage (by fun_prop)

lemma cut_bounded (t : ℝ) : Bornology.IsBounded (cut s t) :=
  (hs.compact.image (show Continuous (@X.tail 3) by fun_prop)).isBounded.subset fun y hy =>
    ⟨X.cons t y, subset_closure hy, by simp⟩

lemma cut_int (hf : ContinuousOn f (closure s)) (t : ℝ) :
    IntegrableOn (slice f t) (cut s t) := by
  have hc : Continuous (X.cons t : X 3 → X 4) := by fun_prop
  exact ((hf.comp hc.continuousOn ((mapsTo_preimage _ _).closure hc)).integrableOn_compact
    (hs.cut_bounded t).isCompact_closure).mono_set subset_closure

end Zone

lemma window_zone (hw : Window (uIcc a b) s) : Zone a b s :=
  ⟨hw.sub, hw.bounded, hw.measurable measurableSet_Icc⟩

/-! ## Fubini and shears -/

/-- Integral over the time section. -/
def trace (s : Set (X 4)) (t : ℝ) (f : X 4 → ℝ) : ℝ :=
  ∫ y in cut s t, f (X.cons t y)

/-- Sheared time-line, spatial velocity `w`. -/
def line (w y : X 3) (t : ℝ) : X 4 := X.cons t (y + t • w)

lemma deriv_line (w y : X 3) (t : ℝ) : HasDerivAt (line w y) (X.cons 1 w) t := by
  have d : HasDerivAt (fun t => y + t • w) w t := by
    simpa using ((hasDerivAt_id' t).smul_const w).const_add y
  exact (X.consEquiv 3).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk d)

namespace Zone

variable (hs : Zone a b s) (hf : ContinuousOn f (closure s))
include hs

lemma trace_eq (t : ℝ) (f : X 4 → ℝ) :
    trace s t f = ∫ y, s.indicator f (X.cons t y) := by
  rw [trace, ← integral_indicator (hs.cut_meas t)]
  exact integral_congr_ae (.of_forall fun _ => indicator_comp_right _)

lemma trace_line (t : ℝ) (f : X 4 → ℝ) (w : X 3) :
    trace s t f = ∫ y, s.indicator f (line w y t) :=
  (hs.trace_eq t f).trans (integral_add_right_eq_self _ _).symm

include hf

lemma trace_line_int (t : ℝ) (w : X 3) :
    Integrable (fun y => s.indicator f (line w y t)) :=
  have hi := (integrable_indicator_iff (hs.cut_meas t)).mpr (hs.cut_int hf t)
  ((measurePreserving_add_right volume (t • w)).integrable_comp hi.1).mpr hi

lemma bulk_trace :
    (∫ x in s, f x) = ∫ t, trace s t f := by
  simp only [hs.trace_eq]
  rw [← integral_indicator hs.meas]
  exact integral_cons ((integrable_indicator_iff hs.meas).mpr (hs.int hf))

lemma line_int (w : X 3) :
    Integrable (fun p : ℝ × X 3 => s.indicator f (line w p.2 p.1)) (volume.prod volume) := by
  have shear := (MeasurePreserving.id volume).skew_product (g := fun t : ℝ => fun y => y+t•w)
    (by unfold Function.uncurry; fun_prop)
    (.of_forall fun t => (measurePreserving_add_right volume (t • w)).map_eq)
  have hi := (integrable_indicator_iff hs.meas).mpr (hs.int hf)
  exact (((volume_cons 3).comp shear).integrable_comp hi.1).mpr hi

lemma bulk_line (w : X 3) :
    (∫ x in s, f x) = ∫ y, ∫ t, s.indicator f (line w y t) := by
  rw [hs.bulk_trace hf]
  simp only [hs.trace_line _ _ w]
  exact (integral_prod _ (hs.line_int hf w)).symm.trans (integral_prod_symm _ (hs.line_int hf w))

omit hf in
lemma line_interval (w y : X 3) (f : X 4 → ℝ) :
    sg a b * (∫ t, s.indicator f (line w y t)) =
    ∫ t in a..b, s.indicator f (line w y t) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := uIcc a b) ?_]
  · rcases sg_choice a b with ⟨ha, h⟩ | ⟨ha, h⟩
    · rw [uIcc_of_le ha, intervalIntegral.integral_of_le ha, h, one_mul, integral_Icc_eq_integral_Ioc]
    · rw [uIcc_of_ge ha.le, intervalIntegral.integral_of_ge ha.le, h, neg_one_mul,
        integral_Icc_eq_integral_Ioc]
  · exact fun t ht => indicator_of_notMem (fun hx => ht (hs.sub hx)) _

end Zone

/-! ## Divergence and balance -/

variable {J K : X 4 → X 4} {g : X 4 → Mat 4} {v : X 4}

/-- Coordinate divergence. -/
def dv (J : X 4 → X 4) (x : X 4) : ℝ :=
  ∑ i, pd i (fun z => J z i) x

/-- Leakage: oriented bulk divergence minus change in slice flux. -/
def balance (a b : ℝ) (s : Set (X 4)) (J : X 4 → X 4) : ℝ :=
  sg a b * (∫ x in s, dv J x) -
    (trace s b (fun z => J z 0) - trace s a (fun z => J z 0))

lemma coord_reg (hJ : COn 1 J s) (i : Fin 4) : COn 1 (fun x => J x i) s :=
  fun x hx => (hJ x hx).clm (ContinuousLinearMap.proj i)

lemma dv_cont (hJ : COn 1 J s) : ContinuousOn (dv J) s := by
  unfold dv
  refine continuousOn_finsetSum _ fun i _ => (((coord_reg hJ i).pd i
    (show 0+1 ≤ (1 : ℕ∞) by simp))).continuousOn

lemma dv_mul {x} (hJ : CAt 1 J x) (hf : CAt 1 f x) :
    dv (fun z => f z • J z) x = fderiv ℝ f x (J x) + f x * dv J x := by
  simp only [dv, Pi.smul_apply, smul_eq_mul,
    pd_mul _ hf.diff1 (CAt.pi_iff.mp hJ _).diff1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, fderiv_eq_sum]
  simp [mul_comm]

lemma dv_const_dir {x} (hf : CAt 1 f x) (v : X 4) :
    dv (fun z => f z • v) x = fderiv ℝ f x v := by
  simpa [dv] using dv_mul (contDiffAt_const (c := v)) hf

lemma dv_add {x} (hJ : CAt 1 J x) (hK : CAt 1 K x) :
    dv (J+K) x = dv J x + dv K x := by
  simp only [dv, Pi.add_apply, pd_add _ (CAt.pi_iff.mp hJ _).diff1 (CAt.pi_iff.mp hK _).diff1,
    Finset.sum_add_distrib]

lemma dv_smul {x} (hJ : CAt 1 J x) (r : ℝ) :
    dv (r • J) x = r * dv J x := by
  simpa using! dv_mul (f := fun _ => r) hJ contDiffAt_const

namespace Zone

variable (hs : Zone a b s)
include hs

lemma trace_add (hf : ContinuousOn f (closure s)) (hh : ContinuousOn h (closure s)) (t : ℝ) :
    trace s t (fun x => f x + h x) = trace s t f + trace s t h :=
  integral_add (hs.cut_int hf t) (hs.cut_int hh t)

lemma balance_add (hJ : COn 1 J (closure s)) (hK : COn 1 K (closure s)) :
    balance a b s (J+K) = balance a b s J + balance a b s K := by
  simp only [balance, Pi.add_apply, hs.trace_add (coord_reg hJ 0).continuousOn
    (coord_reg hK 0).continuousOn]
  rw [setIntegral_congr_fun hs.meas (g := fun x => dv J x + dv K x)
      (fun x hx => dv_add (hJ x (subset_closure hx)) (hK x (subset_closure hx))),
    integral_add (hs.int (dv_cont hJ)) (hs.int (dv_cont hK))]
  ring

lemma balance_smul (hJ : COn 1 J (closure s)) (r : ℝ) :
    balance a b s (r • J) = r * balance a b s J := by
  unfold balance trace
  rw [setIntegral_congr_fun hs.meas (g := fun x => r * dv J x)
    (fun x hx => dv_smul (hJ x (subset_closure hx)) r)]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  ring

lemma balance_degenerate (he : a = b) (hJ : COn 1 J (closure s)) :
    balance a b s J = 0 := by
  subst b
  rw [balance, hs.bulk_line (dv_cont hJ) 0, ← integral_const_mul]
  simp [hs.line_interval]

lemma balance_sum {ι : Type} {j : ι → X 4 → X 4} (r : Finset ι)
    (hj : ∀ i ∈ r, COn 1 (j i) (closure s)) :
    balance a b s (∑ i ∈ r, j i) = ∑ i ∈ r, balance a b s (j i) :=
  map_sum_on (COn 1 · (closure s)) _ (fun ha hb x hx => (ha x hx).add (hb x hx))
    (fun _ _ => contDiffAt_const) hs.balance_add hj

end Zone

lemma balance_vanish (hw : Window (uIcc a b) s) (hJ : COn 1 J (closure s)) (he : EqOn J 0 s) :
    balance a b s J = 0 := by
  have hs := window_zone hw
  rcases eq_or_ne a b with e | hn
  · exact hs.balance_degenerate e hJ
  have dv0 : EqOn (dv J) 0 (interior s) := by
    intro x hx
    have eq (i) : (fun y => J y i) =ᶠ[𝓝 x] (fun _ => 0) :=
      mem_of_superset (mem_interior_iff_mem_nhds.mp hx) fun _ hy => congrFun (he hy) i
    simp [dv, pd_congr _ (eq _)]
  have dv1 : EqOn (dv J) 0 s := dv0.of_subset_closure
    ((dv_cont hJ).mono subset_closure) continuousOn_const interior_subset (hw.thick (inf_lt_sup.mpr hn))
  have tr (t) : trace s t (fun x => J x 0) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ hx => congrFun (he hx) 0
  simp [balance, setIntegral_congr_fun hs.meas dv1, tr]

/-! ## Progress along a line

An elementary version of "lower semicontinuous and locally constant
to the right implies nonincreasing".
-/

/-- Line comparison allowing downward jumps.
Hypothesis: starting at any point and looking forward (toward `b`),
`q` is locally given by a function with derivative `d`.
Proof: take the comparison set `q t - (∫ x in a..t, d x) ≤ q a`,
closed by lower semicontinuity. Its last point has to be `b`,
since otherwise we could move the comparison forward by local FTC. -/
lemma progress (q d : ℝ → ℝ) (hi : Integrable d)
    (hc : LowerSemicontinuousOn q (uIcc a b))
    (hr : ∀ t ∈ uIcc a b, ∃ u : ℝ → ℝ, ∀ᶠ x in 𝓝 t,
      x ∈ uIcc t b → q x = u x ∧ HasDerivAt u (d x) x) :
    q b - q a ≤ ∫ x in a..b, d x := by
  let p := fun t => q t - ∫ x in a..t, d x
  have pc : LowerSemicontinuousOn p (uIcc a b) := hc.add
    (intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable)
      a).neg.continuousOn.lowerSemicontinuousOn
  let k := {t ∈ uIcc a b | p t ≤ q a}
  have hk : IsCompact k := pc.isCompact_inter_preimage_Iic isCompact_uIcc _
  obtain ⟨t, ⟨ht, hqt⟩, hm⟩ := hk.exists_isMinOn
    ⟨a, left_mem_uIcc, by simp [p]⟩ (show ContinuousOn (fun t => |t-b|) k by fun_prop)
  rcases eq_or_ne t b with rfl | hne
  · unfold p at hqt; price only [hqt]
  obtain ⟨u, hu⟩ := hr t ht
  obtain ⟨l, r, hlt, hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  have : t ∈ closure (uIoo t b) := by rw [closure_uIoo hne]; exact left_mem_uIcc
  obtain ⟨x, hxl, hx⟩ := mem_closure_iff.mp this _ isOpen_Ioo hlt
  have hxb : |x-b| < |t-b| := by unfold uIoo at hx; price! only [hx.1, hx.2]
  replace hx := uIoo_subset_uIcc_self hx
  exfalso
  apply hxb.not_ge
  apply hm
  refine ⟨uIcc_subset_uIcc ht right_mem_uIcc hx, ?_⟩
  have id : (∫ y in t..x, d y) = q x - q t := by
    rw [(hu hxl hx).1, (hu hlt left_mem_uIcc).1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy =>
      (hu (ordConnected_Ioo.uIcc_subset hlt hxl hy)
        (uIcc_subset_uIcc left_mem_uIcc hx hy)).2) hi.intervalIntegrable
  unfold p
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t) hi.intervalIntegrable
    hi.intervalIntegrable, id]
  unfold p at hqt
  price only [hqt]

/-- A pointwise version of escape. -/
def leaks (s : Set (X 4)) (g : X 4 → Mat 4) (a b : ℝ) (x : X 4) : Prop :=
  ∀ v, Timelike (g x) dtCov v →
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + (sg a b * t) • v ∉ s

lemma leaks_line {w y : X 3} {t : ℝ} (ht : t ∈ uIcc a b) (hn : line w y t ∉ s)
    (hl : leaks s g a b (line w y t)) (hv : Timelike (g (line w y t)) dtCov (X.cons 1 w)) :
    ∀ᶠ x in 𝓝 t, x ∈ uIcc t b → line w y x ∉ s := by
  have c : Tendsto (fun x => sg a b * (x-t)) (𝓝 t) (𝓝 0) := by
    simpa using ((continuous_id.sub continuous_const (g := fun _ => t)).const_mul (sg a b)).tendsto t
  filter_upwards [c.eventually (eventually_nhdsWithin_iff.mp (hl _ hv))] with x hx hx'
  rcases eq_or_ne x t with rfl | he
  · exact hn
  have hp : 0 < sg a b * (x-t) := by
    unfold uIcc at hx' ht
    rcases sg_choice a b with h | h <;> rw [h.2] <;>
      price! only [hx'.1, hx'.2, ht.1, ht.2, he, h.1]
  specialize hx hp
  rw [← mul_assoc, ← abs_mul_self, abs_mul, abs_sg] at hx
  rw [mul_one, one_mul, ← X.cons_smul, line, ← X.cons_add] at hx
  simpa [line, sub_smul, add_assoc] using hx

/-- Directional inequality on one line, assuming integrable divergence along it.
Lower semicontinuity uses relative openness of the window and nonnegativity.
About a point outside the domain, looking forward:
either the line remains outside (by escape), or we are off the density support.
Either way the indicator density and indicator divergence are both zero. -/
lemma scalar_line (hw : Window (uIcc a b) s) (hf : COn 1 f (closure s))
    (hp : ∀ x ∈ s, 0 ≤ f x) (w y : X 3)
    (he : ∀ x ∈ closure s, x ∉ s → x ∈ tsupport f →
      leaks s g a b x ∧ Timelike (g x) dtCov (X.cons 1 w))
    (hd : let d := dv (fun x => f x • X.cons 1 w)
          Integrable (fun t => s.indicator d (line w y t))) :
    s.indicator f (line w y b) - s.indicator f (line w y a) ≤
      ∫ t in a..b, s.indicator (dv (fun x => f x • X.cons 1 w)) (line w y t) := by
  let γ := line w y
  let F := (fun x => f x • X.cons 1 w)
  have c (t) : ContinuousAt γ t := (deriv_line ..).continuousAt
  have near (t) (ht : γ t ∈ s) : ∀ᶠ x in 𝓝[uIcc a b] t, γ x ∈ s :=
    (c t).continuousWithinAt.tendsto_nhdsWithin (fun _ hx => hx) (hw.nhds _ ht)
  apply progress (s.indicator f ∘ γ) (s.indicator (dv F) ∘ γ) hd
  · intro t _ b hb
    by_cases h : γ t ∈ s
    · rw [Function.comp_apply, indicator_of_mem h] at hb
      have ht := (hf _ (subset_closure h)).continuousAt.comp (c t)
      filter_upwards [near t h, ht.continuousWithinAt (lt_mem_nhds hb)] with _ hm ht
      rw [Function.comp_apply, indicator_of_mem hm]; exact ht
    · rw [Function.comp_apply, indicator_of_notMem h] at hb
      exact .of_forall fun _ => hb.trans_le (indicator_nonneg hp _)
  · intro t ht
    by_cases h : γ t ∈ s
    · refine ⟨f ∘ γ, ?_⟩
      filter_upwards [eventually_nhdsWithin_iff.mp (near t h)] with x hx hx'
      specialize hx (uIcc_subset_uIcc ht right_mem_uIcc hx')
      refine ⟨indicator_of_mem hx _, ?_⟩
      have hf' := hf _ (subset_closure hx)
      rw [Function.comp_apply, indicator_of_mem hx, dv_const_dir hf']
      exact hf'.diff1.hasFDerivAt.comp_hasDerivAt x (deriv_line ..)
    refine ⟨fun _ => 0, ?_⟩
    by_cases hz : γ t ∈ tsupport f
    · have out : ∀ᶠ x in 𝓝 t, x ∈ uIcc t b → γ x ∉ s := by
        by_cases hm : γ t ∈ closure s
        · exact leaks_line ht h (he _ hm h hz).1 (he _ hm h hz).2
        · exact ((c t).eventually (isClosed_closure.isOpen_compl.mem_nhds hm)).mono
            fun _ hx _ he => hx (subset_closure he)
      filter_upwards [out] with x hx hxt
      simp [hx hxt, hasDerivAt_const]
    · filter_upwards [(c t).eventually (notMem_tsupport_iff_eventuallyEq.mp hz).eventually_nhds]
        with x hx _
      change f =ᶠ[𝓝 (γ x)] 0 at hx
      by_cases hm : γ x ∈ s
      · have : dv F (γ x) = 0 := by
          rw [dv_const_dir (hf _ (subset_closure hm)), hx.fderiv_eq]
          simp
        simp [hm, this, hx.eq_of_nhds, hasDerivAt_const]
      · simp [hm, hasDerivAt_const]

lemma scalar_one (hw : Window (uIcc a b) s) (hf : COn 1 f (closure s))
    (hp : ∀ x ∈ s, 0 ≤ f x) (w : X 3)
    (he : ∀ x ∈ closure s, x ∉ s → x ∈ tsupport f →
      leaks s g a b x ∧ Timelike (g x) dtCov (X.cons 1 w)) :
    0 ≤ balance a b s (fun x => f x • X.cons 1 w) := by
  have hs := window_zone hw
  have int := hs.trace_line_int hf.continuousOn
  have hc := dv_cont (J := fun x => f x • X.cons 1 w)
    (fun x hx => (hf x hx).smul contDiffAt_const)
  simp only [balance, Pi.smul_apply, X.cons_zero, smul_eq_mul, mul_one, sub_nonneg]
  rw [hs.trace_line a f w, hs.trace_line b f w, ← integral_sub (int b w) (int a w),
    hs.bulk_line hc w, ← integral_const_mul]
  refine integral_mono_ae ((int b w).sub (int a w))
    ((hs.line_int hc w).integral_prod_right.const_mul _) ?_
  filter_upwards [(hs.line_int hc w).prod_left_ae] with y hy
  rw [hs.line_interval]
  exact scalar_line hw hf hp w y he hy

/-- Directional Stokes inequality. (Normalize the velocity and apply
`scalar_line` on almost every line by Fubini.) -/
lemma scalar (hw : Window (uIcc a b) s) (hf : COn 1 f (closure s))
    (hp : ∀ x ∈ s, 0 ≤ f x) (hv : 0 < v 0)
    (he : ∀ x ∈ closure s, x ∉ s → x ∈ tsupport f →
      leaks s g a b x ∧ Timelike (g x) dtCov v) :
    0 ≤ balance a b s (fun x => f x • v) := by
  let w := X.tail ((v 0)⁻¹ • v)
  have id : X.cons 1 w = (v 0)⁻¹ • v := by
    apply X.ext_tail
    · simp [hv.ne']
    · simp [w]
  have h : 0 ≤ balance a b s (fun x => f x • X.cons 1 w) :=
    scalar_one (g := g) hw hf hp w fun x hx hn hm =>
      ⟨(he x hx hn hm).1, id.symm ▸ (he x hx hn hm).2.smul (inv_pos.mpr hv)⟩
  rw [show (fun x => f x • v) = v 0 • (fun x => f x • X.cons 1 w) by
    funext x
    rw [Pi.smul_apply, smul_comm (v 0), id, smul_inv_smul₀ hv.ne']]
  rw [(window_zone hw).balance_smul]
  · exact mul_nonneg hv.le h
  exact fun x hx => (hf x hx).smul contDiffAt_const

/-! ## Localization -/

lemma nonneg_sum (hw : Window (uIcc a b) s) (hJ : COn 1 J (closure s))
    {ι : Type} (r : Finset ι) (j : ι → X 4 → X 4)
    (hr : ∀ i ∈ r, COn 1 (j i) (closure s))
    (he : ∀ x ∈ s, ∑ i ∈ r, j i x = J x)
    (hp : ∀ i ∈ r, 0 ≤ balance a b s (j i)) :
    0 ≤ balance a b s J := by
  let K := ∑ i ∈ r, j i
  have hK : COn 1 K (closure s) := by
    unfold K; rw [Finset.sum_fn]
    exact fun x hx => ContDiffAt.sum fun i hi => hr i hi x hx
  have h : COn 1 (J-K) (closure s) := fun x hx => (hJ x hx).sub (hK x hx)
  rw [← sub_add_cancel J K, (window_zone hw).balance_add h hK, balance_vanish hw h, zero_add,
    (window_zone hw).balance_sum r hr]
  · exact Finset.sum_nonneg hp
  · exact fun x hx => by simp [K, he x hx]

/-- Partition of unity reduction. -/
lemma localize (hw : Window (uIcc a b) s) (hJ : COn 1 J (closure s))
    (hl : ∀ x ∈ closure s, ∃ u ∈ 𝓝 x,
      ∀ φ : X 4 → ℝ, COn 1 φ (closure s) → (∀ y ∈ s, 0 ≤ φ y) → tsupport φ ⊆ u →
        0 ≤ balance a b s (fun y => φ y • J y)) :
    0 ≤ balance a b s J := by
  classical
  choose! u hu hp using hl
  choose! f hf _ hreg hr h1 using fun x hx => exists_contDiff_tsupport_subset (n := 1) (hu x hx)
  obtain ⟨r, hs, hc⟩ := (window_zone hw).compact.elim_nhds_subcover (fun x => {y | 0 < f x y})
    fun x hx => (hreg x hx).continuous.continuousAt (lt_mem_nhds (by rw [h1 x hx]; exact zero_lt_one))
  let F := fun y => ∑ x ∈ r, f x y
  have nn (x) (hx : x ∈ r) (y) : 0 ≤ f x y := (hr x (hs x hx) ⟨y, rfl⟩).1
  have pos (y) (hy : y ∈ closure s) : 0 < F y := by
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.mp (hc hy)
    exact Finset.sum_pos' (fun x hx => nn x hx y) ⟨x, hx, hp⟩
  have reg : ContDiff ℝ 1 F := ContDiff.sum fun x hx => hreg x (hs x hx)
  let φ := fun x y => f x y * (F y)⁻¹
  have hφ (x) (hx : x ∈ r) : COn 1 (φ x) (closure s) := fun y hy =>
    (hreg x (hs x hx)).contDiffAt.mul (reg.contDiffAt.inv (pos y hy).ne')
  apply nonneg_sum hw hJ r (fun x y => φ x y • J y)
  · exact fun x hx y hy => (hφ x hx y hy).smul (hJ y hy)
  · intro y hy
    rw [← Finset.sum_smul]
    simp only [φ, ← Finset.sum_mul]
    rw [mul_inv_cancel₀ (pos y (subset_closure hy)).ne', one_smul]
  · intro x hx
    exact hp x (hs x hx) (φ x) (hφ x hx)
      (fun y hy => mul_nonneg (nn x hx y) (inv_nonneg.mpr (pos y (subset_closure hy)).le))
      (tsupport_mul_subset_left.trans (hf x (hs x hx)))

/-! ## Strict currents -/

/-- Every timelike vector lies inside a simplex of timelike vectors.
Return the vertices and barycentric coordinates. -/
lemma split_directions (v : X 4) {m : Mat 4} (hv : Timelike m dtCov v) :
    ∃ (n : ℕ) (w : Fin n → X 4) (p : Fin n → X 4 → ℝ),
    (∀ i, Timelike m dtCov (w i)) ∧
    (∀ i, ContDiff ℝ 1 (p i)) ∧ (∀ i, 0 < p i v) ∧ (∀ z, ∑ i, p i z • w i = z) := by
  have s : {z | Timelike m dtCov z} ∈ 𝓝 v :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)) hv.eventually
  obtain ⟨w, h, sub⟩ := exists_mem_interior_convexHull_affineBasis s
  rw [w.interior_convexHull] at h
  refine ⟨_, w, fun i => w.coord i, fun i => sub (subset_convexHull _ _ (mem_range_self _)),
    fun i => ?_, h, w.linear_combination_coord_eq_self⟩
  let c : X 4 →ᴬ[ℝ] ℝ := ⟨w.coord i, (w.coord i).continuous_of_finiteDimensional⟩
  exact c.contDiff

/-- Strict-current version: after localization we can decompose
into finitely many scalar currents. -/
lemma strict (hw : Window (uIcc a b) s) (hJ : COn 1 J (closure s))
    (hg : ContinuousOn g (closure s))
    (ht : ∀ x ∈ closure s, Timelike (g x) dtCov (J x))
    (hf : COn 1 f (closure s)) (hp : ∀ x ∈ s, 0 ≤ f x)
    (he : ∀ x ∈ closure s, x ∉ s → x ∈ tsupport f → leaks s g a b x) :
    0 ≤ balance a b s (fun x => f x • J x) := by
  refine localize hw (fun x hx => (hf x hx).smul (hJ x hx)) ?_
  intro x hx
  obtain ⟨n, w, p, hv, hr, hn, id⟩ := split_directions (J x) (ht x hx)
  have ev : ∀ᶠ y in 𝓝[closure s] x, ∀ i,
      Timelike (g y) dtCov (w i) ∧ 0 < p i (J y) := by
    rw [eventually_all]
    intro i
    exact (((hg x hx).tendsto.prodMk_nhds tendsto_const_nhds).eventually
      (hv i).eventually).and (((hr i).continuous.tendsto _).comp
      (hJ.continuousOn x hx) (lt_mem_nhds (hn i)))
  refine ⟨_, eventually_nhdsWithin_iff.mp ev, ?_⟩
  intro φ hφ hφp hs
  let F := fun i y => (φ y * f y) * p i (J y)
  have reg i : COn 1 (F i) (closure s) := fun y hy =>
    ((hφ y hy).mul (hf y hy)).mul ((hr i).comp_contDiffAt _ (hJ y hy))
  apply nonneg_sum hw _ Finset.univ (fun i y => F i y • w i)
  · exact fun i _ y hy => (reg i y hy).smul contDiffAt_const
  · exact fun y _ => by simp [F, mul_smul, ← Finset.smul_sum, id]
  · intro i _
    refine scalar (g := g) hw (reg i) ?_ (by simpa using (hv i).2) ?_
    · intro y hy
      rcases eq_or_ne (φ y) 0 with hz | hz
      · simp [F, hz]
      exact mul_nonneg (mul_nonneg (hφp y hy) (hp y hy))
        (hs (subset_tsupport _ hz) (subset_closure hy) i).2.le
    · intro y hy hn hm
      have ha : y ∈ tsupport (fun y => φ y * f y) := tsupport_mul_subset_left hm
      exact ⟨he y hy hn (tsupport_mul_subset_right ha),
        (hs (tsupport_mul_subset_left ha) hy i).1⟩
  · exact fun y hy => (hφ y hy).smul ((hf y hy).smul (hJ y hy))

/-- Main Stokes inequality. Current only future causal; assume an auxiliary
timelike field for the approximation. -/
theorem nonneg (hw : Window (uIcc a b) s)
    (hg : ContinuousOn g (closure s))
    (ho : ∀ x ∈ closure s, Temporal (g x))
    (hK : COn 1 K (closure s))
    (ht : ∀ x ∈ closure s, Timelike (g x) dtCov (K x))
    (hJ : COn 1 J (closure s))
    (hF : ∀ x ∈ closure s, Future (g x) dtCov (J x))
    (he : Escapes g (Real.sign (b-a)) s ∨ Buffered s J) :
    0 ≤ balance a b s J := by
  have hs := window_zone hw
  rcases eq_or_ne a b with e | hne
  · exact (hs.balance_degenerate e hJ).ge
  -- First perturb by a little of K and take limits, proving the inequality
  -- with cutoffs supported where escape holds.
  have shift (f : X 4 → ℝ) (hf : COn 1 f (closure s)) (hp : ∀ x ∈ s, 0 ≤ f x)
      (he : ∀ x ∈ closure s, x ∉ s → x ∈ tsupport f → leaks s g a b x) :
      0 ≤ balance a b s (fun x => f x • J x) := by
    set A := balance a b s (fun x => f x • J x)
    let B := balance a b s (fun x => f x • K x)
    have t : Tendsto (fun ε => ε * B + A) (𝓝[>] 0) (𝓝 A) := by
      simpa using (((continuous_id.tendsto (0 : ℝ)).mul_const B).add_const A).mono_left
        nhdsWithin_le_nhds
    apply ge_of_tendsto t
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hr : COn 1 (ε • K) (closure s) := fun x hx =>
      (contDiffAt_const (c := ε)).smul (hK x hx)
    have h := strict (J := ε • K + J) hw (fun x hx => (hr x hx).add (hJ x hx)) hg
      (fun x hx => (ho x hx).timelike_add ((ht x hx).smul hε) (hF x hx)) hf hp he
    rw [show (fun x => f x • (ε • K + J) x) =
      ε • (fun x => f x • K x) + (fun x => f x • J x) by
        funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_add]; rw [smul_comm],
        hs.balance_add, hs.balance_smul] at h
    · exact h
    · exact fun x hx => (hf x hx).smul (hK x hx)
    · exact fun x hx => (contDiffAt_const (c := ε)).smul ((hf x hx).smul (hK x hx))
    · exact fun x hx => (hf x hx).smul (hJ x hx)
  rcases he with he | he
  · -- Global escape: no cutoff needed.
    have : Real.sign (b-a) = sg a b := by
      rcases sg_choice a b with ⟨ha, h⟩ | ⟨ha, h⟩
      · exact (Real.sign_of_pos (sub_pos.mpr (ha.lt_of_ne hne))).trans h.symm
      · exact (Real.sign_of_neg (sub_neg.mpr ha)).trans h.symm
    rw [this] at he
    simpa using shift (fun _ => 1) (fun _ _ => contDiffAt_const) (fun _ _ => zero_le_one)
      (fun x hx hn _ => he x hx hn)
  · -- Buffered: localize to separate the interior from patches of vanishing.
    apply localize hw hJ
    intro x hx
    by_cases h : x ∈ s
    · have hc : closure s ⊆ slab (uIcc a b) := closure_minimal hw.sub (closed a b)
      refine ⟨_, eventually_nhdsWithin_iff.mp (hw.nhds _ h), fun f hf hp ht =>
        shift f hf hp fun y hy hn hm => False.elim (hn (ht hm (hc hy)))⟩
    · refine ⟨_, eventually_nhdsWithin_iff.mp (he x hx h), fun f hf _ ht =>
        (balance_vanish hw (fun y hy => (hf y hy).smul (hJ y hy)) ?_).ge⟩
      intro y hy
      show f y • J y = 0
      rcases eq_or_ne (f y) 0 with hz | hz
      · simp [hz]
      · simp [ht (subset_tsupport _ hz) hy]

/-! ## The periodic zone -/

open Torus

/-- Slab over a torus fundamental domain. -/
def box (a b : ℝ) := {x : X 4 | x 0 ∈ uIcc a b ∧ X.tail x ∈ cube 3}

lemma box_zone (a b : ℝ) : Zone a b (box a b) where
  sub _ hx := hx.1
  bounded :=
    (((isCompact_uIcc (a := a) (b := b)).prod
      (isBounded_cube 3).isCompact_closure).image
      (X.consEquiv 3).continuous).isBounded.subset fun x hx =>
      ⟨(x 0, x.tail), ⟨hx.1, subset_closure hx.2⟩, show X.cons _ _ = x by simp⟩
  meas := (closed a b).measurableSet.inter ((measurableSet_cube 3).preimage (by fun_prop))

lemma box_closure (a b : ℝ) : closure (box a b) ⊆ slab (uIcc a b) :=
  closure_minimal (box_zone a b).sub (closed a b)

lemma box_cut (ht : t ∈ uIcc a b) : cut (box a b) t = cube 3 := by
  ext
  simp only [cut, mem_preimage, box, mem_ofPred_eq, X.cons_zero, X.tail_cons, ht, true_and]

lemma pd_cont (hf : COn 1 f (slab (uIcc a b))) (i : Fin 4) :
    ContinuousOn (pd i f) (closure (box a b)) :=
  (hf.pd i (show 0+1 ≤ (1 : ℕ∞) by simp)).continuousOn.mono (box_closure a b)

lemma box_space (hf : COn 1 f (slab (uIcc a b)))
    (hp : ∀ t ∈ uIcc a b, Per (slice f t)) (i : Fin 3) :
    ∫ x in box a b, pd i.succ f x = 0 := by
  suffices h : ∀ t, trace (box a b) t (pd i.succ f) = 0 by
    rw [(box_zone a b).bulk_trace (pd_cont hf _)]
    simp [h]
  intro t
  unfold trace
  by_cases ht : t ∈ uIcc a b
  · have reg (y : X 3) := hf (X.cons t y) ht
    have e := Per.integral_pd (hp _ ht) (contDiff_iff_contDiffAt.mpr fun y => cAt_slice (reg y)) i
    rw [μ, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (cvol_pos _).le] at e
    rw [box_cut ht]
    simp only [← pd_slice i (reg _).diff1]
    exact (mul_eq_zero.mp e).resolve_left (cvol_pos _).ne'
  · rw [show cut (box a b) t = ∅ from eq_empty_iff_forall_notMem.mpr (fun y h => ht h.1),
      setIntegral_empty]

lemma box_time (hf : COn 1 f (slab (uIcc a b))) :
    sg a b * (∫ x in box a b, pd 0 f x) = trace (box a b) b f - trace (box a b) a f := by
  have hs := box_zone a b
  have int := hs.trace_line_int (hf.continuousOn.mono (box_closure a b))
  rw [hs.bulk_line (pd_cont hf _) 0, ← integral_const_mul, hs.trace_line a f 0, hs.trace_line b f 0,
    ← integral_sub (int b 0) (int a 0)]
  apply integral_congr_ae
  filter_upwards [(hs.line_int (pd_cont hf 0) 0).prod_left_ae] with y hy
  rw [hs.line_interval]
  by_cases hc : y ∈ cube 3
  · have eq (g : X 4 → ℝ) (t) (ht : t ∈ uIcc a b) :
        (box a b).indicator g (line 0 y t) = g (X.cons t y) := by
      rw [line, smul_zero, add_zero, indicator_of_mem]
      exact ⟨ht, by simpa⟩
    rw [eq _ _ left_mem_uIcc, eq _ _ right_mem_uIcc]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (X.cons t y))
      (fun t ht => (eq _ _ ht).symm ▸ hasDerivAt_slice ((hf (X.cons t y) ht).diff1)) hy.intervalIntegrable
  · have h (t) : line 0 y t ∉ box a b := fun ht => hc (by simpa [line] using ht.2)
    simp [h]

/-- Periodic Stokes equality. -/
theorem box_balance (hJ : COn 1 J (slab (uIcc a b)))
    (hp : ∀ t ∈ uIcc a b, Per (slice J t)) : balance a b (box a b) J = 0 := by
  have hz (i : Fin 3) := box_space (coord_reg hJ i.succ)
    (fun t ht => (hp t ht).comp (fun v => v i.succ)) i
  unfold balance dv
  rw [integral_finsetSum _ (fun i _ => (box_zone a b).int (pd_cont (coord_reg hJ i) i)),
    Fin.sum_univ_succ]
  simp only [hz, Finset.sum_const_zero, add_zero, box_time (coord_reg hJ 0), sub_self]

/-! ## Weighted bulk and terminal estimates -/

/-- Abstract energy setup.
`Q` is a nonnegative density to estimate, `F` a nonnegative error source. -/
structure Charge (a b : ℝ) (s : Set (X 4)) (J : X 4 → X 4) (Q F : X 4 → ℝ)
    (A : ℝ) : Prop where
  zone : Zone a b s
  reg : COn 1 J (closure s)
  cont : ContinuousOn Q (closure s)
  source : ContinuousOn F (closure s)
  nnq : ∀ x, 0 ≤ Q x
  nnf : ∀ x, 0 ≤ F x
  leak (w : ℝ → ℝ) : ContDiff ℝ 1 w → (∀ t, 0 ≤ w t) →
    0 ≤ balance a b s (fun x => w (x 0) • J x)
  one : 1 ≤ A
  lower : ∀ x ∈ s, Q x ≤ A * (J x 0)
  upper : ∀ x ∈ s, J x 0 ≤ A * Q x
  pump : ∀ x ∈ s, |dv J x| ≤ A * (Q x + F x)

/-- Weighted spacetime integral. -/
def bulk (s : Set (X 4)) (w : ℝ → ℝ) (Q : X 4 → ℝ) : ℝ :=
  ∫ x in s, w (x 0) * Q x

/-- Exponential weight (decreasing from a to b when the parameter is positive). -/
def wt (a b L c t : ℝ) : ℝ := Real.exp (-sg a b * L * (t-c))

lemma wt_reg (a b L c : ℝ) : ContDiff ℝ 1 (wt a b L c) := by
  unfold wt; fun_prop

lemma wt_nonneg (a b L c t : ℝ) : 0 ≤ wt a b L c t := (Real.exp_pos _).le

lemma wt_collapse (L c : ℝ) (hJ : COn 1 J s) {x} (hx : x ∈ s) :
    let w := wt a b L c
    sg a b * dv (fun x => w (x 0) • J x) x =
      w (x 0) * (-L * J x 0 + sg a b * dv J x) := by
  intro w
  have hw : ContDiff ℝ 1 (fun x : X 4 => w (x 0)) := (wt_reg ..).comp (by fun_prop)
  rw [dv_mul (hJ x hx) hw.contDiffAt]
  have d : HasDerivAt w (w (x 0) * (-sg a b * L)) (x 0) := by
    simpa only [mul_one] using! (((hasDerivAt_id' (x 0)).sub_const c).const_mul (-sg a b * L)).exp
  let P : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  rw [show (fun x : X 4 => w (x 0)) = w ∘ P from rfl,
      (d.hasFDerivAt.comp x P.hasFDerivAt).fderiv]
  simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rcases sg_choice a b with h | h <;> rw [h.2] <;> ring

lemma trace_nonneg (t : ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ trace s t f :=
  integral_nonneg (fun _ => hf _)

lemma bulk_nonneg {w} (hw : ∀ t, 0 ≤ w t) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ bulk s w f := integral_nonneg (fun _ => mul_nonneg (hw _) (hf _))

lemma Zone.trace_le (hs : Zone a b s) (hf : ContinuousOn f (closure s))
    (hh : ContinuousOn h (closure s)) (r t : ℝ) (hle : ∀ x ∈ s, f x ≤ r * h x) :
    trace s t f ≤ r * trace s t h := by
  unfold trace
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hs.cut_int hf t) ((hs.cut_int hh t).const_mul r)
    (hs.cut_meas t) fun _ hx => hle _ hx

lemma trace_mul (w : ℝ → ℝ) (f : X 4 → ℝ) (t : ℝ) :
    trace s t (fun x => w (x 0) * f x) = w t * trace s t f := by
  simp only [trace, X.cons_zero, integral_const_mul]

lemma Zone.bulk_int (hs : Zone a b s) (hf : ContinuousOn f (closure s))
    {w : ℝ → ℝ} (hw : Continuous w) :
    IntegrableOn (fun x => w (x 0) * f x) s :=
  hs.int (((hw.comp (continuous_apply _)).continuousOn).mul hf)

namespace Charge
variable {Q F : X 4 → ℝ} {A L T : ℝ}
variable (H : Charge a b s J Q F A)
include H

lemma positive : 0 < A := zero_lt_one.trans_le H.one

/-- Main estimate with arbitrary nonnegative weighting rate.
Proof: apply nonnegative balance with the exponential weight.
The derivative of the weight supplies the favorable bulk term. -/
lemma scale (hL : 0 ≤ L) (c : ℝ) :
    let w := wt a b L c
    w b * trace s b Q + (L - A^2) * bulk s w Q ≤ A^2 * (w a * trace s a Q + bulk s w F) := by
  intro w
  let D := fun x : X 4 => J x 0
  let K := fun x : X 4 => w (x 0) • J x
  have hn (t) : 0 ≤ w t := wt_nonneg ..
  have hk : COn 1 K (closure s) := fun x hx =>
    ((wt_reg ..).comp (by fun_prop)).contDiffAt.smul (H.reg x hx)
  have pos := H.positive
  have pt (x) (hx : x ∈ s) :
      A * (sg a b * dv K x) + (L - A^2) * (w (x 0) * Q x) ≤
      A^2 * (w (x 0) * F x) := by
    unfold K w
    rw [wt_collapse _ _ H.reg (subset_closure hx)]
    have q : sg a b * dv J x ≤ A * (Q x + F x) := by
      apply le_trans (le_abs_self _)
      simpa [abs_mul, abs_sg] using H.pump x hx
    have nn := wt_nonneg a b L c (x 0)
    linear_combination
      wt a b L c (x 0) * L * (H.lower x hx) +
      wt a b L c (x 0) * A * q
  have hw : Continuous w := (wt_reg ..).continuous
  have i := ((H.zone.int (dv_cont hk)).const_mul (sg a b)).const_mul A
  have j := (H.zone.bulk_int H.cont hw).const_mul (L - A^2)
  have v := setIntegral_mono_on (i.add j)
    ((H.zone.bulk_int H.source hw).const_mul (A^2)) H.zone.meas pt
  simp only [Pi.add_apply] at v
  rw [integral_add i j, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at v
  change A * (sg a b * ∫ x in s, dv K x) + _ * bulk s w Q ≤ _ * bulk s w F at v
  have bal : w b * trace s b D - w a * trace s a D ≤ sg a b * ∫ x in s, dv K x := by
    rw [← trace_mul, ← trace_mul]
    exact sub_nonneg.mp (H.leak w (wt_reg ..) hn)
  have hc : ContinuousOn D (closure s) := (coord_reg H.reg 0).continuousOn
  have q := H.zone.trace_le H.cont hc A b H.lower
  have r := H.zone.trace_le hc H.cont A a H.upper
  have na := hn a
  have nb := hn b
  linear_combination v + A*bal + w b*q + (A*w a)*r

/-- Choosing a sufficiently high rate absorbs the bulk error. -/
theorem weighted (hT : 1 + A^2 ≤ T) (hL : T ≤ L) (c : ℝ) :
    let w := wt a b L c
    w b * trace s b Q + bulk s w Q ≤ T * (w a * trace s a Q + bulk s w F) := by
  intro w
  have hn (t) : 0 ≤ w t := wt_nonneg ..
  refine le_trans ?_ ((H.scale (by price only [hT, hL] : 0 ≤ L) c).trans ?_)
  · exact add_le_add le_rfl (le_mul_of_one_le_left (bulk_nonneg hn H.nnq) (by price only [hL, hT]))
  · exact mul_le_mul_of_nonneg_right (by price only [hT]) (add_nonneg
      (mul_nonneg (hn _) (trace_nonneg _ H.nnq)) (bulk_nonneg hn H.nnf))

/-- Zero rate gives trace control (bulk on the right). -/
theorem terminal (hT : 1 + A^2 ≤ T) :
    trace s b Q ≤ T * (trace s a Q + (∫ x in s, Q x) + ∫ x in s, F x) := by
  have h := H.scale (show 0 ≤ 0 from le_rfl) a
  simp only [wt, mul_zero, zero_mul, Real.exp_zero, one_mul, bulk] at h
  refine le_trans (b := A^2 * (trace s a Q + (∫ x in s, Q x) + ∫ x in s, F x)) ?_ ?_
  · linear_combination h
  · exact mul_le_mul_of_nonneg_right (by price only [hT]) (add_nonneg
      (add_nonneg (trace_nonneg _ H.nnq) (integral_nonneg H.nnq)) (integral_nonneg H.nnf))

/-- Pay an exponential to get an unweighted energy estimate. -/
theorem energy (hT : 1 + A^2 ≤ T) :
    trace s b Q + (∫ x in s, Q x) ≤
      T * Real.exp (T * |b-a|) * (trace s a Q + ∫ x in s, F x) := by
  let w := wt a b T b
  let e := Real.exp (T * |b-a|)
  have hn : 0 ≤ T := by price only [hT]
  have hb (t) (ht : t ∈ uIcc a b) : 1 ≤ w t ∧ w t ≤ e := by
    have h : 0 ≤ -sg a b * (t-b) ∧ -sg a b * (t-b) ≤ |b-a| := by
      unfold uIcc at ht
      rcases sg_choice a b with h | h <;> rw [h.2] <;> price! only [ht.1, ht.2, h.1]
    unfold w wt e
    rw [Real.one_le_exp_iff, Real.exp_le_exp, mul_comm _ T, mul_assoc]
    exact ⟨mul_nonneg hn h.1, mul_le_mul_of_nonneg_left h.2 hn⟩
  have hw : Continuous w := (wt_reg ..).continuous
  refine le_trans ?_ ((H.weighted hT le_rfl b).trans ?_)
  · exact add_le_add
      (le_mul_of_one_le_left (trace_nonneg _ H.nnq) (hb b right_mem_uIcc).1)
      (setIntegral_mono_on (H.zone.int H.cont) (H.zone.bulk_int H.cont hw)
        H.zone.meas fun x hx => le_mul_of_one_le_left (H.nnq _) (hb _ (H.zone.sub hx)).1)
  · change T * (w a * _ + bulk s w F) ≤ T * e * _
    rw [mul_assoc T e, mul_add e, ← integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hn
    exact add_le_add
      (mul_le_mul_of_nonneg_right (hb a left_mem_uIcc).2 (trace_nonneg _ H.nnq))
      (setIntegral_mono_on (H.zone.bulk_int H.source hw) ((H.zone.int H.source).const_mul e)
        H.zone.meas fun x hx =>
          mul_le_mul_of_nonneg_right (hb _ (H.zone.sub hx)).2 (H.nnf x))

end Charge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Stokes
