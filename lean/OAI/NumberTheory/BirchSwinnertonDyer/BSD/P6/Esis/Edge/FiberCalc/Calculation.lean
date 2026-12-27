module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc.Wave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Comets


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc

open Filter Set MeasureTheory Complex
open scoped Real
open scoped Topology ComplexConjugate


open Polar

variable {z : ℂ}

lemma wave_d (v a) :
    HasD z (wave (-v) ∘ proj) a (2*π*I*vz v z * wave (-v) (proj a)) := by
  let P (i : Fin 2) : Row ℝ →L[ℝ] ℂ := ofRealCLM.comp (ContinuousLinearMap.proj i)
  let L := (2*π*I) • (((-v) 0 : ℂ) • P 1 - ((-v) 1 : ℂ) • P 0)
  have l : HasD z L a (2*π*I*vz v z) := by
    refine ⟨by fun_prop,?_⟩
    rw [L.fderiv]
    simp [L,P,vz]
    ring
  have e (x) : wave (-v) (proj x) = exp (L x) := by
    rw [wave_proj]
    simp [L,P]
  rw [show wave (-v) ∘ proj = _ from funext e, e a,mul_comm _ (exp _)]
  exact l.comp (hasDerivAt_exp _)

open scoped Classical in
lemma mode_residue (hz : 0 < z.im) (p : Tor) {f g : Tor → ℂ}
    (hi : Integrable f) (hj : Integrable g)
    (hd : ∀ x, ord p (proj x) = 0 → HasD z (f ∘ proj) x (g (proj x)))
    (R : Tor → ℂ)
    (hR : ∀ x, Tendsto (fun y => f (proj y) * coord z (y-x)) (𝓝[≠] x) (𝓝 (R (proj x))))
    (v : Row ℤ) :
    cf g v + (2*π*I*vz v z) * cf f v =
      2*π*I * ∑ y ∈ ({0,p,-p} : Finset Tor), R y * wave (-v) y := by
  unfold cf
  have ig := i_test hj (wave (-v))
  have iq := (i_test hi (wave (-v))).const_mul (2*π*I*vz v z)
  rw [← integral_const_mul, ← integral_add ig iq]
  refine residue hz _ (i_test hi (wave (-v))) (ig.add iq) ?_ _ ?_
  · intro x hx
    convert! (hd x (by simpa [ord_eq_zero] using hx)).mul (wave_d v x) using 1
    simp only [Pi.add_apply,Function.comp_apply]
    ring
  · intro x _
    apply ((hR x).mul (((wave _).continuous.comp continuous_proj).continuousWithinAt)).congr
    exact fun y => mul_right_comm ..

variable {p : Tor} {W : ℂ → Tor → ℂ}

lemma pass (fw : Frame p W) (hz : 0 < z.im) (v) :
    cf (vert W z) v + (2*π*I*vz v z) * cf (horiz W z) v = 0 := by
  rw [mode_residue hz p (horiz_integrable fw hz) (vert_integrable fw hz)
    (fun x h => (operators fw hz x h).2) (fun _ => 0) (horiz_res fw hz)]
  simp

lemma vert_mode (fw : Frame p W) (hz : 0 < z.im) (hp : p+p ≠ 0) (v) :
    vz v z * cf (vert W z) v = wave (-v) p + (wave (-v) p)⁻¹ - 2 := by
  classical
  have pn : p ≠ 0 := by rintro rfl; simp at hp
  have pp : p ≠ -p := mt eq_neg_iff_add_eq_zero.mp hp
  have h := mode_residue hz p (vert_integrable fw hz) (integrable_const 0)
    (fun x h => (operators fw hz x h).1) (fun x => ord p x) (vert_res fw hz) v
  rw [show cf (fun _ => 0) v = 0 by simp [cf], zero_add,
      Finset.sum_insert (by simp [pn.symm,pn]),
      Finset.sum_insert (by simpa using pp), Finset.sum_singleton,
      wave_at_zero,wave_at_neg, mul_assoc (2*π*I)] at h
  rw [mul_left_cancel₀ (by simp [Real.pi_ne_zero]) h]
  simp [ord,pn]
  ring

lemma cf_gap {f} (p : Tor) (hi : Integrable f) (v) :
    cf (gap p f) v = cf f v * (wave (-v) p - 1) := by
  unfold gap
  rw [cf_sub (hi.comp_sub_right _) hi,cf_shift,mul_sub,mul_one]


lemma vert_coeff (fw : Frame p W) (hz : 0 < z.im) (hp : p+p ≠ 0) (v) :
    cf (gap p (vert W z)) v = spur (wave (-v) p) / vz v z := by
  rw [cf_gap _ (vert_integrable fw hz)]
  rcases eq_or_ne v 0 with rfl|h
  · simp [wave_zero,spur]
  rw [eq_div_iff (vz_ne h hz), spur, ← vert_mode fw hz hp]
  ring

lemma horiz_coeff (fw : Frame p W) (hz : 0 < z.im) (hp : p+p ≠ 0) (v) :
    -(2*π*I) * cf (gap p (horiz W z)) v = spur (wave (-v) p) / (vz v z)^2 := by
  rw [cf_gap _ (horiz_integrable fw hz)]
  rcases eq_or_ne v 0 with rfl|h
  · simp [wave_zero,spur]
  rw [eq_div_iff (pow_ne_zero _ (vz_ne h hz)), spur, ← vert_mode fw hz hp,
    eq_neg_of_add_eq_zero_left (pass fw hz v)]
  ring

/-! ## Convolution -/

def kernel (H V : Tor → ℂ) {t : ℕ} (x : Tor) (y : Fin t → Tor) :=
  H (x - ∑ i, y i) * ∏ i, V (y i)

def convolution (H V : Tor → ℂ) (t : ℕ) (x : Tor) :=
  ∫ y : Fin t → Tor, kernel H V x y

variable {t : ℕ}

private lemma random_sum [Nonempty (Fin t)] (a : Tor) :
    ∀ᵐ y : Fin t → Tor, ∑ i, y i ≠ a := by
  let F : (Fin t → Tor) →+ Tor :=
    { toFun := fun y => ∑ i, y i
      map_zero' := by simp
      map_add' := by simp [Finset.sum_add_distrib] }
  have cf : Continuous F := by
    change Continuous (fun y : Fin t → Tor => ∑ i, y i)
    fun_prop
  have : Measure.IsAddLeftInvariant (volume : Measure (Fin t → Tor)) :=
    MeasureTheory.Pi.isAddLeftInvariant_volume (α:=Tor)
  have : Measure.IsAddHaarMeasure (volume : Measure (Fin t → Tor)) := by
    exact Measure.IsAddHaarMeasure.mk
  have : (Measure.map F volume).IsAddHaarMeasure := by
    have : SecondCountableTopology Tor := inferInstanceAs
      (SecondCountableTopology (Fin 2 → UnitAddCircle))
    have : BorelSpace Tor := inferInstanceAs (BorelSpace (Fin 2 → UnitAddCircle))
    apply Measure.isAddHaarMeasure_map _ _ cf
    · exact fun x => ⟨Pi.single (Classical.arbitrary _) x,by simp [F,Pi.single_apply]⟩
    · rw [cocompact_eq_bot]
      exact tendsto_bot
  have := infinite_circle
  have : Infinite Tor := inferInstance
  rw [ae_iff]
  simp only [not_not]
  change volume (F ⁻¹' {a}) = 0
  rw [← Measure.map_apply cf.measurable (measurableSet_singleton _)]
  rw [Measure.addHaar_singleton]
  by_contra h
  exact measure_ne_top _ _ (infinite_univ.meas_eq_top
    ⟨_,h,fun x _ => (Measure.addHaar_singleton _ x).ge⟩)

structure Mix (H V : Tor → ℂ) : Prop where
  meas : Measurable H
  bd : ∃ C, ∀ x, ‖H x‖ ≤ C
  integrable : Integrable V
  regular : ∃ S : Finset Tor, ∀ x ∉ S, ContinuousAt H x

namespace Mix

variable {H V : Tor → ℂ} (m : Mix H V)
include m

lemma joint :
    Integrable (fun q : Tor × (Fin t → Tor) => kernel H V q.1 q.2) (volume.prod volume) := by
  obtain ⟨C,h⟩ := m.bd
  exact ((Integrable.fintype_prod (fun _ => m.integrable)).comp_snd _).bdd_mul
    (m.meas.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun _ => h _)

lemma slice (x : Tor) : Integrable (kernel H V (t:=t) x) := by
  obtain ⟨C,h⟩ := m.bd
  exact (Integrable.fintype_prod (fun _ => m.integrable)).bdd_mul
    (m.meas.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun _ => h _)

lemma int : Integrable (convolution H V t) :=
  m.joint.integral_prod_left

lemma cont {x} (hx : ContinuousAt H x) : ContinuousAt (convolution H V t) x := by
  obtain ⟨C,h⟩ := m.bd
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun y => (m.slice y).aestronglyMeasurable)
    (.of_forall fun y => .of_forall fun q => ?_)
    ((Integrable.fintype_prod (fun _ => m.integrable)).norm.const_mul C) ?_
  · rw [kernel,norm_mul]
    gcongr
    exact h _
  · have hc : ∀ᵐ y : Fin t → Tor, ContinuousAt H (x - ∑ i, y i) := by
      rcases isEmpty_or_nonempty (Fin t)
      · simpa
      obtain ⟨S,hS⟩ := m.regular
      have h : ∀ᵐ y : Fin t → Tor, ∀ a ∈ S, ∑ i, y i ≠ x-a :=
        (eventually_all_finset S).mpr (fun a _ => random_sum _)
      filter_upwards [h] with y hy
      exact hS _ (fun he => hy _ he (by abel))
    filter_upwards [hc] with y hy
    exact (hy.comp (f:=fun x => x - ∑ i, y i) (by fun_prop)).mul continuousAt_const

lemma cf_convolution (v) :
    cf (convolution H V t) v = cf H v * cf V v ^ t := by
  have e (y : Fin t → Tor) :
      ∫ x, kernel H V x y * wave (-v) x =
        cf H v * ∏ i, (V (y i) * wave (-v) (y i)) := by
    rw [show (fun x => kernel H V x y * wave (-v) x) =
      fun x => H (x - ∑ i, y i) * wave (-v) x * ∏ i, V (y i)
      from funext fun _ => mul_right_comm ..,integral_mul_const,
      Finset.prod_mul_distrib,← show wave (-v) (∑ i, y i) =
        ∏ i, wave (-v) (y i) from by
          generalize (Finset.univ : Finset (Fin t)) = s
          induction s using Finset.induction_on with
          | empty => simp [wave_at_zero]
          | insert _ _ h ih => simp [h,wave_at_add,ih]]
    rw [show ∫ x, H (x - ∑ i, y i) * wave (-v) x =
      cf H v * wave (-v) (∑ i, y i) from cf_shift ..]
    ring
  unfold cf convolution
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap]
  · simp_rw [e,integral_const_mul]
    rw [volume_pi,integral_fintype_prod_eq_prod (fun _ x => V x * wave (-v) x)]
    simp [cf,integral_mul_const]
  · exact m.joint.mul_bdd (by fun_prop) (.of_forall fun _ => (wave_norm_at _ _).le)

end Mix

lemma frame_mix (fw : Frame p W) (hz : 0 < z.im) :
    Mix (gap p (horiz W z)) (gap p (vert W z)) where
  meas :=
    ((measurable fw hz).2.comp (measurable_id.sub_const p)).sub (measurable fw hz).2
  bd := by
    obtain ⟨C,h⟩ := horiz_bound fw hz
    exact ⟨C+C,fun x => (norm_sub_le ..).trans (add_le_add (h _) (h _))⟩
  integrable :=
    ((vert_integrable fw hz).comp_sub_right p).sub (vert_integrable fw hz)
  regular := by
    classical
    refine ⟨{0,p,-p,p+p},fun x hx => ?_⟩
    simp at hx
    have o : ord p (x-p) = 0 := by simp [ord_eq_zero,sub_eq_iff_eq_add,hx]
    exact ((continuous_at fw hz o).2.comp (f:=fun x => x-p) (by fun_prop)).sub
      (continuous_at fw hz (by simp [ord_eq_zero,hx])).2

lemma invert_at {f : Tor → ℂ} (hi : Integrable f) {a : Tor} (hc : ContinuousAt f (-a))
    (c : ℂ) (b : Row ℤ → ℂ)
    (he : ∀ v, c * (cf f v * wave (-v) a) = b v)
    (hs : ∃ y, HasFlurry b y) : HasFlurry b (c * f (-a)) := by
  have eq : cf (fun x => c * f (x-a)) = b := funext fun v => by
    rw [cf_factor,cf_shift,he]
  subst b
  rw [← zero_sub]
  exact inversion ((hi.comp_sub_right _).const_mul _)
    (continuousAt_const.mul ((show ContinuousAt f (0-a) from by simpa).comp
      (f:=fun x => x-a) (by fun_prop))) hs

variable {D : ℕ} [NeZero D] {h R : Tile D} {M : Label D}

lemma double_spot (M : Label D) (hh : h+h ≠ 0) :
    spot M h + spot M h ≠ 0 := by simpa using (spot_injective M).ne hh

lemma regular_off (fw : Frame (spot M h) W) (hz : 0 < z.im) (hr : Off h R) :
    ContinuousAt (gap (spot M h) (vert W z)) (-spot M R) ∧
    ContinuousAt (gap (spot M h) (horiz W z)) (-spot M R) := by
  have o (S) (hs : Off h S) : ord (spot M h) (spot M S) = 0 := by
    rw [ord_eq_zero,← map_zero (spot M),← map_neg]
    exact ⟨(spot_injective M).ne hs.ne,(spot_injective M).ne (by simpa using hs 1),
      (spot_injective M).ne (by simpa using hs (-1))⟩
  have o1 : ord (spot M h) (-spot M R) = 0 := by simpa using o _ hr.neg
  have o2 : ord (spot M h) (-spot M R - spot M h) = 0 := by
    simpa using o _ (hr.neg.sub 1)
  obtain ⟨v,h1⟩ := continuous_at fw hz o1
  obtain ⟨v',h2⟩ := continuous_at fw hz o2
  have tx : ContinuousAt (fun x => x - spot M h) (-spot M R) := by fun_prop
  exact ⟨(v'.comp (f:=fun x => x - spot M h) tx).sub v,
    (h2.comp (f:=fun x => x - spot M h) tx).sub h1⟩

lemma cold (hh : h+h ≠ 0) (fw : Frame (spot M h) W) (hz : 0 < z.im)
    (R) (hr : Off h R) :
    HasFlurry (wintry h R M z) (gap (spot M h) (vert W z) (-spot M R)) := by
  rw [← one_mul (gap (spot M h) (vert W z) (-spot M R))]
  refine invert_at (frame_mix fw hz).integrable (regular_off fw hz hr).1 _ _ (fun v => ?_) ?_
  · rw [one_mul,vert_coeff fw hz (double_spot M hh),wave_spot,wave_spot,wintry]
    ring
  · exact ⟨_,hasFlurry_glaze (summable_glaze_wintry hr hz).hasSum⟩

lemma conv (hh : h+h ≠ 0) (fw : Frame (spot M h) W) (hz : 0 < z.im)
    (t : ℕ) (R) (hr : Off h R) :
    let V := gap (spot M h) (vert W z)
    let H := gap (spot M h) (horiz W z)
    Integrable (kernel H V (t:=t) (-spot M R)) ∧
    HasFlurry (crystal t h R M z) (-(2*π*I)*convolution H V t (-spot M R)) := by
  have m := frame_mix fw hz
  refine ⟨m.slice _,invert_at m.int (m.cont (regular_off fw hz hr).2)
    _ _ (fun v => ?_) ?_⟩
  · rw [m.cf_convolution,← mul_assoc,← mul_assoc,
      horiz_coeff fw hz (double_spot M hh),vert_coeff fw hz (double_spot M hh),
      wave_spot,wave_spot,crystal,div_pow,pow_add,pow_add]
    ring
  · exact ⟨_,hasFlurry_glaze (summable_glaze_crystal hr hz).hasSum⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc
