module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# Whole-space volume compatibility

`reads_volumeZ_of_readable` and `reads_volumeZ`: the integral rendered
in any aligned raw Cartesian space. In the second lemma we allow
noncompact tails on the raw side, if the absolute first moment is
moderate. This will be useful e.g. for Schwartz data.

Also `Decays` (all moments moderate) and a corollary `reads_of_decays`.
Finally `reads_pairing` on aligned spaces and `reads_sftConst`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

public section
noncomputable section

section
open ZoomCalc Ultra MeasureTheory
open scoped FastAdd

/-! ## Preliminary estimate (ordinary integral) -/

namespace Tail

variable {R S : Type} [NormedAddCommGroup R] [NormedAddCommGroup S]

private def cut (r : ℝ) (g : R → S) : R → S :=
  {x | ‖x‖ ≤ r}.indicator g

private theorem cut_in {r : ℝ} {x : R} (h : ‖x‖ ≤ r) (g : R → S) : cut r g x = g x :=
  Set.indicator_of_mem (show x ∈ {x | ‖x‖ ≤ r} from h) _

private theorem cut_out {r : ℝ} {x : R} (h : ¬‖x‖ ≤ r) (g : R → S) : cut r g x = 0 :=
  Set.indicator_of_notMem (show x ∉ {x | ‖x‖ ≤ r} from h) _

variable [MeasureSpace R] [BorelSpace R]

private theorem int {g : R → S} (hi : Integrable g) (r : ℝ) :
    Integrable (cut r g) :=
  hi.indicator (measurableSet_le measurable_norm measurable_const)

variable [NormedSpace ℝ S]

private theorem estimate {g : R → S} (hi : Integrable g)
    (hj : Integrable (fun x => ‖x‖ * ‖g x‖))
    {r : ℝ} (hr : 0 < r) :
    ‖(∫ x, g x) - (∫ x, cut r g x)‖ ≤ (∫ x, ‖x‖ * ‖g x‖) / r := by
  rw [← integral_sub hi (int hi r), ← integral_div]
  refine norm_integral_le_of_norm_le (hj.div_const _) (.of_forall fun x => ?_)
  rw [le_div_iff₀' hr]
  by_cases h : ‖x‖ ≤ r
  · rw [cut_in h, sub_self, norm_zero, mul_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · rw [cut_out h, sub_zero]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (norm_nonneg _)

end Tail

/-! ## Transfer of integrals -/

variable [Zoom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]

section
variable [MeasureSpace R] [BorelSpace R] [Cartesian R] [CartesianVol R] [AlignedCart A R]

omit [BorelSpace R] in
theorem AlignedCart.measure_coord [Fintype (Cart.Index A)] :
    MeasurePreserving (RepsCart.coord (A:=A) (R:=R)) volume volume := by
  obtain ⟨e,he⟩ := AlignedCart.perm (A:=A) (R:=R)
  let p := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
  rw [show ⇑RepsCart.coord = p.symm ∘ (Cartesian.coords (E:=R)) from
    funext fun x => funext fun i => he x i]
  exact (volume_measurePreserving_piCongrLeft _ e).symm.comp CartesianVol.mp

variable [IntegrationTheory] [RenderIntegrationTheory]

theorem reads_volumeZ_of_readable {f : A → B} {g : Hy (R → S)}
    (hm : ModelsOn f g Set.univ) (hs : ReadableSupport A g)
    (hi : Ev (Integrable g)) :
    Reads (integralZ volumeZ f) (∫ x, g x) := by
  let := Fintype.ofFinite (Cart.Index A)
  have := Cartesian.fd R
  let c := Cart.coord (A:=A)
  let d := RepsCart.coord (A:=A) (R:=R)
  let e := d.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp := MeasurePreserving.symm e AlignedCart.measure_coord
  have hmodel : ModelsOn (fun a => f (c.symm a)) (fun x => g (d.symm x)) Set.univ := by
    intro a _ x hx
    refine hm (Set.mem_univ _) (RepsCart.reads_iff.mpr fun i => ?_)
    simp only [c, d, LinearEquiv.apply_symm_apply]
    exact hx i
  have hsupp : ReadableSupport (Cart.Index A → K) (fun x => g (d.symm x)) := by
    intro x hx
    obtain ⟨a,ha⟩ := hs (d.symm x) hx
    refine ⟨c a, fun i => (RepsCart.reads_iff.mp ha i).congr ?_⟩
    exact .of_forall (congrFun (d.apply_symm_apply _) i)
  rw [← volumeZ_reindex Cart.reindex_coord.symm (integrableZ_of_readableSupport hm hs)]
  refine (reads_volumeZ_pi hmodel hsupp ?_).congr (.of_forall (hmp.integral_comp' g))
  exact hi.mono fun h => hmp.integrable_comp_of_integrable h

end

/-! ## Tail extension via a moment bound -/

/-- Reading follows from approximation at each price by readable values. -/
theorem reads_of_approx {b : B} {x : Hy S}
    (h : ∀ p, ∃ y : Hy S, Reads b y ∧ ‖x-y‖ ≲[thin] stepR p) :
    Reads b x := by
  obtain ⟨y,hy,he⟩ := h 0
  obtain ⟨c,hc⟩ := (Moderate.of_thin he).exists_norm_value (A:=B)
  have hx : Reads (c + b) x := by simpa only [sub_add_cancel] using hc.add hy
  have : c + b = b := by
    apply sub_eq_zero.mp
    refine zero_of_price fun p => ?_
    obtain ⟨z,hz,he⟩ := h p
    exact (hx.sub hz).price_norm_iff.mpr he
  exact this ▸ hx

namespace Tail

variable {f : A → B} {g : Hy (R → S)}

private theorem models (hm : ModelsOn f g Set.univ)
    {p : ℝ} (hs : ∀ a, f a ≠ 0 → Price p a) {q : ℝ} (hq : q < p) :
    ModelsOn f (cut (stepR q) g) Set.univ := by
  intro a ha x hx
  by_cases h : Ev (‖x‖ ≤ stepR q)
  · exact (hm ha hx).congr (h.mono fun h => (cut_in h _).symm)
  · have hf : f a = 0 := by
      by_contra hn
      exact h ((hx.price_norm_raw_iff.mp (hs a hn) q hq).mono le_of_lt)
    rw [hf]
    exact Reads.zero.congr ((ev_not.mpr h).mono fun h => (cut_out h _).symm)

omit [NormedSpace ℝ S] in
private theorem readable (q : ℝ) :
    ReadableSupport A (cut (stepR q) g) := by
  intro x hx
  refine Moderate.exists_norm_value (moderate_iff.mpr ⟨q, hx.mono fun h => ?_⟩)
  rw [abs_norm]
  by_contra hn
  exact h (cut_out hn _)

end Tail

open Tail in
/-- Reading of volume integrals, assuming bounded support on the symbolic
side and moderate absolute first moment on the raw side. -/
theorem reads_volumeZ [IntegrationTheory] [RenderIntegrationTheory]
    [MeasureSpace R] [BorelSpace R] [Cartesian R] [CartesianVol R] [AlignedCart A R]
    {f : A → B} {g : Hy (R → S)}
    (hmodel : ModelsOn f g Set.univ) (hsupp : BoundSupportZ f)
    (hi : Ev (Integrable g)) (hj : Ev (Integrable (fun x => ‖x‖ * ‖g x‖)))
    (hm : Moderate (∫ x, ‖x‖ * ‖g x‖)) :
    Reads (integralZ volumeZ f) (∫ x, g x) := by
  refine reads_of_approx fun p => ?_
  obtain ⟨s,hs⟩ := hsupp
  obtain ⟨r,hr⟩ := moderate_iff.mp hm
  obtain ⟨q,hq⟩ := exists_lt (min s (r-p))
  have hi' := hi.mono fun h => Tail.int h (stepR q)
  refine ⟨_, reads_volumeZ_of_readable (models hmodel hs (lt_min_iff.mp hq).1)
    (readable q) hi', .of_le (.of_forall (norm_nonneg _)) ?_⟩
  have hp : p+q < r := lt_sub_iff_add_lt'.mp (lt_min_iff.mp hq).2
  refine (((hi.and hj).and hr).and (stepR_lt hp)).mono ?_
  rintro _ ⟨⟨⟨hi,hj⟩,hr⟩,hlt⟩
  refine (estimate hi hj (stepR_pos q)).trans ((div_le_iff₀ (stepR_pos q)).mpr ?_)
  rw [← stepR_add]
  exact (le_abs_self _).trans (hr.trans hlt.le)

end

open ZoomCalc Ultra MeasureTheory
open scoped FastAdd

/-! ## Decaying families -/

section
variable {R S : Type} [NormedAddCommGroup R] [NormedAddCommGroup S]

/-- All moments moderate for a family. -/
@[expose] def Decays [Zoom] (g : Hy (R → S)) : Prop :=
  ∀ n : ℕ, ∃ M : Hy ℝ, Moderate M ∧ Ev (∀ x, (1+‖x‖)^n * ‖g x‖ ≤ M)

theorem TameRap.decays [Zoom] [NormedSpace ℝ R] [NormedSpace ℝ S]
    {g : Hy (R → S)} (h : TameRap g) : Decays g :=
  fun n => ⟨_, h.mod n, h.rapid.mono fun h x => by simpa using h.bound n 0 (Nat.zero_le n) x⟩

theorem Decays.weight [Zoom] {T : Type} [NormedAddCommGroup T]
    {f : Hy (R → S)} {g : Hy (R → T)} (hf : Decays f) (k : ℕ)
    {C : Hy ℝ} (hm : Moderate C) (hc : Ev (0 ≤ C))
    (h : Ev (∀ x, ‖g x‖ ≤ C * ((1+‖x‖)^k * ‖f x‖))) :
    Decays g := by
  intro n
  obtain ⟨M,b,hb⟩ := hf (n+k)
  refine ⟨_,hm.mul b, ((hc.and h).and hb).mono fun ⟨⟨hc,h⟩,hb⟩ x => ?_⟩
  refine (mul_le_mul_of_nonneg_left (h x) (by positivity)).trans ?_
  rw [mul_left_comm, ← mul_assoc ((1+‖x‖)^n), ← pow_add]
  exact mul_le_mul_of_nonneg_left (hb x) hc

variable [MeasureSpace R]

private theorem int_bound {n : ℕ} (hn : Integrable (fun x : R => ((1+‖x‖)^n)⁻¹))
    {g : R → S} (hm : AEStronglyMeasurable g volume)
    {M : ℝ} (h : ∀ x, (1+‖x‖)^n * ‖g x‖ ≤ M) :
    Integrable g ∧ ∫ x, ‖g x‖ ≤ (∫ x : R, ((1+‖x‖)^n)⁻¹) * M := by
  have b (x : R) : ‖g x‖ ≤ ((1+‖x‖)^n)⁻¹ * M :=
    (le_inv_mul_iff₀ (by positivity)).mpr (h x)
  have hi := (hn.mul_const M).mono' hm (.of_forall b)
  exact ⟨hi, (integral_mono hi.norm (hn.mul_const M) b).trans_eq (integral_mul_const ..)⟩

theorem Decays.integral [Zoom] [(volume : Measure R).HasTemperateGrowth]
    {g : Hy (R → S)} (h : Decays g) (hm : Ev (AEStronglyMeasurable g volume)) :
    Ev (Integrable g) ∧ Moderate (∫ x, ‖g x‖) := by
  obtain ⟨n,hn⟩ := Measure.HasTemperateGrowth.exists_integrable (μ:=(volume : Measure R))
  simp only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] at hn
  obtain ⟨M,b,hb⟩ := h n
  refine ⟨(hm.and hb).mono fun h => (int_bound hn h.1 h.2).1, ?_⟩
  exact ((Moderate.const _).mul b).of_bound (.of_le
    (.of_forall (integral_nonneg (fun _ => norm_nonneg _)))
    ((hm.and hb).mono fun h => (int_bound hn h.1 h.2).2))

end

section
variable [Zoom] [IntegrationTheory] [RenderIntegrationTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
  [MeasureSpace R] [BorelSpace R] [Cartesian R] [CartesianVol R] [AlignedCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]

theorem reads_of_decays {f : A → B} {g : Hy (R → S)}
    (h : ModelsOn f g Set.univ) (hb : BoundSupportZ f)
    (hd : Decays g) (hm : Ev (AEStronglyMeasurable g volume)) :
    Reads (integralZ volumeZ f) (∫ x, g x) := by
  have := Cartesian.fd R
  have := Cartesian.haar R
  have hv : Decays (fun x => ‖x‖ * ‖g x‖) :=
    hd.weight 1 (.const 1) (.of_forall zero_le_one) (.of_forall fun x => by
      rw [pow_one,one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  obtain ⟨hj,m⟩ := hv.integral (hm.mono fun h => aestronglyMeasurable_id.norm.mul h.norm)
  apply reads_volumeZ h hb (hd.integral hm).1 hj
  simpa [norm_mul] using m

end

/-! ## Fourier conventions -/

variable [Zoom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
  [Cartesian R] [AlignedCart A R]

theorem reads_pairing {z w : A} {x y : Hy R}
    (hx : Reads z x) (hy : Reads w y) :
    Reads (pairZ z w) (pairing x y) := by
  let := Fintype.ofFinite (Cart.Index A)
  obtain ⟨e,he⟩ := AlignedCart.perm (A:=A) (R:=R)
  rw [pairZ_eq]
  simp only [pairing_eq, dotProduct, ← Equiv.sum_comp e, ← he]
  exact Reads.sum fun i _ => (RepsCart.reads_iff.mp hx i).mul (RepsCart.reads_iff.mp hy i)

omit [Cartesian R] [AlignedCart A R] in
theorem reads_sftConst : Reads (fourierScale A) (sftConst R) := by
  let := Fintype.ofFinite (Cart.Index A)
  rw [fourierScale_real, sftConst, RepsCart.coord (A:=A) |>.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  exact .real _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
