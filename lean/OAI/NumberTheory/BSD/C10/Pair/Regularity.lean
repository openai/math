module
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import OAI.NumberTheory.BSD.C10.Pair.Right
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C09.Quaternion.Sums
import OAI.NumberTheory.BSD.C11.B.NoiseSmooth
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs
public import OAI.NumberTheory.BSD.C11.B.Noise
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

open Filter Set Topology
open scoped NNReal

namespace OAI.NumberTheory.BSD.C10.Pair

section

variable {α β γ : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β]
  [PseudoEMetricSpace γ] {K : ℝ≥0} {f g : α → β} {s : Set α}

theorem loc_congr (hf : LocallyLipschitzOn s f) (h : EqOn g f s) :
    LocallyLipschitzOn s g := by
  rw [locallyLipschitzOn_iff_restrict,
    show s.domRestrict g = s.domRestrict f from funext fun x => h x.property]
  exact hf.restrict

theorem loc_comp {k : β → γ} (hk : LipschitzWith K k)
    (hf : LocallyLipschitzOn s f) :
    LocallyLipschitzOn s (fun x => k (f x)) :=
  locallyLipschitzOn_iff_restrict.mpr (hk.locallyLipschitz.comp hf.restrict)

theorem loc_sum {ι : Type*} [Fintype ι] (g : ι → α → ℝ)
    (hg : ∀ i, LocallyLipschitzOn s (g i)) :
    LocallyLipschitzOn s (fun x => ∑ i, g i x) := by
  simp_rw [← Finset.sum_apply]
  refine Finset.sum_induction _ _ (fun _ _ => LocallyLipschitzOn.add) ?_ (fun i _ => hg i)
  intro x _
  exact ⟨0, _, univ_mem, fun a _ b _ => by simp⟩

end

theorem loc_of_anti {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    (e : E) (he : 0 ≤ e) (he' : ∀ x : E, x ≤ ‖x‖ • e)
    {s : Set E} (hs : IsOpen s) {g : E → E} (ha : AntitoneOn g s)
    (t : E → ℝ) (ht : ∀ x y : E, y ≤ x → dist x y ≤ dist (t x) (t y))
    (hg : LocallyLipschitzOn s (fun x => t (g x))) :
    LocallyLipschitzOn s g := by
  intro z hz
  obtain ⟨K, u, hu, hl⟩ := hg hz
  rw [hs.nhdsWithin_eq hz] at hu ⊢
  have hv := inter_mem (hs.mem_nhds hz) hu
  have hz' : Tendsto (fun p : E × E => p.1 + dist p.1 p.2 • e) (𝓝 (z, z)) (𝓝 z) := by
    convert (show Continuous (fun p : E × E => p.1 + dist p.1 p.2 • e) by fun_prop).tendsto (z,z)
    simp
  obtain ⟨s₁, h₁, s₂, h₂, h⟩ := mem_nhds_prod_iff.mp (hz' hv)
  refine ⟨K * (2 * ‖e‖₊ + 1), _, inter_mem (inter_mem hv h₁) h₂, .of_dist_le_mul ?_⟩
  rintro x ⟨⟨hx, hx₁⟩, _⟩ y ⟨⟨hy, _⟩, hy₂⟩
  let w := x + dist x y • e
  have hw : w ∈ s ∩ u := h (a := (x,y)) ⟨hx₁, hy₂⟩
  have hxw : x ≤ w := le_add_of_nonneg_right (smul_nonneg dist_nonneg he)
  have hyw : y ≤ w := by unfold w; rw [dist_comm, dist_eq_norm_sub]; exact sub_le_iff_le_add'.mp (he' _)
  apply (dist_triangle_right _ _ (g w)).trans
  refine (add_le_add
    ((ht _ _ (ha hx.1 hw.1 hxw)).trans (hl.dist_le_mul _ hx.2 _ hw.2))
    ((ht _ _ (ha hy.1 hw.1 hyw)).trans (hl.dist_le_mul _ hy.2 _ hw.2))).trans ?_
  rw [← mul_add, NNReal.coe_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  refine (add_le_add le_rfl (dist_triangle _ x _)).trans ?_
  rw [dist_comm y, dist_self_add_right, norm_smul_of_nonneg dist_nonneg]
  push_cast
  exact le_of_eq (by ring)

open scoped RealInnerProductSpace

theorem regular {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsOpen s) {m : E → ℝ} (hm : ContinuousOn m s)
    {v : Set E} (hv : Submodule.span ℝ v = ⊤) {q : E → E} (hq : LocallyLipschitzOn s q)
    (h : ∀ z ∈ s, ∀ x ∈ v,
      HasDerivWithinAt (fun t : ℝ => m (z + t • x)) ⟪q z, x⟫ (Ici 0) 0) :
    ContDiffOn ℝ 1 m s ∧
      (∀ z ∈ s, ∀ x, fderiv ℝ m z x = ⟪q z, x⟫) ∧
      ∀ x, LocallyLipschitzOn s (fun z => fderiv ℝ m z x) := by
  have hcd : ContDiffOn ℝ 1 m s := contDiffOn_one_of_continuous_rightPartials hs hm hv
    (fun x hx => ⟨_, hq.continuousOn.inner continuousOn_const, fun z hz => h z hz x hx⟩)
  have he (z) (hz : z ∈ s) (x) : fderiv ℝ m z x = ⟪q z, x⟫ := by
    induction show x ∈ Submodule.span ℝ v by rw [hv]; trivial using Submodule.span_induction with
    | mem x hx =>
      exact uniqueDiffWithinAt_Ici 0 |>.eq_deriv _
        (((hcd.contDiffAt (hs.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt
          x |> HasDerivAt.hasDerivWithinAt)
        (h z hz x hx)
    | zero => simp
    | add _ _ _ _ ex ey => rw [map_add, ex, ey, inner_add_right]
    | smul _ _ _ ex => rw [map_smul, ex, real_inner_smul_right, smul_eq_mul]
  refine ⟨hcd, he, fun x => ?_⟩
  refine loc_congr (loc_comp (innerSL ℝ x).lipschitzWith hq)
    (fun z hz => (he z hz x).trans (real_inner_comm _ _))

open scoped Matrix Matrix.Norms.Frobenius
open QHerm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "P" => QHerm ι
local notation "Ω" => ι → Θ
local notation "dir" => fun i : ι => rankOne (QCol.e i)

/-- Local hypotheses for the smoothing argument with a given sampled mass and
matrix of right derivatives. -/
public structure Sampled (s : Set P) (N : Noise)
    (f : P → (ι → Θ) → ℝ) (m : P → ℝ) (q : P → P) (a : ℝ) : Prop where
  isOpen : IsOpen s
  cont : ∀ z ∈ s, Continuous (f z)
  lip : ∀ z ∈ s, ∃ K, ∃ t ∈ 𝓝 z, ∀ ω, LipschitzOnWith K (fun y => f y ω) t
  shift : ∀ z ∈ s, ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), ∀ x y, Noise.Shifted i t x y →
    f (z + t • dir i) x = f z y
  eq : ∀ z ∈ s, m z = N.E (f z)
  right : ∀ z ∈ s, ∀ x : QCol ι, HasDerivWithinAt (fun t : ℝ => m (z + t • rankOne x))
    ((q z).eval x) (Ici 0) 0
  bound : ∀ z ∈ s, ∀ z' ∈ s, z ≤ z' → ∀ x : QCol ι,
    (q z').eval x - (q z).eval x ≤ a * ‖x‖^2 * (m z' - m z)

omit [DecidableEq ι] in
public theorem norm_le_trace {x : P} (hx : 0 ≤ x) : ‖x‖ ≤ x.trace := by
  classical
  rcases eq_or_ne x 0 with rfl | h
  · simp
  have := inner_le_right hx (le_norm_smul x)
  rw [real_inner_self_eq_norm_sq, real_inner_smul_right, inner_one, sq] at this
  exact le_of_mul_le_mul_left this (norm_pos_iff.mpr h)

namespace Sampled

variable {s : Set (QHerm ι)} {N : Noise} {f : QHerm ι → (ι → Θ) → ℝ}
variable {m : QHerm ι → ℝ} {q : QHerm ι → QHerm ι} {a : ℝ}
variable (h : Sampled s N f m q a)
include h

public theorem eval_e {z} (hz : z ∈ s) (i : ι) : (q z).eval (QCol.e i) = N.D i (f z) := by
  have hd : HasLineDerivAt ℝ (fun w => N.E (f w)) (N.D i (f z)) z (dir i) := by
    simpa only [zero_smul, add_zero] using! N.hasDerivAt_E i (fun t => f (z + t • dir i))
      (by simpa only [zero_smul, add_zero] using h.cont z hz)
      (by simpa only [zero_smul, add_zero] using h.shift z hz i)
  have he : HasLineDerivAt ℝ m (N.D i (f z)) z (dir i) :=
    hd.congr_of_eventuallyEq ((eventually_mem_set.mpr (h.isOpen.mem_nhds hz)).mono h.eq)
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ (h.right z hz _) (HasDerivAt.hasDerivWithinAt he)

theorem mixed_line {z} (hz : z ∈ s) (i j : ι) :
    HasLineDerivAt ℝ (fun w => N.D j (f w)) (N.DD i j (f z)) z (dir i) := by
  simpa only [zero_smul, add_zero] using! N.hasDerivAt_D i j (fun t => f (z + t • dir i))
    (by simpa only [zero_smul, add_zero] using h.cont z hz)
    (by simpa only [zero_smul, add_zero] using h.shift z hz i)

open MeasureTheory in
theorem loc_sample {w : (Ω) → ℝ} (hw : Integrable w (N.prod ι)) :
    LocallyLipschitzOn s (fun z => ∫ ω, w ω * f z ω ∂N.prod ι) := by
  intro z hz
  obtain ⟨K,t,ht,hl⟩ := h.lip z hz
  rw [h.isOpen.nhdsWithin_eq hz]
  let C : ℝ≥0 := ⟨∫ ω, |w ω| ∂N.prod ι, integral_nonneg fun _ => abs_nonneg _⟩
  refine ⟨C * K,
    _, inter_mem (h.isOpen.mem_nhds hz) ht, .of_dist_le_mul ?_⟩
  rintro z₁ ⟨hz₁,ht₁⟩ z₂ ⟨hz₂,ht₂⟩
  rw [Real.dist_eq, NNReal.coe_mul, mul_assoc]
  rw [← integral_sub (Noise.integrable_weight_cont hw (h.cont _ hz₁))
    (Noise.integrable_weight_cont hw (h.cont _ hz₂))]
  simp_rw [← mul_sub]
  apply Noise.abs_integral_weight_mul_le hw
  intro ω
  exact (hl ω).dist_le_mul _ ht₁ _ ht₂

theorem anti : AntitoneOn (fun z => q z - m z • (a • (1 : P))) s := by
  intro z hz z' hz' hzle x
  simp only [eval_sub, eval_smul, eval_one]
  linear_combination h.bound z hz z' hz' hzle x

theorem lip_m : LocallyLipschitzOn s m := by
  refine loc_congr (h.loc_sample (MeasureTheory.integrable_const 1)) (fun z hz => ?_)
  simpa only [Noise.E, one_mul] using h.eq z hz

theorem lip_trace : LocallyLipschitzOn s (fun z => (q z).trace) := by
  refine loc_congr (loc_sum (fun i z => N.D i (f z))
    (fun i => h.loc_sample (N.integrable_score_prod i))) (fun z hz => ?_)
  simp only [trace_eq_sum_diag, ← h.eval_e hz, QHerm.eval_e]

theorem lip_q : LocallyLipschitzOn s q := by
  let k z := m z • (a • (1 : P))
  have hk : LocallyLipschitzOn s k :=
    loc_comp (ContinuousLinearMap.toSpanSingleton ℝ _).lipschitzWith h.lip_m
  have : LocallyLipschitzOn s (fun z => q z - k z) := by
    refine loc_of_anti 1 zero_le_one le_norm_smul h.isOpen h.anti trace ?_ ?_
    · intro x y hy
      rw [dist_eq_norm_sub, Real.dist_eq]
      refine (norm_le_trace (sub_nonneg.mpr hy)).trans ?_
      rw [← inner_one, inner_sub_left, inner_one, inner_one]
      exact le_abs_self _
    · refine loc_congr (h.lip_trace.sub (loc_comp (innerSL ℝ (1:P)).lipschitzWith hk)) ?_
      intro z _
      change (q z - k z).trace = (q z).trace - ⟪1, k z⟫
      rw [real_inner_comm, ← inner_one, inner_sub_left, inner_one]
  exact loc_congr (this.add hk) (fun z _ => (sub_add_cancel _ _).symm)

public theorem smooth :
    ContDiffOn ℝ 1 m s ∧
      (∀ z ∈ s, ∀ x, fderiv ℝ m z x = ⟪q z, x⟫) ∧
      ∀ x, LocallyLipschitzOn s (fun z => fderiv ℝ m z x) := by
  refine regular h.isOpen h.lip_m.continuousOn span_range_rankOne h.lip_q ?_
  rintro z hz _ ⟨x, rfl⟩
  rw [inner_rankOne]
  exact h.right z hz x

public theorem mixed {z} (hz : z ∈ s) (i j : ι) :
    HasLineDerivAt ℝ (fun w => fderiv ℝ m w (dir j)) (N.DD i j (f z)) z (dir i) ∧
    ContinuousAt (fun w => N.DD i j (f w)) z := by
  constructor
  · refine (h.mixed_line hz i j).congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen.mem_nhds hz] with w hw
    rw [h.smooth.2.1 w hw, inner_rankOne, h.eval_e hw]
  · exact (h.loc_sample (N.integrable_weightTwo i j)).continuousOn.continuousAt
      (h.isOpen.mem_nhds hz)

end Sampled

theorem ratio_growth {m p m' q : ℝ → ℝ} {c : ℝ}
    (hm : ContinuousOn m (Icc 0 1))
    (hp : ContinuousOn p (Icc 0 1))
    (hp0 : ∀ t ∈ Icc 0 1, 0 < p t)
    (hm' : ∀ t ∈ Icc 0 1, HasDerivWithinAt m (m' t) (Ici t) t)
    (hp' : ∀ t ∈ Icc 0 1, HasDerivWithinAt p (p t * q t) (Ici t) t)
    (hle : ∀ t ∈ Icc 0 1, m' t ≤ m t * q t + c * p t) :
    m 1 / p 1 ≤ m 0 / p 0 + c := by
  rw [← mul_one c]
  refine image_le_of_deriv_right_le_deriv_boundary (f := m / p)
    (f' := fun t => (m' t * p t - m t * (p t * q t)) / p t ^ 2)
    (hm.div hp fun t ht => (hp0 t ht).ne') ?_
    (B := fun t => m 0 / p 0 + c * t) (B' := fun _ => c)
    (by simp) (by fun_prop) ?_ ?_ (right_mem_Icc.mpr zero_le_one)
  · intro t ht'
    have ht := Ico_subset_Icc_self ht'
    exact (hm' t ht).div (hp' t ht) (hp0 t ht).ne'
  · intro t _
    simpa using ((hasDerivWithinAt_id t (Ici t)).const_mul c).const_add (m 0 / p 0)
  · intro t ht'
    have ht := Ico_subset_Icc_self ht'
    have := hp0 t ht
    rw [div_le_iff₀ (by positivity)]
    linear_combination p t * hle t ht

public theorem corner {m p : P → ℝ} {q : P → P} {c : ℝ} (hc : 0 ≤ c) {lo hi : P}
    (hm : ContinuousOn m (Icc lo hi)) (hp : ContinuousOn p (Icc lo hi))
    (hp0 : ∀ z ∈ Icc lo hi, 0 < p z)
    (hm' : ∀ z ∈ Icc lo hi, ∃ r : P,
      (∀ d : P, 0 ≤ d →
        HasDerivWithinAt (fun t : ℝ => m (z + t • d)) ⟪r, d⟫ (Ici 0) 0) ∧
      r ≤ m z • q z + (c * p z) • 1)
    (hp' : ∀ z ∈ Icc lo hi, ∀ d : P, HasLineDerivAt ℝ p (p z * ⟪q z, d⟫) z d)
    {z} (hz : z ∈ Icc lo hi) :
    m hi / p hi ≤ m z / p z + c * (hi-lo).trace := by
  choose! r hr hr' using hm'
  let d := hi - z
  let u (t : ℝ) := z + t • d
  have hd : 0 ≤ d := sub_nonneg.mpr hz.2
  have hhi : hi ∈ Icc lo hi := right_mem_Icc.mpr (hz.1.trans hz.2)
  have hu : MapsTo u (Icc 0 1) (Icc lo hi) := fun _ => (convex_Icc _ _).add_smul_sub_mem hz hhi
  have cu : ContinuousOn u (Icc 0 1) := by unfold u; fun_prop
  rw [show z = u 0 by simp [u]]
  conv_lhs => rw [show hi = u 1 by simp [u,d]]
  refine ratio_growth (hm.comp cu hu) (hp.comp cu hu) (fun _ h => hp0 _ (hu h))
    (m' := fun t => ⟪r (u t), d⟫) (q := fun t => ⟪q (u t), d⟫)
    (fun _ h => rightDeriv_shift m (hr _ (hu h) d hd))
    (fun _ h => rightDeriv_shift p (HasDerivAt.hasDerivWithinAt (hp' _ (hu h) d))) ?_
  intro t ht
  apply (inner_le_left (hr' _ (hu ht)) hd).trans
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm d 1, inner_one,
    mul_right_comm c]
  have hp' := (hp0 _ (hu ht)).le
  simp only [Function.comp_apply]
  gcongr
  exact sub_le_sub_left hz.1 _

end OAI.NumberTheory.BSD.C10.Pair
