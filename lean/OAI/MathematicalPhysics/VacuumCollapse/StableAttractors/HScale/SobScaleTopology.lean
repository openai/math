module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Topological lemmas on scales

* Separability and (strong) measurability by coordinates.
* Weak compactness: `compact_read_ball`, stability of `Bd` under
  coordinate limits, and weak convergence from boundedness and
  coordinate convergence (`Space.tendsto_dual`).
* Compact inclusion for `Proper` scales: `Proper.compact_ball`
  via subsequence extraction and a finite/tail split.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

open scoped FastAdditive
open scoped ComplexConjugate
set_option autoImplicit false

@[expose] public section
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℂ E]

open TopologicalSpace MeasureTheory Set Filter
open scoped Topology

variable (S : HScale E) (s : ℝ)

lemma separable_l2 (I : Type) [Countable I] : SeparableSpace (L2 I) := by
  suffices ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H],
      HilbertBasis I ℂ H → SeparableSpace H by
    exact this _ ⟨.refl _ _⟩
  intro H _ _ b
  have h := ((countable_range b).isSeparable.span (R := ℂ)).closure
  rw [← Submodule.topologicalClosure_coe, b.dense_span] at h
  exact isSeparable_univ_iff.mp h

instance : SeparableSpace (S.Space s) := by
  let := separable_l2 S.Idx
  exact isSeparable_univ_iff.mp ((isSeparable_range (S.decode s).continuous).mono
    fun x _ => ⟨_, S.decode_encode s x⟩)

instance : MeasurableSpace (S.Space s) := borel _

instance : BorelSpace (S.Space s) := ⟨rfl⟩

lemma Space.measurableEmbedding :
    MeasurableEmbedding (fun x : S.Space s => S.read x.val) :=
  (continuous_pi fun i => (S.coord s i).continuous).measurableEmbedding
    (fun _ _ e => Space.ext (S.read_injective e))

section

variable {S s} {α : Type*} [MeasurableSpace α] {u : α → S.Space s} {μ : Measure α}

lemma Space.measurable_iff :
    Measurable u ↔ ∀ i, Measurable fun t => S.read (u t).val i :=
  (Space.measurableEmbedding S s).measurable_comp_iff.symm.trans measurable_pi_iff

lemma Space.aemeasurable_iff :
    AEMeasurable u μ ↔ ∀ i, AEMeasurable (fun t => S.read (u t).val i) μ :=
  (Space.measurableEmbedding S s).aemeasurable_comp_iff.symm.trans aemeasurable_pi_iff

lemma Space.aestronglyMeasurable_iff :
    AEStronglyMeasurable u μ ↔ ∀ i, AEMeasurable (fun t => S.read (u t).val i) μ :=
  aestronglyMeasurable_iff_aemeasurable.trans Space.aemeasurable_iff

end

/-! ## Weak compactness -/

section Hilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open InnerProductSpace in
/-- Weak compactness of the closed ball, stated as compactness of
its evaluation image (product topology). -/
lemma compact_weak (r : ℝ) :
    IsCompact ((fun x : H => fun L : H →L[ℂ] ℂ => L x) '' {x | ‖x‖ ≤ r}) := by
  let D := toDual ℂ H
  let g (v : H → ℂ) (L : H →L[ℂ] ℂ) := conj (v (D.symm L))
  have cg : Continuous g :=
    continuous_pi fun L => Complex.continuous_conj.comp (continuous_apply _)
  have eg (x : H) : g (D x) = fun L => L x := by
    funext L
    change conj (inner ℂ x (D.symm L)) = L x
    rw [inner_conj_symm]
    exact toDual_symm_apply
  -- Apply weak-* compactness to the image of the ball under D;
  -- `g` is the continuous ambient map taking it to the desired set.
  have hi := ContinuousLinearMap.isCompact_image_coe_closedBall (D 0) r
  rw [← D.image_closedBall, image_image] at hi
  have hk := hi.image cg
  rw [image_image] at hk
  have e : Metric.closedBall (0 : H) r = {x | ‖x‖ ≤ r} :=
    Set.ext fun _ => mem_closedBall_zero_iff
  simpa only [e, eg] using hk

variable {ι : Type} (L : ι → H →L[ℂ] ℂ)

lemma compact_weak_coords (r : ℝ) :
    IsCompact ((fun x : H => fun i => L i x) '' {x | ‖x‖ ≤ r}) := by
  let p (a : (H →L[ℂ] ℂ) → ℂ) (i : ι) := a (L i)
  have hp : Continuous p := continuous_pi fun i => continuous_apply _
  have h := (compact_weak r).image hp
  rw [image_image] at h
  exact h

/-- On bounded sets, convergence of separating linear measurements
implies weak convergence. -/
lemma tendsto_weak {r : ℝ} {α : Type*} {l : Filter α} {u : α → H} {x : H}
    (sep : ∀ y, (∀ i, L i y = L i x) → y = x)
    (hb : ∀ᶠ a in l, ‖u a‖ ≤ r)
    (h : ∀ i, Tendsto (fun a => L i (u a)) l (𝓝 (L i x))) :
    ∀ T : H →L[ℂ] ℂ, Tendsto (fun a => T (u a)) l (𝓝 (T x)) := by
  let w (x : H) (T : H →L[ℂ] ℂ) := T x
  suffices Tendsto (fun a => w (u a)) l (𝓝 (w x)) from tendsto_pi_nhds.mp this
  apply (compact_weak r).tendsto_nhds_of_unique_mapClusterPt
    (hb.mono fun a ha => ⟨u a, ha, rfl⟩)
  rintro _ ⟨y, _, rfl⟩ hy
  apply congrArg w
  apply sep
  intro i
  have h' := MapClusterPt.continuousAt_comp (continuous_apply (L i)).continuousAt hy
  exact eq_of_nhds_neBot ((ClusterPt.mono h' (h i)).neBot)

end Hilbert

lemma compact_read_ball (r : ℝ) : IsCompact (S.read '' {x | S.Bd s x r}) := by
  have e : S.read '' {x | S.Bd s x r} =
      (fun u : S.Space s => S.read u.val) '' {u | ‖u‖ ≤ r} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, (hx : S.Bd s x r), rfl⟩
      exact ⟨⟨x, hx.has⟩, hx.norm_le, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨_, u.bd.mono hu, rfl⟩
  rw [e]
  exact compact_weak_coords (S.coord s) r

variable {S s} {r : ℝ} {α : Type*} {l : Filter α} {x : α → E}

lemma exists_bd_of_tendsto [l.NeBot] {a : S.Idx → ℂ}
    (hb : ∀ᶠ n in l, S.Bd s (x n) r)
    (h : ∀ i, Tendsto (fun n => S.read (x n) i) l (𝓝 (a i))) :
    ∃ y, S.Bd s y r ∧ S.read y = a :=
  show a ∈ S.read '' {x | S.Bd s x r} from
    (S.compact_read_ball s r).isClosed.mem_of_tendsto (f := fun n => S.read (x n))
      (tendsto_pi_nhds.mpr h) (hb.mono fun n hn => ⟨x n, hn, rfl⟩)

lemma bd_of_tendsto [l.NeBot] {y : E}
    (hb : ∀ᶠ n in l, S.Bd s (x n) r)
    (h : ∀ i, Tendsto (fun n => S.read (x n) i) l (𝓝 (S.read y i))) :
    S.Bd s y r := by
  obtain ⟨y', hy', e⟩ := exists_bd_of_tendsto hb h
  rwa [← S.read_injective e]

lemma exists_bd_ultra (p : Ultrafilter α)
    (hb : ∀ᶠ n in (p : Filter α), S.Bd s (x n) r) :
    ∃ y, S.Bd s y r ∧
      ∀ i, Tendsto (fun n => S.read (x n) i) (p : Filter α) (𝓝 (S.read y i)) := by
  obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := (S.compact_read_ball s r).ultrafilter_le_nhds'
    (p.map (S.read ∘ x)) (hb.mono fun n hn => ⟨x n, hn, rfl⟩)
  rw [Ultrafilter.coe_map] at h
  exact ⟨y, hy, tendsto_pi_nhds.mp h⟩

lemma exists_bd_subseq {x : ℕ → E} (hb : ∀ᶠ n in atTop, S.Bd s (x n) r) :
    ∃ y, S.Bd s y r ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Tendsto (fun n => S.read (x (φ n)) i) atTop (𝓝 (S.read y i)) := by
  obtain ⟨_, ⟨y, hy, rfl⟩, φ, hφ, h⟩ :=
    (S.compact_read_ball s r).tendsto_subseq' (x := S.read ∘ x)
      ((hb.mono fun n hn => ⟨x n, hn, rfl⟩).frequently)
  exact ⟨y, hy, φ, hφ, tendsto_pi_nhds.mp h⟩

lemma Space.tendsto_dual {u : α → S.Space s} {v : S.Space s}
    (hb : ∀ᶠ n in l, ‖u n‖ ≤ r)
    (h : ∀ i, Tendsto (fun n => S.read (u n).val i) l (𝓝 (S.read v.val i))) :
    ∀ L : S.Space s →L[ℂ] ℂ, Tendsto (fun n => L (u n)) l (𝓝 (L v)) :=
  tendsto_weak (S.coord s) (fun _ e => Space.ext (S.read_injective (funext e))) hb h

/-! ## Compactness of inclusions -/

variable {t : ℝ}

lemma Sq.indicator_weight {I : Type} {w : I → ℝ} {a : I → ℂ} (hw : ∀ i, 1 ≤ w i)
    (ha : Sq w s a r) {p : Set I} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i ∈ p, w i ^ (t-s) ≤ C) :
    Sq w t (p.indicator a) (C*r) := by
  apply ha.dom_weight hw hc
  intro i
  rw [← mul_assoc]
  have wi := zero_lt_one.trans_le (hw i)
  by_cases hi : i ∈ p
  · rw [indicator_of_mem hi]
    apply mul_le_mul_of_nonneg_right _ (_root_.norm_nonneg _)
    have h' := mul_le_mul_of_nonneg_right (h i hi) (Real.rpow_nonneg wi.le s)
    rwa [← Real.rpow_add wi, sub_add_cancel] at h'
  · rw [indicator_of_notMem hi, _root_.norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg hc (Real.rpow_nonneg wi.le _)) (_root_.norm_nonneg _)

lemma sq_finite {I : Type} {w : I → ℝ} (a : I → ℂ) (p : Finset I) :
    Sq w s ((p : Set I).indicator a) (√(∑ i ∈ p, (w i ^ s * ‖a i‖)^2)) := by
  have h : HasSum (fun i => (w i ^ s * ‖(p : Set I).indicator a i‖)^2)
      (∑ i ∈ p, (w i ^ s * ‖a i‖)^2) := by
    refine (hasSum_subtype_iff_indicator.mp (p.hasSum _)).congr_fun fun i => ?_
    by_cases hi : i ∈ p <;> simp [hi]
  rw [← h.tsum_eq]
  exact sq_of_summable h.summable

lemma Bd.tail_bound (ht : t ≤ s) {R : ℝ} (hR : 0 < R) {p : Finset S.Idx}
    (hp : ∀ i ∉ p, R ≤ S.w i) {x : E} (hx : S.Bd s x r) :
    S.norm t x ≤ √(∑ i ∈ p, (S.w i ^ t * ‖S.read x i‖)^2) + R^(t-s) * r := by
  have h₁ := sq_finite (w := S.w) (s := t) (S.read x) p
  have h₂ := hx.toSq.indicator_weight S.one_le (t := t) (p := (p : Set S.Idx)ᶜ)
    (Real.rpow_nonneg hR.le _)
    (fun i hi => Real.rpow_le_rpow_of_nonpos hR (hp i hi) (sub_nonpos.mpr ht))
  have h := h₁.add h₂
  rw [indicator_self_add_compl] at h
  exact h.sqNorm_le

lemma Proper.tendsto_norm_zero (hs : S.Proper) (ht : t < s)
    (hb : ∀ᶠ n in l, S.Bd s (x n) r)
    (h : ∀ i, Tendsto (fun n => S.read (x n) i) l (𝓝 0)) :
    Tendsto (fun n => S.norm t (x n)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun R : ℝ => R^(t-s) * r) atTop (𝓝 0) := by
    simpa only [neg_sub, zero_mul] using (tendsto_rpow_neg_atTop (sub_pos.mpr ht)).mul_const r
  obtain ⟨R, htail, hR⟩ :=
    ((hlim.eventually (gt_mem_nhds (half_pos hε))).and (eventually_gt_atTop 0)).exists
  let p := (hs R).toFinset
  have hp : ∀ i ∉ p, R ≤ S.w i :=
    fun i hi => le_of_not_ge fun he => hi ((hs R).mem_toFinset.mpr he)
  let f i n := (S.w i ^ t * ‖S.read (x n) i‖)^2
  have hf (i) : Tendsto (f i) l (𝓝 0) := by
    simpa only [_root_.norm_zero, mul_zero, zero_pow (by decide : 2 ≠ 0)] using
      (((h i).norm.const_mul (S.w i ^ t)).pow 2)
  have hfin : Tendsto (fun n => √(∑ i ∈ p, f i n)) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero, Real.sqrt_zero] using
      (tendsto_finsetSum p (fun i _ => hf i)).sqrt
  filter_upwards [hb, hfin.eventually (gt_mem_nhds (half_pos hε))] with n hn hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (S.norm_nonneg _ _)]
  exact (hn.tail_bound ht.le hR hp).trans_lt
    ((add_lt_add hn' htail).trans_eq (add_halves ε))

lemma Proper.tendsto_norm_sub (hs : S.Proper) (ht : t < s) {y : E} (hy : S.Has s y)
    (hb : ∀ᶠ n in l, S.Bd s (x n) r)
    (h : ∀ i, Tendsto (fun n => S.read (x n) i) l (𝓝 (S.read y i))) :
    Tendsto (fun n => S.norm t (x n - y)) l (𝓝 0) := by
  apply hs.tendsto_norm_zero ht (hb.mono fun _ hn => hn.sub hy.bd)
  intro i
  simp only [read_sub, Pi.sub_apply]
  simpa only [sub_self] using (h i).sub_const (S.read y i)

lemma Proper.compact_ball (hs : S.Proper) (ht : t < s) (r : ℝ) :
    IsCompact {u : S.Space t | S.Bd s u.val r} := by
  rw [isCompact_iff_isSeqCompact]
  intro u hu
  obtain ⟨y, hy, φ, hφ, h⟩ :=
    exists_bd_subseq (x := fun n => (u n).val) (Eventually.of_forall hu)
  refine ⟨⟨y, hy.has.lower ht.le⟩, hy, φ, hφ, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Space.dist_def]
  exact hs.tendsto_norm_sub ht hy.has (Eventually.of_forall fun n => hu (φ n)) h

lemma Proper.compact_incl (hs : S.Proper) (ht : t < s) : IsCompactOperator (S.incl ht.le) := by
  refine ⟨_, hs.compact_ball ht 1, ?_⟩
  apply mem_of_superset (Metric.closedBall_mem_nhds _ zero_lt_one)
  intro u hu
  exact u.bd.mono (mem_closedBall_zero_iff.mp hu)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
