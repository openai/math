module

public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Saturation

/-!
# Spherical completeness and Hahn–Banach

To choose solutions linearly while respecting a gauge on the input,
we extend graphs inside a relation with spherically complete kernel
(`UltraGauge.extend`). This also allows lifting successively through
two nested relations — useful when some inputs enjoy extra regularity.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set
open scoped FastNormed FastCol

variable {ι : Type*} {Y : Type*} [NormedAddCommGroup Y]

/-- Spherical completeness in sequence form. We need only sequences
with an a priori bound on the centers. -/
def Spherical (S : Set Y) : Prop :=
  ∀ (c : ℕ → Y) (r : ℕ → ℝ) (B : ℝ), (∀ n, c n ∈ S) → (∀ n, 0 < r n) →
    0 < B → (∀ n, ‖c n‖ ≤ B) → (∀ i j, i ≤ j → ‖c j - c i‖ ≤ r i) →
    ∃ y ∈ S, ∀ i, ‖y - c i‖ ≤ r i

section
variable [IsUltrametricDist Y]

/-- In the ultrametric case this gives a common point of any nest of
closed balls meeting the set. -/
theorem Spherical.common_point {S : Set Y} (hs : Spherical S) (hne : S.Nonempty)
    (c : ι → Y) (r : ι → ℝ)
    (h : ∀ i j, ‖c i - c j‖ ≤ max (r i) (r j))
    (meets : ∀ i, ∃ y ∈ S, ‖y - c i‖ ≤ r i) :
    ∃ y ∈ S, ∀ i, ‖y - c i‖ ≤ r i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨_, hne.some_mem, isEmptyElim⟩
  have hr (i) : 0 ≤ r i := by simpa using h i i
  -- Relax a cofinal sequence of constraints; recenter in S.
  obtain ⟨q, hq, hlt, lim⟩ := exists_seq_strictAnti_tendsto (iInf r)
  have pos n := (le_ciInf hr).trans_lt (hlt n)
  choose a ha using fun n => exists_lt_of_ciInf_lt (hlt n)
  choose f hf hb using fun n => meets (a n)
  have pair (i j) (hij : i ≤ j) : ‖f j - f i‖ ≤ q i := by
    have hi := (ha i).le
    have hj := (ha j).le.trans (hq.antitone hij)
    exact um_trans ((hb j).trans hj) (um_trans' ((h _ _).trans (max_le hj hi)) ((hb i).trans hi))
  obtain ⟨y, hy, he⟩ := hs f q _ hf pos
    (add_pos_of_pos_of_nonneg (pos 0) (norm_nonneg (f 0)))
    (fun j => (norm_le_norm_sub_add ..).trans
      (add_le_add (pair _ _ (Nat.zero_le j)) le_rfl)) pair
  refine ⟨y, hy, fun i => ?_⟩
  have bound : BddBelow (range r) := ⟨0, forall_mem_range.mpr hr⟩
  rw [← max_eq_right (ciInf_le bound i)]
  refine ge_of_tendsto' (lim.max tendsto_const_nhds) fun n => ?_
  exact um_trans ((um_trans (he n) ((hb n).trans (ha n).le)).trans (le_max_left ..))
    ((h _ _).trans (max_le_max (ha n).le le_rfl))

end

section
variable [Scale] {X : Type} {X₀ : ℕ → Type}
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Model X X₀] [ModelVectorSpace X X₀]

/-- Countable compactness for ball constraints and additional predicates
closed on representatives. One ball is needed, to descend the result. -/
theorem col_ball_compact [Countable ι] [Nonempty ι]
    (c : ι → X) (r : ι → ℝ) (hr : ∀ i, 0 < r i) {P : ι → X → Prop}
    (hc : ∀ i, ∃ C, NClosed C ∧ ∀ ⦃x y⦄, Represents x y → (P i y ↔ C x))
    (h : ∀ s : Finset ι, ∃ y, ∀ i ∈ s, ‖y - c i‖ ≤ r i ∧ P i y) :
    ∃ y, ∀ i, ‖y - c i‖ ≤ r i ∧ P i y := by
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := X₀)
  choose C hc he using hc
  let B i x := (x - reprSeq (c i)) ≼ scalePower (Real.log (r i))
  have hb i : NClosed (B i) := by unfold B; ns_closed
  have iff i {x y} (hy : Represents x y) :
      ‖y - c i‖ ≤ r i ∧ P i y ↔ B i x ∧ C i x := by
    rw [← Real.exp_log (hr i)]
    exact and_congr (hy.sub (represents_reprSeq _)).norm_le_exp_iff (he i hy)
  obtain ⟨x, hx⟩ := saturation_countable (fun i => (hb i).and (hc i)) (by
    intro s
    obtain ⟨y, hy⟩ := h s
    exact ⟨_, fun i hi => (iff i (represents_reprSeq y)).mp (hy i hi)⟩)
  let i : ι := Classical.ofNonempty
  have hp : PolyGrowth (x - reprSeq (c i)) := ⟨_, (hx i).1⟩
  have : PolyGrowth x := by simpa using hp.add (represents_reprSeq (c i)).poly
  obtain ⟨y, hy⟩ := (poly_iff_represents (X := X)).mp this
  exact ⟨y, fun j => (iff j hy).mpr (hx j)⟩

theorem spherical_of_nClosed {S : Set X}
    {C} (hc : NClosed C) (he : ∀ ⦃x y⦄, Represents x y → (y ∈ S ↔ C x)) :
    Spherical S := by
  intro c r _ hf hr _ _ h
  obtain ⟨y, hy⟩ := col_ball_compact c r hr (P := fun _ y => y ∈ S)
    (fun _ => ⟨_, hc, he⟩) (fun s =>
      ⟨c (s.sup id), fun i hi => ⟨h _ _ (Finset.le_sup (f := id) hi), hf _⟩⟩)
  exact ⟨y, (hy 0).2, fun i => (hy i).1⟩

include X₀ in
/-- Spherical completeness of Colombeau spaces, including the field. -/
theorem spherical_col : Spherical (univ : Set X) :=
  spherical_of_nClosed (.const True) (by simp)

end

/-- Bounds for a seminorm, possibly infinite. We do not require
the infimum of bounds to be attained. -/
structure UltraGauge (K : Type*) [NontriviallyNormedField K]
    (E : Type*) [AddCommGroup E] [Module K E] where
  bound : E → ℝ → Prop
  nonneg : ∀ {x r}, bound x r → 0 ≤ r
  zero : bound 0 0
  sub : ∀ {x r y s}, bound x r → bound y s → bound (x - y) (max r s)
  smul : ∀ a : K, ∀ {x r}, bound x r → bound (a • x) (‖a‖ * r)

namespace UltraGauge

variable {K E : Type*} [NontriviallyNormedField K] [AddCommGroup E] [Module K E]
variable [NormedSpace K Y] (P : UltraGauge K E)

/-- The lifts need only be chosen one bound at a time. -/
def Liftable (R : Submodule K (E × Y)) : Prop :=
  Spherical {y | (0, y) ∈ R} ∧
  ∀ ⦃x y⦄, (x, y) ∈ R → ∀ r, P.bound x r → ∃ z, (x, z) ∈ R ∧ ‖z‖ ≤ r

/-- On the projection of the relation we have a section respecting
all bounds. On other inputs no promises. -/
def Splits (R : Submodule K (E × Y)) (L : E →ₗ[K] Y) : Prop :=
  ∀ ⦃x y⦄, (x, y) ∈ R → (x, L x) ∈ R ∧ ∀ r, P.bound x r → ‖L x‖ ≤ r

/-- Boundedness of a partial graph. -/
def Partial (S : Submodule K (E × Y)) : Prop :=
  ∀ p ∈ S, ∀ r, P.bound p.1 r → ‖p.2‖ ≤ r

variable {R S : Submodule K (E × Y)}

/-- The bound at zero makes the graph single-valued. -/
private lemma linear (hs : P.Partial S) :
    ∃ L : E →ₗ[K] Y, ∀ p ∈ S, L p.1 = p.2 := by
  let a := LinearMap.fst K E Y ∘ₗ S.subtype
  let b := LinearMap.snd K E Y ∘ₗ S.subtype
  have hi : a.ker = ⊥ := by
    refine eq_bot_iff.mpr fun p hp => ?_
    have h : p.val.1 = 0 := hp
    have hb := hs _ p.prop 0 (by rw [h]; exact P.zero)
    show p = 0
    exact Subtype.ext (Prod.ext h (norm_le_zero_iff.mp hb))
  obtain ⟨g, hg⟩ := a.exists_leftInverse_of_injective hi
  refine ⟨b.comp g, fun p hp => ?_⟩
  exact congrArg b (DFunLike.congr_fun hg ⟨p, hp⟩)

variable [IsUltrametricDist Y]

/-- Choose a value at `x` compatible with the previous graph. We are
free to vary `y` in its coset of the kernel. -/
private lemma pick (hr : P.Liftable R) (h : S ≤ R) (hs : P.Partial S)
    {x y} (hy : (x, y) ∈ R) :
    ∃ a, (x, a) ∈ R ∧ ∀ p ∈ S, ∀ r, P.bound (x - p.1) r → ‖a - p.2‖ ≤ r := by
  let I := {i : S × ℝ // P.bound (x - i.1.val.1) i.2}
  let p (i : I) := i.val.1.val
  have hp i : p i ∈ S := i.val.1.prop
  -- Ball constraints for z = a - y: nested by partial boundedness;
  -- meet the kernel by the single lift for each difference.
  obtain ⟨z, hz, he⟩ := hr.1.common_point ⟨0, R.zero_mem⟩
    (fun i => (p i).2 - y) (fun i => i.val.2) (by
      intro i j
      rw [sub_sub_sub_cancel_right]
      apply hs _ (S.sub_mem (hp i) (hp j))
      simpa only [sub_sub_sub_cancel_left, max_comm, Prod.fst_sub] using P.sub j.prop i.prop)
    (by
      intro i
      have d := R.sub_mem hy (h (hp i))
      obtain ⟨u, hu, hb⟩ := hr.2 d _ i.prop
      refine ⟨u - (y - (p i).2), ?_, ?_⟩
      · change (0, _) ∈ R
        rw [← sub_self (x - (p i).1)]
        exact R.sub_mem hu d
      · rw [sub_sub, sub_add_sub_cancel, sub_self, sub_zero]
        exact hb)
  refine ⟨z + y, ?_, fun q hq r hr => ?_⟩
  · rw [← zero_add x]
    exact R.add_mem hz hy
  · rw [← sub_sub_eq_add_sub]
    exact he ⟨(⟨q, hq⟩, r), hr⟩

private lemma step (hr : P.Liftable R) (h : S ≤ R) (hs : P.Partial S)
    {x y} (hy : (x, y) ∈ R) :
    ∃ a, (x, a) ∈ R ∧ P.Partial (S ⊔ (K ∙ (x, a))) := by
  obtain ⟨a, ha, he⟩ := P.pick hr h hs hy
  refine ⟨a, ha, ?_⟩
  rintro p hp
  obtain ⟨q, hq, v, hv, rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero]
    exact hs q hq
  intro r hr
  -- Renormalize so x has coefficient 1.
  change P.bound (q.1 + b • x) r at hr
  let t := - (b⁻¹ • q)
  have ht := P.smul b⁻¹ hr
  rw [smul_add, inv_smul_smul₀ hb, add_comm, ← sub_neg_eq_add] at ht
  have ha' : ‖a - -(b⁻¹ • q.2)‖ ≤ ‖b⁻¹‖ * r :=
    he t (S.neg_mem (S.smul_mem _ hq)) _ ht
  rw [sub_neg_eq_add, add_comm, ← inv_smul_smul₀ hb a, ← smul_add, norm_smul] at ha'
  exact le_of_mul_le_mul_left ha' (norm_pos_iff.mpr (inv_ne_zero hb))

/-- Extend a bounded graph inside a liftable relation. -/
theorem extend (hr : P.Liftable R) (h : S ≤ R) (hs : P.Partial S) :
    ∃ L, P.Splits R L ∧ ∀ p ∈ S, L p.1 = p.2 := by
  obtain ⟨M, hsm, ⟨hmr, hm⟩, hmax⟩ :=
    zorn_le_nonempty₀ {T | T ≤ R ∧ P.Partial T} (by
      intro c hc hdir y hy
      have : Nonempty c := ⟨⟨y, hy⟩⟩
      refine ⟨⨆ t : c, t.val, ⟨iSup_le (fun t => (hc t.prop).1), ?_⟩,
        fun t ht => le_iSup_of_le (⟨t, ht⟩ : c) le_rfl⟩
      intro p hp
      obtain ⟨t, ht⟩ := (Submodule.mem_iSup_of_directed _ hdir.directedOn.directed_val).mp hp
      exact (hc t.prop).2 _ ht) S ⟨h, hs⟩
  obtain ⟨L, hL⟩ := P.linear hm
  refine ⟨L, ?_, fun p hp => hL _ (hsm hp)⟩
  intro x y hy
  obtain ⟨a, ha, he⟩ := P.step hr hmr hm hy
  have sub := sup_le hmr ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
  have ha' : (x, a) ∈ M :=
    (le_sup_right.trans (hmax ⟨sub, he⟩ le_sup_left)) (Submodule.mem_span_singleton_self _)
  rw [show L x = a from hL _ ha']
  exact ⟨ha, hm _ ha'⟩

theorem split (hr : P.Liftable R) : ∃ L, P.Splits R L := by
  obtain ⟨L, hL, -⟩ := P.extend hr bot_le (by
    rintro p (hp : p = 0) r h
    subst p
    simpa using P.nonneg h)
  exact ⟨L, hL⟩

/-- A simultaneous bounded section of nested relations. -/
theorem split_nested (hr : P.Liftable R) (hs : P.Liftable S) (h : R ≤ S) :
    ∃ L, P.Splits R L ∧ P.Splits S L := by
  obtain ⟨F, hF⟩ := P.split hr
  have hg : P.Partial (R ⊓ F.graph) := by
    rintro ⟨x, y⟩ ⟨hy, hy'⟩
    rw [(F.mem_graph_iff _).mp hy']
    exact (hF hy).2
  obtain ⟨L, hL, he⟩ := P.extend hs (inf_le_left.trans h) hg
  refine ⟨L, ?_, hL⟩
  intro x y hy
  rw [show L x = F x from he _ ⟨(hF hy).1, (F.mem_graph_iff _).mpr rfl⟩]
  exact hF hy

/-- Sup gauge. -/
def uniform (L : E →ₗ[K] ι → Y) : UltraGauge K E where
  bound x r := 0 ≤ r ∧ ∀ i, ‖L x i‖ ≤ r
  nonneg h := h.1
  zero := by simp
  sub {_ _ _ _} h k := by
    refine ⟨le_max_of_le_left h.1, fun i => ?_⟩
    rw [map_sub, Pi.sub_apply]
    exact um_sub' (h.2 i) (k.2 i)
  smul a {_ _} h := by
    refine ⟨mul_nonneg (norm_nonneg _) h.1, fun i => ?_⟩
    rw [map_smul, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (h.2 i) (norm_nonneg _)

variable [Scale]

/-- Prescribe a bounded linear functional, testing compatibility on finite sums. -/
theorem prescribe [Module 𝓡 E] (P : UltraGauge 𝓡 E) {C : ℝ}
    (v : ι → E) (w : ι → 𝓡) (hc : 0 ≤ C)
    (h : ∀ (s : Finset ι) (a : ι → 𝓡) r, P.bound (∑ i ∈ s, a i • v i) r →
      ‖∑ i ∈ s, a i * w i‖ ≤ C * r) :
    ∃ L : E →ₗ[𝓡] 𝓡, (∀ i, L (v i) = w i) ∧
      ∀ x r, P.bound x r → ‖L x‖ ≤ C * r := by
  let S := Submodule.span 𝓡 (range fun i => (v i, w i))
  let Q : UltraGauge 𝓡 E := {
    bound x r := ∃ t, P.bound x t ∧ C * t = r
    nonneg := by
      rintro _ _ ⟨_, hx, rfl⟩
      exact mul_nonneg hc (P.nonneg hx)
    zero := ⟨_, P.zero, mul_zero _⟩
    sub := by
      rintro _ _ _ _ ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
      exact ⟨_, P.sub hx hy, mul_max_of_nonneg _ _ hc⟩
    smul := by
      rintro b _ _ ⟨_, hx, rfl⟩
      exact ⟨_, P.smul b hx, mul_left_comm ..⟩ }
  have hs : Q.Partial S := by
    rintro p hp _ ⟨r, hp', rfl⟩
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
    rw [Finsupp.sum, Prod.fst_sum] at hp'
    rw [Finsupp.sum, Prod.snd_sum]
    exact h a.support a r hp'
  have ht : Q.Liftable (Y := 𝓡) ⊤ :=
    ⟨spherical_col, fun _ _ _ _ hb => ⟨0, trivial, norm_zero.trans_le (Q.nonneg hb)⟩⟩
  obtain ⟨L, hL, hw⟩ := Q.extend ht le_top hs
  exact ⟨L, fun i => hw _ (Submodule.subset_span ⟨i, rfl⟩),
    fun x r hx => (hL (x := x) (y := 0) trivial).2 _ ⟨r, hx, rfl⟩⟩

end UltraGauge
end AsymptoticField

end

end OAI.Analysis
