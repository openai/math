module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Sets.Compacts

/-!
# Compact-pair criterion for homotopy equivalence (Paper V §17)

A continuous map `p` of separable metric spaces, each a retract of an open subset of a
normed space, is a homotopy equivalence if it has `CompactLifting`: the relative
homotopy-lifting property of Lemma 17.2, here tested on general compact metric pairs
(rather than disks).

In place of invoking nerve and Whitehead theorems, we use the partition-of-unity map
from the nerve idea to apply this stronger lifting lemma directly. See
`CompactLifting.exists_equiv`.

We include a couple of extension lemmas useful also in *proving* the lifting property:
* `dugundji`, extension of continuous maps to vector spaces;
* `collar`, Borsuk homotopy extension, also with open conditions pointwise.
-/

@[expose] public noncomputable section

open Set Metric Filter TopologicalSpace ContinuousMap
open scoped Topology unitInterval

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

/-- Extensions lifting `g` up to a homotopy rel boundary, for compact metric pairs. -/
def CompactLifting {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X, Y)) : Prop :=
  ∀ ⦃D : Type⦄ [MetricSpace D] [CompactSpace D] ⦃A : Set D⦄, IsClosed A →
    ∀ (f : C(A, X)) (g : C(D, Y)), (∀ a : A, g a = p (f a)) →
      ∃ h : C(D, X), (∀ a : A, h a = f a) ∧ g.HomotopicRel (p.comp h) A

section Extension

variable {D V : Type*} [MetricSpace D] {A : Set D}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Extension across a metric space by convex combinations at nearby points. -/
theorem dugundji (hA : IsClosed A) (f : C(A, V)) :
    ∃ g : C(D, V), ∀ a : A, g a = f a := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨.const _ 0, fun a ↦ False.elim a.2⟩
  -- Select continuously from convex hulls, off A.
  let B := Aᶜ
  let r (x : B) := 2 * infDist x.1 A
  have hr : Continuous r :=
    continuous_const.mul ((continuous_infDist_pt A).comp continuous_subtype_val)
  obtain ⟨u, hu⟩ : ∃ u : C(B, V), ∀ x, u x ∈ convexHull ℝ
      (f '' {a : A | dist x.1 a.1 < r x}) := by
    refine exists_continuous_forall_mem_convex_of_local_const (fun _ ↦ convex_convexHull ..)
      fun x ↦ ?_
    have h : infDist x.1 A < r x :=
      lt_two_mul_self ((hA.notMem_iff_infDist_pos hne).mp x.2)
    obtain ⟨a, ha, hxa⟩ := (infDist_lt_iff hne).mp h
    have ev : ∀ᶠ y : B in 𝓝 x, dist y.1 a < r y :=
      (continuous_subtype_val.dist continuous_const).continuousAt.eventually_lt
        hr.continuousAt hxa
    exact ⟨f ⟨a, ha⟩, ev.mono fun _ hy ↦ subset_convexHull _ _ ⟨_, hy, rfl⟩⟩
  let g (x : D) := if h : x ∈ A then f ⟨x, h⟩ else u ⟨x, h⟩
  have hB : ContinuousOn g B :=
    continuousOn_iff_continuous_domRestrict.mpr
      (u.continuous.congr fun x ↦ by symm; exact dite_eq_right x.2)
  refine ⟨⟨g, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩, fun a ↦ dite_eq_left a.2⟩
  by_cases hx : x ∈ A
  · -- Continuity at the boundary by convexity of balls.
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (f.continuousAt ⟨x, hx⟩) ε hε
    refine ⟨δ / 3, by positivity, fun {y} hy ↦ ?_⟩
    simp only [g, dite_eq_left hx]
    split
    · exact h (hy.trans (by linarith only [hδ]))
    · rename_i hya
      refine convexHull_min ?_ (convex_ball _ _) (hu ⟨y, hya⟩)
      rintro _ ⟨a, ha : dist y a.1 < 2 * infDist y A, rfl⟩
      apply h
      refine (dist_triangle_left a.1 x y).trans_lt ?_
      linarith only [ha, hy, infDist_le_dist_of_mem (x := y) hx]
  · exact hB.continuousAt (hA.isOpen_compl.mem_nhds hx)

/-- Run a homotopy to completion at the boundary, cutting off the time parameter
away from it in order to stay admissible. -/
private theorem ramp (hA : IsClosed A) {U : Set (D × I)}
    (hU : IsOpen U) (h0 : ∀ x, (x, 0) ∈ U) (h1 : ∀ a ∈ A, ∀ t, (a, t) ∈ U) :
    ∃ c : C(D, I), (∀ a : A, c a = 1) ∧ ∀ x t, (x, c x * t) ∈ U := by
  have hc := isClosedMap_fst_of_compactSpace _ hU.isClosed_compl
  obtain ⟨g, hg0, hg1, hg⟩ := exists_continuous_zero_one_of_isClosed hc hA
    (Set.disjoint_left.mpr (by rintro _ ⟨⟨a, t⟩, h, rfl⟩ ha; exact h (h1 a ha t)))
  let c : C(D, I) := ⟨_, g.continuous.subtype_mk hg⟩
  refine ⟨c, fun a ↦ Subtype.ext (hg1 a.2), fun x t ↦ ?_⟩
  by_contra h
  have : c x = 0 := Subtype.ext (hg0 ⟨_, h, rfl⟩)
  rw [this, zero_mul] at h
  exact h (h0 x)

/-- Borsuk homotopy extension with open conditions pointwise. -/
theorem collar (hA : IsClosed A) {U : Set (D × V)} (hU : IsOpen U)
    (f : C(D, V)) (hf : ∀ x, (x, f x) ∈ U)
    (H : C(A × I, V)) (hH : ∀ a t, (a.1, H (a, t)) ∈ U)
    (h0 : ∀ a, H (a, 0) = f a) :
    ∃ J : C(D × I, V), (∀ x, J (x, 0) = f x) ∧
      (∀ (a : A) t, J (a, t) = H (a, t)) ∧ ∀ x t, (x, J (x, t)) ∈ U := by
  let B : Set (D × I) := Prod.fst ⁻¹' A
  let i : C(B, A × I) := ⟨fun z ↦ (⟨z.1.1, z.2⟩, z.1.2), by fun_prop⟩
  obtain ⟨g, hgi⟩ := dugundji (hA.preimage continuous_fst) (H.comp i)
  have hg (a : A) (t) : g (a, t) = H (a, t) := hgi ⟨(a, t), a.2⟩
  let L : C(D × I, V) := ⟨fun z ↦ g z - g (z.1, 0) + f z.1, by fun_prop⟩
  have hL0 (x) : L (x, 0) = f x := by simp [L]
  have hLA (a : A) (t) : L (a, t) = H (a, t) := by simp [L, hg, h0]
  obtain ⟨c, hc, hcU⟩ := ramp hA (hU.preimage (continuous_fst.prodMk L.continuous))
    (by simpa only [mem_preimage, hL0] using hf)
    (fun a ha t ↦ by simpa only [mem_preimage, hLA ⟨a, ha⟩] using hH ⟨a, ha⟩ t)
  refine ⟨⟨fun z ↦ L (z.1, c z.1 * z.2), by fun_prop⟩, ?_, ?_, hcU⟩
  · simp [hL0]
  · simp [hc, hLA]

end Extension

/-- Presentation of a space as a retract of an open subset of `V`. -/
structure Thickening (X V : Type*) [TopologicalSpace X] [TopologicalSpace V] where
  dom : Set V
  isOpen_dom : IsOpen dom
  inc : C(X, V)
  inc_mem : ∀ x, inc x ∈ dom
  retract : C(dom, X)
  left_inv : ∀ x, retract ⟨inc x, inc_mem x⟩ = x

namespace Thickening

variable {X V D : Type*} [TopologicalSpace D]

section
variable [TopologicalSpace X] [TopologicalSpace V] (T : Thickening X V)

/-- Open subsets themselves. -/
def ofOpen {U : Set V} (h : IsOpen U) : Thickening U V :=
  ⟨U, h, ⟨_, continuous_subtype_val⟩, fun x ↦ x.2, .id _, fun _ ↦ rfl⟩

/-- Restrict a thickening to an open subset. -/
def restrict {U : Set X} (h : IsOpen U) : Thickening U V where
  dom := Subtype.val '' (T.retract ⁻¹' U)
  isOpen_dom := T.isOpen_dom.isOpenMap_subtype_val _ (h.preimage T.retract.continuous)
  inc := T.inc.restrict _
  inc_mem x := ⟨⟨_, T.inc_mem x⟩, by rw [mem_preimage, T.left_inv]; exact x.2, rfl⟩
  retract := by
    let i : C(↥(Subtype.val '' (T.retract ⁻¹' U)), T.dom) :=
      ⟨_, continuous_subtype_val.subtype_mk (by rintro ⟨_, y, _, rfl⟩; exact y.2)⟩
    exact ⟨_, (T.retract.comp i).continuous.subtype_mk (by rintro ⟨_, y, hy, rfl⟩; exact hy)⟩
  left_inv x := Subtype.ext (T.left_inv x)

private def pull (f : C(D, V)) (hf : ∀ d, f d ∈ T.dom) : C(D, X) :=
  T.retract.comp ⟨_, f.continuous.subtype_mk hf⟩

private theorem pull_eq {f : C(D, V)} {hf : ∀ d, f d ∈ T.dom}
    {d : D} {x : X} (h : f d = T.inc x) : T.pull f hf d = x :=
  (congrArg T.retract (Subtype.ext h)).trans (T.left_inv x)

end

variable [NormedAddCommGroup V]

section Straight
variable [TopologicalSpace X] (T : Thickening X V)

/-- Neighborhood guaranteeing the straight segment stays in the thickening. -/
def ball (x : X) : Set V := eball (T.inc x) (infEDist (T.inc x) T.domᶜ)

theorem inc_mem_ball (x : X) : T.inc x ∈ T.ball x := by
  simpa only [ball, mem_eball, edist_self, infEDist_pos_iff_notMem_closure,
    T.isOpen_dom.isClosed_compl.closure_eq, notMem_compl_iff] using T.inc_mem x

theorem isOpen_ball : IsOpen {z : X × V | z.2 ∈ T.ball z.1} :=
  let h := T.inc.continuous.comp (continuous_fst (Y := V))
  isOpen_lt (continuous_snd.edist h) (continuous_infEDist.comp h)

private theorem ball_subset {x : X} : T.ball x ⊆ T.dom := by
  intro y hy
  by_contra h
  exact (mem_eball'.mp hy).not_ge (infEDist_le_edist_of_mem h)

variable [NormedSpace ℝ V]

private theorem homotopicRel_pull (g : C(D, X)) (f : C(D, V))
    (h : ∀ d, f d ∈ T.ball (g d)) {A : Set D} (hA : ∀ d ∈ A, f d = T.inc (g d)) :
    g.HomotopicRel (T.pull f fun d ↦ T.ball_subset (h d)) A := by
  let p : C(I × D, V) :=
    ⟨fun z ↦ AffineMap.lineMap (T.inc (g z.2)) (f z.2) (z.1 : ℝ), by fun_prop⟩
  have hp (z) : p z ∈ T.dom := T.ball_subset
    ((convex_eball _ _).lineMap_mem (T.inc_mem_ball _) (h _) z.1.2)
  refine ⟨⟨⟨T.pull p hp, fun d ↦ T.pull_eq (AffineMap.lineMap_apply_zero ..),
    fun d ↦ ?_⟩, fun t d hd ↦ ?_⟩⟩
  · exact congrArg T.retract (Subtype.ext (AffineMap.lineMap_apply_one ..))
  · exact T.pull_eq (by simp [p, hA d hd])

/-- Close maps are homotopic, rel any set on which they agree. -/
theorem homotopicRel (f g : C(D, X)) (h : ∀ d, T.inc (g d) ∈ T.ball (f d))
    {A : Set D} (hA : EqOn f g A) : f.HomotopicRel g A := by
  have H := T.homotopicRel_pull f (T.inc.comp g) h (A := A)
    (fun _ hd ↦ congrArg T.inc (hA hd).symm)
  rwa [show T.pull (T.inc.comp g) _ = g from ext fun _ ↦ T.left_inv _] at H

end Straight

variable [MetricSpace X] [NormedSpace ℝ V]

/-- The partition-of-unity step of the nerve idea: move into a union
of finite hulls (images of simplices), locally staying in one. -/
private theorem approx (T : Thickening X V) :
    ∃ (q : C(X, T.dom)) (K : X → Compacts T.dom),
      (ContinuousMap.id X).Homotopic (T.retract.comp q) ∧
        ∀ x, q ⁻¹' K x ∈ 𝓝 x := by
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun v ↦ {x : X | v ∈ T.ball x})
    (fun v ↦ T.isOpen_ball.preimage (continuous_id.prodMk (continuous_const (y := v))))
    (fun x _ ↦ mem_iUnion.mpr ⟨_, T.inc_mem_ball x⟩)
  let f : C(X, V) :=
    ⟨fun x ↦ ∑ᶠ v, φ v x • v,
      φ.continuous_finsum_smul (g := fun v _ ↦ v) (fun _ _ _ ↦ continuousAt_const)⟩
  -- The convex hull attached to x is small and contains all nearby values of f.
  let K (x : X) := convexHull ℝ {v | x ∈ tsupport (φ v)}
  have hb (x) : K x ⊆ T.ball x :=
    convexHull_min (fun v hv ↦ hφ v hv) (convex_eball ..)
  have he (x) : ∀ᶠ y in 𝓝 x, f y ∈ K x :=
    (φ.locallyFinite_tsupport.eventually_subset (fun _ ↦ isClosed_tsupport _) x).mono
      (fun y hy ↦ φ.finsum_smul_mem_convex (g := fun v _ ↦ v) (mem_univ y)
        (fun _ hv ↦ subset_convexHull _ _ (hy (subset_closure hv))) (convex_convexHull ..))
  have hf (x) := hb x (he x).self_of_nhds
  have hK (x) : IsCompact ((Subtype.val : T.dom → V) ⁻¹' K x) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact (φ.finite_tsupport x).isCompact_convexHull _
    · rw [Subtype.range_coe]
      exact (hb x).trans T.ball_subset
  exact ⟨_, fun x ↦ ⟨_, hK x⟩,
    (T.homotopicRel_pull (.id _) f hf (A := ∅) (by simp)).homotopic, he⟩

end Thickening

/-! ## From compact tests to larger spaces

Think of `R : Y → Z → Prop` as a family of fibers (subspaces of `Z`), parametrized
by `Y`. In the application, the homotopy fibers of `p`. -/

namespace CompactLifting

section Across

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Section-extension property for compact test pairs. -/
private def CompactExtension (R : Y → Z → Prop) : Prop :=
  ∀ ⦃D : Type⦄ [MetricSpace D] [CompactSpace D] (g : C(D, Y)) ⦃A : Set D⦄,
    IsClosed A → ∀ (f : C(A, Z)), (∀ a : A, R (g a) (f a)) →
      ∃ h : C(D, Z), (∀ d, R (g d) (h d)) ∧ ∀ a : A, h a = f a

variable {D : Type} [MetricSpace D]

private structure Part (R : D → Z → Prop) where
  dom : Set D
  closed : IsClosed dom
  sec : C(dom, Z)
  good : ∀ d : dom, R d (sec d)

private local instance {R : D → Z → Prop} : Preorder (Part R) where
  le a b := a.dom ⊆ b.dom ∧ ∀ x ha hb, a.sec ⟨x, ha⟩ = b.sec ⟨x, hb⟩
  le_refl _ := ⟨subset_rfl, fun _ _ _ ↦ rfl⟩
  le_trans _ _ _ ab bc := ⟨ab.1.trans bc.1, fun x ha hc ↦
    (ab.2 x ha (ab.1 ha)).trans (bc.2 x _ hc)⟩

/-- Glue partial sections agreeing on the overlap. -/
private theorem Part.glue {R : D → Z → Prop} (a b : Part R)
    (h : ∀ x ha hb, a.sec ⟨x, ha⟩ = b.sec ⟨x, hb⟩) :
    ∃ s, a ≤ s ∧ b ≤ s ∧ s.dom = a.dom ∪ b.dom := by
  classical
  let A := a.dom ∪ b.dom
  let f (x : A) := if hx : x.1 ∈ a.dom then a.sec ⟨_, hx⟩ else b.sec ⟨_, x.2.resolve_left hx⟩
  have hf (x : A) : R x (f x) := by
    unfold f; split
    · exact a.good ⟨x.1, _⟩
    · exact b.good ⟨x.1, _⟩
  have ha (x : A) hx : a.sec ⟨x.1, hx⟩ = f x := by symm; exact dite_eq_left hx
  have hb (x : A) hx : b.sec ⟨x.1, hx⟩ = f x := by
    unfold f; split
    · exact (h ..).symm
    · rfl
  refine ⟨⟨A, a.closed.union b.closed, ⟨f, ?_⟩, hf⟩,
    ⟨subset_union_left, fun x hx hy ↦ ha ⟨x, hy⟩ hx⟩,
    ⟨subset_union_right, fun x hx hy ↦ hb ⟨x, hy⟩ hx⟩, rfl⟩
  have c (s : Part R) (hs : ∀ (x : A) hx, s.sec ⟨x.1, hx⟩ = f x) :
      ContinuousOn f (Subtype.val ⁻¹' s.dom) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((s.sec.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun x ↦ x.2)).congr fun x ↦ hs _ x.2)
  have cf := (c a ha).union_of_isClosed (c b hb)
    (a.closed.preimage continuous_subtype_val) (b.closed.preimage continuous_subtype_val)
  exact continuousOn_univ.mp (cf.mono fun x _ ↦ x.2)

variable {R : Y → Z → Prop}

/-- Extend a partial section across a compact set. -/
private theorem CompactExtension.step (h : CompactExtension R) (g : C(D, Y))
    (a : Part (R ∘ g)) (K : Compacts D) :
    ∃ b, a ≤ b ∧ b.dom = a.dom ∪ ↑K := by
  have : CompactSpace (K : Set D) := isCompact_iff_compactSpace.mp K.isCompact
  let A : Set K := Subtype.val ⁻¹' a.dom
  let i : C(A, a.dom) := ⟨_,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x ↦ x.2⟩
  obtain ⟨u, hu, hi⟩ := h (g.restrict K) (a.closed.preimage continuous_subtype_val)
    (a.sec.comp i) (fun x ↦ a.good (i x))
  obtain ⟨b, hab, -, hdom⟩ := a.glue ⟨_, K.isCompact.isClosed, u, hu⟩
    (fun x ha hx ↦ (hi ⟨⟨x, hx⟩, ha⟩).symm)
  exact ⟨b, hab, hdom⟩

/-- Extend a partial section after restriction along a map which locally lands in
compact sets. -/
private theorem CompactExtension.across (h : CompactExtension R)
    (g : C(D, Y)) (a : Part (R ∘ g))
    {X : Type*} [TopologicalSpace X] [LindelofSpace X]
    (q : C(X, D)) (L : X → Compacts D) (hq : ∀ x, q ⁻¹' L x ∈ 𝓝 x) :
    ∃ u : C(X, Z), (∀ x, R (g (q x)) (u x)) ∧ ∀ x hx, u x = a.sec ⟨q x, hx⟩ := by
  cases isEmpty_or_nonempty X
  · exact ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, isEmptyElim, isEmptyElim⟩
  -- Use just countably many of the compacts.
  obtain ⟨seq, hK⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x ↦ interior (q ⁻¹' L x)) (fun _ ↦ isOpen_interior)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hq x)⟩)
  let K := L ∘ seq
  -- Extend the section across each in turn.
  choose next le dom using h.step g
  let s : ℕ → Part (R ∘ g) := Nat.rec a (fun n b ↦ next b (K n))
  have hs : Monotone s := monotone_nat_of_le_succ (fun n ↦ le (s n) (K n))
  -- Pull back and glue.
  let U (n) := q ⁻¹' (s n).dom
  let v (n) : C(U n, Z) := (s n).sec.comp ⟨_,
    (q.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ x.2⟩
  have cov (x) : ∃ n, U n ∈ 𝓝 x := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hK (mem_univ x))
    exact ⟨n + 1, mem_of_superset (mem_interior_iff_mem_nhds.mp hn)
      (preimage_mono (show ↑(K n) ⊆ (next (s n) (K n)).dom by rw [dom]; exact subset_union_right))⟩
  have comp i j x hi hj : v i ⟨x, hi⟩ = v j ⟨x, hj⟩ := by
    rcases le_total i j with h | h
    · exact (hs h).2 _ hi hj
    · exact ((hs h).2 _ hj hi).symm
  let u := ContinuousMap.liftCover U v comp cov
  have hu n x hx : u x = v n ⟨x, hx⟩ :=
    ContinuousMap.liftCover_coe (⟨x, hx⟩ : U n)
  refine ⟨u, fun x ↦ ?_, fun x hx ↦ hu 0 x hx⟩
  obtain ⟨n, hn⟩ := cov x
  have hx := mem_of_mem_nhds hn
  rw [hu n x hx]
  exact (s n).good ⟨q x, hx⟩

/-- Any two sections along the same map are homotopic. -/
private theorem CompactExtension.homotopic (h : CompactExtension R)
    [SeparableSpace D] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Thickening D V) (g : C(D, Y)) (a b : C(D, Z))
    (ha : ∀ x, R (g x) (a x)) (hb : ∀ x, R (g x) (b x)) :
    a.Homotopic b := by
  obtain ⟨q, K, hq, hk⟩ := T.approx
  refine ((Homotopic.refl a).comp hq).trans (.trans ?_ ((Homotopic.refl b).comp hq.symm))
  let π : C(I × T.dom, D) := T.retract.comp snd
  let G := g.comp π
  -- Prescribe a and b at the ends.
  let side (t : I) (f : C(D, Z)) (hf : ∀ x, R (g x) (f x)) : Part (R ∘ G) :=
    ⟨{z | z.1 = t}, isClosed_eq continuous_fst continuous_const,
      (f.comp π).restrict _, fun z ↦ hf (π z.1)⟩
  obtain ⟨s, sa, sb, -⟩ := (side 0 a ha).glue (side 1 b hb)
    (fun _ hx hy ↦ (zero_ne_one ((Eq.symm hx).trans hy)).elim)
  obtain ⟨u, -, hu⟩ := h.across G s ((ContinuousMap.id _).prodMap q)
    (fun z ↦ (⊤ : Compacts I) ×ˢ K z.2)
    (fun z ↦ (continuousAt_snd.eventually (hk z.2)).mono (fun _ hz ↦ ⟨trivial, hz⟩))
  exact ⟨⟨u, fun x ↦ (hu (0, x) (sa.1 rfl)).trans (sa.2 _ rfl _).symm,
    fun x ↦ (hu (1, x) (sb.1 rfl)).trans (sb.2 _ rfl _).symm⟩⟩

end Across

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : C(X, Y)}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Homotopy fiber family. -/
private def Fiber (p : C(X, Y)) (y : Y) (z : X × C(I, Y)) : Prop :=
  z.2 0 = y ∧ z.2 1 = p z.1

private theorem fiber_extension (hp : CompactLifting p) (T : Thickening Y W) :
    CompactExtension (Fiber p) := by
  intro D _ _ g A hA f hf
  -- First, extend the given paths starting at g.
  obtain ⟨j, hj0, hjA, hj⟩ := collar hA (T.isOpen_dom.preimage continuous_snd)
    (T.inc.comp g) (fun _ ↦ T.inc_mem _)
    (T.inc.comp (snd.comp f).uncurry) (fun _ _ ↦ T.inc_mem _)
    (fun a ↦ congrArg T.inc (hf a).1)
  let J := T.pull j (fun z ↦ hj z.1 z.2)
  have hJ0 x : J (x, 0) = g x := T.pull_eq (hj0 x)
  have hJA (a : A) t : J (a, t) = (f a).2 t := T.pull_eq (hjA a t)
  -- Now lift at the endpoint, obtaining a further path K (constant on A).
  let g' : C(D, Y) := ⟨fun x ↦ J (x, 1), by fun_prop⟩
  obtain ⟨k, hk, ⟨K⟩⟩ := hp hA (fst.comp f) g'
    (fun a ↦ (hJA a 1).trans (hf a).2)
  -- Splice in K without changing J on A: offset the tail of J.
  -- In L, think of the two time parameters as J-time and K-time.
  -- K-time=0 gives J; J-time=1 gives K. Thus we can safely 'turn on'
  -- K near the end of J. On A it makes no difference (K constant).
  let L : C((D × I) × I, W) :=
    ⟨fun z ↦ T.inc (J z.1) - T.inc (g' z.1.1) + T.inc (K (z.2, z.1.1)), by fun_prop⟩
  have hL0 z : L (z, 0) = T.inc (J z) := by simp [L]
  have hL1 x t : L ((x, 1), t) = T.inc (K (t, x)) := by simp [L, g']
  obtain ⟨c, hc1, hc⟩ := ramp
    (isClosed_eq continuous_snd (continuous_const (y := (1 : I))))
    (T.isOpen_dom.preimage L.continuous)
    (fun z ↦ by rw [mem_preimage, hL0]; exact T.inc_mem _)
    (by rintro ⟨x, _⟩ rfl t; rw [mem_preimage, hL1]; exact T.inc_mem _)
  let H : C(D × I, W) := ⟨fun z ↦ L (z, c z * z.2), by fun_prop⟩
  refine ⟨k.prodMk (T.pull H (fun z ↦ hc z z.2)).curry, fun x ↦
    ⟨T.pull_eq (by simp [H, hL0, hJ0]), T.pull_eq ?_⟩, fun a ↦
    Prod.ext (hk a) (ext fun t ↦ T.pull_eq ?_)⟩
  · have h1 : c (x, 1) = 1 := hc1 ⟨_, rfl⟩
    simp [H, hL1, h1]
  · simp [H, L, hJA, K.eq_fst _ a.2]

/-- Compact-pair lifting implies homotopy equivalence for retracts of opens,
in the separable metric case. -/
theorem exists_equiv [SeparableSpace X] [SeparableSpace Y] (hp : CompactLifting p)
    (S : Thickening X V) (T : Thickening Y W) :
    ∃ e : X ≃ₕ Y, e.toFun = p := by
  have he := hp.fiber_extension T
  -- Lift retract ∘ q, a map homotopic to the identity on Y.
  obtain ⟨q, K, ⟨H⟩, hq⟩ := T.approx
  obtain ⟨u, hu, -⟩ := he.across T.retract
    ⟨∅, isClosed_empty, ⟨isEmptyElim, continuous_of_discreteTopology⟩, fun a ↦ False.elim a.2⟩
    q K hq
  refine ⟨⟨p, fst.comp u, ?left, ?right⟩, rfl⟩
  case right =>
    -- u gives paths retract ∘ q → p ∘ candidate inverse; also use H.
    apply Homotopic.symm
    exact Homotopic.trans ⟨H⟩ ⟨⟨⟨fun z ↦ (u z.2).2 z.1, by fun_prop⟩,
      fun y ↦ (hu y).1, fun y ↦ (hu y).2⟩⟩
  case left =>
    -- Two lifts of retract ∘ q ∘ p: one from u, the other tautological.
    let L : C(X × I, Y) := ⟨fun z ↦ H.symm (z.2, p z.1), by fun_prop⟩
    exact (Homotopic.refl fst).comp (he.homotopic S ((T.retract.comp q).comp p) (u.comp p)
      ((ContinuousMap.id X).prodMk L.curry) (fun x ↦ hu (p x))
      (fun x ↦ ⟨H.symm.apply_zero (p x), H.symm.apply_one (p x)⟩))

end CompactLifting

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
