module

public import OAI.GeometricTopology.Shrinking.NullFamily
public import Mathlib.Topology.Metrizable.Urysohn

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking

/-!
Build the actual quotient of the favorable model. Closed relation, Hausdorff, metrizable,
include singular locus and fiber calculations.
-/
open Set Function Topology TopologicalSpace Filter Metric

set_option autoImplicit false
noncomputable section
variable {X Y : Type*} {ι : Type*}

section metric
variable {Z : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {q : Z → Y}

-- closed map from compact domain, no openness
theorem secondCountable_quotient [SecondCountableTopology Z] [CompactSpace Z] [T2Space Y]
    (v : Continuous q)
    (s : Surjective q) : SecondCountableTopology Y := by
  classical
  have h := v.isClosedMap
  let U := countableBasis Z
  let G (a : Finset U) := ⋃ i ∈ a, i.val
  let f (a : Finset U) := (q '' (G a)ᶜ)ᶜ
  apply IsTopologicalBasis.secondCountableTopology (b := range f) _ (countable_range f)
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro u ⟨a, rfl⟩; apply (h _ _).isOpen_compl; exact (isOpen_biUnion
      (fun i (_ : i ∈ a) => (isBasis_countableBasis Z).isOpen i.prop)).isClosed_compl
  intro x N m k
  let K := q ⁻¹' {x}
  choose w u i b using fun y (d : y ∈ K) => (isBasis_countableBasis Z).mem_nhds_iff.mp
    ((k.preimage v).mem_nhds (show q y ∈ N from (show q y = x from d).symm ▸ m))
  let g (y : K) : U := ⟨w y.val y.prop, u _ _⟩
  obtain ⟨S, V⟩ := (isClosed_singleton.preimage v).isCompact.elim_nhds_subcover' w
    (fun y h => ((isBasis_countableBasis Z).isOpen (u y h)).mem_nhds (i y h))
  let t := S.image g
  refine ⟨_, mem_range_self t, ?_, ?_⟩
  · rintro ⟨y, z, d⟩
    obtain ⟨p, a, j⟩ := mem_iUnion₂.mp (V (show y ∈ K from d))
    exact z (mem_iUnion₂.mpr ⟨g p, Finset.mem_image_of_mem g a, j⟩)
  intro y h; obtain ⟨z, rfl⟩ := s y
  have d : z ∈ G t := by
    by_contra g; exact h ⟨z, g, rfl⟩
  obtain ⟨i, m, l⟩ := mem_iUnion₂.mp d
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp m
  exact b _ _ l

theorem quotient_haus [CompactSpace Z] [T2Space Z] (p : IsQuotientMap q)
    (h : IsClosed {y : Z×Z | q y.1 = q y.2}) : T2Space Y := by
  let M := {y : Z×Z | q y.1 = q y.2}
  have V : IsClosedMap q := by
    intro C k; apply p.isClosed_preimage.mp
    have e : q ⁻¹' (q '' C) = Prod.fst '' (M ∩ (univ ×ˢ C)) := by
      ext a; constructor; rintro ⟨v, k, u⟩; exact ⟨(a, v), ⟨Eq.symm u, mem_univ _, k⟩, rfl⟩
      rintro ⟨⟨x, y⟩, ⟨h,-, k⟩, rfl⟩; exact ⟨y, k, Eq.symm (show q x = q y from h)⟩
    rw [e]; exact ((h.inter (isClosed_univ.prod k)).isCompact.image continuous_fst).isClosed
  have v (x : Y) : IsCompact (q ⁻¹' {x}) := by
    obtain ⟨x, rfl⟩ := p.surjective x
    exact (h.preimage (show Continuous (fun y : Z => (y,x)) by fun_prop)).isCompact -- defeq?
  constructor
  intro x y e
  obtain ⟨a, b, u, r, c, d, H⟩ := SeparatedNhds.of_isCompact_isCompact (v x) (v y)
    (Disjoint.preimage _ (disjoint_singleton.mpr e))
  refine ⟨_, _, (V _ u.isClosed_compl).isOpen_compl, (V _ r.isClosed_compl).isOpen_compl,
    fun ⟨w, t, v⟩ => t (c v), fun ⟨w, t, v⟩ => t (d v), disjoint_left.mpr fun z f g => ?_⟩
  obtain ⟨z, rfl⟩ := p.surjective z
  exact disjoint_left.mp H (show z ∈ a from by by_contra v; exact f ⟨_, v, rfl⟩) (by by_contra v; exact g ⟨_, v, rfl⟩)
end metric

variable [MetricSpace X]

structure NullDecomposition {X : Type*} [MetricSpace X] (A : ι → Set X) : Prop where
  closed (i) : IsClosed (A i)
  apart : Pairwise (Disjoint on A)
  null (ε : ℝ) : 0 < ε → {i | ¬HasSmallImage ε id (A i)}.Finite

namespace NullDecomposition
variable {A : ι → Set X} (p : NullDecomposition A)

def collapseRelation : Setoid X where
  r x y := x = y ∨ ∃ i, x ∈ A i ∧ y ∈ A i
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := fun h => h.elim (.inl ∘ Eq.symm) (fun ⟨i, t, u⟩ => Or.inr ⟨i, u, t⟩)
    trans := fun h k => by
      rcases h with rfl|⟨i, t, u⟩; exact k
      rcases k with rfl|⟨j, a, b⟩; exact Or.inr ⟨i, t, u⟩
      obtain rfl : i = j := Classical.byContradiction (fun e => disjoint_left.mp (p.apart e) u a)
      exact Or.inr ⟨i, t, b⟩ }

lemma isClosed_relation : IsClosed {z : X×X | p.collapseRelation.r z.1 z.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ e
  let ε := dist x y /2
  have i : x ≠ y := fun v => e (Or.inl v)
  have d := dist_pos.mpr i
  have h : 0 < ε := half_pos d
  let S := {i | ¬HasSmallImage ε id (A i)}; let U := ⋃ i ∈ S, A i ×ˢ A i
  have b : (x, y) ∉ U := fun t => by
    obtain ⟨i,-, t⟩ := mem_iUnion₂.mp t; exact e (Or.inr ⟨_, t⟩)
  filter_upwards [((p.null ε h).isClosed_biUnion (fun i _ => (p.closed i).prod (p.closed i))).isOpen_compl.mem_nhds b,
    (show IsOpen {t : X×X | ε < dist t.1 t.2} from isOpen_lt continuous_const (continuous_fst.dist continuous_snd)).mem_nhds
      (x := (x, y)) (half_lt_self d)] with z t v
  rintro (H|⟨j, a, b⟩)
  · exact dist_pos.mp (h.trans (show ε < dist z.1 z.2 from v)) H
  exact t (mem_iUnion₂.mpr ⟨j, (show j ∈ S from fun u =>
    not_lt_of_ge (show ε < dist z.1 z.2 from v).le (u z.1 a z.2 b)), ⟨a, b⟩⟩)

abbrev QuotientSpace := Quotient p.collapseRelation

abbrev q : X → p.QuotientSpace := Quotient.mk _

theorem eq (x y) : p.q x = p.q y ↔ x = y ∨ ∃ i, x ∈ A i ∧ y ∈ A i := Quotient.eq''

theorem cont : Continuous p.q := continuous_quotient_mk'

theorem surj : Surjective p.q := Quotient.mk_surjective

section
variable [CompactSpace X]
-- Use original notation for spaces only around this module; to avoid diamonds later produce α:X→X
instance : T2Space p.QuotientSpace := quotient_haus (q := p.q) isQuotientMap_quotient_mk'
    (by simp_rw [eq]; exact p.isClosed_relation)
instance : SecondCountableTopology p.QuotientSpace := secondCountable_quotient p.cont p.surj
noncomputable scoped instance : MetricSpace p.QuotientSpace := TopologicalSpace.metrizableSpaceMetric _

omit [CompactSpace X] in
theorem fiber_eq {i : ι} {x : X} (h : x ∈ A i) : p.q ⁻¹' {p.q x} = A i := by
  ext a; constructor <;> intro u
  · rcases (p.eq a x).1 u with rfl|⟨j, a, b⟩; exact h
    obtain rfl : i = j := Classical.byContradiction (fun e => disjoint_left.mp (p.apart e) h b)
    exact a
  exact (p.eq a x).2 (Or.inr ⟨i, u, h⟩)

omit [CompactSpace X] in
theorem projection_size : HasNullFibers p.q := by
  classical
  intro ε h
  -- possibly empty pieces, fill sample with arbitrary y if X Nonempty
  cases isEmpty_or_nonempty X
  · exact finite_empty.subset (fun x t => by obtain ⟨x,-⟩ := p.surj x; exact isEmptyElim x)
  let : Inhabited X := Classical.inhabited_of_nonempty inferInstance
  let f (i : ι) := if h : (A i).Nonempty then h.choose else default
  refine ((p.null ε h).image (p.q ∘ f)).subset ?_
  rintro z ⟨x, y, a, b, t⟩
  obtain ⟨i, c, d⟩ := ((p.eq x y).1 (a.trans b.symm)).resolve_left (dist_pos.mp (h.trans_le t))
  have g : (A i).Nonempty := ⟨x, c⟩
  refine ⟨i, fun u => not_lt_of_ge t (u x c y d), (Eq.trans ?_ a)⟩
  apply (p.eq (f i) x).mpr; exact Or.inr ⟨i, by unfold f; rw [dite_eq_left g]; exact g.choose_spec, c⟩

end
end NullDecomposition

end
end GeometricTopology.Shrinking

end

end OAI
