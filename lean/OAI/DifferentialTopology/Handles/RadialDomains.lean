module

public import OAI.DifferentialTopology.Handles.ConeExtension

namespace OAI

@[expose] public section

/-! Compact bodies presented via coordinates in a normed space and positive radial gauge. -/

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure RadialBody (K : Set X) (i : X → E) (r : E → ℝ) : Prop where
  continuousInjection : ContinuousInjection i
  mem_iff : ∀ v, v ∈ range i ↔ r v ≤ 1
  boundary_iff : ∀ x, x ∈ K ↔ r (i x) = 1
  closed : IsClosed K
  positive : ∀ v, v ≠ 0 → 0 < r v
  homogeneous : ∀ v t, 0 ≤ t → r (t • v) = t * r v

variable {i : X → E} {j : Y → F} {r : E → ℝ} {s : F → ℝ}
  {K : Set X} {L : Set Y}

namespace RadialBody
variable (b : RadialBody K i r)
include b

omit [CompactSpace X] [T2Space X] in
lemma inside (x) : r (i x) ≤ 1 := (b.mem_iff _).mp (mem_range_self x)

omit [CompactSpace X] [T2Space X] in
lemma small {x} : r (i x) < 1 ↔ x ∉ K := by
  rw [b.boundary_iff]; exact (b.inside x).lt_iff_ne

omit [CompactSpace X] [T2Space X] in
lemma base : r 0 = 0 := by simpa using b.homogeneous 0 0 le_rfl

omit [T2Space X] in
lemma exists_radial_contraction :
    ∃ (c : K × timeParameter → X), Continuous c ∧
      ∀ (z : K × timeParameter), i (c z) = (z.2 : ℝ) • i z.1 := by
  have h (z : K × timeParameter) : (z.2 : ℝ) • i z.1 ∈ range i := by
    rw [b.mem_iff, b.homogeneous _ _ z.2.prop.1, (b.boundary_iff _).mp z.1.prop, mul_one]
    exact z.2.prop.2
  choose c e using h
  refine ⟨c, b.continuousInjection.isClosedEmbedding.isEmbedding.continuous_iff.mpr ?_, e⟩
  simp only [Function.comp_def, e]
  have := b.continuousInjection.continuous
  fun_prop

omit [T2Space X] in
lemma compactRadialBody : CompactRadialBody K := by
  obtain ⟨o, o0⟩ := (b.mem_iff _).mpr (b.base.le.trans zero_le_one)
  obtain ⟨c, h, e⟩ := b.exists_radial_contraction
  have u (z : K × timeParameter) : r (i (c z)) = z.2.val := by
    rw [e, b.homogeneous _ _ z.2.prop.1, (b.boundary_iff _).mp z.1.prop, mul_one]
  refine ⟨b.closed.isCompact, o, c, h, fun z => ?_,?_,?_,?_⟩
  · constructor
    · intro a; rw [← Set.Icc.coe_eq_zero,← u, a, o0, b.base]
    intro d; apply b.continuousInjection.injective; rw [e, d]; simp [o0]
  · intro k
    apply b.continuousInjection.injective
    simp [e]
  · rintro ⟨x, t⟩ ⟨y, s⟩ a n
    have z := u (x, t)
    rw [a, u] at z
    obtain rfl : t = s := Subtype.ext z.symm
    have w : t ≠ 0 := n
    have ee : t.val • i x.val = t.val • i y.val :=
      (e (x, t)).symm.trans (a ▸ e (y, t))
    exact Prod.ext (Subtype.ext (b.continuousInjection.injective
      (smul_right_injective E (unitInterval.coe_ne_zero.mpr w) ee))) rfl
  intro x n
  have ne : i x ≠ 0 := fun d => n (b.continuousInjection.injective (d.trans o0.symm))
  have m := b.positive _ ne
  have d : r ((r (i x))⁻¹ • i x) = 1 := by
    rw [b.homogeneous _ _ (by positivity), inv_mul_cancel₀ m.ne']
  obtain ⟨z, z0⟩ := (b.mem_iff _).mpr d.le
  refine ⟨(⟨z, (b.boundary_iff _).mpr (by rwa [z0])⟩, ⟨_, m.le, b.inside x⟩), b.continuousInjection.injective ?_⟩
  rw [e]
  simp [z0, smul_smul, m.ne']

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma prod (a : RadialBody L j s) :
    RadialBody {z : X × Y | z.1 ∈ K ∨ z.2 ∈ L} (Prod.map i j)
      (fun z => max (r z.1) (s z.2)) := by
  refine ⟨b.continuousInjection.prod a.continuousInjection, fun z => ?_, fun z => ?_,?_, fun z h => ?_, fun z t h => ?_⟩
  · simp only [max_le_iff,← b.mem_iff,← a.mem_iff]
    rw [Set.range_prodMap]; rfl
  · change _ ∨ _ ↔ max (r (i z.1)) (s (j z.2)) = 1
    rw [b.boundary_iff, a.boundary_iff]; have := b.inside z.1; have := a.inside z.2
    grind
  · exact (b.closed.preimage continuous_fst).union (a.closed.preimage continuous_snd)
  · by_cases w : z.1 = 0
    · exact lt_of_lt_of_le (a.positive _ fun t => h (Prod.ext w t)) (le_max_right _ _)
    · exact lt_of_lt_of_le (b.positive _ w) (le_max_left _ _)
  · simp [b.homogeneous _ _ h, a.homogeneous _ _ h, mul_max_of_nonneg _ _ h]

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma pullback (e : Y ≃ₜ X) :
    RadialBody (e ⁻¹' K) (i ∘ e) r := by
  refine ⟨b.continuousInjection.comp (.of_homeomorph e), ?_, fun _ => b.boundary_iff _,
    b.closed.preimage e.continuous, b.positive, b.homogeneous⟩
  rw [range_comp, e.surjective.range_eq, image_univ]; exact b.mem_iff

omit b
omit [T2Space Y] in
lemma transport_radialBody (a : ContinuousInjection j) (k : IsClosed L)
    (mem : ∀ v, v ∈ range j ↔ s v ≤ 1)
    (rim : ∀ y, y ∈ L ↔ s (j y) = 1)
    (pos : ∀ v, v ≠ 0 → 0 < s v)
    (rad : ∀ v t, 0 ≤ t → s (t • v) = t * s v) :
    CompactRadialBody L :=
  (show RadialBody L j s from ⟨a, mem, rim, k, pos, rad⟩).compactRadialBody

lemma radialBody_interval :
    RadialBody {t : timeParameter | t = 0 ∨ t = 1} (fun t => 2*t.val-1) abs := by
  refine ⟨⟨by fun_prop, fun x y h => Subtype.ext ?_⟩,?_,?_,?_,?_,?_⟩
  · linarith
  · intro v
    rw [abs_le]
    constructor
    · rintro ⟨t, rfl⟩; exact
        ⟨by have := t.prop.1; linarith, by have := t.prop.2; linarith⟩
    · rintro ⟨u, t⟩
      exact ⟨⟨(v+1)/2, by constructor <;> linarith⟩, by dsimp; ring⟩
  · intro x
    simp only [mem_ofPred_eq,← Set.Icc.coe_eq_zero,← Set.Icc.coe_eq_one]
    grind
  · exact (isClosed_singleton (X := timeParameter)).union isClosed_singleton
  · exact fun v h => abs_pos.mpr h
  · simp +contextual [abs_mul, abs_of_nonneg]

end RadialBody
end DifferentialTopology.Handles

end

end

end OAI
