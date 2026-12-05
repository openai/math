module

public import OAI.DifferentialTopology.Handles.RadialDomains
public import OAI.DifferentialTopology.Handles.VariableCylinders

/-! A symmetric cylinder of variable height over a compact space. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {P U : Type}
 [TopologicalSpace P] [CompactSpace P] [T2Space P]
 [TopologicalSpace U] [CompactSpace U] [T2Space U]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {K : Set P} {i : P → E} {r : E → ℝ}

lemma exists_variableCylinder
    (b : RadialBody K i r) (c : Continuous (r ∘ i)) :
    ∃ (W : CompactHausdorff) (l n : P → W),
      GluedEmbeddings (K.domRestrict id) (K.domRestrict id) l n ∧ CompactRadialBody (range l ∪ range n) ∧
      ∃ f h, VariableCylinder l n f h := by
  let s p := 1-r (i p)
  have d : Continuous s := continuous_const.sub c
  have q (p) : 0 ≤ s p := sub_nonneg.mpr (b.inside p)
  have e (p) : s p ≤ 1 := sub_le_self _ (by
    by_cases h : i p = 0
    · rw [h, b.base]
    exact (b.positive _ h).le)
  let X : Set (P × ℝ) := {z | |z.2| ≤ s z.1}
  have : CompactSpace X := isCompact_iff_compactSpace.mp (by
    apply (isCompact_univ.prod (isCompact_Icc (a := -1) (b := 1))).of_isClosed_subset
      (isClosed_le continuous_snd.abs (d.comp continuous_fst))
    exact fun z w => ⟨trivial, abs_le.mp (le_trans w (e _))⟩)
  let l (p : P) : X := ⟨(p,-s p), show |-s p| ≤ s p from by simp [abs_of_nonneg (q p)]⟩
  let n (p : P) : X := ⟨(p, s p), (abs_of_nonneg (q p)).le⟩
  have h : GluedEmbeddings (K.domRestrict id) (K.domRestrict id) l n := by
    refine ⟨⟨by unfold l; fun_prop, fun _ _ t => congr_arg Prod.fst (congr_arg Subtype.val t)⟩,
      ⟨by unfold n; fun_prop, fun _ _ t => congr_arg Prod.fst (congr_arg Subtype.val t)⟩, ?_⟩
    rintro p w
    constructor
    · intro t
      obtain ⟨rfl, z⟩ := Prod.mk.inj (congr_arg Subtype.val t)
      exact ⟨⟨p, (b.boundary_iff p).mpr (by dsimp [l, n, s] at z; linarith)⟩, rfl, rfl⟩
    rintro ⟨u, rfl, rfl⟩
    apply Subtype.ext
    simp [l, n, Set.domRestrict, s, (b.boundary_iff u.val).mp u.prop]
  refine ⟨compactHausdorff X, l, n, h,?_,?_⟩
  · apply RadialBody.transport_radialBody ((ContinuousInjection.subtype X).join (b.continuousInjection.prod (ContinuousInjection.identity ℝ)))
      (h.leftInjection.isClosedEmbedding.isClosed_range.union h.rightInjection.isClosedEmbedding.isClosed_range)
      (s := fun z => r z.1 + |z.2|)
    · intro ⟨v, t⟩
      rw [add_comm,← le_sub_iff_add_le]
      constructor
      · rintro ⟨⟨⟨p, j⟩, w⟩, z⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj z
        exact w
      intro z
      obtain ⟨p, rfl⟩ := (b.mem_iff v).mpr (by linarith [abs_nonneg t])
      exact ⟨⟨(p, t), z⟩, rfl⟩
    · change ∀ (y : X), _ ↔ r (i y.val.1) + |y.val.2| = 1
      rintro y
      constructor
      · rintro (⟨p, rfl⟩|⟨p, rfl⟩) <;> dsimp [l, n] <;>
          simp [abs_of_nonneg (q p)] <;> unfold s <;> ring
      rcases y with ⟨⟨p, t⟩, _⟩
      change r (i p) + |t| = 1 → _
      rcases le_total t 0 with w|w
      · exact fun u => Or.inl ⟨p, Subtype.ext (Prod.ext rfl (by
          dsimp [l, s]; rw [abs_of_nonpos w] at u; linarith))⟩
      · exact fun u => Or.inr ⟨p, Subtype.ext (Prod.ext rfl (by
          dsimp [n, s]; rw [abs_of_nonneg w] at u; linarith))⟩
    · intro v n
      by_cases t : v.1 = 0
      · rw [t, b.base, zero_add]
        exact abs_pos.mpr (by intro y; exact n (Prod.ext t y))
      exact add_pos_of_pos_of_nonneg (b.positive _ t) (abs_nonneg _)
    intro v t w
    simp [b.homogeneous _ _ w, abs_mul, abs_of_nonneg w, mul_add]
  · refine ⟨(fun z : X => (z.val.1, z.val.2 + s z.val.1)), fun p => s p+s p,?_⟩
    change VariableCylinder l n _ _
    refine ⟨⟨by fun_prop,?_⟩, fun p t => ?_, ?_, ?_⟩
    · rintro ⟨⟨p, t⟩, h⟩ ⟨⟨q, u⟩, w⟩ d
      obtain ⟨pq, k⟩ := Prod.mk.inj d
      dsimp at pq k; subst q
      exact Subtype.ext (Prod.ext rfl (by linarith))
    · constructor
      · rintro ⟨⟨⟨b, u⟩, z⟩, h⟩
        obtain ⟨hp, rfl⟩ := Prod.mk.inj h; dsimp at hp; subst b
        obtain ⟨v, k⟩ := abs_le.mp (show |u| ≤ s p from z)
        constructor <;> dsimp <;> linarith
      · rintro ⟨v, k⟩
        exact ⟨⟨(p, t-s p), abs_le.mpr (by exact
            (show -(s p) ≤ t-s p ∧ t-s p ≤ s p from ⟨by linarith, by linarith⟩))⟩,
          Prod.ext rfl (sub_add_cancel _ _)⟩
    · simp [l]
    · exact fun _ => rfl

def HasCompatibleHomeomorphism (l r : P → U) :=
  (∃ e : P ≃ₜ P, ∀ z v, l z = r v → e z = v) ∧
  ∀ e : P ≃ₜ P, (∀ z v, l z = r v → e z = v) →
    ∃ f h, VariableCylinder l (r ∘ e) f h

lemma radialBody_ambientMap (b : RadialBody K i r) (c : Continuous (r ∘ i))
    {l m : P → U} (s : ContinuousInjection l) (t : ContinuousInjection m)
    (v : CompactRadialBody (range l ∪ range m))
    (kl : l ⁻¹' range m = K) (km : m ⁻¹' range l = K) :
    HasCompatibleHomeomorphism l m := by
  let g := m ∘ K.domRestrict id
  have h (z : K) : g z ∈ range l := (show z.val ∈ m ⁻¹' range l from by rw [km]; exact z.prop)
  have h' {a u} (e : l a = m u) : a ∈ K ∧ u ∈ K :=
    ⟨kl ▸ show l a ∈ range m from ⟨u, e.symm⟩, km ▸ show m u ∈ range l from ⟨a, e⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp b.closed.isCompact
  constructor
  · choose p q using h
    change ∀ z, l (p z) = m z.val at q
    have pp : range p = K := by
      ext a
      constructor
      · rintro ⟨z, rfl⟩
        exact (h' (q z)).1
      intro w
      obtain ⟨d, f⟩ := show l a ∈ range m from (show a ∈ l ⁻¹' range m from by rw [kl]; exact w)
      exact ⟨⟨d, (h' f.symm).2⟩, s.injective ((q _).trans f)⟩
    obtain ⟨e, he⟩ := CompactRadialBody.cast (p := p) (q := fun z : K => z.val)
      (by rw [pp]; exact b.compactRadialBody) (by rw [Subtype.range_coe_subtype]; exact b.compactRadialBody)
      (s.isClosedEmbedding.isEmbedding.continuous_iff.mpr (by
        rw [show l ∘ p = g from funext q]
        exact t.continuous.comp continuous_subtype_val))
      continuous_subtype_val (by
        intro u v
        rw [← s.mem, q, q]
        exact t.mem)
    refine ⟨e, fun a d f => ?_⟩
    let z : K := ⟨d, (h' f).2⟩
    rw [s.injective (f.trans (q z).symm)]
    exact he z
  intro e he
  have wt : GluedEmbeddings (K.domRestrict id) (K.domRestrict id) l (m ∘ e) := by
    refine ⟨s, (ContinuousInjection.of_homeomorph e).join t,?_⟩
    intro u d
    constructor
    · intro k
      rw [← e.injective (he u _ k)]
      exact ⟨⟨u, (h' k).1⟩, rfl, rfl⟩
    rintro ⟨z, rfl, rfl⟩
    obtain ⟨u, h⟩ := (show l z.val ∈ range m from (show z.val ∈ l ⁻¹' range m from by rw [kl]; exact z.prop))
    change l z.val = (m ∘ e) (z.val)
    rw [comp_apply, he z.val u h.symm, h]
  have d : CompactRadialBody (range l ∪ range (m ∘ e)) := by simpa [range_comp] using v
  obtain ⟨W, a, n, u, w, f, h, g⟩ := exists_variableCylinder b c
  obtain ⟨z, i, j⟩ := d.double w wt u
  refine ⟨f ∘ z, h, (ContinuousInjection.of_homeomorph _).join g.continuousInjection,?_,?_,?_⟩
  · rw [range_comp, z.surjective.range_eq, image_univ]; exact g.range_iff
  · simp [i, g.bottom]
  · intro p
    rw [comp_apply, j, g.top]

end DifferentialTopology.Handles

end

end

end OAI
