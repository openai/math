module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homeomorph.Lemmas

namespace OAI

@[expose] public section

/-!
A product parametrization induces a homeomorphism between its two ends. The incoming
parametrization is prescribed and the outgoing end is specified by its image.
-/

namespace GeometricTopology

open Set Function Topology TopologicalSpace
open scoped unitInterval ContinuousMap

set_option autoImplicit false
noncomputable section

variable {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

/-- Cylinder convention throughout this development: time last. -/
def slice (X : Type*) (t : I) (x : X) : X × I := (x, t)

theorem slice_embeds (t : I) : IsClosedEmbedding (slice X t) where
  toIsEmbedding := isEmbedding_prodMkLeft t
  isClosed_range := by
    rw [show range (slice X t) = Prod.snd ⁻¹' {t} from ?_]
    · exact isClosed_singleton.preimage continuous_snd
    ext ⟨x, u⟩
    simp [slice]
    exact eq_comm

/-- Test *both* inclusion equivalences in the coordinate product (in fact any slice works). -/
def sliceEquiv (X : Type*) [TopologicalSpace X] (t : I) : X ≃ₕ (X × I) where
  toFun := ⟨slice X t, (slice_embeds t).continuous⟩
  invFun := ⟨Prod.fst, continuous_fst⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := ⟨{
    toFun := fun z => (z.2.1, Icc.convexComb t z.2.2 z.1)
    continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
      (Icc.continuous_convexComb_prod.comp (continuous_const.prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))
    map_zero_left := fun x => by
      change (x.1, Icc.convexComb t x.2 0) = (x.1, t); rw [Icc.convexComb_zero]
    map_one_left := fun x => by
      change (x.1, Icc.convexComb t x.2 1) = x; rw [Icc.convexComb_one]
  }⟩

theorem sliceEquiv_apply (t : I) (x : X) : sliceEquiv X t x = slice X t x := rfl

omit [TopologicalSpace X] in
theorem slices_disjoint {s t : I} (h : s ≠ t) :
    Disjoint (range (slice X s)) (range (slice X t)) := by
  rw [disjoint_left]
  rintro z ⟨x, hx⟩ ⟨y, hy⟩
  exact h (congrArg Prod.snd (hx.trans hy.symm))

/-- Product relative to incoming end, taking the top slice ONTO the outgoing end. -/
structure RelativeProduct (incoming : X → W) (outgoing : Y → W) where
  homeomorph : (X × I) ≃ₜ W
  at_zero (x : X) : homeomorph (x, 0) = incoming x
  range_at_one : range (⇑homeomorph ∘ slice X 1) = range outgoing

variable {i : X → W} {j : Y → W}

namespace RelativeProduct

def boundaryHomeomorph (p : RelativeProduct i j) (hj : IsEmbedding j) : X ≃ₜ Y :=
  ((p.homeomorph.isEmbedding.comp (slice_embeds 1).toIsEmbedding).toHomeomorph.trans
    (Homeomorph.setCongr p.range_at_one)).trans hj.toHomeomorph.symm

theorem boundaryHomeomorph_apply (p : RelativeProduct i j) (hj : IsEmbedding j) (x : X) :
    j (p.boundaryHomeomorph hj x) = p.homeomorph (x, 1) := by
  let z := Homeomorph.setCongr p.range_at_one
    ((p.homeomorph.isEmbedding.comp (slice_embeds 1).toIsEmbedding).toHomeomorph x)
  exact congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply z)

omit [TopologicalSpace Y] in
theorem disjoint_ends (p : RelativeProduct i j) : Disjoint (range i) (range j) := by
  rw [← p.range_at_one, disjoint_left]
  rintro z ⟨x, hx⟩ ⟨x', hx'⟩
  rw [← p.at_zero x] at hx
  exact zero_ne_one (congrArg (Prod.snd (α := X)) (p.homeomorph.injective (hx.trans hx'.symm)))

/-- Variant for use after decomposing cobordism by handles: also parameterize the
bottom initially by an equality of ranges, with an arbitrary product base. -/
def ofRanges {A : Type*} [TopologicalSpace A] (hi : IsEmbedding i)
    (e : (A × I) ≃ₜ W) (h : range i = range (⇑e ∘ slice A 0))
    (k : range j = range (⇑e ∘ slice A 1)) : RelativeProduct i j := by
  let s : IsEmbedding (⇑e ∘ slice A 0) := e.isEmbedding.comp (slice_embeds _).toIsEmbedding
  let b : X ≃ₜ A := (hi.toHomeomorph.trans (Homeomorph.setCongr h)).trans s.toHomeomorph.symm
  refine ⟨(b.prodCongr (Homeomorph.refl _)).trans e, fun x => ?_, ?_⟩
  · exact congrArg Subtype.val (s.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr h (hi.toHomeomorph x)))
  change range ((⇑e ∘ slice A 1) ∘ b) = _
  rw [k, range_comp (g := ⇑e ∘ slice A 1), b.surjective.range_eq, image_univ]

/-- TOP coordinate test. No collar/product *differentiability* is being asserted. -/
def cylinder (X : Type*) [TopologicalSpace X] :
    RelativeProduct (slice X 0) (slice X 1) where
  homeomorph := Homeomorph.refl _
  at_zero _ := rfl
  range_at_one := rfl

theorem cylinder_test (x : X) :
    (cylinder X).homeomorph (x, 0) = sliceEquiv X 0 x ∧
    (cylinder X).homeomorph (x, 1) = sliceEquiv X 1 x ∧
    (cylinder X).boundaryHomeomorph (slice_embeds 1).toIsEmbedding x = x :=
  ⟨rfl, rfl, (slice_embeds 1).injective ((cylinder X).boundaryHomeomorph_apply _ x)⟩

end RelativeProduct

end
end GeometricTopology

end

end OAI
