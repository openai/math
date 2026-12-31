module

public import OAI.NumberTheory.Langlands.DG.PreShape.Conil
import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open Function

theorem section_extend {I J : Type*} {f : I → J} (h : Injective f)
    (A : J → Type*) [∀ j, Nonempty (A j)] (x : ∀ i, A (f i)) :
    ∃ y : ∀ j, A j, ∀ i, y (f i) = x i := by
  have e j : ∃ a : A j, ∀ i, f i = j → a ≍ x i := by
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      exact ⟨x i,fun k e => by rw [h e]⟩
    · exact ⟨Classical.ofNonempty,fun i e => (hj ⟨i,e⟩).elim⟩
  exact ⟨fun j => (e j).choose, fun i => eq_of_heq ((e _).choose_spec i rfl)⟩

namespace PreShape.HomData

variable {K L : PreShape} (f : K.HomData L) (o : Injective f.obj)

include o

/-- Decode tensor square if decoders given for each factor. -/
theorem duo_back (g : ∀ i j, L.edge (f.obj i) (f.obj j) →ₗ[ℚ] K.edge i j)
    (i j : K.Obj) :
    ∃ r : L.duo (f.obj i) (f.obj j) →ₗ[ℚ] K.duo i j,
      ∀ (k : K.Obj) x y, r (L.join x y) = K.join (g k j x) (g i k y) := by
  obtain ⟨y,e⟩ := section_extend o
    (fun l => L.edge l (f.obj j) →ₗ[ℚ] L.edge (f.obj i) l →ₗ[ℚ] K.duo i j)
    (fun k => K.join.compl₁₂ (g k j) (g i k))
  refine ⟨Gr.foldDuo y, ?_⟩
  intro k x z
  rw [Gr.fold_joinDuo,e]
  rfl

theorem duo_eq_zero_of_inj {S : K.Sub}
    (h : ∀ i j, ∀ x ∈ S i j, f.map x = 0 → x = 0)
    {i j} {z} (hz : z ∈ K.reducedSpan S i j) (e : f.duoMap z = 0) : z = 0 := by
  have b i j : ∃ g : L.edge (f.obj i) (f.obj j) →ₗ[ℚ] K.edge i j,
      ∀ x ∈ S i j, g (f.map x) = x := by
    let r := f.map.val.comp (S i j).subtype
    have : r.ker = ⊥ := eq_bot_iff.mpr (fun x hx => Subtype.ext (h i j _ x.2 hx))
    obtain ⟨g,hg⟩ := r.exists_leftInverse_of_injective this
    exact ⟨(S i j).subtype.comp g, fun x hx => congrArg Subtype.val
      (LinearMap.congr_fun hg ⟨x,hx⟩)⟩
  choose g hg using b
  obtain ⟨r,hr⟩ := f.duo_back o g i j
  have s : K.reducedSpan S i j ≤ (r.comp f.duoMap - LinearMap.id).ker := by
    refine reducedSpan_le ?_
    intro k x y _ _ _ _ hx _ _ hy
    apply sub_eq_zero.mpr
    change r (f.duoMap _) = _
    rw [f.duoMap_join,hr,hg _ _ x hx,hg _ _ y hy]
    rfl
  have t : r (f.duoMap z) = z := sub_eq_zero.mp (s hz)
  exact t.symm.trans (by rw [e,map_zero])

end PreShape.HomData
end OAI.NumberTheory.Langlands.DG
