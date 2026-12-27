module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.FaceMap.FaceMapWith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Embedding.ClosedMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeEnds
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# A simplex with augmentation

Let `X` be a diagram on nonempty faces of `s`, with a given extension to
a diagram on the cube; assume the cube cochain complex is exact below
the top degree. Then so is the simplex cochain complex, except in
degree 1, where (if `s` has at least two elements) its cohomology
identifies with the vertex at the empty face.

For two such simplices, with the same vertex, a restriction respecting
the rays from this vertex to singleton faces is iso on `H¹`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
namespace BSD.SharedCat

variable {ι : Type*} [LinearOrder ι] {s t : Finset ι}
variable {C : Type*} [Category* C] [Abelian C]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Inclusion of the nonempty faces as an outgoing subcell. -/
@[instance_reducible]
def rim (s : Finset ι) : Cell.Embedding (simplex s) (cubeFr s) where
  e :=
    { toFun := fun i => ⟨i.val,i.2.1⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun i : Subsets s => i.val) h)
      map_rel_iff' := Iff.rfl }
  deg _ := rfl
  inc _ _ := rfl

lemma rim_upper (s : Finset ι) : (rim s).Upper := by
  refine (rim s).upper ?_
  rintro _ j h ⟨i,rfl⟩
  exact ⟨⟨_,j.2,i.2.2.mono h⟩,rfl⟩

lemma rim_iso (Y : Subsets s ⥤ C) {n : ℤ} (hn : 0 < n) :
    IsIso (((rim s).incl Y (rim_upper _)).f n) := by
  refine ⟨(rim s).resTerm Y n,(rim s).inclTerm_resTerm Y n,?_⟩
  apply Cell.π_ext
  intro i h
  change (i.val.card : ℤ) = n at h
  have hp : i.val.Nonempty := Finset.card_pos.mp (by omega)
  let j : Faces s := ⟨i.val,i.2,hp⟩
  change _ ≫ (cubeFr s).π Y n (rim s j) = _
  rw [Category.assoc,Cell.Embedding.incl_π,Cell.Embedding.resTerm_π,Category.id_comp]
  rfl

/-- A simplex extended to an exact-below-top cube. -/
structure Mast (H : C) (X : Faces s ⥤ C) where
  Y : Subsets s ⥤ C
  head : H ≅ Y.obj ⟨∅,Finset.empty_subset _⟩
  side : X ≅ (rim s).pull Y
  good (n : ℤ) (hn : n < s.card) : ((cubeFr s).cochain Y).ExactAt n

namespace Mast
open HomologicalComplex

section
variable {K L : CochainComplex C ℤ} (f : K ⟶ L)
  (hf : ∀ {n : ℤ}, 0 < n → IsIso (f.f n))

include hf
private lemma positive_cycles : IsIso (cyclesMap f 1) := by
  unfold cyclesMap
  apply ShortComplex.isIso_cyclesMap_of_isIso_of_mono'
  · exact hf (by decide)
  · change Mono (f.f _)
    rw [show (ComplexShape.up ℤ).next 1 = 2 by simp]
    have := hf (n := 2) (by decide)
    infer_instance

private lemma positive_quasi {n : ℤ} (hn : 1 < n) : QuasiIsoAt f n := by
  rw [quasiIsoAt_iff]
  refine @ShortComplex.quasiIso_of_isIso _ _ _ _ _ _ _ _ ?_
  refine @ShortComplex.isIso_of_isIso _ _ _ _ _ _ (hf ?_) (hf ?_) (hf ?_)
  all_goals (try simp); omega

end

/-- Leading cycles of an exact augmented complex recover its head. -/
lemma lead (L : CochainComplex C ℤ)
    (h : IsZero (L.X (-1))) (h0 : L.ExactAt 0) (h1 : L.ExactAt 1) :
    IsIso (L.toCycles 0 1) := by
  have e0 : (L.sc 0).Exact := h0
  have e1 : (L.sc 1).Exact := h1
  have m : Mono (L.d 0 ((ComplexShape.up ℤ).next 0)) :=
    e0.mono_g (by change L.d _ _ = 0; rw [show (ComplexShape.up ℤ).prev 0 = -1 by simp]; exact h.eq_of_src ..)
  have : Mono (L.sc 1).f := by
    change Mono (L.d _ _)
    rw [show (ComplexShape.up ℤ).prev 1 = 0 by simp]
    rwa [show (ComplexShape.up ℤ).next 0 = 1 by simp] at m
  have i : IsIso (L.toCycles ((ComplexShape.up ℤ).prev 1) 1) := e1.isIso_toCycles
  rwa [show (ComplexShape.up ℤ).prev 1 = 0 by simp] at i

variable {H : C} {X : Faces s ⥤ C} (m : Mast H X)

/-- Activation at a face. -/
def ray (i : Faces s) : H ⟶ X.obj i :=
  m.head.hom ≫ m.Y.map (homOfLE (Finset.empty_subset _) :
    (⟨∅, Finset.empty_subset _⟩ : Subsets s) ⟶ rim s i) ≫ m.side.inv.app i

/-- Include the simplex into its augmentation. -/
def addHead : (simplex s).cochain X ⟶ (cubeFr s).cochain m.Y :=
  (simplex s).cochainMap m.side.hom ≫ (rim s).incl _ (rim_upper _)

lemma iso_positive {n : ℤ} (hn : 0 < n) : IsIso (m.addHead.f n) := by
  rw [addHead,comp_f]
  have := rim_iso m.Y hn
  have : IsIso ((simplex s).cochainMap m.side.hom) :=
    inferInstanceAs (IsIso ((simplex s).cochainFunctor.map m.side.hom))
  infer_instance

instance iso_positiveCycles : IsIso (cyclesMap m.addHead 1) :=
  positive_cycles _ m.iso_positive

include m in
lemma exactAt (n : ℤ) (hne : n ≠ 1) (hn : n < s.card) :
    ((simplex s).cochain X).ExactAt n := by
  rcases lt_or_gt_of_ne hne with h|h
  · have := Simplex.isStrictlyGE s X
    exact .of_isZero (((simplex s).cochain X).isZero_of_isStrictlyGE 1 _ h)
  · have := positive_quasi m.addHead m.iso_positive h
    exact (exactAt_iff_of_quasiIsoAt m.addHead n).mpr (m.good n hn)

/-- Map to 1-cycles, given by the singleton activation rays. -/
def seed : H ⟶ ((simplex s).cochain X).cycles 1 :=
  m.head.hom ≫ (cubeFr s).ι m.Y 0 ⟨∅, Finset.empty_subset _⟩ ≫
    ((cubeFr s).cochain m.Y).toCycles 0 1 ≫ inv (cyclesMap m.addHead 1)

lemma iso_seed (hs : 2 ≤ s.card) : IsIso m.seed := by
  have := CubeFr.isStrictlyGE s m.Y
  have := lead ((cubeFr s).cochain m.Y)
    (((cubeFr s).cochain m.Y).isZero_of_isStrictlyGE 0 _ (by decide))
    (m.good _ (by omega)) (m.good _ (by omega))
  have := (CubeFr.solo_empty s).isIso_ι m.Y
  unfold seed
  infer_instance

@[reassoc]
lemma addHead_π (n i) :
    m.addHead.f n ≫ (cubeFr s).π m.Y n (rim s i) =
      (simplex s).π X n i ≫ m.side.hom.app i := by
  rw [addHead,comp_f,Category.assoc, Cell.Embedding.incl_π,Cell.cochainMap_π]

@[reassoc]
lemma seed_π (i : Faces s) (hi : (simplex s).deg i = 1) :
    m.seed ≫ ((simplex s).cochain X).iCycles 1 ≫ (simplex s).π X 1 i =
      m.ray i := by
  rw [← cancel_mono (m.side.hom.app i), ray, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id, ← addHead_π, ← cyclesMap_i_assoc]
  rw [seed, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, toCycles_i_assoc]
  rcases i with ⟨i,h,ne⟩
  obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (by simpa using hi)
  erw [CubeFr.d_π_singleton _ _ _ (Finset.singleton_subset_iff.mp h), ← Category.assoc ((cubeFr s).ι ..)]
  rw [Cell.ι_π _ _ (by simp), Category.id_comp]

private lemma π_iso : IsIso (((simplex s).cochain X).homologyπ 1) := by
  have := Simplex.isStrictlyGE s X
  exact ((simplex s).cochain X).isIso_homologyπ 0 1 (by simp)
    ((((simplex s).cochain X).isZero_of_isStrictlyGE 1 _ (by decide)).eq_of_src ..)

/-- From the vertex to first cohomology. -/
def unit : H ⟶ ((simplex s).cochain X).homology 1 :=
  m.seed ≫ ((simplex s).cochain X).homologyπ 1

lemma iso_unit (hs : 2 ≤ s.card) : IsIso m.unit := by
  have := m.iso_seed hs
  have := π_iso (X := X)
  unfold unit; infer_instance

variable {Z : Faces t ⥤ C} (m' : Mast H Z) (j : t ⊆ s)
    (f : (simplexFaceMap j).functor ⋙ X ⟶ Z)
    (hf : ∀ i : Faces t, (simplex t).deg i = 1 →
      m.ray (simplexFaceMap j i) ≫ f.app i = m'.ray i)

include hf

lemma seed_res :
    m.seed ≫ cyclesMap ((simplexFaceMap j).resWith (X := X) f) 1 = m'.seed := by
  rw [← cancel_mono (((simplex t).cochain Z).iCycles 1)]
  apply Cell.π_ext
  intro i hi
  rw [Category.assoc, Category.assoc, cyclesMap_i_assoc, Cell.FaceMap.resWith_π,
    seed_π_assoc m (simplexFaceMap j i) hi, hf i hi, Category.assoc, seed_π _ _ hi]

lemma unit_res :
    m.unit ≫ homologyMap ((simplexFaceMap j).resWith (X := X) f) 1 = m'.unit := by
  rw [unit, unit, Category.assoc, homologyπ_naturality,
    ← Category.assoc, m.seed_res m' j f hf]

lemma quasi (many : 2 ≤ t.card) :
    QuasiIsoAt ((simplexFaceMap j).resWith (X := X) f) 1 := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm := m.iso_unit (many.trans (Finset.card_le_card j))
  have ht := m'.iso_unit many
  rw [← m.unit_res m' j f hf] at ht
  exact IsIso.of_isIso_comp_left m.unit _

end Mast
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
