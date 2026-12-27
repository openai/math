module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain

/-!
# Sharpness: reading from the top star
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts

variable {J : Finset ℝ}

abbrev Facet (J : Finset ℝ) := {s : Faces J // s.val.card + 1 = J.card}
abbrev crown (ne : J.Nonempty) : Faces J := ⟨J, le_rfl, ne⟩
abbrev highest (J : Finset ℝ) : ℤ := J.card + (-1)

section

variable {B : Type*} [Category* B] [Abelian B]

variable (F : Finset ℝ ⥤ B)

abbrev topπ (ne : J.Nonempty) : ((faceCochain (-1) J).obj F).X (highest J) ⟶ F.obj J :=
  faceCochain.π (-1) J F _ (crown ne)

lemma epi_topπ (ne : J.Nonempty) : Epi (topπ F ne) := by
  let i := faceCochain.lift (-1) J F (T := F.obj J) (highest J) fun s h =>
    eqToHom (congrArg F.obj (Finset.eq_of_subset_of_card_le s.property.1
      (by dsimp [highest] at h; omega)).symm)
  exact epi_of_epi_fac (show i ≫ topπ F ne = 𝟙 _ by rw [topπ, faceCochain.lift_π]; rfl; rfl)

private lemma dπ (ne : J.Nonempty) (i j : ℤ) (h : i + 1 = j) :
    ((faceCochain (-1) J).obj F).d i j ≫ faceCochain.π _ _ _ j (crown ne) =
      (simplex J).δ (faceIncl J ⋙ F) (faceCochain.π (-1) J F i) (crown ne) := by
  subst j; exact faceCochain.d_π ..

lemma d_topπ (ne : J.Nonempty) {T : B} (g : F.obj J ⟶ T)
    (h : ∀ s : Facet J, F.map (homOfLE s.val.property.1) ≫ g = 0) :
    ((faceCochain (-1) J).obj F).d (highest J - 1) (highest J) ≫ topπ F ne ≫ g = 0 := by
  erw [← Category.assoc, dπ _ _ _ _ (sub_add_cancel ..), Cell.δ, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun s hs => ?_
  replace hs := (simplex J).step ((simplex J).mem_faces.mp hs)
  erw [Category.assoc, Cell.edge_of_le]
  · have hfac : s.val.card + 1 = J.card := by
      change (s.val.card : ℤ) + 1 = J.card at hs; exact_mod_cast hs
    erw [Preadditive.zsmul_comp, h ⟨s, hfac⟩, smul_zero, comp_zero]
  · exact s.property.1

instance (ne : J.Nonempty) : IsIso (topπ F ne) := by
  have : Mono (topπ F ne) := ⟨fun g h e => faceCochain.π_ext (-1) J F fun s h => by
    obtain rfl : s = crown ne := Subtype.ext (Finset.eq_of_subset_of_card_le s.property.1
      (by change J.card ≤ _; dsimp [highest] at h; omega))
    exact e⟩
  have := epi_topπ F ne
  exact isIso_of_mono_of_epi _

open HomologicalComplex

abbrev rim (J : Finset ℝ) (G : Finset ℝ ⥤ B) :=
  ((faceCochain (-1) J).obj G).homology (highest J)

abbrev rimMap (J : Finset ℝ) {F G : Finset ℝ ⥤ B} (f : F ⟶ G) :
    rim J F ⟶ rim J G :=
  homologyMap ((faceCochain (-1) J).map f) (highest J)

lemma isoι : IsIso (((faceCochain (-1) J).obj F).homologyι (highest J)) := by
  let X := (faceCochain (-1) J).obj F
  have e : X.d (highest J) (highest J + 1) = 0 := faceCochain.π_ext (-1) J F fun s h => by
    have := Finset.card_le_card s.property.1
    dsimp [highest] at h; omega
  exact (X.isoHomologyι _ _ (by simp) e).isIso_hom

attribute [local instance] isoι

/-- Top term maps onto top cohomology. -/
def stamp (ne : J.Nonempty) : F.obj J ⟶ rim J F :=
  inv (topπ F ne) ≫ ((faceCochain (-1) J).obj F).pOpcycles (highest J) ≫
    inv (((faceCochain (-1) J).obj F).homologyι (highest J))

instance (ne : J.Nonempty) : Epi (stamp F ne) := by
  unfold stamp
  infer_instance

variable {F}

@[reassoc]
lemma stamp_map (ne : J.Nonempty) {G} (f : F ⟶ G) :
    stamp F ne ≫ rimMap J f = f.app J ≫ stamp G ne := by
  rw [← cancel_epi (topπ F ne)]
  erw [← cancel_mono
    (((faceCochain (-1) J).obj G).homologyι (highest J))]
  have e : _ ≫ topπ G ne = topπ F ne ≫ f.app J :=
    faceCochain.map_π (-1) J f _ (crown ne)
  simp only [stamp, rimMap, Category.assoc,
    homologyι_naturality, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc,
    p_opcyclesMap, IsIso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, ← e, Category.assoc, IsIso.hom_inv_id_assoc]

lemma factors (ne : J.Nonempty) {T : B} (g : F.obj J ⟶ T)
    (h : ∀ s : Facet J, F.map (homOfLE s.val.property.1) ≫ g = 0) :
    ∃ r : rim J F ⟶ T, stamp F ne ≫ r = g := by
  let X := (faceCochain (-1) J).obj F
  refine ⟨X.homologyι _ ≫ X.descOpcycles _ _ (by simp) (d_topπ F ne g h), ?_⟩
  rw [stamp, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, p_descOpcycles,
    IsIso.inv_hom_id_assoc]
end

structure Canvas (J : Finset ℝ) extends Stars.Mesh J G where
  ne : J.Nonempty

def Fits (m : Canvas J) (n : Node) (L : Set ℝ) : Prop :=
  m.toMesh.Within (n.Ok L)

variable {m : Canvas J} {n : Node} {L : Set ℝ}

abbrev Canvas.heart (m : Canvas J) := m.star (crown m.ne)

lemma Canvas.whole (m : Canvas J) : m.heart.face = J := m.face _

namespace Fits

variable (w : Fits m n L)

abbrev site (s : Faces J) : n.Site L := ⟨m.star s, w s⟩
abbrev sun := w.site (crown m.ne)
abbrev moon (s : Facet J) := w.site s.val
theorem le (s) : w.moon s ≤ w.sun := m.mono s.val.property.1
abbrev arr (s) : w.moon s ⟶ w.sun := homOfLE (w.le s)
theorem full : w.sun.val.face = J := m.whole
theorem mono {k : Node} (h : n ≤ k) (p : Fits m n L) : Fits m k L :=
  fun s => Node.ok_mono h _ (p s)
end Fits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- Test on the top star that misses boundaries. -/
def Test (w : Fits m n L) (X : n.Site L ⥤ C) {Q : C} (p : X.obj w.sun ⟶ Q) : Prop :=
  ∀ s, X.map (w.arr s) ≫ p = 0

variable {w : Fits m n L} {X Y : n.Site L ⥤ C} {Q : C} {p : X.obj w.sun ⟶ Q}

lemma Test.comp (t : Test w X p) (f : Y ⟶ X) : Test w Y (f.app w.sun ≫ p) := by
  intro s
  rw [f.naturality_assoc, t, comp_zero]

lemma Test.win {B : Type*} [Category* B] [Abelian B]
    {F : C ⥤ B} [F.PreservesEpimorphisms] [F.PreservesZeroMorphisms]
    (t : Test w X p) (ep : Epi p) (a : Fold F X) (e : Epi (a.proj w.sun w.full.ge)) :
    ∃ r : rim J a.faces ⟶ F.obj Q,
      stamp _ m.ne ≫ r = a.proj w.sun w.full.ge ≫ F.map p ∧ Epi r := by
  obtain ⟨r, h⟩ := factors m.ne (a.proj w.sun w.full.ge ≫ F.map p) (fun s => by
    rw [a.res_proj_assoc, ← a.proj_res (w.arr s) (m.face s.val).ge, Category.assoc,
      ← F.map_comp, t, F.map_zero, comp_zero])
  exact ⟨r, h, epi_of_epi_fac h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp
