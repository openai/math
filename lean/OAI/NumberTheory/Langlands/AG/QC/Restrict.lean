module

public import OAI.NumberTheory.Langlands.AG.QC.Move

/-!
# Restricting morphisms over a base

For a base space W and X, Y over W, we consider restrictions of
morphisms and sections along a map Y ⟶ X over W. These include
transport along the equality so we can compose restrictions cleanly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

open CategoryTheory

variable {k : Type} [CommRing k] {W X Y Z : Space k}
  {a a' a'' : X ⟶ W} {b : Y ⟶ W} {c : Z ⟶ W} {M N P : QC W}
  {A : CommAlgCat.{0} k}

/-- Identification of pullbacks. -/
def pullEq (h : a = a') (M : QC W) : (pull a).obj M ≅ (pull a').obj M :=
  eqToIso (congrArg (fun v => (pull v).obj M) h)

@[simp] lemma pullEq_rfl (a : X ⟶ W) (M : QC W) :
    pullEq (rfl : a = a) M = Iso.refl _ := rfl

@[simp] lemma pullEq_symm (h : a = a') (M : QC W) :
    (pullEq h M).symm = pullEq h.symm M := by cases h; rfl

@[reassoc (attr := simp)] lemma pullEq_trans (h : a = a') (h' : a' = a'') (M : QC W) :
    (pullEq h M).hom ≫ (pullEq h' M).hom = (pullEq (h.trans h') M).hom := by
  cases h; cases h'; rfl

lemma pullEq_inv (h : a = a') (M : QC W) :
    (pullEq h M).inv = (pullEq h.symm M).hom := by cases h; rfl

lemma pullEq_app (h : a = a') (x : X A) (m : M.obj (a.app x)) :
    (pullEq h M).hom.app x m = M.move (show a.app x = a'.app x by rw [h]) m := by cases h; rfl

@[reassoc] lemma pullEq_naturality (h : a = a') (f : M ⟶ N) :
    (pull a).map f ≫ (pullEq h N).hom = (pullEq h M).hom ≫ (pull a').map f := by cases h; rfl

lemma map_pullEq (p : Y ⟶ X) (h : a = a') (M : QC W) :
    (pull p).map (pullEq h M).hom = (pullEq (show p ≫ a = p ≫ a' by rw [h]) M).hom := by
  cases h; rfl

variable (p : Y ⟶ X) (q : Z ⟶ Y)

section

variable (f : (pull a).obj M ⟶ (pull a).obj N)

/-- Restrict a morphism. -/
def res (p : Y ⟶ X) (h : p ≫ a = b) (f : (pull a).obj M ⟶ (pull a).obj N) :
    (pull b).obj M ⟶ (pull b).obj N :=
  h ▸ (pull p).map f

lemma res_rfl : res p rfl f = (pull p).map f := rfl

lemma res_eq (h : p ≫ a = b) :
    res p h f = (pullEq h M).inv ≫ (pull p).map f ≫ (pullEq h N).hom := by cases h; rfl

@[simp] lemma res_pull (h : p ≫ a = b) (f : M ⟶ N) :
    res p h ((pull a).map f) = (pull b).map f := by cases h; rfl

@[simp] lemma res_identity : res (𝟙 X) (Category.id_comp a) f = f := rfl

lemma res_res (h : p ≫ a = b) (h' : q ≫ b = c) :
    res q h' (res p h f) = res (q ≫ p) (by rw [Category.assoc, h, h']) f := by
  cases h; cases h'; rfl

lemma res_congr {p p' : Y ⟶ X} (hp : p = p') (h : p ≫ a = b) :
    res p h f = res p' (by rw [← hp, h]) f := by cases hp; rfl

@[simp] lemma res_id (h : p ≫ a = b) (M : QC W) :
    res p h (𝟙 ((pull a).obj M)) = 𝟙 _ := by cases h; rfl

@[simp] lemma res_comp (h : p ≫ a = b) (g : (pull a).obj N ⟶ (pull a).obj P) :
    res p h (f ≫ g) = res p h f ≫ res p h g := by cases h; rfl

end

/-- Restrict an isomorphism. -/
@[simps]
def resIso (h : p ≫ a = b) (e : (pull a).obj M ≅ (pull a).obj N) :
    (pull b).obj M ≅ (pull b).obj N where
  hom := res p h e.hom
  inv := res p h e.inv
  hom_inv_id := by rw [← res_comp, e.hom_inv_id, res_id]
  inv_hom_id := by rw [← res_comp, e.inv_hom_id, res_id]

namespace Sec

/-- Restrict a section. -/
def res (h : p ≫ a = b) (s : ((QC.pull a).obj M).Sec) : ((QC.pull b).obj M).Sec :=
  h ▸ s.pull p

variable (s : ((QC.pull a).obj M).Sec)

lemma res_rfl : s.res p rfl = s.pull p := rfl

lemma res_eq (h : p ≫ a = b) :
    s.res p h = (s.pull p).map (pullEq h M).hom := by cases h; rfl

@[simp] lemma res_pull (h : p ≫ a = b) (s : M.Sec) :
    (s.pull a).res p h = s.pull b := by cases h; rfl

@[simp] lemma res_identity : s.res (𝟙 X) (Category.id_comp a) = s := rfl

lemma res_res (h : p ≫ a = b) (h' : q ≫ b = c) :
    (s.res p h).res q h' = s.res (q ≫ p) (by rw [Category.assoc, h, h']) := by
  cases h; cases h'; rfl

lemma res_congr {p p' : Y ⟶ X} (hp : p = p') (h : p ≫ a = b) :
    s.res p h = s.res p' (by rw [← hp, h]) := by cases hp; rfl

@[simp] lemma res_map (h : p ≫ a = b) (f : (QC.pull a).obj M ⟶ (QC.pull a).obj N) :
    (s.map f).res p h = (s.res p h).map (QC.res p h f) := by cases h; rfl

end Sec

end OAI.NumberTheory.Langlands.AG.QC
