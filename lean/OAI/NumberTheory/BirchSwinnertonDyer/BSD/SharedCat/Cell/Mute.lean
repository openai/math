module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CellParts
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Cellular total with horizontal differentials zero

The total splits as a direct sum of shifts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Limits Preadditive HomologicalComplex

namespace BSD.SharedCat.Cell

variable {I : Type*} [Preorder I] (c : Cell I)
  {C : Type*} [Category* C] [Preadditive C]
  (X : ChDiagram I C)

/-- No horizontal differentials. -/
def Mute : Prop := ∀ i j, c.edge X i j = 0

lemma mute_subsingleton [Subsingleton I] : c.Mute X := by
  intro i j; obtain rfl := Subsingleton.elim i j
  exact c.edge_zero X (c.inc_self _)

variable [HasLimitsOfShape (Discrete I) C] [Finite I]

namespace Mute

variable {c X} (h : c.Mute X)

set_option backward.isDefEq.respectTransparency false

include h in
omit [Finite I] in
lemma offdiag (n) {i j} (hne : i ≠ j) :
    c.totalι X n (n - c.deg i) i ≫ (c.total X).d n (n+1) ≫
      c.totalπ X (n+1) (n+1 - c.deg j) j = 0 := by
  rw [c.totalι_d_totalπ_aux X _ _ _ _ rfl,
    c.totalι_totalπ_ne_assoc X _ _ _ hne, h i j]
  simp

omit [HasLimitsOfShape (Discrete I) C] [Finite I] in
private lemma shift_d (i : I) (n m : ℤ) :
    ((X.obj i)⟦-c.deg i⟧).d n m =
      ((c.deg i).negOnePow : ℤ) • (X.obj i).d (n - c.deg i) (m - c.deg i) := by
  rw [CochainComplex.shiftFunctor_obj_d']
  simp
  rfl

@[simps]
def π (i : I) : c.total X ⟶ (X.obj i)⟦-c.deg i⟧ where
  f n := c.totalπ X n (n - c.deg i) i
  comm' := by
    rintro n _ rfl
    refine c.totalι_ext X ?_
    rintro _ j rfl
    by_cases hj : j = i
    · subst j
      rw [totalι_totalπ_assoc _ _ rfl, totalι_d_totalπ_vert _ _ rfl, shift_d]
    rw [totalι_totalπ_ne_assoc _ _ _ _ _ hj, h.offdiag n hj, zero_comp]

@[simps]
def ι (i : I) : (X.obj i)⟦-c.deg i⟧ ⟶ c.total X where
  f n := c.totalι X n (n - c.deg i) i
  comm' := by
    rintro n _ rfl
    refine c.totalπ_ext X ?_
    rintro _ j rfl
    rw [assoc, assoc]
    by_cases hj : i = j
    · subst j
      rw [totalι_d_totalπ_vert _ _ rfl, totalι_totalπ _ _ rfl, shift_d]
      exact (comp_id _).symm
    rw [totalι_totalπ_ne _ _ _ _ _ hj, h.offdiag n hj, comp_zero]

@[simps!]
def parts : Parts (fun i => (X.obj i)⟦-c.deg i⟧) (c.total X) :=
  Parts.ofEpi h.ι h.π
    (fun _ => by ext; exact totalι_totalπ _ _ rfl)
    (fun hj => by ext; exact totalι_totalπ_ne _ _ _ _ _ hj)
    .finite
    (fun _ _ k => by
      ext n; apply totalι_ext; rintro _ i rfl
      exact congrArg (fun f => f.f n) (k i))

variable {Y : ChDiagram I C} (h' : c.Mute Y) (f : X ⟶ Y)

@[reassoc]
lemma naturality (i : I) :
    c.totalMap f ≫ h'.π i =
      h.π i ≫ (f.app i)⟦-c.deg i⟧' := by
  ext n
  exact totalMap_totalπ _ _ _ _ _

end Mute

variable [Subsingleton I]

/-- Singleton-cell identification. -/
def singletonIso (i : I) : c.total X ≅ (X.obj i)⟦-c.deg i⟧ :=
  let h := (c.mute_subsingleton X).parts
  { hom := h.π i
    inv := h.ι i
    hom_inv_id := h.ι_ext (fun j => by
      rw [Subsingleton.elim j i, h.ι_π_assoc, comp_id])
    inv_hom_id := h.ι_π _ }

@[reassoc]
lemma singletonIso_naturality {X Y : ChDiagram I C} (f : X ⟶ Y) (i : I) :
    c.totalMap f ≫ (c.singletonIso Y i).hom =
      (c.singletonIso X i).hom ≫ (f.app i)⟦-c.deg i⟧' :=
  (c.mute_subsingleton X).naturality (c.mute_subsingleton Y) f i

end BSD.SharedCat.Cell

end OAI.NumberTheory.BirchSwinnertonDyer
