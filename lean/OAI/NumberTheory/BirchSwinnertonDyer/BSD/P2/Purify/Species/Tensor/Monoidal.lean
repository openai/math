module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Tensor.Whisker
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
Symmetric monoidal structure.

Associator naturality is checked by varying one variable at a time:
use projection lifting in that direction to get output representatives
for both bracketings at once. The remaining coherence diagrams are
equalities of reindexings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

open CategoryTheory

variable {M : Type*} [AddCommGroup M] [Language M]
variable {X Y Z W : Obj M}
variable {I J K : Shape}

namespace Tensor

variable [Rank M]

lemma assoc_fst (f : W ⟶ X) (Y Z : Obj M) :
    wr (wr f Y) Z ≫ (assoc X Y Z).hom =
      (assoc W Y Z).hom ≫ wr f (obj Y Z) := by
  refine Graph.ext fun x hx => ?_
  have hx' := (assoc_ch W Y Z).mem hx
  obtain ⟨y', hy', h⟩ := lift_col f (obj Y Z).num hx'
  have hy := (assoc_ch X Y Z).mem' hy'
  exact ⟨y', ⟨_, wr_r _ Z hx hy (fun k =>
      wr_r f Y (hx.col k) (hy.col k) (fun j => h (j, k))), assoc_acts X Y Z hy⟩,
    _, assoc_acts W Y Z hx, wr_r f _ hx' hy' h⟩

lemma assoc_last (W X : Obj M) (f : Y ⟶ Z) :
    wl (obj W X) f ≫ (assoc W X Z).hom =
      (assoc W X Y).hom ≫ wl W (wl X f) := by
  refine Graph.ext fun x hx => ?_
  obtain ⟨y, hy, h⟩ := lift_row (obj W X).num f hx
  have hx' := (assoc_ch W X Y).mem hx
  have hy' := (assoc_ch W X Z).mem hy
  exact ⟨_, ⟨_, wl_r _ f hx hy h, assoc_acts W X Z hy⟩,
    _, assoc_acts W X Y hx, wl_r W _ hx' hy' (fun i =>
      wl_r X f (hx'.row i) (hy'.row i) (fun j => h (i, j)))⟩

omit [Rank M] in
lemma Acts.mem {f : X ⟶ Y} {v} (h : Acts f v) {x} (hx : x ∈ X.num) :
    v.sel x ∈ Y.num := f.tgt (h hx)

lemma assoc_mid (W : Obj M) (f : X ⟶ Y) (Z : Obj M) :
    wr (wl W f) Z ≫ (assoc W Y Z).hom =
      (assoc W X Z).hom ≫ wl W (wr f Z) := by
  refine Graph.ext fun x hx => ?_
  -- Lift in the middle direction by reindexing it to the first direction.
  obtain ⟨y, hy₀, h⟩ := lift_col f (obj W Z).num
    ((assoc_ch X W Z).mem (((swap_acts W X).wr Z).mem hx))
  have hy := ((swap_acts Y W).wr Z).mem ((assoc_ch Y W Z).mem' hy₀)
  have hx' := (assoc_ch W X Z).mem hx
  have hy' := (assoc_ch W Y Z).mem hy
  exact ⟨_, ⟨_, wr_r _ Z hx hy (fun k =>
      wl_r W f (hx.col k) (hy.col k) (fun i => h (i, k))), assoc_acts W Y Z hy⟩,
    _, assoc_acts W X Z hx, wl_r W _ hx' hy' (fun i =>
      wr_r f Z (hx'.row i) (hy'.row i) (fun k => h (i, k)))⟩

def hom (f : W ⟶ X) (g : Y ⟶ Z) := wr f Y ≫ wl X g

lemma assoc_nat {X' Y' Z' : Obj M} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    hom (hom f g) h ≫ (assoc X' Y' Z').hom =
      (assoc X Y Z).hom ≫ hom f (hom g h) := by
  unfold hom
  rw [wr_comp, wl_comp]
  simp only [Category.assoc]
  rw [assoc_last, ← Category.assoc (wr (wl _ _) _), assoc_mid, Category.assoc,
    ← Category.assoc (wr (wr _ _) _), assoc_fst, Category.assoc]

lemma hom_comp {X' Y' : Obj M} (f : W ⟶ X) (g : Y ⟶ Z) (h : X ⟶ X') (k : Z ⟶ Y') :
    hom f g ≫ hom h k = hom (f ≫ h) (g ≫ k) := by
  unfold hom
  rw [wr_comp, wl_comp, Category.assoc, ← Category.assoc (wl _ _), exchange]
  simp only [Category.assoc]

lemma left_nat (f : X ⟶ Y) :
    wl (unit M) f ≫ (left Y).hom = (left X).hom ≫ f :=
  Graph.ext fun x hx => by
    obtain ⟨y, hy, h⟩ := lift_row (unit M).num f hx
    exact ⟨_, ⟨_, wl_r _ _ hx hy h, left_acts Y hy⟩, _, left_acts X hx, h ()⟩

lemma right_nat (f : X ⟶ Y) :
    wr f (unit M) ≫ (right Y).hom = (right X).hom ≫ f :=
  Graph.ext fun x hx => by
    obtain ⟨y, hy, h⟩ := lift_col f (unit M).num hx
    exact ⟨_, ⟨_, wr_r _ _ hx hy h, right_acts Y hy⟩, _, right_acts X hx, h ()⟩

instance : MonoidalCategory (Obj M) where
  tensorObj := obj
  tensorUnit := unit M
  whiskerLeft Z := wl Z
  whiskerRight := wr
  associator := assoc
  leftUnitor := left
  rightUnitor := right
  tensorHom_def _ _ := rfl
  whiskerLeft_id := wl_id
  id_whiskerRight := wr_id
  id_tensorHom_id X Y := by
    rw [wr_id, wl_id, Category.id_comp]
  tensorHom_comp_tensorHom := hom_comp
  associator_naturality := assoc_nat
  leftUnitor_naturality := left_nat
  rightUnitor_naturality := right_nat
  pentagon W X Y Z :=
    (((assoc_acts W X Y).wr Z).comp
      ((assoc_acts W _ Z).comp ((assoc_acts X Y Z).wl W))).eq
      ((assoc_acts (obj W X) Y Z).comp (assoc_acts W X (obj Y Z))) (fun _ => rfl)
  triangle X Y :=
    ((assoc_acts X (unit M) Y).comp ((left_acts Y).wl X)).eq
      ((right_acts X).wr Y) (fun _ => rfl)

lemma swap_nat_right (X : Obj M) (f : Y ⟶ Z) :
    wl X f ≫ (swap X Z).hom = (swap X Y).hom ≫ wr f X := by
  simp only [wl, Category.assoc, swap_sq, Category.comp_id]

lemma swap_nat_left (f : X ⟶ Y) (Z : Obj M) :
    wr f Z ≫ (swap Y Z).hom = (swap X Z).hom ≫ wl Z f := by
  rw [wl, ← Category.assoc, swap_sq, Category.id_comp]

instance : BraidedCategory (Obj M) where
  braiding := swap
  braiding_naturality_right X := swap_nat_right X
  braiding_naturality_left := swap_nat_left
  hexagon_forward X Y Z :=
    ((assoc_acts X Y Z).comp ((swap_acts X _).comp (assoc_acts Y Z X))).eq
      (((swap_acts X Y).wr Z).comp ((assoc_acts Y X Z).comp ((swap_acts X Z).wl Y)))
      (fun _ => rfl)
  hexagon_reverse X Y Z :=
    ((assoc_inv_acts X Y Z).comp ((swap_acts _ Z).comp (assoc_inv_acts Z X Y))).eq
      (((swap_acts Y Z).wl X).comp ((assoc_inv_acts X Z Y).comp ((swap_acts X Z).wr Y)))
      (fun _ => rfl)

instance : SymmetricCategory (Obj M) where
  symmetry := swap_sq

end Tensor

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species
