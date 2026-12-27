module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Category
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Rank

/-!
Tensor product on objects. Reindexing arrays provides all the structural
isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

open CategoryTheory

variable {M : Type*} [AddCommGroup M] [Language M]
variable {X Y Z W : Obj M}
variable {I J K : Shape}

lemma Cut.push_sup (v : V I J) (A B : Cut M I) :
    (A ⊔ B).push v = A.push v ⊔ B.push v := by
  apply Cut.ext
  intro y
  constructor
  · rintro ⟨_, ⟨x, hx, z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, hx, rfl⟩, _, ⟨_, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, hx, _, hz, rfl⟩, rfl⟩

lemma Cut.push_eq (v : V I J) (w : V J I)
    (hw : ∀ y : Arr M J, v.sel (w.sel y) = y)
    (A : Cut M I) (B : Cut M J)
    (h : ∀ x ∈ A, v.sel x ∈ B)
    (g : ∀ y ∈ B, w.sel y ∈ A) :
    A.push v = B :=
  le_antisymm (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)
    (fun y hy => ⟨_, g _ hy, hw y⟩)

namespace Tensor

def obj (X Y : Obj M) : Obj M where
  shape := X.shape.mul Y.shape
  num := X.num.box Y.num
  den := X.den.box Y.num ⊔ X.num.box Y.den
  le := sup_le (Cut.box_mono X.le le_rfl) (Cut.box_mono le_rfl Y.le)

lemma obj_num (X Y : Obj M) : (obj X Y).num = X.num.box Y.num := rfl
lemma obj_den (X Y : Obj M) : (obj X Y).den = X.den.box Y.num ⊔ X.num.box Y.den := rfl

variable (M) in
def unit : Obj M := ⟨.one, ⊤, ⊥, bot_le⟩

/-- An arrow acts by reindexing. -/
def Acts (f : X ⟶ Y) (v : V X.shape Y.shape) : Prop :=
  ∀ ⦃x⦄, x ∈ X.num → f.r x (v.sel x)

lemma Acts.comp {f : X ⟶ Y} {g : Y ⟶ Z} {v w}
    (h : Acts f v) (k : Acts g w) : Acts (f ≫ g) (v.seq w) :=
  fun _ hx => ⟨_, h hx, k (f.tgt (h hx))⟩

lemma Acts.id (X : Obj M) : Acts (𝟙 X) .id := fun _ => Graph.id_r

lemma Acts.eq {f g : X ⟶ Y} {v w} (h : Acts f v) (k : Acts g w)
    (he : ∀ x : X.arr, v.sel x = w.sel x) : f = g :=
  Graph.ext fun x hx => ⟨_, h hx, he x ▸ k hx⟩

structure Change (X Y : Obj M) (v : V X.shape Y.shape) (w : V Y.shape X.shape) : Prop where
  left (x : X.arr) : w.sel (v.sel x) = x
  right (y : Y.arr) : v.sel (w.sel y) = y
  num : X.num.push v = Y.num
  den : X.den.push v = Y.den

namespace Change

variable {v : V X.shape Y.shape} {w : V Y.shape X.shape} (h : Change X Y v w)

def hom : X ⟶ Y :=
  Graph.select X Y v
    (by rw [← h.num]; exact fun _ hx => ⟨_, hx, rfl⟩)
    (by rw [← h.den]; exact fun _ hx => ⟨_, hx, rfl⟩)

def inv : Y ⟶ X :=
  Graph.select Y X w
    (by rw [← h.num]; rintro _ ⟨x, hx, rfl⟩; rw [h.left]; exact hx)
    (by rw [← h.den]; rintro _ ⟨x, hx, rfl⟩; rw [h.left]; exact hx)

lemma acts : Acts h.hom v := fun _ hx => ⟨hx, by simp⟩
lemma acts_inv : Acts h.inv w := fun _ hx => ⟨hx, by simp⟩

include h

lemma mem {x} (hx : x ∈ X.num) : v.sel x ∈ Y.num := h.hom.tgt (h.acts hx)
lemma mem' {y} (hy : y ∈ Y.num) : w.sel y ∈ X.num := h.inv.tgt (h.acts_inv hy)

def iso : X ≅ Y where
  hom := h.hom
  inv := h.inv
  hom_inv_id := (h.acts.comp h.acts_inv).eq (Acts.id _) h.left
  inv_hom_id := (h.acts_inv.comp h.acts).eq (Acts.id _) h.right

end Change

def sw (I J : Shape) : V (I.mul J) (J.mul I) where
  idx p := (p.2, p.1)
  supp_idx _ := Finset.union_comm ..
  idx_move _ _ := rfl

lemma sw_box (A : Cut M I) (B : Cut M J) :
    (A.box B).push (sw I J) = B.box A := by
  apply Cut.push_eq _ (sw J I) (fun _ => rfl)
  · exact fun _ hx => ⟨hx.row, hx.col, fun j i h => hx.overlap i j (fun e => h e.symm)⟩
  · exact fun _ hx => ⟨hx.row, hx.col, fun j i h => hx.overlap i j (fun e => h e.symm)⟩

lemma sw_ch (X Y : Obj M) :
    Change (obj X Y) (obj Y X) (sw X.shape Y.shape) (sw Y.shape X.shape) where
  left _ := rfl
  right _ := rfl
  num := sw_box ..
  den := by dsimp only [obj]; rw [Cut.push_sup, sw_box, sw_box, sup_comm]

def swap (X Y : Obj M) := (sw_ch X Y).iso

lemma swap_acts (X Y : Obj M) : Acts (swap X Y).hom (sw X.shape Y.shape) :=
  (sw_ch X Y).acts

lemma swap_sq (X Y : Obj M) : (swap X Y).hom ≫ (swap Y X).hom = 𝟙 _ :=
  ((swap_acts _ _).comp (swap_acts _ _)).eq (Acts.id _) (fun _ => rfl)

def assocV (I J K : Shape) : V ((I.mul J).mul K) (I.mul (J.mul K)) where
  idx p := ((p.1, p.2.1), p.2.2)
  supp_idx _ := Finset.union_assoc ..
  idx_move _ _ := rfl

def assocW (I J K : Shape) : V (I.mul (J.mul K)) ((I.mul J).mul K) where
  idx p := (p.1.1, p.1.2, p.2)
  supp_idx _ := (Finset.union_assoc ..).symm
  idx_move _ _ := rfl

lemma assoc_box (A : Cut M I) (B : Cut M J) (C : Cut M K) :
    ((A.box B).box C).push (assocV I J K) = A.box (B.box C) := by
  apply Cut.push_eq _ (assocW I J K) (fun _ => rfl)
  · intro x hx
    refine ⟨fun p => (hx.col p.2).col p.1, ?_, ?_⟩
    · intro i
      refine ⟨fun k => (hx.col k).row i, fun j => hx.row (i, j), fun j k ho => ?_⟩
      exact hx.overlap (i, j) k (fun h => ho (Finset.disjoint_union_left.mp h).2)
    · rintro i ⟨j, k⟩ ho
      by_cases h : Disjoint (I.supp i) (J.supp j)
      · exact hx.overlap (i, j) k (fun h' => ho (Finset.disjoint_union_right.mpr
          ⟨h, (Finset.disjoint_union_left.mp h').1⟩))
      · exact (hx.col k).overlap i j h
  · intro y hy
    refine ⟨fun k => ⟨fun j => hy.col (j,k), fun i => (hy.row i).col k, ?_⟩,
      fun p => (hy.row p.1).row p.2, ?_⟩
    · exact fun i j ho => hy.overlap i (j,k) (fun h => ho (Finset.disjoint_union_right.mp h).1)
    · rintro ⟨i,j⟩ k ho
      by_cases d : Disjoint (J.supp j) (K.supp k)
      · exact hy.overlap i (j,k) (fun h => ho (Finset.disjoint_union_left.mpr
          ⟨(Finset.disjoint_union_right.mp h).2,d⟩))
      · exact (hy.row i).overlap j k d

section
variable [Rank M]

lemma assoc_ch (X Y Z : Obj M) :
    Change (obj (obj X Y) Z) (obj X (obj Y Z))
      (assocV X.shape Y.shape Z.shape) (assocW X.shape Y.shape Z.shape) where
  left _ := rfl
  right _ := rfl
  num := assoc_box ..
  den := by
    dsimp only [obj]
    rw [Cut.box_sup, Cut.sup_box, Cut.push_sup, Cut.push_sup, assoc_box, assoc_box,
      assoc_box, sup_assoc]

def assoc (X Y Z : Obj M) := (assoc_ch X Y Z).iso

lemma assoc_acts (X Y Z : Obj M) :
    Acts (assoc X Y Z).hom (assocV X.shape Y.shape Z.shape) :=
  (assoc_ch X Y Z).acts

lemma assoc_inv_acts (X Y Z : Obj M) :
    Acts (assoc X Y Z).inv (assocW X.shape Y.shape Z.shape) :=
  (assoc_ch X Y Z).acts_inv

end

def leftV (I : Shape) : V (Shape.one.mul I) I where
  idx i := ((), i)
  supp_idx _ := Finset.empty_union _
  idx_move _ _ := rfl

def leftW (I : Shape) : V I (Shape.one.mul I) where
  idx p := p.2
  supp_idx _ := (Finset.empty_union _).symm
  idx_move _ _ := rfl

lemma left_box (A : Cut M I) :
    ((⊤ : Cut M .one).box A).push (leftV I) = A := by
  apply Cut.push_eq _ (leftW I) (fun _ => rfl)
  · exact fun _ hx => hx.row ()
  · exact fun _ hy => ⟨fun _ => trivial, fun _ => hy, fun _ _ h => (h (by simp)).elim⟩

lemma left_ch (X : Obj M) :
    Change (obj (unit M) X) X (leftV X.shape) (leftW X.shape) where
  left _ := rfl
  right _ := rfl
  num := left_box _
  den := by
    dsimp only [obj, unit]
    rw [Cut.bot_box, bot_sup_eq, left_box]

def left (X : Obj M) := (left_ch X).iso

lemma left_acts (X : Obj M) : Acts (left X).hom (leftV X.shape) := (left_ch X).acts

def rightV (I : Shape) : V (I.mul .one) I := (sw _ _).seq (leftV _)

def right (X : Obj M) := swap X (unit M) ≪≫ left X

lemma right_acts (X : Obj M) : Acts (right X).hom (rightV X.shape) :=
  (swap_acts _ _).comp (left_acts _)

end Tensor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species
