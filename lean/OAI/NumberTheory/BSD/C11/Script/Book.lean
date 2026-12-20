module

public import OAI.NumberTheory.BSD.C11.Script.Defs
public import OAI.NumberTheory.BSD.C11.Mural.Defs
public import OAI.NumberTheory.BSD.C11.B.Biform
import OAI.NumberTheory.BSD.Cat.NaryBasic
import OAI.NumberTheory.BSD.C11.Mural.Basic

/-!
# Tensor-compatible grading data for scripts

For each word and choice of cell at each letter, the product grading
has such a cell. `Book` packages exactly the spans in the
categorical construction, before any degrees; its axiom characterizes
the product cell on arbitrary objects of the indicated tensor powers.

The cell index maps here are order isomorphisms, so one can use `Matches`.
The shift data are block sums.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open scoped Quaternion Matrix

variable {G : Stage} [G.Tensor] {X Y : G.Obj} {ι κ : Type}

namespace Shape

section
variable {J : Type} [PartialOrder J]

def permCells (s : Shape ι) (t : Shape κ) (e : s.idx ≃ t.idx) :
    (s.idx → J) ≃o (t.idx → J) where
  toFun j := j ∘ e.symm
  invFun j := j ∘ e
  left_inv j := funext fun i => by simp
  right_inv j := funext fun i => by simp
  map_rel_iff' := by
    intro j k
    change (∀ i, j (e.symm i) ≤ k (e.symm i)) ↔ _
    exact ⟨fun h i => by simpa using h (e i), fun h _ => h _⟩

@[simp] theorem permCells_apply (s : Shape ι) (t : Shape κ) (e : s.idx ≃ t.idx)
    (j : s.idx → J) (i : t.idx) :
    s.permCells t e j i = j (e.symm i) := rfl

@[simp] theorem permCells_symm_apply (s : Shape ι) (t : Shape κ) (e : s.idx ≃ t.idx)
    (j : t.idx → J) (i : s.idx) :
    (s.permCells t e).symm j i = j (e i) := rfl

def addCells (s t : Shape ι) :
    ((s.idx ⊕ t.idx) → J) ≃o (s.idx → J) × (t.idx → J) where
  toFun j := (j ∘ Sum.inl, j ∘ Sum.inr)
  invFun j := Sum.elim j.1 j.2
  left_inv j := funext fun i => by cases i <;> rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro j k
    exact ⟨fun h i => by cases i with
                           | inl i => exact h.1 i
                           | inr i => exact h.2 i,
      fun h => ⟨fun _ => h _, fun _ => h _⟩⟩

@[simp] theorem addCells_apply (s t : Shape ι) (j : (s.idx ⊕ t.idx) → J) :
    s.addCells t j = (j ∘ Sum.inl, j ∘ Sum.inr) := rfl

@[simp] theorem addCells_symm_apply (s t : Shape ι) (j : (s.idx → J) × (t.idx → J)) :
    (s.addCells t).symm j = Sum.elim j.1 j.2 := rfl

def oneCells (J : Type) [PartialOrder J] : (Unit → J) ≃o J where
  toFun j := j ()
  invFun j _ := j
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro j k; exact ⟨fun h _ => h, fun h => h ()⟩

@[simp] theorem oneCells_apply (j : Unit → J) : oneCells J j = j () := rfl

@[simp] theorem oneCells_symm_apply (j : J) (u : Unit) : (oneCells J).symm j u = j := rfl

end

section Shift
variable {J : Type}

/-- Letter charges applied at cells of the product grading. -/
def shifts (s : Shape ι) (q : J → QHerm ι) (j : s.idx → J) : QHerm s.axis :=
  QHerm.blocks s.coord (q ∘ j)

@[simp] theorem shifts_zero (s : Shape ι) :
    s.shifts (0 : J → QHerm ι) = 0 := by
  funext j
  exact map_zero (QHerm.blocksLinear s.coord)

variable [Fintype ι]

theorem eval_shifts (s : Shape ι) (q : J → QHerm ι) (j : s.idx → J) (z : QCol s.axis) :
    (s.shifts q j).eval z = ∑ i : s.idx, (q (j i)).eval (s.localize z i) :=
  QHerm.eval_blocks s.coord (q ∘ j) z

@[simp] theorem one_shifts [DecidableEq ι] (q : J → QHerm ι) (j : Unit → J) :
    (one ι).shifts q j = q (j ()) := by
  apply QHerm.ext_eval
  intro z
  rw [eval_shifts]
  change ∑ i : Unit, _ = _
  rw [Fintype.sum_unique]
  rfl

theorem add_eval_shifts (s t : Shape ι) (q : J → QHerm ι) (j : (s.idx ⊕ t.idx) → J)
    (x : QCol s.axis) (y : QCol t.axis) :
    ((s.add t).shifts q j).eval (Matrix.fromRows x y) =
      (s.shifts q (j ∘ Sum.inl)).eval x + (t.shifts q (j ∘ Sum.inr)).eval y := by
  rw [eval_shifts, eval_shifts, eval_shifts]
  change ∑ i : s.idx ⊕ t.idx, _ = _
  rw [Fintype.sum_sum_type]
  rfl

theorem perm_eval_shifts [PartialOrder J] (s t : Shape ι) (e : s.idx ≃ t.idx)
    (q : J → QHerm ι) (j : s.idx → J) (x : QCol t.axis) :
    (s.shifts q j).eval (x.submatrix (s.permAxis t e) id) =
      (t.shifts q (s.permCells t e j)).eval x := by
  rw [eval_shifts, eval_shifts, ← Equiv.sum_comp e]
  simp

theorem shifts_cong [DecidableEq κ] [Fintype κ]
    (s : Shape ι) (q : J → QHerm κ) (j : s.idx → J) (M : Matrix κ ι ℍ) :
    s.shifts (fun i => (q i).cong Mᴴ) j =
      ((s.rebase κ).shifts q j).cong (s.up M)ᴴ := by
  apply QHerm.ext_eval
  intro z
  rw [QHerm.eval_cong, Matrix.conjTranspose_conjTranspose,
      s.eval_shifts, (s.rebase κ).eval_shifts q j (s.up M * z)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [QHerm.eval_cong, Matrix.conjTranspose_conjTranspose, localize_up_mul]

end Shift
end Shape

variable {J : Type} [PartialOrder J]

section
variable [Finite J]

/-- Tensor product grading on words. -/
structure Book (m : Mural J X Y) where
  mur {ι : Type} (w : Duo X Y ι) : Mural (w.idx → J) w.leftObj w.rightObj
  ink {ι : Type} (w : Duo X Y ι) (j : w.idx → J) (x y) :
    (mur w).Ink j x y ↔
      ∃ t, Hom.tensor (fun i => (m.net.hi (j i)).incl) t = w.leftRepr x ∧
        Hom.tensor (fun i => m.paint (j i)) t = w.rightRepr y

namespace Book

variable {m : Mural J X Y} (b : Book m)

omit [G.Tensor] in
private theorem matches_of_ink {I K : Type} [PartialOrder I] [Finite I]
    [PartialOrder K] [Finite K] {X' Y' : G.Obj}
    {m : Mural I X Y} {n : Mural K X' Y'}
    {e : I ≃o K} {f : X ≅ₒ X'} {g : Y ≅ₒ Y'}
    (h : ∀ j x y, m.Ink (e.symm j) x y ↔ n.Ink j (f x) (g y)) :
    m.Matches n e f g where
  tracks := fun {i _ _} hx => (h (e i) ..).mp (by simpa)
  rev := fun {_ _ _} hx => (h ..).mpr (by simpa only [Iso.hom_apply, Iso.apply_symm_apply])

omit [G.Tensor] in
private theorem sq₂ {A A' X' Y' : G.Obj} {d : A ≅ₒ A'} {f : X ≅ₒ X'} {g : Y ≅ₒ Y'}
    {l : A ⟶ₒ X} {l' : A' ⟶ₒ X'} {r : A ⟶ₒ Y} {r' : A' ⟶ₒ Y'}
    {x : X} {x' : X'} {y : Y} {y' : Y'}
    (h : Sq d.hom f.hom l l') (k : Sq d.hom g.hom r r')
    (hx : f x = x') (hy : g y = y') :
    (∃ t, l t = x ∧ r t = y) ↔ ∃ t, l' t = x' ∧ r' t = y' := by
  subst x' y'
  rw [d.surjective.exists]
  refine exists_congr fun t => ?_
  have hl : f (l t) = l' (d t) := h.w_apply t
  have hr : g (r t) = r' (d t) := k.w_apply t
  rw [← hl, ← hr, f.injective.eq_iff, g.injective.eq_iff]

theorem one [Fintype ι] [DecidableEq ι] :
    (b.mur (.one X Y ι)).Matches m (Shape.oneCells J) (.refl _) (.refl _) := by
  refine matches_of_ink fun j x y => ?_
  rw [b.ink]
  exact sq₂
    (tensorOne_sq (fun _ : Unit => (m.net.hi j).incl))
    (tensorOne_sq (fun _ : Unit => m.paint j))
    ((tensorOne (fun _ : Unit => X)).apply_symm_apply x)
    ((tensorOne (fun _ : Unit => Y)).apply_symm_apply y)

theorem perm (w v : Duo X Y ι) (e : w.idx ≃ v.idx) :
    (b.mur w).Matches (b.mur v) (w.permCells v.toShape e)
      (w.left.permObj v.left e) (w.right.permObj v.right e) := by
  refine matches_of_ink fun j x y => ?_
  rw [b.ink, b.ink]
  exact sq₂
    (tensorEquiv_sq e (fun i => (m.net.hi (j i)).incl))
    (tensorEquiv_sq e (fun i => m.paint (j i)))
    (v.leftRepr.apply_symm_apply _).symm
    (v.rightRepr.apply_symm_apply _).symm

theorem rebase (w : Duo X Y ι) (κ : Type) [Fintype κ] [DecidableEq κ] :
    b.mur (w.rebase κ) = b.mur w := by
  apply Mural.ext
  intro j x y
  rw [b.ink, b.ink]

instance : Subsingleton (Book m) := ⟨by
  rintro ⟨f,h⟩ ⟨g,k⟩
  congr
  funext ι w
  exact Mural.ext (fun j x y => (h ..).trans (k ..).symm)⟩

end Book
end

end OAI.NumberTheory.BSD.C11
