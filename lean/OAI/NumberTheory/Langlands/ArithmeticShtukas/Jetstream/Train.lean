module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Dose
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cure
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Diagonal trains

Tagged yearly families of hops induce boards with diagonal matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open CategoryTheory.Langlands

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ}

structure Train (M : Machine I) (D : Type) (n : ℕ) where
  tag : Vtx n → Entry I D
  idx (i : I) : Fidx
  car (i : I) (j : idx i) : Hop M i n

@[instance_reducible]
def Train.board (t : Train M D n) : Board M D n where
  obj v := ⟨fun i => ⟨t.idx i, fun j => (t.car i j).atV v⟩, t.tag v⟩
  map e := fun i k => Mat.rows id (fun j => (t.car i j).walk k e)

@[instance_reducible]
def boost {i : I} (x : Atom (M.N i) Grade) (q : Hop M i n) : Hop M i n where
  ped := x.aux ⊗ₒ q.ped
  gain v := x.g + q.gain v
  act k _ _ h := (q.walk k h).wl x

namespace Train

@[instance_reducible]
def single (tag : Vtx n → Entry I D) (q : Motion M n) : Train M D n where
  tag := tag
  idx _ := .one
  car i _ := q i

variable [AddCommGroup D]

@[instance_reducible]
def wl (p : Sheet M.N D) (t : Train M D n) : Train M D n where
  tag v := p.tag + t.tag v
  idx i := (p.box i).idx.prod (t.idx i)
  car i j := boost ((p.box i).term j.1) (t.car i j.2)

private lemma boost_rows {G : Type} [AddCommGroup G] {N C : Ac.{0}} [Tensor N] {R : Graded N G}
    {F : AF N C} {A : Active F} {p q : Pkt N G} (r : Pkt N G)
    (e : p.idx → q.idx) (f : ∀ i, Ent R A (p.term i) (q.term (e i))) :
    ((Mat.rows (p := p) (q := q) e f).wl r) =
      Mat.rows (p := r.mul p) (q := r.mul q) (fun i => (i.1, e i.2)) (fun i => (f i.2).wl (r.term i.1)) := by
  apply Mat.ext
  rintro ⟨k, i⟩ ⟨l, j⟩
  by_cases h : k = l
  · subst l
    rw [Mat.wl_same]
    by_cases g : e i = j
    · subst j
      rw [Mat.rows_same, Mat.rows_same]
    · rw [Mat.rows_ne _ _ g, Mat.rows_ne _ _ (fun p => g (congrArg Prod.snd p)), Ent.wl_zero]
  · rw [Mat.wl_ne, Mat.rows_ne _ _ (fun p => h (congrArg Prod.fst p))]
    exact h

lemma board_wl (p : Sheet M.N D) (t : Train M D n) :
    (t.wl p).board = t.board.wl p := by
  refine congrArg (@Board.mk _ M D n _) ?_
  funext v u h i k
  exact (boost_rows (p := (t.board.obj v).box i) (q := (t.board.obj u).box i)
    (p.box i) id (fun j => (t.car i j).walk k h)).symm

@[instance_reducible]
def convoy (c : Convoy M D n) : Train M D n where
  tag v := c.base.tag + level v • c.fee
  idx i := (c.base.box i).idx
  car i j := boost ((c.base.box i).term j) (c.hop i j)

lemma board_convoy (c : Convoy M D n) : (convoy c).board = c.board := rfl

lemma launch (l : Launch M D) :
    (single (fun v => level v • l.fee) l.q).board = l.board := by
  refine congrArg (@Board.mk _ M D l.n _) ?_
  funext v u h i k
  funext j j'
  have e : j = j' := by rfl
  subst j'
  exact onlyAt_same _ _

lemma launch_band (l : Launch M D) (d : D) :
    (single (fun v => (l.band d).obj v |>.tag) (band l.q)).board = l.band d := by
  refine congrArg (@Board.mk _ M D _ _) ?_
  funext v u h i k
  funext j j'
  have e : j = j' := by rfl
  subst j'
  exact onlyAt_same _ _

lemma relief (d : Fin n → D) :
    (single (fun v => .pure (wane d v)) (levelMotion M n)).board = reliefBoard M d := by
  rfl

end Train
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
