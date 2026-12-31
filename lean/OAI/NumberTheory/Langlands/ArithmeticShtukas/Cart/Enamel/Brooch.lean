module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Pearl
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Gilt
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Panel.Traffic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! # Matching from capsules -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT
open scoped Ac

variable {I : Type} {B : Bench} {B' : I → Bench}
variable {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}

namespace Enamel

open Supply Panel Stamping

variable {E : Enamel R R'}

section auto

variable {A D W : Tokens} {X Y : B.N} {X' Y' : ∀ i, (B' i).N}

def Turns (x : E.Cross X X') (f : Mor X (R.v (deg A) ⊗ₒ X))
    (f' : ∀ i, Mor (X' i) ((R' i).v (deg A) ⊗ₒ X' i)) : Prop :=
  E.Mate x x (auto f) (fun i => auto (f' i))

lemma Turns.zero (x : E.Cross X X') :
    Turns (A := A) x 0 (fun _ => 0) := by
  simp only [Turns, auto, Mor.zero_seq, AF.map_zero]
  exact E.zero ..

lemma Turns.still (x : E.Cross X X') :
    Turns x (still R X) (fun i => still (R' i) (X' i)) := by
  simp only [Turns, auto_still]
  exact (E.id x).regrade _

lemma MoverMate.arrow {v : R.Mover A} {v' : ∀ i, (R' i).Mover A}
    (h : E.MoverMate v v') (b : Bool) :
    Turns h.cross (arrow v b) (fun i => arrow (v' i) b) := by
  cases b
  · exact Turns.still h.cross
  · exact h.mate

private lemma wrap_void (h : deg A + deg D ≠ deg W)
    (f : Mor X (R.v (deg A) ⊗ₒ X)) (g : Mor Y (R.v (deg D) ⊗ₒ Y)) :
    wrap f g W = 0 := by
  simp [wrap, Palet.swim, Palet.plug, Graded.book, h]

lemma Turns.wrap {x : E.Cross X X'} {y : E.Cross Y Y'} {f f' g g'}
    (hf : Turns (A := A) x f f') (hg : Turns (A := D) y g g') (W) :
    Turns (E.tensor x y) (wrap f g W) (fun i => wrap (f' i) (g' i) W) := by
  by_cases h : deg A + deg D = deg W
  · simp only [Turns, auto_wrap _ _ h]
    exact E.thenTo h (E.whiskR y hf) (E.whiskL x hg)
  · simp only [wrap_void h]
    exact .zero _

end auto

variable {n : ℕ} {β : Type}

structure Film (E : Enamel R R') (c : Capsule R n β) where
  spark (i : I) (j) : β → (R' i).Mover (c.word j)
  aux : ∀ i, (B' i).N
  sparkMate j d : E.MoverMate (c.spark j d) (fun i => spark i j d)
  cross : E.Cross c.aux aux

namespace Film

variable {c : Capsule R n β} (φ : E.Film c)

@[instance_reducible]
def right (i : I) : Capsule (R' i) n β :=
  ⟨c.k, c.foot, c.word, φ.spark i, c.anchor, φ.aux i⟩

lemma ped (xs) :
    E.Cross (c.panel.ped xs) (fun i => (φ.right i).panel.ped xs) := by
  induction xs with
  | nil => exact E.unit
  | cons a _ ih => exact E.tensor ih (φ.sparkMate a.1 a.2).cross

lemma drive (d w xs A) : Turns (φ.ped xs) (c.panel.drive d w xs A)
    (fun i => (φ.right i).panel.drive d w xs A) := by
  induction xs generalizing A with
  | nil =>
    simp only [Panel.drive]
    by_cases h : A = ∅
    · subst A
      simp only
      exact Turns.still E.unit
    · simp only [dite_eq_right h]
      exact .zero _
  | cons a xs ih =>
    simp only [Panel.drive]
    exact (ih (c.panel.bag (keys xs d w))).wrap
      ((φ.sparkMate a.1 a.2).arrow (lit d w a)) _

lemma frame [Finite β] (d : β) :
    E.GridMate (c.frame d) (fun i => (φ.right i).frame d) :=
  .mk {
    k := c.k
    rack := {
      ped := _
      ped' := _
      pedCross := φ.ped _
      word := c.word
      grab := c.panel.grab d
      grab' i := (φ.right i).panel.grab d
      grabRel w := φ.drive d w _ _
    }
    anchor := c.anchor
    aux := c.aux
    aux' := φ.aux
    auxCross := φ.cross
  }

end Film

end Enamel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
