module

public import OAI.NumberTheory.Langlands.BlochKato.TP.HopAPI

/-!
# Noncommutative polynomial used for Hop
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay

open Local
open scoped LiftChain
open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Venue p W} {S : Shader p ι} {I J : Gap p} {w : ℤ}


structure Ledger (ι R : Type) where
  P : Matrix ι ι R
  U : Matrix ι ι R
  B : R
  x : R
  y : R

namespace Ledger

variable {A : Type} [Ring A]

abbrev text (L : Matrix ι ι ℤ) : Matrix ι ι R := L.map (Int.castRingHom _)

def page (u : Ledger ι R) (L : Matrix ι ι ℤ) := u.P * (text L : Matrix ι ι R) * u.U
def due (u : Ledger ι R) := u.B * u.x
def amount (u : Ledger ι R) (L) (i j) := u.page L i j * u.y

structure Sync (u : Ledger ι R) (v : Ledger ι A) (s : R → A → Prop) : Prop where
  int (n : ℤ) : s n n
  add {x y z w} : s x z → s y w → s (x+y) (z+w)
  mul {x y z w} : s x z → s y w → s (x*y) (z*w)
  P (i j) : s (u.P i j) (v.P i j)
  U (i j) : s (u.U i j) (v.U i j)
  B : s u.B v.B
  x : s u.x v.x
  y : s u.y v.y

namespace Sync

variable {u : Ledger ι R} {v : Ledger ι A} {s : R → A → Prop}
    (g : Sync u v s)
include g

omit [Fintype ι] [DecidableEq ι] in
lemma due : s u.due v.due := g.mul g.B g.x

omit [Fintype ι] in
lemma sum {x : ι → R} {y : ι → A} (h : ∀ i, s (x i) (y i)) (T : Finset ι) :
    s (∑ i ∈ T, x i) (∑ i ∈ T, y i) := by
  induction T using Finset.induction with
  | empty => simpa using g.int 0
  | @insert i T hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact g.add (h i) ih

lemma amount (L) (i j) : s (u.amount L i j) (v.amount L i j) := by
  refine g.mul ?_ g.y
  simp only [page,Matrix.mul_apply]
  exact g.sum (fun _ => g.mul (g.sum (fun _ => g.mul (g.P ..) (g.int _)) _) (g.U ..)) _

end Sync
end Ledger
end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
