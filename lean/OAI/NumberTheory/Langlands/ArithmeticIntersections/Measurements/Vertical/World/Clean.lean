module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Printed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldCost

/-!
# Respecting finite specification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

namespace World

variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {S : D.Basket}

def Clean (w : World D) : Prop :=
  ∀ᶠ n in D.U, Printed (D.c n) (w.k n)

/-- Relation used to ensure that transactions can use printed kits if starting there. -/
def Prints (w v : World D) : Prop := w.Clean → v.Clean

lemma Prints.trans (h : u.Prints v) (k : v.Prints w) : u.Prints w :=
  fun x => k (h x)

lemma prints_add (hp : ∀ᶠ n in D.U, Program (D.c n) (w.k n) (S n))
    {hs : w.Legal S} :
    w.Prints (w.add S hs) := by
  intro h
  filter_upwards [h,hp] with n hn hp using hn.add hp

lemma diag_clean {v : ℕ → World D} (h : ∀ᶠ i in atTop, (v i).Clean) :
    ∀ᶠ g in D.diagonal, (diag g v).Clean := by
  unfold Clean at *
  filter_upwards [eventually_slow h,diag_k v] with g hg he
  rw [he]; exact hg

lemma diag_prints {v : ℕ → World D} (h : ∀ i, w.Prints (v i)) :
    ∀ᶠ g in D.diagonal, w.Prints (diag g v) := by
  by_cases h0 : w.Clean
  · exact (diag_clean (.of_forall fun i => h i h0)).mono fun _ g _ => g
  · exact .of_forall fun _ e => (h0 e).elim
end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
