module

public import Mathlib.Data.Nat.Basic

/-!
# One-sorted search language

The language has constants, unary and binary function symbols and a unary
predicate. De Bruijn indices represent variables. A loose variable defaults
to the first constant.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch

inductive Tm
  | var (i : ℕ)
  | con (k : ℕ)
  | un (k : ℕ) (t : Tm)
  | bin (k : ℕ) (t u : Tm)

inductive Fm
  | eq (t u : Tm)
  | neg (φ : Fm)
  | conj (φ ψ : Fm)
  | all (φ : Fm)
  | truth (t : Tm)

structure World where
  D : Type
  con : ℕ → D
  un : ℕ → D → D
  bin : ℕ → D → D → D
  truth : D → Prop

def Tm.eval (t : Tm) (w : World) (e : List w.D) : w.D :=
  match t with
  | .var i => e[i]?.getD (w.con 0)
  | .con k => w.con k
  | .un k t => w.un k (t.eval w e)
  | .bin k t u => w.bin k (t.eval w e) (u.eval w e)

def Fm.eval (φ : Fm) (w : World) (e : List w.D) : Prop :=
  match φ with
  | .eq t u => t.eval w e = u.eval w e
  | .neg ψ => ¬ ψ.eval w e
  | .conj ψ χ => ψ.eval w e ∧ χ.eval w e
  | .all ψ => ∀ x, ψ.eval w (x :: e)
  | .truth t => w.truth (t.eval w e)

/-- Terms standing in for zero and successor in a validity problem. -/
structure Clock where
  z : Tm
  tick : Tm

def Clock.num (c : Clock) (w : World) : ℕ → w.D
  | 0 => c.z.eval w []
  | n + 1 => c.tick.eval w [c.num w n]

/-- Does the closed formula imply the query, with the specified pair
of numeral parameters? -/
def Valid (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) : Prop :=
  ∀ w : World, φ.eval w [] → ψ.eval w [c.num w p.1, c.num w p.2]

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
