module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Erasing a spectator

A deletion operation via midpoint iteration (cf. Paper 4,
`arithmetic-heat`, heat:drop). Only uses pointed tensor and CAT structure;
compatible with further tensorings and relabelings, scalar-compatible
in generic geometries. The midpoint formulation also lets us see that
erasure preserves joint-preserved inequalities such as the energy budget.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab Filter
open scoped Topology

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

namespace Erase

/-- Label of `2^n` copies. -/
def copies (B : Lab K) : ℕ → Lab K
  | 0 => B
  | n+1 => (copies B n).prod (copies B n)

/-- One step of midpoint iteration. -/
def step (x : State G (A.prod B)) : State G (A.prod (B.prod B)) :=
  let l := push (.assoc A B B) (x ⊗ₑ 0)
  interp l (push ((Gate.refl A).prod (.swap B B)) l) (1 / 2)

/-- Iterate, with a binary tree of copies. -/
def iter (x : State G (A.prod B)) : (n : ℕ) → State G (A.prod (copies B n))
  | 0 => x
  | n+1 => step (iter x n)

end Erase

/-- Erase the second register. The first register converges (in a split geometry)
to a limit while all copies of the second register asymptotically decouple
and become cold. -/
def erase (x : State G (A.prod B)) : State G A :=
  Classical.epsilon fun y => Tendsto (fun n => dist (Erase.iter x n) (y ⊗ₑ 0)) atTop (𝓝 0)

end OAI.NumberTheory.Langlands.EN
