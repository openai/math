module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.PairedSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling.Radius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs

/-!
# Thin interface for the disk calculation
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

open Local Filling P3.Paired

variable [HasLimitsOfShape ℕᵒᵖ C] {p : Nat.Primes}

namespace Stock

variable {H H' : C}
/-- Blockwise estimate on the perturbation: integral at compact depths,
and expands from any relative depth with a possible loss. We leave
a little room for the conversion between actual and series depths. -/
structure Gush (A : Slot p H) (A' : Slot p H') (c d e : ℝ) (f : H ⟶ H') : Prop where
  small : e ≤ 1
  compact : MapsTo f (A.U c 0) (A'.U d 0)
  expands (t) (ht : 0 ≤ t) :
    MapsTo f (A.U c t) (A'.U d (1200 * t + 2 + e))

end Stock

variable {H : Pair C ℤ}

/-- Inputs: the lanes in series coordinates (dependence on cutoff
included), bound on height, and control on the perturbation. -/
structure Plan (r : Radius p) (j : ℕ) (A : PairedSlot p H) where
  film (i) : (A.lane i).Film
  tall (i) : (A.lane i).height ≤ r.q
  e : ℤ → ℝ
  poly : Bound.Poly (↑) e
  gush (n : ℕ) (t : Tag) (i : ℤ) :
    Stock.Gush (A.lane i) (A.lane (t.dst i)) (r.high n) (r.high (n + j)) (e i)
      ((H.blocks - Blocks.basic H.R).get t i)

namespace Plan

variable {r : Radius p} {j : ℕ} {A : PairedSlot p H} (P : Plan r j A)

include P in
lemma takes (n) : A.Takes (r.high n) (r.high (n + j)) 0 0 :=
  fun t i => (P.gush n t i).compact

include P

lemma pass (n) : Pass H.blocks (A.U (r.high n) 0) (A.U (r.high (n + j)) 0) :=
  (P.takes n).unperturbed (r.high_mono (by omega)) le_rfl

lemma move (n i) : MapsTo (H.complex.d i (i + 1))
    ((A.term i).U (r.high n) 0) ((A.term (i + 1)).U (r.high (n + j)) 0) :=
  (P.takes n).d (r.high_mono (by omega)) le_rfl ..

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
