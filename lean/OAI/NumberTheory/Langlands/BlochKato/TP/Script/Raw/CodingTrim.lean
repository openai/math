module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.CodingHuge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Trim
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Padding trim in a coded grid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Filter
open scoped Ac

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable [Serre.Available.{0}] {U : UFrame I}
variable {P : Type}

namespace Raw

local notation "P₀" => U.ranked C
local notation "P∞" => U.huge (ULPlan.weight (U.ranked C))

namespace Coding

variable [SemilatticeSup P] [Nonempty P]
variable {a : ∀ i, Raw (C i) P} {g : Grid (U.ranked C).cat P}
variable (c : Coding a g)

theorem ambient_sb (p : P) :
    (elen (P∞).cat).sb (c.ambient.w p) =
      ENNReal.ofReal (len _ (g.obj p)) := by
  calc
    _ = elen (P∞).cat ((P₀).up (g.obj p)) :=
      (elen _).rk_monic (c.ambient.monic p)
    _ = elen (P₀).cat (g.obj p) := (P₀).elen_up _
    _ = _ := ((P₀).ofReal_len _).symm

include c in
theorem trim [Add P] (pad : ℕ → P) (v : P → ℝ)
    (h : ∀ u p n, u + p ≤ u + pad n + p)
    (hv : ∀ u p, Tendsto (fun n => v (u + pad n + p)) atTop (nhds (v (u + p))))
    (hlen : ∀ p, len _ (g.obj p) = v p) :
    Trim (huge U a).w pad := by
  rw [← c.ambient_w]
  refine trim_of_length _ _ v (fun u p n => c.ambient.mono (h u p n)) hv (fun p => ?_)
  rw [c.ambient_sb, hlen]

end Coding
end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
