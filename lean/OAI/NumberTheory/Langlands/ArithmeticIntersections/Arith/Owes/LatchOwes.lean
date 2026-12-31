module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Latch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes.OwesBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Debt of a three-way constraint
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes

open scoped Ac

variable {R : Arith} {X Y Z : R.C} {ν a b c : ℝ}

theorem of_push {U : Sb X} {L : Sb Y} {f : Mor X Y}
    (h : R.Owes ν (f.push U) L c) : R.Owes ν U (f.pull L) c := by
  obtain ⟨V, hv, hl, hc⟩ := h
  refine ⟨U ⊓ f.pull V, inf_le_left, inf_le_right.trans (f.pull_mono hl), ?_⟩
  have e : f.push (U ⊓ f.pull V) = V := by
    rw [Mor.push_inf_pull, inf_eq_right.mpr hv]
  rwa [← e, R.chi_push, R.chi_push, inf_assoc,
    inf_eq_right.mpr (f.ker_le_pull V), sub_sub_sub_cancel_right] at hc

theorem both {U L L' : Sb X} (h : R.Owes ν U L a) (g : R.Owes ν U L' b)
    (hν : 0 ≤ ν) (hu : NeutralObj U.obj) : R.Owes ν U (L ⊓ L') (a + b) :=
  inf_idem U ▸ h.inf g hν (by simpa)

theorem latch {D : Sb (bip X Y)} {m : Mor (bip X Y) Z}
    {U : Sb X} {V : Sb Y} {W : Sb Z}
    (h : R.Owes ν (bip.fst.push D) U a)
    (k : R.Owes ν (bip.snd.push D) V b)
    (g : R.Owes ν (m.push D) W c)
    (hν : 0 ≤ ν) (hd : NeutralObj D.obj) :
    R.Owes ν D (latch m U V W) (a + b + c) :=
  (h.of_push.both k.of_push hν hd).both g.of_push hν hd

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes
