module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdinaryMark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Install

/-! # Activation and Jensen marking on a portable physical system -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct
open Arith Meters Digit
variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower}
    {P : Portable B T} (h : P.Correct) (w : PosReal)
include h

lemma register [ShellAPI] {p : Nat.Primes}
    {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
    (hV : S.Domain V)
    {D : ALab finiteKit} [PPower p D] {u : Tilt p (Cp p) → DShell p D}
    (hu : MovesOn S V u) :
    Marking.Registers P.marking S V
      (fun z => (P.states w p).rep ((P.model w p).read D (u z))) := by
  have e y : (P.states w p).rep ((P.model w p).read D y) =
      (P.run w).sample (p := p) ⟨D,y⟩ := h.rep_sample w p _
  simp only [e]
  exact (Selection.Run.register (h.fired w) (h.correct w) (Set.mem_univ p)
    (Physical.stencil_valid T) hV (Physical.Motion.mk D u hu)).mono
      (le_iSup (fun w => (P.run w).mark Physical.stencil) w p)

lemma eval_read {p : Nat.Primes} (ω : (B.prime p).Eval) (D u) :
    (B.prime p).sections.rep ((P.states w p).rep ((P.model w p).read D u)) ω =
      (P.states w p).image ω ((P.modelAt w ω).read D u) :=
  (h.states w p).eval ω _ (h.reg_sample w p _)

lemma activates (p) : (P.model w p).Activates :=
  Physical.activates (h.act_good w p) (h.loc_rate w p)

lemma activates_at [EvalRank] {p} (ω : (B.prime p).Eval) : (P.modelAt w ω).Activates :=
  Physical.activates (h.atEval_good w ω) (h.fiber_rate w ω)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct
