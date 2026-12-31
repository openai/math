module

public import OAI.NumberTheory.Langlands.SectorAPI
public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalShift

/-!
# Agreement of sectors via evaluation matches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open ArithmeticIntersections Arith

section
variable {B E : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
  [E.Regular] [E.R.Grouping] [E.R.GroupingEval]
variable {r : Reversal B.R E.R} {p : Nat.Primes}

theorem sector_match (h : B.Dual E r) {e f} (m : (h.prime p).Matches e f)
    (F : LField) : B.sector p e F = E.sector p f F := by
  let v := B.sector p e F
  symm
  rw [E.sector_eq_iff]
  by_contra hn
  let t := B.place F (.finite v)
  have hp : 0 < e.len (t.window 0 1) := B.picks_sector p e F
  have hl := ((h.place F (.finite v)).local_tor _).mpr (t.isLocal_window 0 1)
  rw [← m.len, (E.subsector_prime (B.p_sector p e F)).eval.len_eq_zero hn hl] at hp
  exact hp.false

end

/-- In particular finite-prime evaluations are identified by matching, preserving
sectors at every field. -/
theorem sectors [HaveGroupingKit] [EvalSimplex] {B E : Base} [B.Valid] [E.Valid]
    {r : Reversal B.R E.R} (h : B.Dual E r) (p) :
    ∃ φ : (B.prime p).Eval ≃ₜ (E.prime p).Eval,
      (∀ e f, (h.prime p).Matches e f ↔ φ e = f) ∧
      ∀ e F, B.sector p e F = E.sector p (φ e) F :=
  ⟨(h.prime p).evalHomeo, fun _ _ => (h.prime p).matches_iff,
    fun _ => sector_match h ((h.prime p).matches_eval _)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
