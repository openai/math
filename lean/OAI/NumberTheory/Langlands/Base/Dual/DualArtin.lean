module

public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.SectorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalMatches
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalShift

/-!
# Agreement of Artin colors on dual arithmetic bases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Base.Dual

open ArithmeticIntersections Arith

variable {B E : Base} [B.Regular] [E.Regular]
  [B.R.Grouping] [E.R.Grouping] [B.R.GroupingEval] [E.R.GroupingEval]
  {r : Reversal B.R E.R} (h : B.Dual E r)
  {p : Nat.Primes} {e : (B.prime p).Eval} {f : (E.prime p).Eval}

theorem sector (hm : (h.prime p).Matches e f) (F : LField) :
    B.sector p e F = E.sector p f F := by
  let v := B.sector p e F
  have sub := E.subsector_prime (B.p_sector p e F)
  let u := B.place F (.finite v)
  let X := u.window 0 1
  have hx : 0 < f.len (r.tor X) := (hm.len X).symm ▸ B.picks_sector p e F
  refine (E.sector_eq_iff.mpr ?_).symm
  by_contra hn
  exact hx.ne' (sub.eval.len_eq_zero hn (((h.place F _).local_tor X).mpr (u.isLocal_window ..)))

theorem artin_matches (hm : (h.prime p).Matches e f) (F : GField) :
    (B.artin F).h p e = (E.artin F).h p f := by
  rw [B.artin_h, E.artin_h, h.sector hm]

end OAI.NumberTheory.Langlands.Base.Dual
