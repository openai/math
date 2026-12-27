module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl.Furl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl.FurlFlag

/-! # Letter flags and leg degrees -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl

/-- Upper triangularization of a letter lattice mod p with diagonal
mass bounds and prescribed total. -/
lemma exists_flag (a : Letter) (p : Nat.Primes) (c : ℝ) [LinearOrder a.ι] :
    ∃ h, Flag a p c (· < ·) h := by
  exact Impl.exists_flag a p c

lemma degree_leg (p : Nat.Primes) (l : Leg) :
    degree p (Leg.xiL p 1 l).val = Leg.charge l := by
  exact Impl.degree_leg p l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl
