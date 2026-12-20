module

public import OAI.NumberTheory.RankCircuits.Analytic.PNT

/-! Basic log-prime conventions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology

namespace OAI.NumberTheory.BSD

export RankCircuits.PNT (logp logp_pos primesLE mem_primesLE primesOC mem_primesOC)

theorem exp_logp (p : Nat.Primes) : Real.exp (logp p) = p.val :=
  Real.exp_log (by exact_mod_cast p.property.pos)

def primeMass (p : Nat.Primes) : ℝ := logp p / p.val

theorem primeMass_pos (p : Nat.Primes) : 0 < primeMass p :=
  div_pos (logp_pos _) (by exact_mod_cast p.property.pos)

end OAI.NumberTheory.BSD
