module

public import OAI.NumberTheory.BSD.RADCOM.C07.C.Support.Defs

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

public class SupportTheory [EvalTheory] : Prop where
  rotations {W : Coh} [W.Here] {P : GoodSet} {tr : Nat.Primes → ℤ}
    {c : ℕ → PhaseRF W P ⊤ → Prop} (h : Tested tr c) :
    ∃ R : Rotation (W.evalBase P) ⊤, R.Trace tr ∧ ∀ {i F}, c i F → F.Transport R

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
