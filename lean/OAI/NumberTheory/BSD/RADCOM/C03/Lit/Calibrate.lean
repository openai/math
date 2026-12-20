module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Prim
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Lit
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zone

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

class CalibrateLit : Prop where
  run {W : Coh} [W.Strict] {F : NF} (P : W.Prim F) : P.Ready →
    ∃ L : W.Lit F, ∀ {p : Nat.Primes} (v : Abs (some p)) (q : W.Place),
      P.Calibrated v q → ∀ t : ℝ, L.line (t • (v.restr F).zone.bill) = q.line t

end OAI.NumberTheory.BSD.RADCOM.Coh
