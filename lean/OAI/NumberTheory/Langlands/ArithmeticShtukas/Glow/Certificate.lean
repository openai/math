module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Pawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Satin
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Coupon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Spark
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lighter

/-!
# A stationary detection certificate

Priced before advancing into a firm joint placement or settlement.
At a given head and X pricing counter this supplies a sparking
test, with charge guaranteed by gold at the given layout and mask.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications Mandate Gold

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}
  (H : Head P) (L : Layout P) (Ω : Worth.Mask S) (X : H.D.Rig)

def Certificate (s : (H.counter false X).desk.Script) :=
  (∃ D ps tc, Satin (D := D) L ps tc) ∧
  ∃ e, Pawn H Ω X e ∧ Spark (H.counter false X) L.hx s e

open BoxOffice

noncomputable abbrev wax := P.s.q.dial H.neutral (P.side false) (P.t.sched.paint _)

variable {H L Ω X}

theorem certificate_of_honors {g : Slip H.D.A (wax H) X}
    {m c n a u pay t} (h : Honors m c n a u pay t g)
    (trade : m.Trade H.D.A c n) (valid : (wax H).Valid)
    (pos : ∀ i, 0 < L.hx i)
    {D ps tc} (satin : Satin (D := D) L ps tc)
    (pawn : Pawn H Ω X g.v) :
    Certificate H L Ω X g.s :=
  ⟨⟨_,_,_,satin⟩,_,pawn, spark_award a u _ h.valid h.star trade H.k.epoch.armed h.price valid pos⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
