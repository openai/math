module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Gate
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-!
# Charging a tape test at many places

Packaging the charge inequality across primes when local gates all pass.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here]

/-- Single-prime invoice: test source X, target Y; U = survivors X ∩ comap Y. -/
def Invoice (S T : W.C.Ob) (f : W.C.Back.Arr) (X Y U : W.G.Back.Cut)
    (p : Nat.Primes) (z : ℝ) : Prop :=
  ∃ d G, 0 ≤ d ∧
    G ≤ (W.place p).bar d S X ∧
    ((W.place p).bredArr d f).map G ≤ (W.place p).bar d T Y ∧
    z ≤ W.bmass.gap G ((W.place p).bar d S U)

namespace Invoice

variable [BackAPI] [BackLocal]
  {S T : W.C.Ob} {f : W.C.Back.Arr} {X Y U : W.G.Back.Cut}

lemma full (x : W.Regular S X) (u : W.Regular S U)
    {p : Nat.Primes} {d : ℝ} (hd : 0 ≤ d)
    (pass : ((W.place p).bredArr d f).map ((W.place p).bar d S X) ≤
      (W.place p).bar d T Y) :
    Invoice S T f X Y U p (d * (len X - len U)) := by
  refine ⟨_,_,hd,le_rfl,pass,?_⟩
  rw [mul_sub, ←(normal p).bmass_bar hd x.toBHost,
    ←(normal p).bmass_bar hd u.toBHost]
  exact ((W.place p).strict_bred hd S).sub_le_gap _ (by wt)

lemma pay (hf : f :ₒ S.back ⟶ T.back) (x : W.Regular S X) (y : W.Regular T Y)
    (n : W.Neutral T) (eu : U = X ⊓ (W.Harr f).comap Y)
    {P : Finset Nat.Primes} {z : Nat.Primes → ℝ}
    (charge : ∀ p ∈ P, Invoice S T f X Y U p (z p)) :
    ∑ p ∈ P, z p ≤ W.cost S X - W.cost S U + W.cost T Y := by
  subst U
  unfold Invoice at charge
  choose! d G hd hg hm hz using charge
  apply le_trans _ (sub_le_self _
    ((y.sup (x.map n.bundle hf)).cost_nonneg n))
  apply le_trans _ (x.charge_many y hf P (fun p => W.place p)
    (fun _ _ _ _ h => W.coprime (by simpa using h)) d hd G hg)
  exact Finset.sum_le_sum (fun p hp => by
    rw [W.bmass.gap_of_le (hm p hp), sub_zero]
    exact hz p hp)

end Invoice
end OAI.NumberTheory.BSD.RADCOM.C14.Drum
