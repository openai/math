module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Paid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Within.Distance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterSample
public import OAI.NumberTheory.Langlands.Bind
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric

/-!
# Lattice cost certificates
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
@[expose] public section
open FundamentalCurve Trop
open scoped Ac

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]
variable {R : Arith} {s : k →+* R.k} {X : R.G}

/-- Matching certificate for a system ratio and a generic unit.
The action need not mention the unit, so the certificate makes sense
even if the unit will only be representable after localization.
Parameters: cost to reach the starting lattice, budget for the discrepancy. -/
def Match (ℓ : TorsionLength R) (F : Form X)
    (ρ : B →ₐ[k] R.End s X) (U V : System k B) (i : IsoA X X) (c b : ℝ) : Prop :=
  ∃ L M N, F.Paid ρ U L M ∧ F.Paid ρ V L N ∧
    ℓ.Within L F (.refl _) c ∧ ℓ.Within N M i b

variable {ℓ : TorsionLength R} {F : Form X} {ρ : B →ₐ[k] R.End s X}
variable {U V : System k B} {i : IsoA X X} {c c' b b' : ℝ}

lemma Match.mono (h : ℓ.Match F ρ U V i c b) (hc : c ≤ c') (hb : b ≤ b') :
    ℓ.Match F ρ U V i c' b' := by
  obtain ⟨L,M,N,hm,hn,hl,hi⟩ := h
  exact ⟨L,M,N,hm,hn,hl.mono hc,hi.mono hb⟩

lemma Match.map [(F.meter s).Regular] [(F.meter s).Carries (F.meter s).height]
    {C : Type} [CommRing C] [Algebra k C] {σ : C →ₐ[k] R.End s X}
    (h : ℓ.Match F ρ U V i c b) (f : B →ₐ[k] C)
    (hσ : (Reading.fixed σ).OK (F.meter s)) (he : ∀ x, σ (f x) = ρ x) :
    ℓ.Match F σ (U.map f) (V.map f) i c b := by
  obtain ⟨L,M,N,hm,hn,hl,hi⟩ := h
  exact ⟨L,M,N,hm.map f hσ he,hn.map f hσ he,hl,hi⟩

lemma Match.one {L : Form X} (hL : ℓ.Within L F (.refl _) c)
    (hi : ℓ.Within L L i b) :
    ℓ.Match F ρ 1 1 i c b := by
  have e : edist L F < ⊤ := by rw [Form.edist_lt_top]; exact hL.finite
  exact ⟨L,L,L,.refl e,.refl e,hL,hi⟩

/-- Budget principle for ultra-prices of absolute discrepancies. -/
def BudgetLaw (ℓ : TorsionLength R) (s : k →+* R.k) : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra k B]
    {X} {F : Form X} {r : Reading k (R.End s X) B}
    {u : Bˣ} {U V : System k B} {c b : ℝ},
    r.OK (F.meter s) →
    (∀ n, ℓ.Match F (r.eval n) U V (KEnd.isoOf (r.eval n) u)
      (c * r.weight n) (b * r.weight n)) →
    r.beta (F.fee s ℓ) |U.term - V.term - prin k u| ≤ b

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
