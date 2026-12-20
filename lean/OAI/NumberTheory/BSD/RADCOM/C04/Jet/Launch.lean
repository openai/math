module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Tuner
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Charts
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Prices
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Price
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules

/-!
# Specifications for search on a first page
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Find

variable {T : First} {E : Curve} {g : ℕ}

/-- Normalization of an initial page for search. -/
structure Page.Initial (p : Page T E (Fin g)) (W R : ℝ) (k : ℕ) : Prop where
  valid : p.Valid
  span (i) : p.span i = R
  rho : p.rho = W⁻¹
  field : T.K = E.packetField k
  pos : 0 < R
  width : 0 < W

lemma Page.Initial.sub {p : Page T E (Fin g)} {W R : ℝ} {k : ℕ}
    (h : p.Initial W R k) : E.packetField k ≤ T.big :=
  h.field.symm.le.trans T.le

/-- Charts and prices on initial pages. -/
class LaunchAPI : Prop where
  charts {T : First} [T.Valid] {E : Curve} {g : ℕ} {p : Page T E (Fin g)}
      {W R : ℝ} {k : ℕ} (h : p.Initial W R k) :
    ∃ U, Charts (p.tuner W R) U R W k
  prices (E : Curve) (C₀ : ℝ) :
    ∃ C > 0, ∀ {T : First} [T.Valid] (_ : T.Price C₀)
      {g : ℕ} {p : Page T E (Fin g)} {W R : ℝ} {k : ℕ} (h : p.Initial W R k),
      Prices (p.A W) (p.tuner W R) R W C k h.sub

end OAI.NumberTheory.BSD.RADCOM.Jet
