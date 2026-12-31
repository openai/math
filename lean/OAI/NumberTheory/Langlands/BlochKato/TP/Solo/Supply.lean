module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Graft
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Model
public import OAI.NumberTheory.Langlands.BlochKato.TP.Squadron
public import OAI.NumberTheory.Langlands.BlochKato.TP.PortSplit

/-!
# The two-rotor package

For V in a squadron, here is the interface to request the broad-support
wind data and simultaneously much tighter support for testing the single
coefficient. The solo rotor has archimedean multiplicity n complex
and local field degree twice n. It is coupled to the broad rotor by a
`Graft`. Both rotors act on two indices (the catalyst and the packing
index); packing has been arranged to achieve both parts of the graft.

This concerns just rotors; doesn't arrange Cargo, Lie level, etc.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open FRep Wind Filter Module

/-- Data in response to the Supply request. -/
def TwoRotors [LocalWDData]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    (H : HilbRep (TimeGroup K))
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (V : FRep (QpBar p) (AbsGal ℚ)) : Prop :=
  ∃ (D I : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
    (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
    (n : ℕ) (_ : NeZero n)
    (U : K → Matrix D D ℂ) (a : Basis (Fin (2 * n)) ℝ (Fin n → ℂ))
    (R : Rotor K p (D × Fin (2 * n))) (h : R.Sound)
    (R' : Rotor K p (D × I))
    (bad : Finset Nat.Primes) (r : ℕ),
    Fintype.card D = V.dim ∧
    Bright H U (V.ordL ι ∅).toNat ∧
    (∀ᶠ q in cofinite, Squadron.ActiveTrace ι V U q) ∧
    (∀ k, R.U k = Pack.mat a (fun _ => U k)) ∧
    Model V (pRep h.gal) (2 * n) ∧
    R.rate = 1/2 ∧ R.Awake ∧
    ⟨p, Fact.out⟩ ∈ bad ∧
    (∀ q ∉ bad, R.Unram (place q)) ∧
    R'.Sound ∧ R'.rate = 1/2 ∧ R'.Awake ∧
    (∀ q ∉ bad, R'.Unram (place q)) ∧
    (∀ l, R'.Lesser l → ∀ m ≥ r, ∃ W : Wind I, W.Blow (R'.twist m) l bad) ∧
    ∃ x π, Graft R R' x π

def Supply [PeriodRings] [LocalWDData] : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    {H : HilbRep (TimeGroup K)}, Active H →
    ∀ {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (V : FRep (QpBar p) (AbsGal ℚ)),
      V.Geometric →
      (∃ (E S D : Type) (_ : Field E) (_ : NumberField E)
        (_ : Fintype S) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
        (σ : S ≃ (E →ₐ[ℚ] QpBar p))
        (A : S → AbsGal ℚ →* Matrix D D (QpBar p)) (s : S),
        Squadron ι σ A ∧ V.Iso (ofMatrix (A s))) →
      TwoRotors H ι V

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
