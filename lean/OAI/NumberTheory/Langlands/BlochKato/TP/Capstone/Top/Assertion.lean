module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Top.Backing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Permit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.Warranty
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.Tablet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Wire.Warranty
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation.Warranty
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.Locks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Width.RampaAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.Curtain.Play
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Glyph
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Genuine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Setup
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.FRep.Chi
public import OAI.NumberTheory.Langlands.FRep.DPlus
public import OAI.NumberTheory.Langlands.NormalizationAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Zoom

/-!
# Capstone (X, B restorations)

Verification perimeter. Read from bottom `Assertion`, whose witnesses
include sites carrying architectures for restriction/recovery and
other laws of equalizers for arbitrary coefficients, and aligned runs
exhibiting also rank, stable comparison and arithmetic projection on
the same equalizers in the matched case, with amplifiers.

This is on the *changed geometry*; not literal manuscript claims.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone

namespace Top
open _root_.Filter Studio Gait Scale

section
/-! ### Sites and scans -/

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.Wave K]

section
variable (R : Rates K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)

/-- Equalizers trialled with a given coefficient and punctures; all valid desks. -/
def Sweep {I : Type} [Fintype I] (S : Finset (Place ℚ)) (ρ : TimeGroup K → Matrix I I ℝ) :
    Prop :=
  let r : Echo.Radar K I := ⟨R,S,ρ⟩
  (window S).Nonempty ∧
  (∀ d : Desk K, d.Plays D S →
    Equation.Warranty D r d ∧ X.Recovery (d.orchestra B T r) ∧
      X.Locks (d.orchestra B T r) d.width) ∧
  Width.Law B T S r ∧
  Pendulum.Curtain B T r S


/-- Site credential, including sweeps at all real coefficients. -/
def Site : Prop :=
  Primer.Warranty D R ∧
  Wire.Warranty B T ∧
  (∀ {I : Type} [Fintype I] [DecidableEq I] (Y : K → Matrix I I ℝ), Action Y →
     (∀ᶠ S in atTop, Permit Y S) ∧ (∀ S, Permit Y S → Sweep R B T S (withTime Y))) ∧
  (∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (Y : K → Matrix I I ℝ) (Z : K → Matrix J J ℝ),
     Action Y → Action Z → ∀ S, Permit Y S → Permit Z S →
       MX.Conduct B T R S (withTime Y) (withTime Z)) ∧
  Backing R dye

/-! ### Matched trials -/

variable {p : ℕ} [Fact p.Prime]

/-- Matched trial. Axes `A`; mode and pack; arithmetic test at representation `P`.
At the baseline desk. Scales `T`, `Ω`.
-/
def Trial {Δ J : Type} [Fintype Δ] [DecidableEq Δ] [Fintype J] [DecidableEq J] {n : ℕ}
    [Epoch ()] (Ω : Zoom T.target)
    (m plus : ℕ)
    (XM : TimeGroup K → Matrix (Δ × Fin 2) (Δ × Fin 2) ℝ)
    (XP : TimeGroup K → Matrix (Δ × J) (Δ × J) ℝ)
    (P : AbsGal ℚ → Matrix (Δ × J) (Δ × J) ℤ_[p])
    (ins : Fin n → Matrix (Δ × J) (Δ × Fin 2) ℝ)
    (test : Fin n → Matrix (Δ × Fin 2) (Δ × J) ℝ)
    (S : Finset (Place ℚ)) (A : Finset ℕ) : Prop :=
  let r : Echo.Radar K (Δ × J) := ⟨R,S,XP⟩
  MX.Glyph B T Ω R S XM XP ins test m A ∧
    Projection.Genuine (Primer.tablet D p) (T.zoom Ω) S P A (2*n*m) (2*n*plus)
      ((D.baseline S).moor B T r A Ω)

/-- Tests at this site for this mode/pack. -/
def Run {Δ J : Type} [Fintype Δ] [DecidableEq Δ] [Fintype J] [DecidableEq J] {n : ℕ}
    (m plus : ℕ)
    (Y : K → Matrix (Δ × Fin 2) (Δ × Fin 2) ℝ)
    (Z : K → Matrix (Δ × J) (Δ × J) ℝ)
    (P : AbsGal ℚ → Matrix (Δ × J) (Δ × J) ℤ_[p])
    (ins : Fin n → Matrix (Δ × J) (Δ × Fin 2) ℝ)
    (test : Fin n → Matrix (Δ × Fin 2) (Δ × J) ℝ) : Prop :=
  ∀ [Epoch ()], Nonempty (Zoom T.target) ∧ ∀ Ω : Zoom T.target,
    ∀ᶠ S in atTop,
      Permit Y S ∧ Permit Z S ∧
      ∀ A : Finset ℕ, A.card = 4 → (∀ x ∈ A, D.b x = 1) →
        Trial R B T Ω m plus (withTime Y) (withTime Z) P ins test S A

end

variable [PeriodRings] [LocalWDData]

/-- Matching the given simple arithmetic trial to the archimedean mode/pack. -/
def Aligned (R : Rates K) {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    (V : FRep (QpBar p) (AbsGal ℚ)) : Prop :=
  ∃ (Δ J : Type) (_ : Fintype Δ) (_ : DecidableEq Δ) (_ : Fintype J) (_ : DecidableEq J)
    (n m : ℕ)
    (U : K → Matrix Δ Δ ℂ)
    (Y : K → Matrix (Δ × Fin 2) (Δ × Fin 2) ℝ)
    (Z : K → Matrix (Δ × J) (Δ × J) ℝ)
    (P : AbsGal ℚ → Matrix (Δ × J) (Δ × J) ℤ_[p])
    (ins : Fin n → Matrix (Δ × J) (Δ × Fin 2) ℝ)
    (test : Fin n → Matrix (Δ × Fin 2) (Δ × J) ℝ),
    V.ordL ι ∅ = m ∧ V.hSelmer ∅ = m ∧
    Setup ι V U Y Z P ins test ∧ Action Y ∧ Action Z ∧
    ∃ (D : Cadre K) (dye : D.Pigment) (B : Braid D dye),
      Nonempty (TanShift D.E) ∧ ∀ T : TanShift D.E,
        Site R B T ∧ Run R B T m V.dPlus Y Z P ins test

/-! ### The perimeter -/

variable (K)

def Claim : Prop :=
  ∃ R : Rates K,
    (∃ (D : Cadre K) (dye : D.Pigment) (B : Braid D dye),
      Nonempty (TanShift D.E) ∧ ∀ T : TanShift D.E, Site R B T) ∧
    ∀ (p : ℕ) [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (V : FRep (QpBar p) (AbsGal ℚ)),
      V.Geometric → V.Simple → V.HasWeight ι (-1) →
        Aligned R ι V

end

def Assertion [PeriodRings] [LocalWDData] : Prop :=
  ∃ (_ : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveContact) (_ : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.HavePrimeDistribution)
    (B : Base) (_ : B.Valid) (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) (_ : T.Valid),
    Claim T.K

end Top
end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone
