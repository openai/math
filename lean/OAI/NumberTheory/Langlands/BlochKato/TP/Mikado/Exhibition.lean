module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Shown
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Regalia
public import OAI.NumberTheory.Langlands.BlochKato.TP.EuchreBound

/-!
# Supplementary canonical comparison

An outcome after Triumph, with arithmetic-side hypotheses satisfied in intended
applications. Further `eventually` clauses as in Triumph. See `Shown`, `Screen`,
`School.Conclusion`.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Crown Studio CMP _root_.Filter Duality

section

variable [PeriodRings]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d}
  {A : Aura K} {e : Court A.S} {S : Finset VPlace}

def Exhibit (_z : Zenith R c.χ A e) (tr : Routes c S) (a : Axes A.b)
    (d₀ : Dress e tr) : Prop :=
  ∀ᶠ b in FIN.boards, ∀ w : (d₀.main.gallery A.T a).Pin, ∀ᶠ i in depths,
    Shown (d₀.main.festivity a) b i.1 A.T w.val i.2.1 (max i.2.1 i.2.2) (le_max_left ..)

end

def ExhibitionAPI [PeriodRings] : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
    {R : Rates K} [R.Valid] {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
    [DecidableEq d] [Nonempty Δ] [Nonempty ι] {c : Cargo K p Δ ι d}
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq I]
    (hc : c.Legal.{0}) (t : Toy 2) (u : Toy p) (r : ℕ) (m : I → Mode c J),
    t.Legal.{0} → u.Legal.{0} → t.wing.Relevant → c.wing.Relevant → TateOK 2 →
    Flutters (pRep hc.sound.globalRep) →
    r = dPlus (pRep hc.sound.globalRep) →
    total m = 2 * altitude (pRep hc.sound.globalRep) →
    ∀ {A e} (z : Zenith R c.χ A e), ∀ᶠ S in atTop, ∀ (tr : Routes c S)
      (s : Armor.Safe 2 S) (a : Axes A.b), HitZero a e s tr.safe t u →
      ∀ f d₀, Triumph True r m z tr a f d₀ → Exhibit z tr a d₀

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
