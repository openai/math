module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Air
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Single
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Presents
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Regalia

/-!
# Arithmetic squeeze by the analytic reconstruction method

Here is what gets achieved even without prior saturation:
matching bounds, now also in the single-mode experiment.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Studio Scale Crown

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [PeriodRings] [LocalWDData]

structure Anniversary (R : Rates K) : Prop where
  earned : ∀ {i : Unit} [e : Epoch i] {p : ℕ} [Fact p.Prime]
    {Δ I d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype I] [DecidableEq I] [Fintype d]
    [DecidableEq d] [Nonempty Δ] [Nonempty I] {c : Cargo K p Δ I d}
    {H : HilbRep (TimeGroup K)} {ι : QpBar p ≃+* ℂ} {V : FRep (QpBar p) (AbsGal ℚ)}
    {U : K → Matrix Δ Δ ℂ} {n : ℕ} [NeZero n] {w : Word c n}
    {t : Toy 2} {u : Toy p} {r : ℕ} {C : Launch.Craft R c.χ},
    Powered R → Air C → Header (epoch := e) R c → ∀ s : Single H ι V U w t u r,
      total w.mode = 2 * altitude (pRep s.festal.legal.sound.globalRep)

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
