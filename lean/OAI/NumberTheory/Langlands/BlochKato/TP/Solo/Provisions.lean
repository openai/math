module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Air
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Single
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Presents
public import OAI.NumberTheory.Langlands.LevelHeight
public import OAI.NumberTheory.Langlands.EdgeTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave

/-!
# Preparing the experiment

For each simple coefficient provide the coefficient data,
assuming the arithmetic upper bound for that coefficient;
including the markers and multiplicities, preparation for comparison,
and availability of reconstruction technology.

This is an intermediate assertion used on the way to March, and used
also for the solo route to the order inequality.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Studio Scale Crown

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [PeriodRings] [LocalWDData]

structure Provisions (R : Rates K) (H : HilbRep (TimeGroup K)) : Prop extends Atmosphere R where
  response {d : Type} [Fintype d] (χ : Chime K d) (q : LieQuotient K) :
    χ.Born H q.proj → χ.Spare → ∃ C : Launch.Craft R χ, Air C
  find {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (V : FRep (QpBar p) (AbsGal ℚ)) :
    V.Geometric → V.Simple → V.HasWeight ι (-1) →
    (V.hSelmer ∅ : ℤ) ≤ V.ordL ι ∅ →
    ∃ (D J d : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
      (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (_ : Fintype d) (_ : DecidableEq d)
      (n : ℕ) (_ : NeZero n) (U : K → Matrix D D ℂ) (c : Cargo K p D J d)
      (w : Word c n) (t : Toy 2) (u : Toy p) (r : ℕ),
      Single H ι V U w t u r ∧
      (∃ C : Launch.Craft R c.χ, Air C) ∧
      ∀ {i : Unit} [e : Epoch i], Header (epoch := e) R c

open FundamentalCurve ED

def Provisioned [Division] : Prop :=
  ∃ (_ : HaveContact) (_ : HavePrimeDistribution) (B : Base) (_ : B.Valid)
    (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) (_ : T.Valid),
    T.rates.Valid ∧ T.EdgeCosts T.rates ∧ Provisions T.rates T.heightRep

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
