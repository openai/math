module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Air
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Single
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Jubilee
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Exhibition

/-!
# Matched experiment
Site credentials, including availability of trials for every epoch. For use in
reconstruction results *alongside* the arithmetic comparison.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Studio Crown CMP _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [PeriodRings] [LocalWDData]

structure March (R : Rates K) (H : HilbRep (TimeGroup K)) : Prop extends Atmosphere R where
  walk {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (V : FRep (QpBar p) (AbsGal ℚ)) :
    V.Geometric → V.Simple → V.HasWeight ι (-1) →
    ∃ (D J d : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
      (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (_ : Fintype d) (_ : DecidableEq d)
      (n : ℕ) (_ : NeZero n) (U : K → Matrix D D ℂ) (c : Cargo K p D J d)
      (w : Word c n) (t : Toy 2) (u : Toy p) (r : ℕ),
      Single H ι V U w t u r ∧
      V.ordL ι ∅ = V.hSelmer ∅ ∧
      (∃ C : Launch.Craft R c.χ, Air C) ∧
      ∀ {i : Unit} [epoch : Epoch i] {A e} (z : Zenith (epoch := epoch) R c.χ A e),
        Nonempty (Axes A.b) ∧
        ∀ᶠ S in atTop, ∃ (tr : Routes c S) (_ : Armor.Safe 2 S),
          Nonempty (Orb z.sound c.q S) ∧ Nonempty (Dress e tr) ∧
          ∀ f d₀, Jubilee r w.mode z tr f d₀ ∧ ∀ a, Mikado.Exhibit z tr a d₀

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
