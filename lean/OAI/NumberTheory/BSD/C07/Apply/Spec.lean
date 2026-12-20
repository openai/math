module

public import OAI.NumberTheory.BSD.C07.Persistence.Kit
public import OAI.NumberTheory.BSD.C07.Payload.Calibration
public import OAI.NumberTheory.BSD.C07.Separator.Factor
public import OAI.NumberTheory.BSD.C07.Profile.Raw
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear
public import OAI.NumberTheory.BSD.C12.Test.Defs

@[expose] public section
namespace OAI.NumberTheory.BSD.C07

open RankCircuits.EC (Geo)

variable [RFClosed] {E : Geo} {S T : ArithSys}

/-- The vertical markers can be rotated. -/
def Kit.CanTurn {κ : Type} [Finite κ] (D : Kit S E ⊤ κ) (K : ℝ)
    (P : Probes E S.A.N) (H : PhaseGroup) : Prop :=
  ∃ N, let D' := {D with act := N}
       D'.Valid K ∧ D'.Calibrated P (fun g => H.demote g)

/-- A persistence allowing rotations. -/
structure Rotor [SlotAPI] (P : Probes E S.A.N) (f : S.Plus T) : Prop where
  turn {κ : Type} [Finite κ] {D : Kit S E ⊤ κ} {K} {R : Rot (S.goodEnv E) ⊤}
    (h : D.Valid K) (cand : ∀ A, (D.mask A).Candidate R)
    (cal : D.Calibrated P (fun g => g))
    (H) (mem : ∀ p e, (R.h p e : UQuat) ∈ H) :
      (D.persist f).CanTurn K (P.push f.base.F.N) H

class Rotation [SlotAPI] : Prop where
  rotate {E : Geo} {S : ArithSys} [S.A.Dense] [S.A.Trimmed]
    {P : Probes E S.A.N} (h : P.Good S.k.N) :
      ∃ (T : ArithSys) (f : S.Plus T), T.A.Dense ∧ T.A.Trimmed ∧ f.factor = 1 ∧ Rotor P f

end OAI.NumberTheory.BSD.C07
