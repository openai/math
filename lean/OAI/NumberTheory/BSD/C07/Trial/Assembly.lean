module

public import OAI.NumberTheory.BSD.C07.Trial.TrialInput
public import OAI.NumberTheory.BSD.C07.Payload.Calibration
public import OAI.NumberTheory.BSD.C07.Melt.Rank.Make
public import OAI.NumberTheory.BSD.C07.Separator.Feeds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open RankCircuits.EC (Geo)

class Assembly [RFClosed] : Prop where
  assemble {S : ArithSys} [S.A.Dense] [S.A.Trimmed]
    {E : Geo} {ι : Type} [Finite ι] [Nonempty ι]
    {T : Thermos S E ι} {K : ℝ} (hT : T.Valid .axial 1 K)
    {P : Probes E S.A.N} (hP : P.Good S.k.N)
    (inp : TrialInput T (recipe S E P none)) :
    ∃ D : Kit S E ⊤ ι, D.Valid K ∧ D.Calibrated P (fun x => x) ∧
      ∀ {a : ι → ℚ}, (∀ i, 0 < a i) →
        (D.mask (.diag a)).Special (S.goodEnv E) ∧
        (D.mask (.diag a)).CrossComm (S.goodEnv E) ∧
        (D.mask (.diag a)).Feeds

end OAI.NumberTheory.BSD.C07.Trial
