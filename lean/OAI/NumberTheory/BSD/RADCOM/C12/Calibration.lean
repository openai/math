module

public import OAI.NumberTheory.BSD.RADCOM.C12.BasisWitness
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Witness
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Flatten
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge

namespace OAI.NumberTheory.BSD.RADCOM.C12
open Sheet Coh Diag

public class Calibration : Prop where
  run [UPTheory] (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
    {ι κ : Type 1} {U : Ultrafilter ι} {H : Ultrafilter κ} [FreeUl U] [FreeUl H]
    {W V D₀ D : Coh} [W.Here] [V.Here] [D₀.Here] [D.Here] [W.Scaled]
    [Split.RepSplitting (UP U (fun _ => W.N))]
    [W.Linear KB] [V.Linear KB] [D₀.Linear KB] [D.Linear KB]
    {F : W.Strong V} [F.Here] [F.Linear KB]
    {G : QGroup} {Φ : CoreAction W G} [Φ.Optimal]
    {L : Joint U V D₀} [Shifted L] [L.Linear KB]
    {M : Joint H D₀ D} [Shifted M] [M.Linear KB]
    {N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D} [Shifted N] [N.Linear KB]
    {a : ℕ} {I : Type} [Fintype I]
    {c : CalBase D₀ a I (ZSeq G ι)} {R₀ : Rig F L Φ} :
    Limit.Flatten Prod.mk (fun _ => V) (fun _ => L) M N → c.Valid R₀ →
    ∃ (R : Rig F N Φ) (b : BasisStage T D a I (ZSeq G (κ × ι))), b.Valid R

end OAI.NumberTheory.BSD.RADCOM.C12
