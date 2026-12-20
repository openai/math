module
public import OAI.NumberTheory.BSD.RADCOM.C12.Aligned
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Witness
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Flatten
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
public import OAI.NumberTheory.BSD.RADCOM.IsoSat.Diagonal
public import OAI.NumberTheory.BSD.RADCOM.ST.Full
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.C08.Persist.Defs
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Task
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C12
open Sheet Coh Diag

/-- Extension to the last system. Compatible with the ultralimit
along the flattened filter for all relevant purposes, while also
compatible via the outer UL for e.g. linearity and lines at infinity.

In particular push from V to D via `i` **need not** use any extension
through D₀.
-/
class Installer : Prop where
  install [UPTheory] {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {V D₀ : Coh} [V.Coords] [D₀.Here] [D₀.Linear KB]
    (L : Joint U V D₀) [Shifted L] [L.Linear KB] :
    ∃ H : Ultrafilter GoodSize, ∃ _ : FreeUl H,
    ∃ D : Coh, ∃ _ : D.Coords,
    ∃ M : Joint H D₀ D,
    ∃ N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D,
    ∃ i : N.Const,
      IsGoodUl (fubiniOn H (fun _ => U) Prod.mk) ∧
      Shifted M ∧ M.Linear KB ∧
      Nonempty (Limit.Flatten Prod.mk (fun _ => V) (fun _ => L) M N) ∧
      N.Here ∧ N.Linear KB ∧ i.Coords

/-- Achieving alignment. Core action on W abstract (e.g. from
an earlier rotation), compatible with the one used on V for
renewal; no rotation data through D₀ needed.
-/
class Stage : Prop where
  align
    [UPTheory] [EvalTheory]
    (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
    {a : ℕ} (ha : 0 < a)
    {G : QGroup} (hG : G.Full)
    {W V D₀ D : Coh}
    [W.Here] [V.Here] [D₀.Here] [D.Here]
    [W.Linear KB] [V.Linear KB] [D₀.Linear KB] [D.Linear KB]
    [W.Scaled] [V.Scaled] [D.Scaled] [V.TorComplete] [D.TorComplete]
    {F : W.Strong V} [F.Here] [F.Linear KB]
    {Φ : CoreAction W G} [Φ.Optimal]
    {P : GoodSet} (R : Rotation (V.evalBase P) G)
    [R.rotor.action.Optimal]
    (pad : R.rotor.action.PadSupply)
    (pres : F.PreserveCore Φ R.rotor.action)
    {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    [Split.RepSplitting (UP U (fun _ => W.N))]
    {L : Joint U V D₀} [Shifted L] [L.Linear KB]
    {r : Rig F L Φ}
    {I : Type} [Fintype I] {c : CalBase D₀ a I (ZSeq G ι)} (hc : c.Valid r)
    {H : Ultrafilter GoodSize} [FreeUl H]
    {M : Joint H D₀ D} [Shifted M] [M.Linear KB]
    {N : Joint (fubiniOn H (fun _ => U) Prod.mk) V D} [N.Here] [N.Linear KB]
    (ν : Limit.Flatten Prod.mk (fun _ => V) (fun _ => L) M N)
    (i : N.Const) [i.Here] [i.Linear KB]
    {Y : Tests T V.N} (hY : Y.Good) :
    ∃ S : Spectrum T D a, S.Laws ∧
      S.Calibrated ((Y.push V.NIncl).push i.c) ∧
      S.Aligned i.toMap (·.Ready R) (·.Ready (R.push i.toStrong))

end OAI.NumberTheory.BSD.RADCOM.C12
