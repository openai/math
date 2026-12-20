module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.PadSupply
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Distinguish
public import OAI.NumberTheory.BSD.RADCOM.C11.World.RigGuard
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Step
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Flat
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.RepsDefs
public import OAI.NumberTheory.BSD.RADCOM.ST.Full

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Diag Filter

class BToC : Prop where
  exists_step [UPTheory]
    {G : QGroup} (hG : G.Full)
    {W T D D' : Coh} [W.Here] [T.Here] [D.Here] [D'.Here]
    [W.Linear KB] [T.Linear KB] [D.Linear KB] [D'.Linear KB]
    [D'.G.Linear ℂ] [D'.G.Compatible ℂ] [D'.G.Tower KB ℂ]
    {Φ : CoreAction W G} [Φ.Optimal] (hpad : Φ.PadSupply)
    {F : W.Strong T} [F.Here] [F.Linear KB]
    {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {L : Joint U T D} [Shifted L] [L.Linear KB] {R : Rig F L Φ}
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {M : Joint u D D'} [Shifted M] [M.Linear KB]
    {reps : ScalarReps u KB ℂ} (hr : reps.Compatible M.g)
    {N : Joint (fubiniOn u (fun _ => U) Prod.mk) T D'}
    [Shifted N] [N.Linear KB] {R' : Rig F N Φ}
    {ν : Coh.Limit.Flatten Prod.mk (fun _ => T) (fun _ => L) M N}
    (hf : Rig.Flat ν (fun _ => R) R')
    {β : Beta} {S : Finset TBin} [Nonempty S] {s : ℕ → Sample D.G β}
    (hs : Sample.ValidSeq u S s)
    (hst : ∀ i, (s i).chain.Strict)
    (hg : ∀ i, (R.worldGuard β).Holds (s i).raw) :
    ∃ w : Step M.g β, w.Valid s ∧
      ∃ r : Realize G F N PProbe,
        r.Final w.cen.words PProbe.translate ∧
        r.Padded R' w.l.tgt w.cen.words.distinguish

end OAI.NumberTheory.BSD.RADCOM.C11
