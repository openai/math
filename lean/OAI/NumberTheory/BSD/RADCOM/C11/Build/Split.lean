module
public import OAI.NumberTheory.BSD.RADCOM.C11.BToC
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vertical

/-!
# Intermediate steps of BToC

* Stage: construct graded plane sequences, realizable. In centered
  system, with pads and vanishing unary energy.
* Vertical: construct partial plane limit.
* Horizontal: along Vertical, construct realization with agreement.
  When padded and vanishing unary, also get stronger Final and Padded.
* Seal: use agreement to complete plane law (no degree gain on
  tensor rectangles).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Filter Topology Sheet Diag

variable {β : Beta}

/-- vanishing unary energy at fixed probes -/
@[expose] def Plane.Vanish {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
    (u : Ultrafilter ℕ) {X : ℕ → C.Ob} (w : ∀ i, Plane β (X i)) : Prop :=
  ∀ p : Unit → PProbe, Tendsto
    (fun i => (((w i).words.chart p).lat ((X i).word Unit).oneCol).energy)
    u (𝓝 0)

/-- Potentially with pad (if `central`). -/
@[expose] def Plane.Realizable [UPTheory] {G : QGroup} {W T D : Coh}
    [W.Here] [T.Here] [D.Here]
    {ι : Type 1} {U : Ultrafilter ι} {Φ : CoreAction W G}
    {F : W.Strong T} {L : Joint U T D}
    {X : D.G.Ob} (w : Plane β X) (e : β.Euler (Fin 2))
    (R : Rig F L Φ) (central : Prop) : Prop :=
  ∃ (r : Realize G F L PProbe) (v : Vis X),
    r.Sim w.words PProbe.translate β e.correction v ∧
      (central → r.Padded R X w.words.distinguish)

namespace Build

class SequenceTask : Prop where
  grade [UPTheory]
    {G : QGroup} (hG : G.Full)
    {W T D : Coh} [W.Here] [T.Here] [D.Here]
    [W.Linear KB] [T.Linear KB] [D.Linear KB]
    {Φ : CoreAction W G} [Φ.Optimal] (hpad : Φ.PadSupply)
    {F : W.Strong T} [F.Here] [F.Linear KB]
    {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {L : Joint U T D} [Shifted L] [L.Linear KB] {R : Rig F L Φ}
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {β : Beta} {S : Finset TBin} [Nonempty S] {s : ℕ → Sample D.G β}
    (hs : Sample.ValidSeq u S s)
    (hst : ∀ i, (s i).chain.Strict)
    (hg : ∀ i, (R.worldGuard β).Holds (s i).raw) :
    (∃ E, Sample.WorldSeq u s E) ∧
    Plane.Vanish u (fun i => (s i).cen) ∧
    (∀ i, (s i).unc.Realizable (s i).e R False) ∧
    (∀ i, (s i).cen.Realizable (s i).centeredE R True)

class HorizontalTask : Prop where
  realize [UPTheory]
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
    {β : Beta} {l : M.g.UPLink}
    {X : ℕ → D.G.Ob} {w : ∀ i, Plane β (X i)} {e E}
    (hn : Plane.Net u w e E)
    {v} (hv : Plane.Vertical l w v)
    (central : Prop) (hrz : ∀ i, (w i).Realizable (e i) R central)
    (hc : central → E = 0 ∧ Plane.Vanish u w) :
    ∃ r : Realize G F N PProbe,
      r.Valid l.tgt ∧ r.Agrees v.words PProbe.translate ∧
      (central →
        r.Final v.words PProbe.translate ∧
        r.Padded R' l.tgt v.words.distinguish)

class SealTask : Prop where
  finish [UPTheory]
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {G : QGroup} {W T D D' : Coh} [W.Here] [T.Here] [D.Here] [D'.Here]
    [D.Linear KB] [D'.Linear KB] [D'.G.Linear ℂ]
    {M : Joint u D D'}
    {F : W.Strong T} {ι : Type 1} {U : Ultrafilter ι}
    {N : Joint U T D'}
    {β : Beta} {l : M.g.UPLink}
    {X : ℕ → D.G.Ob} {w : ∀ i, Plane β (X i)} {e E}
    (hn : Plane.Net u w e E)
    {v} (hv : Plane.Vertical l w v)
    {r : Realize G F N PProbe} (hr : r.Valid l.tgt)
    (ha : r.Agrees v.words PProbe.translate) :
    v.WithGood E

end Build
end OAI.NumberTheory.BSD.RADCOM.C11
