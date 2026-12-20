module
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready
public import OAI.NumberTheory.BSD.RADCOM.ST.SepTheory
public import OAI.NumberTheory.BSD.RADCOM.ST.ExcessDefs
public import OAI.NumberTheory.BSD.RADCOM.ST.Trace
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Chain

public section

namespace OAI.NumberTheory.BSD.RADCOM.ST
open Filter OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Quaternion

class CheapService [EvalTheory] : Prop where
  cheap {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop)
      {w : ℝ} (hw : 0 < w) :
    R.Cheap U w (fun P => len (F.ker w P) / F.fam.ρ)
  negativeSep {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) {w : ℝ} (hw : 0 < w) :
    NegativeSep w (F.h w)

/-- Regularity approximation and kernel consequences. -/
structure Law {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G) : Prop where
  layerable : Profile.Layerable F.Test
  dense : Dense {P | F.Test P}
  visible (w P) : W.Visible (F.fam.T w) (F.ker w P)
  visible_slotKer (B w P) : W.Visible (F.fam.S B w) (F.slotKer B w P)
  low (w : ℝ) (P : Profile G) :
    W.Cheap (F.fam.T w) atTop (fun n => F.ker w (P.rt (Z.tau (-n))))
  focus {w : ℝ} (hw : 0 < w) (z : Z G) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, F.Test P ∧ P.ThinAt z ε ∧ 0 < P.mass ∧
      F.h w P ≤ ↑(w * P.comass + ε * P.mass : ℝ)

class UpgradeService [EvalTheory] : Prop where
  prefull {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) (r : R.Haar) : F.Prefull R
  law {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Prefull R) : Law F

theorem _root_.OAI.NumberTheory.BSD.RADCOM.PhaseRF.Prefull.st [EvalTheory] [UpgradeService]
    {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
    {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
    (h : F.Prefull R) : Law F :=
  UpgradeService.law h

class FinishService [EvalTheory] : Prop where
  haar {W : Coh} [W.Here] [W.TorComplete] {S : GoodSet} {G : QGroup}
      {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}
      (h : F.Seeded R) (full : F.fam.IsRF S)
      {a} (trace : R.Trace a)
      (minimal : ∀ H : QGroup, (∀ p ω, (R.h p ω : ℍ) ∈ H) → G ≤ H) :
    R.Haar

end OAI.NumberTheory.BSD.RADCOM.ST
