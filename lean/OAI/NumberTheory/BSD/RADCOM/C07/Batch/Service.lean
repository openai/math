module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Engine
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Calibration
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Valid
public import OAI.NumberTheory.BSD.RADCOM.C06.Tagged

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]

/-- Strong vertical system on E-axes, normalized. -/
structure Armed (K : ℝ) (v : VMark T .E W P) : Prop
    extends v.Strong v.y 1 K where
  axes : ∀ i ∈ v.y, color i = .E

variable {G : QGroup}

/-- Venue from phase-marked system. -/
abbrev place (v : PhaseV T W P G) (A : HMat ℕ) (B : Box) (w : ℝ) :
    Arena T W P :=
  ⟨v.toVMark, A, B, w⟩

namespace Engine

variable (o : Engine T W P)

/-- Raw colength for a win and a mask. -/
def both (v : PhaseV T W P G) (A : HMat ℕ) (B : Box) (w : ℝ)
    (m : Set (Z G)) (t : Draw) (e l : ℝ) (i : Fin 4) (s : Bool) : ℝ :=
  let L := place v A B w
  (L.gslot * o.gx t).rk -
    len ((v.proj A B w m).ker * (o.gx t).full ⊔ o.win L t e l i s)

/-- Properties of a furnished trial engine. -/
structure Furnished [T.CoreBridge] (K : ℝ) (Y : Tests T W.N) : Prop
    extends o.Laws (Armed K) where
  /-- Singleton signal. Both sides with raw lengths (unscaled). -/
  signal {G : QGroup} {v : PhaseV T W P G} {A B} (w : ℝ) {t : Draw}
      {e l} {m : Set (Z G)} (hv : Armed K v.toVMark) (hm : v.Masks v.y)
      (ht : t.At v.y A) (hz : t.z % 8 = 0)
      (hl : t.w.Legal B e l) (h : MeasurableSet m) :
    ∑ i, t.w.signal (o.both v A B w m t e l i) • axis i =
      v.calGram Y B w t.y t.z e l m (A + t.w.c • HMat.diagId {t.z}) t.y t.z

end Engine

/-- Supply trial execution against any good tagged quaternionic tests. -/
class BatchService : Prop where
  engine {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      (P : GoodSet) [W.RRegular P]
      (K : ℝ) (good : ∀ p ∈ P, T.E.Good p) {Y : Tests T W.N}
      (hy : Y.Good) (tag : Y.Tagged) :
    ∃ o : Engine T W P, o.Furnished K Y

end OAI.NumberTheory.BSD.RADCOM.Trials
