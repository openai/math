module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Kit

/-!
# Batch subtask interfaces

These are the principal lemmas for providing `BatchService`. Each proves
one group of laws for the explicit engine of `Kit`. Some will be used
only in final assembly (e.g. the singleton mixed signal); others,
notably `Fusion`, have multiple downstream uses within Batch.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open scoped Quaternion
open Sheet Pen Cones Eul

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
namespace Kit
variable [T.CoreBridge] (k : Kit T W P)

/-- Rank, external product and clock laws. -/
structure Motion : Prop where
  ext : k.engine.Extern
  timed ⦃L D⦄ : k.Active L D → k.engine.Timed L D

/-- Computing a batch win by the joint trial data agrees with the
singleton engine kernel tensored through. -/
structure Fusion : Prop where
  hit {L D} (h : k.Active L D) {a : Ask} (ha : a.t ∈ D) (i s) :
    k.engine.hit L D a i s = k.fire L D a i s

/-- Local kernel for just the cone. -/
def coneAt (L : Arena T W P) (D : Finset Draw)
    (p : Nat.Primes) (d : ℝ) (a : Ask) : W.C.Cut :=
  ((L.desk D).locNet L.B L.w p d).event L.B (batchPair D) a.cone * (k.passive D).full

/-- Local plus kernel. -/
def plusAt (L : Arena T W P) (D : Finset Draw)
    (p : Nat.Primes) (d : ℝ) (r : Probe) : W.C.Cut :=
  ((W.place p).redArr d ((k.turn L D r).row (k.rig L D) (L.anchor D))).ker

/-- Trial kernels law in finite runs. Also the computation of specialized
win for use in naturality. -/
structure Display : Prop where
  panel ⦃L D⦄ : k.Active L D → k.engine.Panel L D
  spec {L D} (h : k.Active L D) {a : Ask} (ha : a.Live L.B D)
      {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d) (i s) :
    (W.place p).spec d (k.host L D) (k.fire L D a i s) =
      k.coneAt L D p d a ⊔ k.plusAt L D p d (a.t.yProbe i s) ⊔ k.plusAt L D p d (a.t.zProbe i)

/-- Small batch moment laws. -/
structure Rates : Prop where
  one {a : Ask} {L : Arena T W P} :
    k.Active L {a.t} → a.t.w.Legal L.B a.e a.l → k.engine.OneRate L {a.t} a
  two {a b : Ask} {L : Arena T W P} :
    k.Active L {a.t, b.t} → a.t ≠ b.t →
      a.t.w.Legal L.B a.e a.l → b.t.w.Legal L.B b.e b.l →
      k.engine.TwoRate L {a.t, b.t} a b

/-- Price bound for singleton runs. -/
structure Price : Prop where
  bound (M : ℝ) : 10 ≤ M → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 0.54 →
    ∃ K : ℝ, ∀ ⦃L⦄ (t : Draw), k.Active L {t} →
      L.B.ell = ℓ → 0 < L.B.h → L.w = L.B.mass → k.engine.Price L {t} M K t

/-- Singleton mixed signal. -/
structure Signal : Prop where
  read {G : QGroup} {v : PhaseV T W P G} {A B} (w : ℝ) {t : Draw}
      {e l} {m : Set (Z G)} (hv : k.ready v.toVMark) (hm : v.Masks v.y)
      (ht : t.At v.y A) (hz : t.z % 8 = 0)
      (hl : t.w.Legal B e l) (h : MeasurableSet m) :
    ∑ i, t.w.signal (k.engine.both v A B w m t e l i) • axis i =
      v.calGram k.Y B w t.y t.z e l m (A + t.w.c • HMat.diagId {t.z}) t.y t.z

abbrev Natural := k.engine.Natural k.ready

class MotionLaw : Prop where
  get {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] (k : Kit T W P) : k.Motion

class FusionLaw : Prop where
  get {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] (k : Kit T W P) : k.Fusion

class DisplayLaw : Prop where
  get {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] (k : Kit T W P) : k.Display

class RatesLaw : Prop where
  get {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] (k : Kit T W P) : k.Rates

class PriceLaw : Prop where
  get {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] (k : Kit T W P) : k.Price

class SignalLaw : Prop where
  get {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] (k : Kit T W P) : k.Signal

class NaturalLaw : Prop where
  get {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] (k : Kit T W P) : k.Natural

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
