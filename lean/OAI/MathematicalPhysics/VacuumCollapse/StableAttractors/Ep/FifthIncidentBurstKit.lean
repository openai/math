module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentTone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentFace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentLine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.ForceDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Pixel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScreenDrive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendBrushKit

-- internal

/-!
# The single pixel as a mixed burst

Feeds a local mixed calculation with the printing incidence generated
by the pixel and actual low prescription. The resulting burst's
force in centered coordinates, after pulling in the bound-field
contribution, is `tone`.

For three kinds of estimates via Canon:

* `dirty` for any good prescription (reducing the dirty bound if
  the drive isn't too expensive).
* `cal` gives the nominal, clean gauge certificate, calibrated on the
  two incident payloads and bias. At any epoch, using a late-actuator
  drive template if necessary.
* `live`: more strongly, including the infinitesimal early motion
  due to a clean low variation.

All are used with the stated path conditions in Screen's
synthesis via the conormal retarded solver.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth Fifth.Canon

/-- Centered proper fields; used on nonempty proper subsets. -/
def inkWave [Epoch] [Cur] (n : ℤ) (c : Tint) (m : Pixel) (v : Low) (s : Finset Slot) :
    CT := /-impl-/
  centerCT c.sender n (brushWave v m.spot n m.sign s)

variable [Epoch]

@[expose] section
variable [Cur]

def inkBurst (n : ℤ) (c : Tint) (m : Pixel) (v : Low) : Burst where
  b := printBase c.sender n v.lf
  wave := inkWave n c m v
  force := tone c.sender n v m.spot m.sign

def calScene (a : Bool) : Low :=
  (0, if a then tplDrive else 0)

def lineScene (l : LF) (t : ℝ) : Low :=
  (printLine l t, 0)

def calBurst (n : ℤ) (c : Tint) (m : Pixel) : Burst :=
  { inkBurst n c m (calScene c.sender) with b := nom c.sender }

def liveBurst (n : ℤ) (c : Tint) (m : Pixel) (l : LF) : Burst :=
  Burst.tangent (dPrint false n l) printGain (fun t => inkBurst n c m (lineScene l t))

/-- Window for calibration alone (zero variation). -/
def darkWindow (k : Loom) : Window where
  chart := 0
  reset := 0
  row i := printFace (k.beam i.1) i.2
  dRow := 0

/-- Window including the variation on an early calibration. -/
def liveWindow (n : ℤ) (l : LF) (k : Loom) : Window where
  chart := printFix n l
  reset := printBias n l
  row i := printFace (k.beam i.1) i.2
  dRow i := dFace n l (k.beam i.1)

end

/-- Mixed burst contract. See API file for the `Usually` theorem. -/
class BurstKit : Prop where
  scene (a : ℋ Bool) :
    Low.Good (calScene a) ∧ LowDrive.Good (-1) (calScene a).drive

  dirty (n : ℋ ℤ) {c : Tint} {m : ℋ Pixel} (hm : Pixel.Valid m c)
      {v : ℋ Low} (hv : Low.Good v) :
    Valid c.x c.h (nom c.sender) m.polar (inkBurst n c m v) 1007

  dirty_cheap (n : ℋ ℤ) {c : Tint} {m : ℋ Pixel} (hm : Pixel.Valid m c)
      {v : ℋ Low} (hv : Low.Good v) (hd : c = .act → LowDrive.Good (-2) v.drive) :
    Valid c.x c.h (nom c.sender) m.polar (inkBurst n c m v) 8

  path (n : ℋ ℤ) {c : Tint} {k : PlotKind} {m : ℋ (ℝ → Pixel)}
      (hm : ∀ t : ℋ ℝ, K.PlotDom k t → Pixel.Valid (m t) c)
      (hp : Pixel.Path k m)
      {v : ℋ Low} (hv : Low.Good v) :
    Burst.Path k (fun t => (m t).polar) (fun t => inkBurst n c (m t) v)

  mute (n : ℋ ℤ) {c : Tint} {m : ℋ Pixel} (hm : Pixel.Valid m c)
      {v : ℋ Low} (hv : Low.Good v)
      {x : ℋ (X 4)} (hx : World x) (hh : ¬ Pixel.Hit m x) :
    ∃ i : Slot, Burst.Mute m.polar (inkBurst n c m v) i x

  cal (n : ℋ ℤ) {c : Tint} {m : ℋ Pixel} (hm : Pixel.Valid m c)
      {k : ℋ Loom} (hk : Ev (m.base.loom = k)) :
    Lit c.x c.h m.polar (calBurst n c m) 0 (darkWindow k) ∧
    Fits c.h m.polar (calBurst n c m) 0 (darkWindow k) m.payload

  live (n : ℋ ℤ) {c : Tint} (hc : c ≠ .act)
      {m : ℋ Pixel} (hm : Pixel.Valid m c) {k : ℋ Loom} (hk : Ev (m.base.loom = k))
      {h : ℋ ER.TenF} (hh : Clean h) :
    Lit c.x c.h m.polar (calBurst n c m)
      (liveBurst n c m (linLowLF h)) (liveWindow n (linLowLF h) k) ∧
    Fits c.h m.polar (calBurst n c m)
      (liveBurst n c m (linLowLF h)) (liveWindow n (linLowLF h) k) m.payload

  live_path (n : ℋ ℤ) {c : Tint} (hc : c ≠ .act) {k : PlotKind} {m : ℋ (ℝ → Pixel)}
      (hm : ∀ t : ℋ ℝ, K.PlotDom k t → Pixel.Valid (m t) c)
      (hp : Pixel.Path k m)
      {l : ℋ LF} (hl : PrintDir l) :
    Burst.Path k (fun t => (m t).polar) (fun t => liveBurst n c (m t) l)

  live_mute (n : ℋ ℤ) {c : Tint} (hc : c ≠ .act)
      {m : ℋ Pixel} (hm : Pixel.Valid m c)
      {l : ℋ LF} (hl : PrintDir l)
      {x : ℋ (X 4)} (hx : World x) (hh : ¬ Pixel.Hit m x) :
    ∃ i : Slot, Burst.Mute m.polar (calBurst n c m) i x ∧
      Burst.Mute m.polar (liveBurst n c m l) i x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
