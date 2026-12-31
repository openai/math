module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenVariation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScreenDrive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRaster

/-!
# Screen theorem, specification

See `Screen.API` for `screenKit`. This collects the program validity,
radiated waves, calibration, variation and sensing estimates of
Screen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

@[expose] public section
noncomputable section

open Packet ER
open Ep (K tplDrive metric frozen rasterAt printTime workV)
open scoped Matrix.Norms.Elementwise

variable [Epoch]

/-- All guarantees on the emitted radiation. -/
class ScreenKit : Prop where
  -- General regularity, Cauchy data, early calibration, etc.
  report {a : ℋ Aim} {c : Tint} (ha : Aim.Valid a c) : Aim.Report a c
  -- Variation and sensing
  response {a : ℋ Aim} {c : Tint} (ha : Aim.Valid a c) (hc : c ≠ .act) :
    Aim.Response a c

  -- Wave relation, restoring price
  equation {a : ℋ Aim} {c : Tint} (ha : Aim.Valid a c)
      {s : ℋ Song} (hs : Song.Valid s a c)
      {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ)
      (x : ℋ (X 4)) (hx : (workV 35).has x)
      (ht : Ev (x 0 ≤ printTime c.sender + Ep.mark i)) :
    K.Negl ((frozen v.lf).linF (metric v.lf) (K.val ^ (-c.price) • a.disp s v i) x -
      rasterAt (a.album s) v i x)
  future {a : ℋ Aim} {c : Tint} (ha : Aim.Valid a c)
      {s : ℋ Song} (hs : Song.Valid s a c)
      {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ)
      (x : ℋ (X 4)) (hx : (workV 35).has x)
      (ht : Ev (printTime c.sender + Ep.mark i - K.val ^ (-0.9 : ℝ) ≤ x 0)) :
    K.Negl (rasterAt (a.album s) v i x)
  early {a : ℋ Aim} {c : Tint} (ha : Aim.Valid a c) (hc : c ≠ .act)
      {s : ℋ Song} (hs : Song.Valid s a c)
      {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ)
      (x : ℋ (X 4)) (hx : (workV 35).has x) :
    K.Negl (rasterAt (a.album s) v i x -
      rasterAt (a.album s) (v.lf, 0) i x)

  -- Calibration with actuator drive
  drive : LowDrive.Good (-1) tplDrive
  late {a : ℋ Aim} (ha : Aim.Valid a .act) (i : ℋ ℤ) :
    Aim.Nominal a .act (0, tplDrive) i
  transfer {a : ℋ Aim} (ha : Aim.Valid a .act)
      {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ)
      {r : ℋ ℝ} (hr : K.Bd 500 r)
      (p : ℝ) (hp : 0 ≤ p)
      (close : ∀ j : ℋ Spout, Ev (∃ k ∈ a.slots, a.loom k = .late j) →
        K.Pays p (v.drive j i - r • tplDrive j i))
      {z : ℋ PS.Z3} (hz : Aim.Zone a .act z) :
    K.ASym Tint.act.cap (60 - p)
      (a.branch v i - r • a.branch (v.lf, tplDrive) i) z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
