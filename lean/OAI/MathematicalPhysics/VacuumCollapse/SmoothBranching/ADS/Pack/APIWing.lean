module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWingDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBasics

/-!
# Radial representation for optics

Seen through the characteristic `wing`, the Wigner expectation of the
cutoff plane symbol can be written as an integral of `haze` against dr.
This also gives tail estimates comparing with the full symbol.
See ADS.

For the latter estimates we focus here on the regime used for matrix
elements for separated charts: physical scale v, wave
states a b installed at scale v, probe twistor Y near another broad plane.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

/-- Decay of a characteristic, globally, and analyticity at small scales.
The cutoff tail in the radial representation decays like cutoff⁻². -/
structure WingDecay [Zoom] (p : ℝ) (v : K) (a b : WallOsc) (Y : Zond) : Prop where
  hol (r : KC × KC) : Hol (wing v a b Y) (disc (10^4*p) r)
  price : Price (-(10^7*p)) (wing v a b Y)
  price_far {c : ℝ} {r : KC × KC} (hr : Low (-c) r) :
    Price (2*c - 10^7*p) (wing v a b Y r)
  price_haze (t : K) :
    Price (-(10^7*p)) (t • haze (cloud (wing v a b Y)) t)
  price_haze_far {c : ℝ} {t : K} (ht : Low (-c) t) :
    Price (2*c - 10^7*p) (t • haze (cloud (wing v a b Y)) t)
  approx_optic {c : ℝ} {T : K} (tpos : 0 < T) (hT : Low (-c) T) :
    Price (2*c - 10^7*p)
      ((∫ᶻ t in 0..T, haze (cloud (wing v a b Y)) t) - v • optic a b Y)

class WingTheory : Prop where
  lifts_wing [Zoom] {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (s : K) :
    Lifts (Function.uncurry (wing s a b))
  lifts_haze_wing [Zoom] {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (s : K) :
    Lifts (fun (p : Zond × K) => haze (cloud (wing s a b p.1)) p.2)
  opticCut_via_wing [Zoom] {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b)
      {s T : K} (hs : 0 < s) (hT : 0 < T) (Z : Zond) :
    s • opticCut (T * K.sqrt s) a b Z =
      ∫ᶻ t in 0..T, haze (cloud (wing s a b Z)) t
  wingDecay [Zoom] {p V : ℝ} (hp : 0 < p)
      {q q' v : K} (hv : Narrow (10^17*p) V v) (hq : Across p q q')
      {y y' : Rad} (hy : Band p y) (hy' : Band p y')
      (py : Price (-p) y) (py' : Price (-p) y')
      {u : K} (pu : Price (10^7*p) u)
      {Z : Zond} (pZ : Price (-p) Z) (hz : Low p Z.1)
      {Y : Zond} (hY : Y = twLoc q u Z ∨ Y = twFlip (twLoc q u Z)) :
    WingDecay p v (inst q' v y) (inst q' v y') Y

export WingTheory (lifts_wing lifts_haze_wing opticCut_via_wing wingDecay)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
