module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Plane.APIPlaneDefs

/-!
# Cutoff of the angular weight in the self-interaction

In the flat kernel the weight `afWeight` is not smooth on collinear spinors.
We use instead a plane-integral cutoff dependent on T > 0:

* amplitude error of order T⁻² (price);
* bandwidth governed by T;
* exact in many matrix elements already at moderately large T.

This is useful not only in strong asymptotics relating the flat to the actual
kernel, but also in more refined localization arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

section

variable [Zoom]

/-- Scalar weight with cutoff (using the adjusted plane cutoff). -/
def afWeightCut (T L : K) (z : Duo) : K :=
  2 * Plane.hSharp T (K.sqrt (detSq z)) +
    detSq z / 2 * (K.log 2 + L)

/-- A weight acting on a pair state. -/
def weightOp (w : Duo → K) (a : Twin) : Twin :=
  fun z => w z • a z

end

class AFCutTheory : Prop where
  /-- Pointwise error. -/
  price_afWeightCut [Zoom] {T : K} (hT : 0 < T) {r : ℝ} (ht : Low r T)
      (L : K) :
    Price (-2*r) (afWeightCut T L - afWeight L)

  lifts_afWeightCut [Zoom] :
    LiftsOn (fun p : K × K × Duo => afWeightCut p.1 p.2.1 p.2.2) {p | 0 < p.1}

  hol_afWeightCut [Zoom] {q r : ℝ}
      {z : Sp} (pz : Price (-r) z)
      {T : K} (hT : 0 < T) (ht : Price (-q) T)
      (L : K) (w : Sp) :
    Hol (fun w' => afWeightCut T L (z,w')) (disc (r+q) w)

  band_weightCut [Zoom] {p : ℝ} (hp : 0 ≤ p)
      {a : Twin} (ha : Band p a)
      {T : K} (hT : 0 < T) {r : ℝ} (hr : 0 ≤ r) (ht : Price (-r) T)
      (L : K) :
    PhaseBand p (p+r) (weightOp (afWeightCut T L) a)

  /-- Exact pairing in one leg. The needed cutoff depends on the size
  of the other spinor and on the bandwidth in the integrated variable. -/
  slice_afWeightCut [Zoom] {p q r : ℝ} {f : WallOsc}
      (hf : PhaseBand p q f)
      {z : Sp} (hz : Low r z)
      {T : K} (hT : 0 < T) (ht : ¬Price (-q-r) T)
      (L : K) :
    ∫ᶻ w, afWeightCut T L (z,w) • f w =
      ∫ᶻ w, afWeight L (z,w) • f w

  /-- Hence exact after contracting with a bra, if the input is annular
  in the slot left open. -/
  contract_weightCut [Zoom] {p : ℝ}
      {a : Twin} (ha : Band p a) (hann : ∀ z, a z ≠ 0 → Low p z.1)
      {x : Rad} (hx : Band p x)
      {T : K} (hT : 0 < T) (ht : ¬Price (-2*p) T)
      (L : K) :
    contract (weightOp (afWeightCut T L) a) x =
      contract (weightOp (afWeight L) a) x

  /-- General error in matrix element. -/
  price_kip2_weightCut [Zoom] {p q r : ℝ}
      {a b : Twin} (ha : SoftZ a) (hb : SoftZ b)
      (pa : Price p (knorm2 a)) (pb : Price q (knorm2 b))
      {T : K} (hT : 0 < T) (ht : Low r T)
      (L : K) :
    Price (p+q-2*r) (kip2 b (weightOp (afWeightCut T L) a) -
      kip2 b (weightOp (afWeight L) a))

  /-- General error in norm after contraction. -/
  price_contract_weightCut [Zoom] {p q r : ℝ}
      {a : Twin} (ha : SoftZ a) (pa : Price p (knorm2 a))
      {x : Rad} (hx : SoftZ x) (px : Price q (knorm2 x))
      {T : K} (hT : 0 < T) (ht : Low r T)
      (L : K) :
    Price (p+q-2*r) (knorm2 (contract (weightOp (afWeightCut T L) a) x -
      contract (weightOp (afWeight L) a) x))

export AFCutTheory (price_afWeightCut lifts_afWeightCut band_weightCut slice_afWeightCut
  contract_weightCut price_kip2_weightCut price_contract_weightCut hol_afWeightCut)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
