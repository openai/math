module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWallDefs

/-!
# Packet theorem on the wall

`WallTheory` collects the results.

* In a sufficiently narrow chart (`mark_packets`), installation followed by wall
  trace gives a bijection to positive wall packets, and the response operator
  behaves like the third time derivative there.
* The bijection preserves liftable families and arcs. For arcs the wall argument
  must be moved with the mark.
* Some bounds are left quite coarse here, since we have ample room before
  the scales in the compensated driven solution.

See also the installation results for the separate properties of `inst`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

/-- Reading a response to a marked drive f. -/
structure PacketResponse [Zoom] (q u : K) (U : ℝ) (c : ℝ) (f r : WallFn) : Prop where
  adj_eq :
    markAdj q u f = (-KC.I / (2 * K.real c) : KC) • markInv q u r
  adj_conj : markAdj q u (wconj f) = 0
  pairing {y : WallOsc} (hy : Pos y) :
    kip2 y (inst q u (markAdj q u f)) = wwip (Grav.kWall y) f
  opposite {y : WallOsc} (hy : Pos y) :
    wwip (Grav.kWall y) (wconj f) = 0
  leading {a : ℝ} :
    Price a (wwnorm (wdt (wdt (wdt f)))) →
    Price (a+U) (wwnorm
      (r - K.real (responseCoeff c) • wdt (wdt (wdt f))))

/-- Estimates and inversion at one chart. -/
structure MarkPackets [Zoom] (q u : K) (p U : ℝ) (s s' : RayRow) : Prop where
  mark_tube {x : Rad} (hx : BlendTube p s s' x) :
    MarkTube q u p s s' (mark q u x)
  inv_tube {f : WallFn} (hf : MarkTube q u p s s' f) :
    BlendTube p s s' (markInv q u f)
  inv_mark {x : Rad} (hx : BlendTube p s s' x) :
    markInv q u (mark q u x) = x
  mark_inv {f : WallFn} (hf : MarkTube q u p s s' f) :
    mark q u (markInv q u f) = f
  inv_conj {f : WallFn} (hf : MarkTube q u p s s' f) :
    markInv q u (wconj f) = 0
  mark_lin : CLinOn (BlendTube p s s') (mark q u)
  inv_lin : CLinOn (MarkTube q u p s s') (markInv q u)
  mark_even {x : Rad} (hx : BlendTube p s s' x) :
    wEven (mark q u x) ↔ rflip x = x
  mark_price {x : Rad} (hx : BlendTube p s s' x) {a : ℝ} :
    Price a x → Price (a-3*U) (mark q u x)
  inv_price {f : WallFn} (hf : MarkTube q u p s s' f) {a : ℝ} :
    Price a f → Price (a+U) (markInv q u f)

  dt {f : WallFn} (hf : MarkTube q u p s s' f) :
    MarkTube q u p s s' (wdt f)
  regular {f : WallFn} (hf : MarkTube q u p s s' f) :
    RegularZ (U+2*p) f Set.univ
  pointwise {f : WallFn} (hf : MarkTube q u p s s' f) {a : ℝ} :
    Price a (wwnorm f) → Price (a-3*U) f

  response {f r : WallFn} {c : ℝ} (hc : c ≠ 0)
      (hf : MarkTube q u p s s' f) (hr : MarkTube q u p s s' r)
      (hdr : DriveMatch c f r) :
    PacketResponse q u U c f r

/-- Allowed packets in the inverse family statements: either sign, any bandwidth
up to p. We include zero explicitly for convenience. -/
def EitherMark [Zoom] (p : ℝ) (q u : K) (f : WallFn) : Prop :=
  f = 0 ∨ ∃ r s s', 0 < r ∧ r ≤ p ∧ RowPair r s s' ∧
    (MarkTube q u r s s' f ∨ MarkTube q u r s s' (wconj f))

class WallTheory : Prop where
  mark_packets [Zoom] {p U : ℝ} {s s' : RayRow} (q : K) {u : K}
      (hp : 0 < p) (hu : Narrow (10^20 * p) U u) (hr : RowPair p s s') :
    MarkPackets q u p U s s'

  wwnorm_price [Zoom] {a : ℝ} {f : WallFn}
      (hf : SmoothZ f Set.univ) : Price a f → Price a (wwnorm f)
  wwnorm_smul [Zoom] (b : K) {f : WallFn} (hf : SmoothZ f Set.univ) :
    wwnorm (b • f) = |b| * wwnorm f

  lifts_mark [Zoom] {X R : Type} [Reps X R] {s : Set X} {q u : X → K} {x : X → Rad}
      {U p : ℝ} (hu : ∀ t ∈ s, 0 < u t ∧ Price (-U) (u t) ∧ Price (-U) (u t)⁻¹)
      (hx : ∀ t ∈ s, RadBand p (x t))
      (lq : LiftsOn q s) (lu : LiftsOn u s) (lx : LiftPacket x s) :
    LiftPacket (fun t => mark (q t) (u t) (x t)) s

  /-- Holomorphic motion with q: the wall argument translates.
  In particular this applies to families of radiation tubes. -/
  arc_mark [Zoom] {q u : K → K} {x : K → Rad} {p : ℝ} (hp : 0 < p)
      (hu : ∀ t ∈ delta, 0 < u t ∧ High (2*p) (u t / u 0 - 1))
      (hx : ∀ t ∈ delta, RadBand p (x t)) (au : Arc u) (ax : Arc x) :
    Arc (fun t (y : KCyl) => mark (q t) (u t) (x t) (y.1 + q t, y.2))

  mark_zero [Zoom] (q u : K) : mark q u 0 = 0
  markInv_zero [Zoom] (q : K) {u : K} {p U : ℝ}
      (hp : 0 < p) (hu : Narrow (10^20 * p) U u) :
    markInv q u 0 = 0
  markAdj_zero [Zoom] (q : K) {u : K} {p U : ℝ}
      (hp : 0 < p) (hu : Narrow (10^20 * p) U u) :
    markAdj q u 0 = 0
  lifts_markInv [Zoom] {X R : Type} [Reps X R] {s : Set X}
      {q u : X → K} {f : X → WallFn} {a p V : ℝ} (hp : 0 < p)
      (hu : ∀ t ∈ s, ∃ U ≤ V, Narrow (10^20 * p) U (u t))
      (hf : ∀ t ∈ s, EitherMark p (q t) (u t) (f t))
      (bf : ∀ t ∈ s, Price a (f t))
      (lq : LiftsOn q s) (lu : LiftsOn u s) (lf : LiftPacket f s) :
    LiftPacket (fun t => markInv (q t) (u t) (f t)) s
  arc_markInv [Zoom] {q u : K → K} {f : K → WallFn} {p U : ℝ} (hp : 0 < p)
      (hu : ∀ t ∈ delta, Narrow (10^20 * p) U (u t))
      (hmove : ∀ t ∈ delta, High (5*p) (u t / u 0 - 1))
      (hf : ∀ t ∈ delta, EitherMark p (q t) (u t) (f t))
      (au : Arc u)
      (af : Arc (fun t (y : KCyl) => f t (y.1 + q t, y.2))) :
    Arc (fun t => markInv (q t) (u t) (f t))

export WallTheory (mark_packets wwnorm_price wwnorm_smul lifts_mark arc_mark mark_zero markInv_zero markAdj_zero
  lifts_markInv arc_markInv)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
