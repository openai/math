module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APICrossOpt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIGeometryDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs

/-!
# Optical estimates

For the classical probe we use the full twistor Z, not always assumed horizontal.
Energy normalization just asks for a price bound on Z. The optical potentials in
packet states use the Wigner expectation of the plane symbol. Here are their
invariances, regularity and size, as well as the AF self approximation.

ADS. The sharp price statements are at bandwidth p for
the profiles, separation (`Across`) also at cost p, losses ≤ 10^7 p. The width u
has a much bigger valuation U. Remember to multiply `optic` by u when using the
estimate with states installed with that width.

* The probe may be anywhere; we give derivative estimates in the form of Lipschitz
  bounds. In particular, the diagonal potential can be used off the broad plane.
* In a neighborhood of that plane the probe scale in the transverse direction is u,
  so we use coordinates `twLoc`. Then we can track even analytic arcs.
* There is also analyticity near a different broad plane for horizontal probes,
  including dependence on chart parameters.

Prices are valuation bounds (larger means smaller). The sign convention is optical:
the real symbol F is nonnegative off the singular set. In ADS notation
the cross delay compares (up to global normalization) to
`√(u*v) • optic ...`; our estimates usually factor out u as that is the
scale used to rescale both packets' twistor coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ComplexConjugate

class OpticTheory : Prop where
  /- Optical potential -/

  optic_lim [Zoom] {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (Z : Zond) :
    LimZ Filter.atTop (fun T => opticCut T a b Z) (optic a b Z)

  optic_lin [Zoom] {b : WallOsc} (hb : SoftZ b) (Z : Zond) :
    CLinOn SoftZ (fun a => optic a b Z)
  optic_anti [Zoom] {a : WallOsc} (ha : SoftZ a) (Z : Zond) :
    CAntiOn SoftZ (fun b => optic a b Z)
  optic_conj [Zoom] {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (Z : Zond) :
    conj (optic a b Z) = optic b a Z

  optic_hom [Zoom] {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (t : K) (Z : Zond) :
    optic a b (t • Z) = (t^2) • optic a b Z
  optic_twPhase [Zoom] {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (t : K) (Z : Zond) :
    optic a b (twPhase t Z) = optic a b Z
  optic_twFlip [Zoom] {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (Z : Zond) :
    optic a b (twFlip Z) = optic a b Z

  optic_wflip [Zoom] {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (Z : Zond) :
    optic (wflip a) (wflip b) Z = optic a b Z
  optic_wtime [Zoom] {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (t : K) (Z : Zond) :
    optic (wtime t a) (wtime t b) (twRot t Z) = optic a b Z
  optic_wspin [Zoom] {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (r : KS3) (Z : Zond) :
    optic (wspin r a) (wspin r b) (twWall (twSpin r (twCenter Z))) = optic a b Z
  optic_winvert [Zoom] {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (Z : Zond) :
    optic (winvert a) (winvert b) (twRot K.pi Z) = optic a b Z

  price_optic [Zoom] {p α β : ℝ} {a b : WallOsc}
      (hp : 0 < p) (ha : Band p a) (hb : Band p b) (pa : Price α a) (pb : Price β b)
      {Z : Zond} (hZ : Price (-p) Z) :
    Price (α+β - 10^4*p) (optic a b Z)

  lifts_optic [Zoom] {X R : Type} [Reps X R] {s : Set X} {a b : X → WallOsc}
      {p : ℝ} (ha : ∀ x ∈ s, Band p (a x)) (hb : ∀ x ∈ s, Band p (b x))
      (la : LiftPacket a s) (lb : LiftPacket b s)
      {Z : X → Zond} (lZ : LiftsOn Z s) :
    LiftsOn (fun x => optic (a x) (b x) (Z x)) s

  arc_optic [Zoom] {a b : K → WallOsc} {p : ℝ}
      (ha : ∀ t ∈ delta, Band p (a t)) (hb : ∀ t ∈ delta, Band p (b t))
      (aa : Arc a) (ab : Arc b) (Z : Zond) :
    Arc (fun t => optic (a t) (b t) Z)

  /-- The cutoff limit, uniformly in the probe and wave packets. -/
  approx_optic [Zoom] {p : ℝ} (hp : 0 < p) (c d : ℝ) :
    ∃ r : ℝ, ∀ {a b : WallOsc}, Band p a → Band p b → Price c a → Price c b →
      ∀ {Z : Zond}, Price (-p) Z → ∀ {T : K}, 0 < T → Low (-r) T →
      Price d (opticCut T a b Z - optic a b Z)

  hol_optic_broad [Zoom] {p : ℝ} (hp : 0 < p) {a b : WallOsc}
      (ha : Band p a) (hb : Band p b) {z : Sp} (pz : Price (-p) z) (hz : Low p z) (q : K) :
    Hol (optic a b) (disc (1000*p) (twBroad q z))

  optic_integralZ_left [Zoom] {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
      {a : X → WallOsc} {b : WallOsc}
      {p : ℝ} (ha : ∀ t ∈ μ.set, Band p (a t)) (la : LiftPacket a μ.set)
      (hb : SoftZ b) (Z : Zond) :
    optic (fun z => ∫ᶻ t, a t z ∂μ) b Z = ∫ᶻ t, optic (a t) b Z ∂μ

  optic_integralZ_right [Zoom] {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
      {a : WallOsc} {b : X → WallOsc}
      (ha : SoftZ a) {p : ℝ} (hb : ∀ t ∈ μ.set, Band p (b t)) (lb : LiftPacket b μ.set)
      (Z : Zond) :
    optic a (fun z => ∫ᶻ t, b t z ∂μ) Z = ∫ᶻ t, optic a (b t) Z ∂μ

  /- AF potential -/

  /-- Exact cutoff by Fourier support. -/
  afOpt_eq_cut [Zoom] {p : ℝ} (hp : 0 < p) {x y : Rad}
      (hx : Band p x) (hy : Band p y) {Z : Zond} (pZ : Price (-p) Z) (hZ : Low p Z.1)
      {T : K} (tpos : 0 < T) (hT : Low (-(20*p)) T) (L : K) :
    afOpt L x y Z = afOptCut T L x y Z

  afOpt_lin [Zoom] {y : Rad} (hy : SoftZ y) (L : K) (Z : Zond) :
    CLinOn SoftZ (fun x => afOpt L x y Z)
  afOpt_anti [Zoom] {x : Rad} (hx : SoftZ x) (L : K) (Z : Zond) :
    CAntiOn SoftZ (fun y => afOpt L x y Z)
  afOpt_conj [Zoom] {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (L : K) (Z : Zond) :
    conj (afOpt L x y Z) = afOpt L y x Z

  afOpt_hom [Zoom] {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (L t : K) (Z : Zond) :
    afOpt L x y (t • Z) = (t^2) • afOpt L x y Z
  afOpt_twPhase [Zoom] {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (L t : K) (Z : Zond) :
    afOpt L x y (twPhase t Z) = afOpt L x y Z

  afOpt_rspin [Zoom] {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (L : K)
      (r : KS3) (Z : Zond) :
    afOpt L (rspin r x) (rspin r y) (twSpin r Z) = afOpt L x y Z
  afOpt_rflip [Zoom] {x y : Rad} (hx : SoftZ x) (hy : SoftZ y) (L : K) (Z : Zond) :
    afOpt L (rflip x) (rflip y) (antip Z.1, antip Z.2) = afOpt L x y Z

  /-- Under spatial inversion symmetry, the slope in the log parameter is
  just test energy times the matrix element of the energy multiplier. -/
  afOpt_addL_even [Zoom] {x y : Rad} (hx : SoftZ x) (hy : SoftZ y)
      (ex : rflip x = x) (ey : rflip y = y) (L L' : K) (Z : Zond) :
    afOpt (L+L') x y Z =
      afOpt L x y Z + (L' * erg Z.1) • kip2 y (mADens 1 x)

  price_afOpt [Zoom] {p α β : ℝ} {x y : Rad}
      (hp : 0 < p) (hx : Band p x) (hy : Band p y) (px : Price α x) (py : Price β y)
      {L : K} (hL : Price 0 L) {Z : Zond} (pZ : Price (-p) Z) :
    Price (α+β - 10^4*p) (afOpt L x y Z)

  lifts_afOpt [Zoom] {X R : Type} [Reps X R] {s : Set X} {x y : X → Rad}
      {p : ℝ} (hx : ∀ t ∈ s, Band p (x t)) (hy : ∀ t ∈ s, Band p (y t))
      (lx : LiftPacket x s) (ly : LiftPacket y s)
      {L : X → K} {Z : X → Zond} (lL : LiftsOn L s) (lZ : LiftsOn Z s) :
    LiftsOn (fun t => afOpt (L t) (x t) (y t) (Z t)) s

  arc_afOpt [Zoom] {x y : K → Rad} {p : ℝ}
      (hx : ∀ t ∈ delta, Band p (x t)) (hy : ∀ t ∈ delta, Band p (y t))
      (ax : Arc x) (ay : Arc y) {L : K → K} (aL : Arc L) (Z : Zond) :
    Arc (fun t => afOpt (L t) (x t) (y t) Z)

  arc_afOpt_probe [Zoom] {x y : K → Rad} {p : ℝ} (hp : 0 < p)
      (hx : ∀ t ∈ delta, Band p (x t)) (hy : ∀ t ∈ delta, Band p (y t))
      (ax : Arc x) (ay : Arc y) {L : K → K} (aL : Arc L)
      {Z : K → Zond} (aZ : Arc Z) (pZ : Price (-p) (Z 0)) (hZ : Low p (Z 0).1)
      (iZ : ∀ t ∈ delta, High (100*p) (Z t - Z 0)) :
    Arc (fun t => afOpt (L t) (x t) (y t) (Z t))

  /- Sharp pricing -/

  price_optic_self [Zoom] {p U : ℝ} {x y : Rad} {u : K} (hp : 0 < p)
      (hu : Narrow (10^17*p) U u) (hx : RadSmall p x) (hy : RadSmall p y)
      {Z : Zond} (pZ : Price (-p) Z) (q : K) :
    Price (-(10^7*p)) (u • optic (inst q u x) (inst q u y) Z)

  lip_optic_self [Zoom] {p U : ℝ} {x y : Rad} {u : K} (hp : 0 < p)
      (hu : Narrow (10^17*p) U u) (hx : RadSmall p x) (hy : RadSmall p y)
      {Z Z' : Zond} (pZ : Price (-p) Z) (pZ' : Price (-p) Z')
      {d : ℝ} (h : Price d (Z - Z')) (q : K) :
    Price (d - U - 10^7*p)
      (u • (optic (inst q u x) (inst q u y) Z - optic (inst q u x) (inst q u y) Z'))

  /-- In a diagonal matrix element (i.e. in a single packet chart), the Lipschitz
  loss improves away from either broad plane. -/
  lip_optic_self_far [Zoom] {p U : ℝ} {x y : Rad} {u : K} (hp : 0 < p)
      (hu : Narrow (10^17*p) U u) (hx : RadSmall p x) (hy : RadSmall p y)
      {Z Z' : Zond} (pZ : Price (-p) Z) (pZ' : Price (-p) Z')
      {d : ℝ} (h : Price d (Z - Z'))
      {r : ℝ} (hr : 0 ≤ r) {q : K}
      (hz : Low r (twUnmove q Z).1) (hζ : Low r (twUnmove q Z).2) :
    Price (d - r - 10^7*p)
      (u • (optic (inst q u x) (inst q u y) Z - optic (inst q u x) (inst q u y) Z'))

  price_optic_cross [Zoom] {p U V : ℝ} {x y : Rad} {u v q q' : K} (hp : 0 < p)
      (hu : Narrow (10^17*p) U u) (hv : Narrow (10^17*p) V v)
      (hx : RadSmall p x) (hy : RadSmall p y)
      (hq : Across p q q') (hm : V ≤ U)
      {Z : Zond} (pZ : Price (-p) Z) :
    Price (U + V - 10^7*p) (u • optic (inst q u x) (inst q' v y) Z)

  lip_optic_cross [Zoom] {p U V : ℝ} {x y : Rad} {u v q q' : K} (hp : 0 < p)
      (hu : Narrow (10^17*p) U u) (hv : Narrow (10^17*p) V v)
      (hx : RadSmall p x) (hy : RadSmall p y)
      (hq : Across p q q') (hm : V ≤ U)
      {Z Z' : Zond} (pZ : Price (-p) Z) (pZ' : Price (-p) Z')
      {d : ℝ} (h : Price d (Z - Z')) :
    Price (d + V - 10^7*p)
      (u • (optic (inst q u x) (inst q' v y) Z - optic (inst q u x) (inst q' v y) Z'))

  /-- Second-moment (variance) estimate, by duality. -/
  price_optic_variance [Zoom] {p U : ℝ} {x : Rad} {u : K} (hp : 0 < p)
      (hu : Narrow (10^17*p) U u) (hx : RadSmall p x)
      {b : WallOsc} (hb : SoftZ b) (pb : Price 0 (knorm2 b))
      {Z : Zond} (pZ : Price (-p) Z) (hZ : twHorizontal Z) (q : K) :
    Price (-(10^7*p)) (u • optic (inst q u x) b Z)

  /-- Self optical AF asymptotic to second order. -/
  optic_self_af [Zoom] {p U : ℝ} {x y : Rad} {u : K} (hp : 0 < p)
      (hu : Narrow (10^17*p) U u) (hx : RadSmall p x) (hy : RadSmall p y)
      {Z : Zond} (pZ : Price (-p) Z) (hz : Low p Z.1) (q : K) :
    Price (2*U - 10^7*p)
      (u • optic (inst q u x) (inst q u y) (twLoc q u Z) - afOpt (-K.log u) x y Z)

  arc_optic_self [Zoom] {x y : K → Rad} {p U : ℝ} (hp : 0 < p)
      {u : K} (hu : Narrow (10^17*p) U u)
      (hx : ∀ t ∈ delta, Band p (x t)) (hy : ∀ t ∈ delta, Band p (y t))
      (ax : Arc x) (ay : Arc y)
      {Z : K → Zond} (aZ : Arc Z) (pZ : Price (-p) (Z 0)) (hz : Low p (Z 0).1)
      (iZ : ∀ t ∈ delta, High (10^7*p) (Z t - Z 0)) (q : K) :
    Arc (fun t => optic (inst q u (x t)) (inst q u (y t)) (twLoc q u (Z t)))

  /-- Arcs near a transverse broad plane. Here we also allow chart motion.
  There is no comparison of the widths; v can even be arbitrarily small. -/
  arc_optic_across [Zoom] {p : ℝ} (hp : 0 < p) {q q' v r : K → K}
      (av : Arc v) (aq : Arc q) (aq' : Arc q') (ar : Arc r)
      (hv : 0 < v 0) (iv : ∀ t ∈ delta, High (10^7*p) (v t / v 0 - 1))
      (hq : Across p (q 0) (q' 0)) (iq : ∀ t ∈ delta, High (10^7*p) (q t - q 0))
      (iq' : ∀ t ∈ delta, High (10^7*p) (q' t - q' 0))
      (pr : ∀ t ∈ delta, Price (10^7*p) (r t))
      {y y' : K → Rad}
      (hy : ∀ t ∈ delta, Band p (y t)) (hy' : ∀ t ∈ delta, Band p (y' t))
      (ay : Arc y) (ay' : Arc y')
      {Z : K → Zond} (aZ : Arc Z) (pZ : Price (-p) (Z 0)) (hz : Low p (Z 0).1)
      (iZ : ∀ t ∈ delta, High (10^7*p) (Z t - Z 0))
      (h : ∀ t ∈ delta, twHorizontal (twLoc (q t) (r t) (Z t))) :
    Arc (fun t => optic (inst (q' t) (v t) (y t)) (inst (q' t) (v t) (y' t))
      (twLoc (q t) (r t) (Z t)))

  /- Retained through field -/

  /-- Spin phase reduction of the drop on the broad plane. -/
  optic_broad [Zoom] {y y' : Rad} (hy : SoftZ y) (hy' : SoftZ y')
      {v : K} (hv : 0 < v) (q q' : K) (z : Sp) :
    v • optic (inst q' v y) (inst q' v y') (twBroad q z) =
      erg z • crossOpt q q' v y y' (dir z)

  crossOpt_conj [Zoom] {y y' : Rad} (hy : SoftZ y) (hy' : SoftZ y')
      {v : K} (hv : 0 < v) (q q' : K) (n : KS2) :
    conj (crossOpt q q' v y y' n) = crossOpt q q' v y' y n

  crossOpt_even [Zoom] {y y' : Rad} (hy : ess y) (hy' : ess y')
      (ey : rflip y = y) (ey' : rflip y' = y')
      {v : K} (hv : 0 < v) (q q' : K) (n : KS2) :
    crossOpt q q' v y y' (-n) = crossOpt q q' v y y' n

  lifts_crossOpt [Zoom] {X R : Type} [Reps X R] {s : Set X} {y y' : X → Rad}
      {p : ℝ} (hy : ∀ t ∈ s, Band p (y t)) (hy' : ∀ t ∈ s, Band p (y' t))
      (ly : LiftPacket y s) (ly' : LiftPacket y' s)
      {q q' v : X → K} (hv : ∀ t ∈ s, 0 < v t)
      (lq : LiftsOn q s) (lq' : LiftsOn q' s) (lv : LiftsOn v s) :
    LiftPacket (fun t => crossOpt (q t) (q' t) (v t) (y t) (y' t)) s

  arc_crossOpt [Zoom] {y y' : K → Rad} {p : ℝ}
      (hy : ∀ t ∈ delta, Band p (y t)) (hy' : ∀ t ∈ delta, Band p (y' t))
      (ay : Arc y) (ay' : Arc y') {v : K} (hv : 0 < v) (q q' : K) :
    Arc (fun t => crossOpt q q' v (y t) (y' t))

  regular_crossOpt [Zoom] {p : ℝ} (hp : 0 < p)
      {y y' : Rad} (hy : Band p y) (hy' : Band p y')
      {v : K} (hv : 0 < v) (q q' : K) :
    RegularZ (10*p) (crossOpt q q' v y y') Set.univ

  price_crossOpt [Zoom] {p V : ℝ} {v : K} (hp : 0 < p) (hv : Narrow (10^17*p) V v)
      {y y' : Rad} (hy : RadSmall p y) (hy' : RadSmall p y') (q q' : K) :
    Price (-(10^7*p)) (crossOpt q q' v y y')

export OpticTheory (optic_lim optic_lin optic_anti optic_conj optic_hom optic_twPhase optic_twFlip
  optic_wflip optic_wtime optic_wspin optic_winvert price_optic lifts_optic arc_optic approx_optic
  hol_optic_broad optic_integralZ_left optic_integralZ_right afOpt_eq_cut afOpt_lin afOpt_anti
  afOpt_conj afOpt_hom afOpt_twPhase afOpt_rspin afOpt_rflip afOpt_addL_even price_afOpt
  lifts_afOpt arc_afOpt arc_afOpt_probe price_optic_self lip_optic_self lip_optic_self_far
  price_optic_cross lip_optic_cross price_optic_variance optic_self_af arc_optic_self
  arc_optic_across optic_broad crossOpt_conj crossOpt_even lifts_crossOpt arc_crossOpt
  regular_crossOpt price_crossOpt)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
