module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Measure.LanternMeasureSolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI

/-!
# Launch formulas for the bridge

The optical pattern can be described quite explicitly at launch. We want the
specified restricted launch momentum, including a free function controlling
the initial radial velocity, **and** the decomposition into a base phase
and a tilted tiling; this determines small correction terms in both phases.

All years use the same deck slope close to the pitch on a plate. The deck slope
is prepared in advance (independent of year and weather).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.FPrice ZoomCalc.ZMove KArith
section
open scoped ZoomCalc.ZMove.Side ZoomCalc.ZRead

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Geod

/-! ## The fixed deck slope -/

/-- A rational just to the left of a given real number. -/
def farthing [Grain] (g : Plate) : ℚ :=
  Classical.epsilon fun q => (g.pitch - q / Real.sqrt 27) ∈
    Set.Icc (Grain.p ^ 30) (2 * Grain.p ^ 30)

section
open scoped RealLinear
variable [Grain] (g : Plate)

def slope : ℝ := farthing g / Real.sqrt 27

def denom : ℝ := (farthing g).den

lemma denom_pos : 0 < denom g := Nat.cast_pos.mpr (farthing g).den_pos

theorem slope_mem : (g.pitch - slope g) ∈ Set.Icc (Grain.p ^ 30) (2 * Grain.p ^ 30) := by
  have hn : 0 < Real.sqrt 27 := by positivity
  obtain ⟨q,h,k⟩ := exists_rat_btwn (mul_lt_mul_of_pos_right (show
    g.pitch - 2 * Grain.p ^ 30 < g.pitch - Grain.p ^ 30 by
      rlinear [pow_pos Grain.pos 30]) hn)
  apply Classical.epsilon_spec (p := fun q : ℚ => (g.pitch - q / Real.sqrt 27) ∈
    Set.Icc (Grain.p ^ 30) (2 * Grain.p ^ 30))
  rw [← div_lt_iff₀ hn] at k
  rw [← lt_div_iff₀ hn] at h
  exact ⟨q, by rlinear [k], by rlinear [h]⟩

end

/-! ## Launch data -/

/-- Extra operations, to use one set of formulas over ℝ and K. -/
class Ocean (A : Type) where
  patch : Vec4 A → Vec4 A
  mast : Vec4 A → Mat4 A
  unwrap : A → Vec4 A → Vec4 A
  rise : A → A

instance : Ocean ℝ := ⟨Ax.polar, Ax.polarJac, Ax.polarInv, Real.smoothTransition⟩
instance [Zoom] : Ocean K := ⟨AxK.polar, AxK.polarJac, AxK.polarInv, K.smoothTransition⟩

/-- Parameters of a chart before fixing dynamic inputs (ledger). -/
structure Keel (A : Type) where
  g : Plate
  e : Bool
  spin : A
  gain : A

section
variable {A : Type} [Field A] [Hall.Scalar A] [Ocean A] [Grain]
open Hall.Scalar (sqrt real)

/-- A symmetrical cutoff to `[-r,r]`; only active in the outer
`10⁻⁵` relative width or beyond. -/
def tuck (r z : A) : A :=
  z * Ocean.rise (100000 * (1 - z/r)) * Ocean.rise (100000 * (1 + z/r))

def reserve : A := real (Grain.p ^ 30)
def beta : A := sqrt 3 / 100000

namespace Keel

variable (k : Keel A)

/-- Wing sign. -/
def σ := (Wing.sign k.e : A)

def deck : A := real (slope k.g)
def pitch : A := real k.g.pitch
def diff : A := k.pitch - k.deck
def lat : A := real k.g.lat
def start : A := real k.g.start
def vel : A := real k.g.vel

def oval (l : Launch A) : Vec4 A :=
  vec4 (k.σ * sqrt 27 * l 0) (k.σ * l 1) (3 + sqrt 3 * l 2) (k.σ * k.lat)

def mast : Vec4 A := vec4 (k.σ * sqrt 27) 0 0 k.σ

/-- Gap in pitch. Changes slowly in the physical units, but
uniformly very small (extend with a cutoff). -/
def gap (l : Launch A) := k.diff + beta * tuck reserve (l 2)

def tilt (l : Launch A) := 9 * k.diff / k.gap l

variable (d : Ledger A)

/-- Provides some freedom in the launch velocities. For bridges, we
use it to graze. For mates, this is constant. -/
def angle (l : Launch A) : A :=
  if k.g = .eq then
    let q := dec k.spin k.e (l,0);
    -(k.σ * d.graze.ζ (q 0) (q 2) (q 1)) / 3
  else -k.spin * k.vel / sqrt 3

def song (l : Launch A) :=
  (l 0 + k.deck * l 1) + k.gap l * (k.angle d l / beta)

/-- The launches. Momentum in the coordinates (T,z,ρ). -/
def guide : Guide A where
  g := d.nom
  q l := Ocean.patch (k.oval l)
  lead l := Ocean.mast (k.oval l) *ᵥ k.mast
  j l := k.tilt l • vec3 1 (k.deck + k.gap l) (k.angle d l)

/--
Tile jump is affine. The angle corrections cancel in the weighted
combination to give exactly the desired restricted momentum.
-/
def fringe : Fringe A where
  tile l := k.gain * k.song d l
  base l := 9 * k.diff * (l 1 - k.angle d l / beta)
  tilt l := k.tilt l / k.gain
  focus := 0
  bias := 0

/-- Clipping to a safe slab. -/
def tack (q : Vec4 A) : Vec4 A :=
  vec4 (q 0) (q 1)
    (tuck (961 / 10000) (q 2 - 156 / 1000) + 156 / 1000)
    (tuck (12495 / 10000) (q 3 + k.start) - k.start)

/-- Recover the unwrapped coordinates (expect longitude displacement
from launch bounded away from ±π/2). -/
def view (φ : A) (u : Vec4 A) : Vec4 A :=
  let v := Ocean.unwrap φ u
  vec4 (v 0) (v 1) ((v 2 - 3) / k.spin) (v 3)

end Keel
end

namespace Raw
variable [Grain] (τ : ℝ) (k : Keel ℝ) (d : Ledger ℝ)

/-- Clipped chart. -/
def path (q : Vec4 ℝ) : Vec4 ℝ :=
  let l := enc k.spin k.e (k.tack q)
  (Geod.Raw.run τ (k.guide d) l.1 ((k.guide d).j l.1) l.2).1

def pos (a : Coord ℝ) := path τ k d (dec k.spin k.e a)

def run (q : Vec4 ℝ) := k.view (q 1) (path τ k d q)
end Raw

variable [Zoom]

namespace Keel
variable [Grain] (k : Keel K) (d : Ledger K)

/-- Clipped chart. -/
def path (q : K4) : K4 :=
  (k.guide d).Z (enc k.spin k.e (k.tack q))

def pos (a : Coord K) := k.path d (dec k.spin k.e a)
def run (q : K4) := k.view (q 1) (k.path d q)
end Keel

/-! ## Bounds for clipping -/

lemma tuck_zero {r z : K} (hr : 0 < r) (h : r ≤ |z|) : tuck r z = 0 := by
  unfold tuck
  change z * K.smoothTransition _ * K.smoothTransition _ = _
  rcases le_abs.mp h with h|h
  · rw [K.smoothTransition.zero_of_nonpos (by karith [ (one_le_div hr).mpr h ]),
      mul_zero, zero_mul]
  · rw [K.smoothTransition.zero_of_nonpos (a := _ * (1+_)) (by
      karith [ (one_le_div hr).mpr h ]), mul_zero]

lemma tuck_bound {r : K} (hr : 0 < r) (z : K) : |tuck r z| ≤ r := by
  rcases le_total r |z| with h|h
  · rw [tuck_zero hr h, abs_zero]
    exact hr.le
  unfold tuck
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ Ocean.rise _ from K.smoothTransition.nonneg _),
    abs_of_nonneg (show 0 ≤ Ocean.rise _ from K.smoothTransition.nonneg _), mul_assoc]
  refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) h
  exact (mul_le_of_le_one_left (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)).trans (K.smoothTransition.le_one _)

lemma tuck_self {r z : K} (hr : 0 < r) (h : |z| ≤ 0.99999*r) : tuck r z = z := by
  unfold tuck
  change z * K.smoothTransition _ * K.smoothTransition _ = _
  have hh : |z/r| ≤ 0.99999 := by rwa [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  rw [K.smoothTransition.one_of_one_le (by karith [(abs_le.mp hh).1,(abs_le.mp hh).2]),
    K.smoothTransition.one_of_one_le (by karith [(abs_le.mp hh).1,(abs_le.mp hh).2]), mul_one, mul_one]

variable [Grain]

lemma reserve_pos : 0 < (reserve : K) := by
  have := K.real_strictMono (pow_pos Grain.pos 30)
  rwa [map_zero] at this

lemma reserve_exact : ExactPrice 0 (reserve : K) := ExactPrice.real (pow_pos Grain.pos 30).ne'

omit [Grain] in
lemma beta_pos : 0 < (beta : K) :=
  div_pos (K.sqrt_pos.mpr (by karith)) (by karith)

omit [Grain] in
lemma beta_le : (beta : K) ≤ 1 / 1000 := by
  change K.sqrt 3 / _ ≤ _
  karith [K.sq_sqrt (by karith : (0:K) ≤ 3), sq_nonneg (K.sqrt 3 - 1)]

namespace Keel
variable (k : Keel K)

lemma diff_mem : k.diff ∈ Set.Icc reserve (2*reserve) := by
  have h := K.real_strictMono.monotone (slope_mem k.g).1
  have j := K.real_strictMono.monotone (slope_mem k.g).2
  rw [map_sub] at h j
  rw [map_mul, map_ofNat] at j
  exact ⟨h,j⟩

lemma gap_mem (l : Launch K) : k.gap l ∈ Set.Icc (reserve/2) (3*reserve) := by
  have h := abs_le.mp (tuck_bound reserve_pos (l 2))
  have q := mul_le_mul_of_nonneg_right beta_le reserve_pos.le
  unfold gap
  exact ⟨by karith [k.diff_mem.1,mul_le_mul_of_nonneg_left h.1 beta_pos.le,q,reserve_pos],
    by karith [k.diff_mem.2,mul_le_mul_of_nonneg_left h.2 beta_pos.le,q,reserve_pos]⟩

lemma gap_pos (l : Launch K) : 0 < k.gap l := by karith [(k.gap_mem l).1,reserve_pos]

lemma gap_exact (l : Launch K) : ExactPrice 0 (k.gap l) := by
  zprice +sign [(k.gap_mem l).1,(k.gap_mem l).2,reserve_exact,reserve_pos]

omit [Grain] in
lemma tack_self {q : K4} (h : q ∈ k.g.slab (-1e-5)) : k.tack q = q := by
  have h3 : |q 3 + k.start| ≤ _ := add_comm (K.real k.g.start) (q 3) ▸ h.2
  unfold tack
  rw [tuck_self (by karith) (by rw [abs_le]; constructor <;> karith [h.1.1,h.1.2]),
    sub_add_cancel, tuck_self (by karith) (by karith [h3]), add_sub_cancel_right]
  ext i; fin_cases i <;> rfl

omit [Grain] in
lemma tack_mem (q : K4) : k.tack q ∈ k.g.slab (-5e-4) := by
  have h := abs_le.mp (tuck_bound (r := 961 / 10000) (by karith) (q 2 - 156/1000))
  refine ⟨?_,?_⟩
  · change tuck _ _ + 156/1000 ∈ _
    exact ⟨by karith [h.1], by karith [h.2]⟩
  · change |k.start + (tuck _ _ - k.start)| ≤ _
    rw [add_sub_cancel]
    exact (tuck_bound (by karith) _).trans (by karith)

end Keel
section
omit [Grain]
variable {A R : Type} [Reps A R] {S : Set A}

@[scoped zmove]
lemma arc3 {a b c : K → K} (ha : Arc a) (hb : Arc b) (hc : Arc c) :
    Arc (fun t => vec3 (a t) (b t) (c t)) := by
  intro i
  fin_cases i <;> assumption

@[scoped zmove]
lemma lifts3 {a b c : A → K}
    (ha : LiftsOn a S) (hb : LiftsOn b S) (hc : LiftsOn c S) :
    LiftsOn (fun t => vec3 (a t) (b t) (c t)) S := by
  apply LiftsOn.pi
  intro i
  fin_cases i <;> assumption

@[scoped zmove]
lemma arc4 {a b c d : K → K} (ha : Arc a) (hb : Arc b) (hc : Arc c) (hd : Arc d) :
    Arc (fun t => vec4 (a t) (b t) (c t) (d t)) := by
  intro i
  fin_cases i <;> assumption

@[scoped zmove]
lemma lifts4 {a b c d : A → K}
    (ha : LiftsOn a S) (hb : LiftsOn b S) (hc : LiftsOn c S) (hd : LiftsOn d S) :
    LiftsOn (fun t => vec4 (a t) (b t) (c t) (d t)) S := by
  apply LiftsOn.pi
  intro i
  fin_cases i <;> assumption

end

/-! ## Analyticity of the launch pattern

Given arc movements of the angle parameter and launch labels, only
need price-zero increments in the radial input.
-/

omit [Grain] in
lemma tuck_arc [ElemTheory] {r : K} (hr : Low 0 r) {z : K → K}
    (hz : Arc z) (hm : ∀ t ∈ delta, Price 0 (z t - z 0)) :
    Arc (fun t => tuck r (z t)) := by
  change Arc (fun t => _ * K.smoothTransition _ * K.smoothTransition _)
  zmove [hz]
  all_goals
    intro t ht
    rw [← mul_sub]
    first | rw [sub_sub_sub_cancel_left, ← sub_div] | rw [add_sub_add_left_eq_sub, ← sub_div]
    zprice [hm t ht,hr]

omit [Grain] in
lemma tuck_lifts (r : K) : Lifts (tuck r) := by
  change Lifts (fun z => _ * K.smoothTransition _ * K.smoothTransition _)
  zmove

namespace Keel
variable (k : Keel K)

lemma gap_arc [ElemTheory] {l : K → Launch K} (hl : Arc l)
    (hm : ∀ t ∈ delta, Price 0 (l t 2 - l 0 2)) :
    Arc (fun t => k.gap (l t)) :=
  (Arc.const _).add ((Arc.const _).mul (tuck_arc reserve_exact.low (hl.apply 2) hm))

lemma gap_lifts : Lifts k.gap := by unfold gap; zmove [tuck_lifts]; zside
lemma tilt_lifts : Lifts k.tilt := by
  unfold tilt
  zmove [k.gap_lifts]
  exact fun x _ => (k.gap_pos x).ne'

structure Sings (d : K → Ledger K) (l : K → Launch K) : Prop where
  j : Arc (fun t => (k.guide (d t)).j (l t))
  tile : Arc (fun t => (k.fringe (d t)).tile (l t))
  base : Arc (fun t => (k.fringe (d t)).base (l t))
  tilt : Arc (fun t => (k.fringe (d t)).tilt (l t))

lemma sings [ElemTheory] [ArcTheory]
    {d : K → Ledger K} {l : K → Launch K} (ha : Arc (fun t => k.angle (d t) (l t)))
    (hl : Arc l) (hm : ∀ t ∈ delta, Price 0 (l t 2 - l 0 2)) :
    k.Sings d l := by
  have g := k.gap_arc hl hm
  have t : Arc (fun t => k.tilt (l t)) :=
    (Arc.const _).div g (fun _ _ => (k.gap_exact _).price) (k.gap_exact _).low
  constructor <;> simp only [guide, fringe, song] <;> zmove [ha,hl,g,t]

/-- Broad launch hypotheses (`w` pays for variation of the angle field). -/
structure Tuned (d : K → Ledger K) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  exact : ExactPrice 0 k.gain
  uniform : UniformZ w (fun z : K × Launch K => k.angle (d z.1) z.2)
  bound (v l) : Price 0 (k.angle (d v) l)

variable [ElemTheory] [ArcTheory] {k : Keel K} {d : K → Ledger K} {w : ℝ}

namespace Tuned
variable (o : k.Tuned d w)
include o

lemma sings (x : K × Launch K) {z : K → K × Launch K}
    (hz : Arc z) (hm : Set.MapsTo z delta (disc w x)) :
    k.Sings (fun t => d (z t).1) (fun t => (z t).2) :=
  k.sings (o.uniform.hol x hz hm) hz.snd (fun t ht => by
    have h : Price 0 (z t - z 0) := by
      rw [← sub_sub_sub_cancel_right _ _ x]
      zprice [hm ht, hm zero_mem_delta, o.nonneg]
    exact h.snd.apply 2)

lemma tile : UniformZ w
    (fun z : K × Launch K => (k.fringe (d z.1)).tile z.2) where
  hol x _ hz hm := (o.sings x hz hm).tile
  lifts := by
    simp only [fringe,song]
    zmove [o.uniform.lifts,k.gap_lifts,k.tilt_lifts]; zside

lemma base : UniformZ w
    (fun z : K × Launch K => (k.fringe (d z.1)).base z.2) where
  hol x _ hz hm := (o.sings x hz hm).base
  lifts := by
    simp only [fringe]
    zmove [o.uniform.lifts]

lemma tilt : UniformZ w
    (fun z : K × Launch K => (k.fringe (d z.1)).tilt z.2) where
  hol x _ hz hm := (o.sings x hz hm).tilt
  lifts := by
    simp only [fringe]
    zmove [o.uniform.lifts,k.gap_lifts,k.tilt_lifts]; zside

lemma j : UniformZ w
    (fun z : K × Launch K => (k.guide (d z.1)).j z.2) where
  hol x _ hz hm := (o.sings x hz hm).j
  lifts := by
    simp only [guide]
    zmove [o.uniform.lifts,k.gap_lifts,k.tilt_lifts]; zside

lemma fringe_joint (v l) : Fringe.Joint w (fun v => k.fringe (d v)) v l where
  launch := by
    refine ⟨o.nonneg, ?_, ?_⟩
    · intro z hz hm
      obtain ⟨_,t,b,s⟩ := o.sings _ hz hm
      exact (t.sub (Arc.const _)).pair ((b.sub (Arc.const _)).pair (s.pair (Arc.const ((0:K), (0:Launch K)))))
    · rintro ⟨v',l'⟩ h
      have h' : Price 0 (l'-l) := by
        have : Price 0 ((v',l') - (v,l)) := by zprice [h,o.nonneg]
        exact this.snd
      simp only [Fringe.probe, fringe, song, Pi.zero_apply, ← mul_sub]
      have b : ExactPrice 0 (beta : K) := by
        change ExactPrice 0 (K.sqrt 3 / _)
        fprice <;> karith
      change Price _ (_,_, k.tilt l' / _, _, _)
      rw [add_sub_add_comm, add_sub_add_comm, ← mul_sub, sub_sub_sub_comm]
      have c : Price 0 k.deck := Price.real _
      have d' : Price 0 k.diff := (Price.real _).sub c
      unfold Keel.tilt
      have hh (i) : Price 0 (l' i - l i) := h'.apply i
      fprice [c,d',b,o.exact,k.gap_exact,o.bound,hh] with [o.nonneg]

end Tuned

end Keel

section
omit [Grain]
variable {X : Type} [Add X] [SMul K X]
  {x v : X} {f : X → K} {a : K}

lemma dmul (c : K) (h : HasDifZ f x v a) :
    HasDifZ (fun y => c * f y) x v (c * a) := by
  simpa only [zero_mul,zero_add] using (HasDifZ.const c).mul h

lemma ddiv (c : K) (h : HasDifZ f x v a) :
    HasDifZ (fun y => f y / c) x v (a / c) := by
  simpa only [div_eq_mul_inv,mul_zero,add_zero] using h.mul (.const c⁻¹)

lemma dshift (c : K) (h : HasDifZ f x v a) :
    HasDifZ (fun y => c + f y) x v a := by
  simpa only [zero_add] using (HasDifZ.const c).add h

end

namespace Keel
variable (k : Keel K)

def clear (l : Launch K) : Prop :=
  ∀ y ∈ disc 0 l, tuck reserve (y 2) = y 2

lemma clear_of_small {l : Launch K} (h : |l 2| ≤ reserve / 2) : clear l := by
  intro y hy
  apply tuck_self reserve_pos
  have hx : High 0 (y 2 - l 2) := High.apply hy 2
  have : |y 2 - l 2| ≤ reserve / 4 := by zprice +sign [hx,reserve_exact,reserve_pos]
  have t := abs_sub_le (y 2) (l 2) 0
  simp only [sub_zero] at t
  karith [t,h,this,reserve_pos]

lemma gap_has {l : Launch K} (h : clear l) (u : Launch K) :
    HasDifZ k.gap l u (beta * u 2) := by
  refine (dshift k.diff (dmul beta ((HasDifZ.id (x:=l) (v:=u)).apply 2))).congr ?_
  filter_upwards [disc_mem_nhdsZ 0] with y hy
  rw [gap,h y hy]

lemma tilt_has {l : Launch K} (h : clear l) (u : Launch K) :
    HasDifZ k.tilt l u (- (k.tilt l * (beta * u 2)) / k.gap l) := by
  have := (HasDifZ.const (9*k.diff)).div (k.gap_has h u) (k.gap_pos l).ne'
  rw [tilt, div_mul_eq_mul_div, ← neg_div, div_div]
  rw [zero_mul,zero_sub,pow_two] at this
  exact this

lemma tile_has {d : Ledger K} {l u : Launch K} {a : K}
    (h : clear l) (ha : HasDifZ (k.angle d) l u a) :
    HasDifZ (k.fringe d).tile l u (k.gain *
      (u 0 + k.deck * u 1 + (k.angle d l * u 2 + k.gap l * (a / beta)))) := by
  let hu := HasDifZ.id (x:=l) (v:=u)
  rw [show k.angle d l * u 2 = beta * u 2 * (k.angle d l / beta) by field_simp [beta_pos.ne']]
  exact dmul _ (((hu.apply 0).add (dmul _ (hu.apply 1))).add
    ((k.gap_has h u).mul (ddiv _ ha)))

/-- The momentum decomposition, including the angle corrections. -/
lemma score {d : Ledger K} {l u : Launch K} {a : K} (hg : k.gain ≠ 0)
    (h : clear l) (ha : HasDifZ (k.angle d) l u a) :
    (k.guide d).j l ⬝ᵥ u =
      difZ (k.fringe d).base l u + (k.fringe d).tilt l * difZ (k.fringe d).tile l u := by
  have b : HasDifZ (k.fringe d).base l u (9*k.diff * (u 1 - a/beta)) :=
    dmul _ (((HasDifZ.id (x:=l) (v:=u)).apply 1).sub (ddiv _ ha))
  rw [b.difZ,(k.tile_has h ha).difZ]

  simp only [guide, fringe]
  rw [← mul_assoc, div_mul_cancel₀ _ hg]
  rw [show 9*k.diff = k.tilt l * k.gap l by rw [tilt,div_mul_cancel₀ _ (k.gap_pos l).ne']]
  simp [dotProduct, Fin.sum_univ_succ]
  karith

omit [Grain] in
lemma fair_launch {A : Type} [Prices A] [Arcs A]
    {w : ℝ} {v l} {f : K × Launch K → A} (h : FairZ w (v,l) f) :
    FairZ w l (fun y => f (v,y)) := by
  have pair : Set.MapsTo (fun y => (v,y)) (disc w l) (disc w (v,l)) := by
    intro y hy
    change High w (v-v,y-l)
    rw [sub_self]
    exact High.zero.pair hy
  exact ⟨h.nonneg, fun _ hz hm => h.hol ((Arc.const _).pair hz) (pair.comp hm),
    fun _ hy => h.bound _ (pair hy)⟩

namespace Tuned
variable [ElemTheory] [ArcTheory] {k : Keel K} {d : K → Ledger K} {w : ℝ}
    (o : k.Tuned d w)
include o

omit [ElemTheory] [Grain] in
lemma angleHol (v l) : HolAt (k.angle (d v)) l :=
  HolAt.comp (x:=l) (f:=fun y => (v,y)) ((o.uniform.hol (v,l)).at_disc mem_disc_self) ((HolAt.const v).pair .id)

lemma fringe_ready {l} (h : clear l) (v) :
    (k.fringe (d v)).Ready w (k.guide (d v)) l where
  wide := fair_launch (o.fringe_joint v l).launch
  slope y hy := by
    have cy : clear y := by
      intro z hz
      apply h
      change High 0 (z - l)
      rw [← sub_add_sub_cancel z y]
      zprice [hy,hz,o.nonneg]
    funext i
    have := k.score o.exact.low.ne_zero cy ((o.angleHol v y).hasDifZ (Pi.single i 1))
    rw [dotProduct_single,mul_one] at this
    exact this
  bias_j := dotProduct_zero _
  bias_tile := difZ_dir_zero _ _

end Tuned
end Keel

/-! ## Clipping is free -/

section
omit [Grain]
variable [ElemTheory]

lemma tuck_fair {r : K} (hr : 0 < r) (he : ExactPrice 0 r) (z : K) :
    FairZ 0 z (tuck r) := by
  refine ⟨le_rfl, fun _ hf hm => tuck_arc he.low hf fun t ht => ?_, fun y _ => ?_⟩
  · rw [← sub_sub_sub_cancel_right _ _ z]
    zprice [hm ht,hm zero_mem_delta]
  · zprice +sign [he,tuck_bound hr y]

lemma tuck_high [ArcTheory] {r : K} (hr : 0 < r) (he : ExactPrice 0 r)
    {p : ℝ} (hp : 0 ≤ p) {x y : K} (h : High p (y-x)) :
    High p (tuck r y - tuck r x) := by
  simpa only [mul_zero,sub_zero] using (tuck_fair hr he x).high_sub (by zprice [h,hp]) h

namespace Keel
variable (k : Keel K)

omit [ElemTheory] in
lemma tack_lifts : Lifts k.tack := by unfold tack; zmove [tuck_lifts] <;> zside

lemma tack_arc {f : K → K4} (hf : Arc f) (hp : ∀ t ∈ delta, Price 0 (f t - f 0)) :
    Arc (fun t => k.tack (f t)) := by
  unfold tack
  zmove [tuck_arc,hf]
  · zprice []
  · intro t ht
    rw [sub_sub_sub_cancel_right]
    exact (hp t ht).apply 2
  · zprice []
  · intro t ht
    rw [add_sub_add_right_eq_sub]
    exact (hp t ht).apply 3

lemma tack_high [ArcTheory] {p : ℝ} (hp : 0 ≤ p) {x y : K4} (h : High p (y-x)) :
    High p (k.tack y - k.tack x) := by
  apply high_pi_iff.mpr
  intro i
  fin_cases i
  · exact h.apply 0
  · exact h.apply 1
  · change High _ (tuck (_:K) _ + (_:K) - (tuck (_:K) _ + (_:K)))
    rw [add_sub_add_right_eq_sub]
    apply tuck_high (by karith) (by zprice []) hp
    rw [sub_sub_sub_cancel_right]
    exact h.apply 2
  · change High _ ((tuck (_:K) _ - (_:K)) - (tuck (_:K) _ - (_:K)))
    rw [sub_sub_sub_cancel_right]
    apply tuck_high (by karith) (by zprice []) hp
    rw [add_sub_add_right_eq_sub]
    exact h.apply 3

end Keel
end

/-! ## Reading raw launch formulas -/

section
omit [Grain]
variable {a b c u : K} {a' b' c' u' : Hy ℝ}

@[scoped zread]
lemma reads_vec3 (h : Reads a a') (i : Reads b b') (j : Reads c c') :
    Reads (vec3 a b c) (vec3 a' b' c') := by
  intro l
  fin_cases l <;> assumption

@[scoped zread]
lemma reads_vec4 (h : Reads a a') (i : Reads b b') (j : Reads c c') (k : Reads u u') :
    Reads (vec4 a b c u) (vec4 a' b' c' u') := by
  intro l
  fin_cases l <;> assumption

@[scoped zread]
lemma reads_rise (h : Reads a a') :
    Reads (Ocean.rise a) (Ocean.rise a') := h.smoothTransition

@[scoped zread]
lemma reads_root (h : Reads a a') :
    Reads (Hall.Scalar.sqrt a) (Hall.Scalar.sqrt a') := h.sqrt

@[scoped zread]
lemma reads_tuck (h : Reads a a') (j : Reads b b') (hn : a ≠ 0) :
    Reads (tuck a b) (tuck a' b') := by
  unfold tuck
  zread [h,j]; exact hn

lemma reads_beta : Reads (beta : K) beta := by unfold beta; zread; karith

end

namespace Keel
variable (k : Keel K)

/-- Counterpart with fixed plate. -/
def raw (s a : ℝ) : Keel ℝ := ⟨k.g,k.e,s,a⟩

structure Link (s a : Hy ℝ) : Prop where
  spin : Reads k.spin s
  gain : Reads k.gain a
  spin_ne : k.spin ≠ 0
  gain_ne : k.gain ≠ 0

namespace Link
variable {k : Keel K} {s a : Hy ℝ} (w : k.Link s a)
include w

-- Thread the same witness through all these representation clauses.

set_option linter.unusedSectionVars false

lemma σ : Reads k.σ (k.raw s a).σ := sign_reads k.e
lemma pitch : Reads k.pitch (k.raw s a).pitch := Reads.real _
lemma deck : Reads k.deck (k.raw s a).deck := Reads.real _
lemma start : Reads k.start (k.raw s a).start := Reads.real _
lemma lat : Reads k.lat (k.raw s a).lat := Reads.real _
lemma vel : Reads k.vel (k.raw s a).vel := Reads.real _

lemma diff : Reads k.diff (k.raw s a).diff := w.pitch.sub w.deck

lemma gap : Models k.gap (k.raw s a).gap := by
  unfold Keel.gap
  have hr : Reads (reserve : K) reserve := Reads.real _
  zread [hr,w.diff,reads_beta]
  exact reserve_pos.ne'

lemma tilt : Models k.tilt (k.raw s a).tilt := by
  unfold Keel.tilt
  zread [w.diff,w.gap]
  exact fun _ _ => (k.gap_pos _).ne'

lemma oval : Models k.oval (k.raw s a).oval := by unfold Keel.oval; zread [w.σ,w.lat]
lemma mast : Reads k.mast (k.raw s a).mast := by unfold Keel.mast; zread [w.σ]
lemma tack : Models k.tack (k.raw s a).tack := by
  unfold Keel.tack
  zread [w.start] <;> karith

variable {d : Ledger K} {r : Hy (Ledger ℝ)} (h : d.Link r)
include h

lemma angle : Models (k.angle d) ((k.raw s a).angle r) := by
  intro l hl l' rl
  by_cases p : k.g = .eq
  · have rr : Reads (dec k.spin k.e (l,0)) (dec s k.e (l',0)) :=
      dec_reads k.e w.spin w.spin_ne (rl.pair Reads.zero)
    simp only [Keel.angle,raw,p,ite_true]
    exact ((w.σ.mul (h.graze.ζ (rr.apply 0) (rr.apply 2) (rr.apply 1))).neg).div
      (.ofNat 3) (show (3 : K) ≠ 0 by norm_num)
  · simp only [Keel.angle,raw,p,ite_false]
    exact (w.spin.neg.mul w.vel).div (Reads.ofNat 3).sqrt sqrt3_ne

lemma song : Models (k.song d) ((k.raw s a).song r) := by
  unfold Keel.song
  zread [w.deck,w.gap,w.angle h,reads_beta]
  exact beta_pos.ne'

lemma j : Models (k.guide d).j ((k.raw s a).guide r).j := by
  simp only [guide]
  zread [w.deck,w.gap,w.angle h,w.tilt]

lemma tile : Models (k.fringe d).tile ((k.raw s a).fringe r).tile := by
  simp only [fringe]
  zread [w.song h]; exact w.gain

lemma base : Models (k.fringe d).base ((k.raw s a).fringe r).base := by
  simp only [fringe]
  zread [w.angle h,w.diff,reads_beta]
  exact beta_pos.ne'

lemma shade : Models (k.fringe d).tilt ((k.raw s a).fringe r).tilt := by
  simp only [fringe]
  zread [w.tilt]
  exact w.gain
  exact w.gain_ne

end Link
end Keel

/-! ## Tuning in each year

Round to arrange that *both* pure time and pure longitude deck
turns cost an integer number of tiles.
-/

section
variable (g : Plate)

def beat := denom g * Real.sqrt 27 / (2*Real.pi)

def taps (τ : ℝ) := ⌈1 / (τ * beat g)⌉

def gain (τ : ℝ) : ℝ := taps g τ * (τ * beat g)

omit [Zoom] in
lemma beat_pos : 0 < beat g := by unfold beat; have := denom_pos g; positivity

omit [Zoom] in
lemma gain_mem {τ : ℝ} (h : 0 < τ) : gain g τ ∈ Set.Icc 1 (1+τ*beat g) := by
  have p := mul_pos h (beat_pos g)
  refine ⟨(div_le_iff₀ p).mp (Int.le_ceil _), ?_⟩
  rw [gain, ← le_div_iff₀ p, add_div, div_self p.ne']
  exact (Int.ceil_lt_add_one _).le

omit [Zoom] in
lemma taps_id {τ : ℝ} (h : τ ≠ 0) (j k : ℝ) :
    gain g τ * (j*(2*Real.pi) / Real.sqrt 27 + slope g * (k*(2*Real.pi))) / τ =
      taps g τ * (j * denom g + k * (farthing g).num) := by
  have hs : slope g = (farthing g).num / denom g / Real.sqrt 27 := by rw [slope,Rat.cast_def]; rfl
  rw [gain,beat,hs]
  field_simp [(denom_pos g).ne']

def tunedGain (t : Hy ℝ) : K := K.of (gain g t)

structure Tempo (t : Hy ℝ) (τ : K) : Prop where
  read : Reads (tunedGain g t) (gain g t)
  high : High 0 (tunedGain g t - 1)
  one : 1 ≤ tunedGain g t
  pitch (j k : K) : IntK j → IntK k →
    IntK (tunedGain g t * (j*(2*K.pi) / K.sqrt 27 + K.real (slope g) * (k*(2*K.pi))) / τ)

lemma tempo {t : Hy ℝ} {τ : K} (r : Reads τ t) (p : 0 < τ) (v : High 0 τ) : Tempo g t τ := by
  have e := Reads.zero.ev_lt r p
  have m := Reads.one.add (r.mul (.real (beat g)))
  obtain ⟨u,ru⟩ := (show Moderate (gain g t) from m.moderate.of_bound
    (.of_le (e.mono fun h => zero_le_one.trans (gain_mem g h).1)
      (e.mono fun h => (gain_mem g h).2))).exists_value
  have r' : Reads (tunedGain g t) (gain g t) := by rw [tunedGain,ru.of_eq]; exact ru
  have l := Reads.one.le r' (e.mono fun h => (gain_mem g h).1)
  refine ⟨r', ?_, l, ?_⟩
  · have w := sub_le_iff_le_add'.mpr (r'.le m (e.mono fun h => (gain_mem g h).2))
    zprice +sign [w,sub_nonneg.mpr l,v,Price.real (beat g)]
  · rintro j k ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨taps g t * (x * (farthing g).den + y * (farthing g).num), ?_⟩
    let r2 := (Reads.ofNat (A := K) 2).mul (.real Real.pi)
    refine ((r'.mul (((hx.mul r2).div (Reads.ofNat 27).sqrt sqrt27_ne).add
      ((Reads.real (slope g)).mul (hy.mul r2)))).div r p.ne').congr (e.mono ?_)
    intros; push_cast; apply taps_id; positivity

end

end

/-!
# Socket of a lantern in cylinder units

Use cylinder coordinates (the parameters used for the oval,
and oriented latitude) for estimates at launch. The lead of our socket
is the time plus latitude coordinate vector. The launch quadratic is
evaluated in this basis; this saves work in perturbation estimates
owing to the near-diagonal form of the metric.

-/

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Geod

variable [Zoom]
open Matrix

lemma leftInv {A : Mat4 K} (h : A.det ≠ 0) (v : K4) : A⁻¹ *ᵥ A *ᵥ v = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

lemma rightInv {A : Mat4 K} (h : A.det ≠ 0) (v : K4) : A *ᵥ A⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

lemma pullDot (A : Mat4 K) (v w : K4) : (Aᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ A *ᵥ w := by
  rw [mulVec_transpose, dotProduct_mulVec]

/-- Tilt of the last column in the socket. -/
def shear : Mat4 K := transvection 0 3 1

lemma shear_det : shear.det = 1 := det_transvection_of_ne _ _ (by decide) _

lemma shear_pull (v : K4) : shearᵀ *ᵥ v = v + Pi.single 3 (v 0) := by
  rw [shear, transvection, transpose_add, transpose_one, transpose_single, add_mulVec,
    one_mulVec, single_mulVec, one_mul]
  rfl

lemma shear_act (v : K4) : shear *ᵥ v = v + Pi.single 0 (v 3) := by
  rw [shear, transvection, add_mulVec, one_mulVec, single_mulVec, one_mul]
  rfl

lemma shear_pull_point (v : K4) (i : Fin 3) : (shearᵀ *ᵥ v) i.castSucc = v i.castSucc := by
  rw [shear_pull, Pi.add_apply, Pi.single_eq_of_ne (by fin_cases i <;> decide), add_zero]

/-- Cylinder quadratic data. `H` is the inverse metric. -/
structure Cylinder where
  H : Mat4 K
  j : Launch K

namespace Cylinder
variable (f : Cylinder)

/-- Momentum before the correction. -/
def stem : K4 := pack f.j (-f.j 0)

/-- `b` gives the uncorrected transverse velocity. -/
def b : K := - (f.H *ᵥ f.stem) 3

def c : K := f.stem ⬝ᵥ f.H *ᵥ f.stem

def delta : K := f.b^2 - f.H 3 3 * f.c

def fix : K := f.c / (f.b + K.sqrt f.delta)

/-- Launch momentum and velocity. -/
def p : K4 := f.stem + f.fix • Pi.single 3 1

def w : K4 := -(f.H *ᵥ f.p)

lemma restrict (i : Fin 3) : f.p i.castSucc = f.j i := by
  rw [p, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne (by fin_cases i <;> decide),
    smul_zero, add_zero, stem, pack, Fin.snoc_castSucc]

lemma transverse (hb : 0 < f.b) (hd : 0 ≤ f.delta) : f.w 3 = K.sqrt f.delta := by
  have h : f.w 3 = f.b - f.fix * f.H 3 3 := by
    rw [w, p, mulVec_add, mulVec_smul, mulVec_single_one, Pi.neg_apply, Pi.add_apply, neg_add']
    rfl
  rw [h, fix, sub_eq_iff_eq_add, div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff
    (add_pos_of_pos_of_nonneg hb (K.sqrt_nonneg _)).ne']
  have := K.sq_sqrt hd
  unfold delta at *
  karith [this]

/-- Relation with geodesic socket data. -/
structure Port (d : Socket K) (O : Mat4 K) : Prop where
  basis : d.E = O * shear
  metric : f.H = (Oᵀ * d.g * O)⁻¹
  momentum : d.k = f.j

namespace Port
variable {f : Cylinder} {O : Mat4 K} {d : Socket K} (h : f.Port d O)
include h

lemma action (u : K4) : f.H *ᵥ u = O⁻¹ *ᵥ d.g⁻¹ *ᵥ O⁻¹ᵀ *ᵥ u := by
  rw [mulVec_mulVec (M := d.g⁻¹), mulVec_mulVec, transpose_nonsing_inv, h.metric,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev]

lemma form (u v : K4) :
    Geod.bil d.g⁻¹ (O⁻¹ᵀ *ᵥ u) (O⁻¹ᵀ *ᵥ v) = u ⬝ᵥ f.H *ᵥ v := by
  rw [Geod.bil, pullDot, h.action]

lemma det : d.E.det = O.det := by rw [h.basis, det_mul, shear_det, mul_one]

lemma covector {v u : K4} (e : shearᵀ *ᵥ u = v) :
    d.E⁻¹ᵀ *ᵥ v = O⁻¹ᵀ *ᵥ u := by
  rw [h.basis, Matrix.mul_inv_rev, transpose_mul, ← mulVec_mulVec, ← e,
    transpose_nonsing_inv shear, leftInv (by rw [det_transpose,shear_det]; exact one_ne_zero)]

lemma P : d.P = O⁻¹ᵀ *ᵥ f.stem := by
  apply h.covector
  rw [h.momentum]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [shear_pull, Pi.add_apply]
    change -f.j 0 + f.j 0 = 0
    rw [neg_add_cancel]
  · rw [shear_pull_point, stem, pack, Fin.snoc_castSucc, pack, Fin.snoc_castSucc]

lemma n : d.n = O⁻¹ᵀ *ᵥ Pi.single 3 1 := by
  apply h.covector
  rw [shear_pull, Pi.single_eq_of_ne (by decide), Pi.single_zero, add_zero]
  ext i
  fin_cases i <;> rfl

lemma a : d.a = f.H 3 3 := by
  rw [Socket.a, h.n, h.form, single_dotProduct, one_mul, mulVec_single_one]
  rfl

lemma b : d.b = f.b := by
  rw [Socket.b, h.n, h.P, h.form, single_dotProduct, one_mul]
  rfl

lemma c : d.c = f.c := by
  rw [Socket.c, h.P, h.form]
  rfl

lemma delta : d.delta = f.delta := by
  rw [Socket.delta, h.a, h.b, h.c]
  rfl

lemma root : d.root = O⁻¹ᵀ *ᵥ f.p := by
  rw [Socket.root_def, Socket.rootWith, h.P, h.c, h.b, h.delta, h.n, p, mulVec_add, mulVec_smul]
  rfl

lemma velocity (a : O.det ≠ 0) : -(d.g⁻¹ *ᵥ d.root) = O *ᵥ f.w := by
  rw [h.root, w, h.action, mulVec_neg, rightInv a]

/-- Verify a candidate launch momentum using the cylinder basis. -/
lemma unique [ShootAPI] (a : d.Valid) (p : K4)
    (null : p ⬝ᵥ d.g⁻¹ *ᵥ p = 0)
    (rest : ∀ i : Fin 3, (Oᵀ *ᵥ p) i.castSucc = f.j i)
    (pos : 0 < (O⁻¹ *ᵥ -(d.g⁻¹ *ᵥ p)) 3) : p = d.root := by
  apply a.unique
  refine ⟨?_, null, ?_⟩
  · intro i
    rw [h.basis, transpose_mul, ← mulVec_mulVec, shear_pull_point, h.momentum, rest]
  · rw [h.n, pullDot, single_dotProduct, one_mul]
    rwa [mulVec_neg] at pos

lemma law (a : d.Valid) :
    Oᵀ *ᵥ d.root = f.p ∧ O⁻¹ *ᵥ -(d.g⁻¹ *ᵥ d.root) = f.w := by
  have ne : O.det ≠ 0 := h.det ▸ a.section_ne
  rw [h.velocity ne, leftInv ne, h.root, transpose_nonsing_inv,
    rightInv (by rwa [det_transpose])]
  exact ⟨rfl,rfl⟩

lemma velocity_unique [ShootAPI] (a : d.Valid) {v : K4}
    (rest : ∀ i : Fin 3, ((Oᵀ * d.g * O) *ᵥ v) i.castSucc = -f.j i)
    (null : v ⬝ᵥ (Oᵀ * d.g * O) *ᵥ v = 0)
    (pos : 0 < v 3) : v = f.w := by
  have ne : O.det ≠ 0 := h.det ▸ a.section_ne
  simp only [← mulVec_mulVec] at rest null
  let p := -(d.g *ᵥ O *ᵥ v)
  have k : O⁻¹ *ᵥ -(d.g⁻¹ *ᵥ p) = v := by
    rw [mulVec_neg (A := d.g⁻¹), neg_neg, leftInv a.regular, leftInv ne]
  suffices p = d.root from k.symm.trans (by rw [this, (h.law a).2])
  refine h.unique a p ?_ ?_ (k.symm ▸ pos)
  · rw [mulVec_neg, leftInv a.regular, neg_dotProduct, dotProduct_neg, neg_neg]
    rwa [← dotProduct_comm, pullDot] at null
  · intro i; rw [mulVec_neg, Pi.neg_apply, rest, neg_neg]

end Port

lemma send (f : Cylinder) {G : Mat4 K} (h : f.H = G⁻¹) (g : G.det ≠ 0) :
    G *ᵥ f.w = -f.p := by rw [w,h,mulVec_neg,rightInv g]

end Cylinder

/-! ## Opposite sockets -/

def antipode : Mat4 K := diagonal (vec4 (-1) (-1) 1 (-1))

lemma antipode_shear : antipode * shear = shear * antipode := by
  rw [antipode, shear, transvection, add_mul, mul_add, mul_one, one_mul]
  congr 1
  ext i j
  rw [diagonal_mul, mul_diagonal, single_apply]
  split
  · rename_i h; rw [← h.1, ← h.2, mul_comm]; rfl
  · rw [mul_zero, zero_mul]

lemma antipode_cot : antipode⁻¹ᵀ = antipode := by
  have : antipode⁻¹ = antipode := by
    apply inv_eq_right_inv
    rw [antipode, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i; fin_cases i <;> simp
  rw [this, antipode, diagonal_transpose]

lemma bil_neg (g : Mat4 K) (u v : K4) :
    Geod.bil g (-u) (-v) = Geod.bil g u v := by
  rw [Geod.bil, Geod.bil, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

lemma root_antipode {d d' : Socket K} (frame : d'.E = d.E * antipode) (g : d'.g = d.g)
    (k : antipode *ᵥ pack d'.k 0 = -pack d.k 0) :
    d'.root = -d.root := by
  have push {v w} (p : antipode *ᵥ v = -w) : d'.E⁻¹ᵀ *ᵥ v = -(d.E⁻¹ᵀ *ᵥ w) := by
    rw [frame, Matrix.mul_inv_rev, transpose_mul, antipode_cot, ← mulVec_mulVec, p, mulVec_neg]
  have P : d'.P = -d.P := push k
  have n : d'.n = -d.n := by
    apply push; ext i; rw [antipode, mulVec_diagonal]
    fin_cases i
    · exact (mul_zero _).trans (neg_zero (G:=K)).symm
    · exact (mul_zero _).trans (neg_zero (G:=K)).symm
    · exact (mul_zero _).trans (neg_zero (G:=K)).symm
    · exact mul_one _
  simp only [Socket.root_def, Socket.rootWith, Socket.delta, Socket.a, Socket.b, Socket.c,
    P, n, g, bil_neg, smul_neg, neg_add]

/-! ## Coordinates of a launch -/

lemma pack_single (i : Fin 3) : pack (Pi.single i (1 : K)) 0 = Pi.single i.castSucc 1 := by
  ext j
  fin_cases i <;> fin_cases j <;> rfl

lemma sqrt27 : K.sqrt 27 = 3 * K.sqrt 3 := by
  rw [show (27:K) = 3^2 * 3 by karith, K.sqrt_mul (sq_nonneg _), K.sqrt_sq (by karith)]

lemma s27 : 0 < K.sqrt 27 := K.sqrt_pos.mpr (by karith)
lemma s3 : 0 < K.sqrt 3 := K.sqrt_pos.mpr (by karith)

namespace Keel
variable (k : Keel K)

/-- Cylinder units as the diagonal. -/
def units := vec4 (k.σ * K.sqrt 27) k.σ (K.sqrt 3) k.σ

lemma σ_abs : |k.σ| = 1 := by unfold σ; cases k.e <;> simp [Wing.sign]
lemma σ_sq : k.σ^2 = 1 := by rw [← sq_abs,k.σ_abs,one_pow]
lemma σ_twice (t : K) : k.σ * (k.σ * t) = t := by rw [← mul_assoc, ← sq, k.σ_sq, one_mul]

lemma det_units : (diagonal k.units).det = k.σ * 9 := by
  rw [det_diagonal, Fin.prod_univ_four]
  change k.σ * K.sqrt 27 * k.σ * K.sqrt 3 * k.σ = _
  rw [mul_right_comm _ (K.sqrt 27), ← sq, k.σ_sq, sqrt27]
  rw [one_mul, mul_assoc 3, ← sq, K.sq_sqrt (by karith)]
  karith

lemma det_units_ne : (diagonal k.units).det ≠ 0 := by
  rw [det_units]
  exact mul_ne_zero (abs_ne_zero.mp (by rw [σ_abs]; exact one_ne_zero)) (by karith)

lemma oval_has (l u : Launch K) :
    HasDifZ k.oval l u (diagonal k.units *ᵥ pack u 0) := by
  have d := HasDifZ.id (x := l) (v := u)
  apply hasDifZ_pi_iff.mpr
  intro i
  rw [mulVec_diagonal]
  fin_cases i
  · exact dmul _ (d.apply 0)
  · exact dmul _ (d.apply 1)
  · exact dshift _ (dmul _ (d.apply 2))
  · change HasDifZ (fun _ => k.σ * k.lat) l u (_ * 0)
    rw [mul_zero]; exact HasDifZ.const _

def label (q : K4) : Coord K := enc k.spin k.e q
def slice (q : K4) := vec4 (q 0) (q 1) (q 2) (k.σ * k.lat)

/-- Launch coordinates before conversion to Cartesian. -/
def pier (q : K4) := physical k.spin (k.slice q)

lemma oval_label (q : K4) : k.oval (k.label q).1 = k.pier q := by
  ext i; fin_cases i
  · change k.σ * K.sqrt 27 * (k.σ * q 0 / K.sqrt 27) = q 0
    rw [mul_assoc, mul_div_cancel₀ _ s27.ne', σ_twice]
  · exact k.σ_twice _
  · change 3 + K.sqrt 3 * (_ / K.sqrt 3) = _
    rw [mul_div_cancel₀ _ s3.ne']
    rfl
  · rfl

variable (d : Ledger K)

lemma angle_label (q : K4) (h : k.spin ≠ 0) :
    k.angle d (k.label q).1 =
      if k.g = .eq then -(k.σ * d.graze.ζ (q 0) (q 2) (q 1)) / 3 else -k.spin*k.vel / K.sqrt 3 := by
  have e : dec k.spin k.e ((k.label q).1,0) = vec4 (q 0) (q 1) (q 2) 0 :=
    dec_enc h k.e (vec4 (q 0) (q 1) (q 2) 0)
  rw [angle,e]
  rfl

lemma mast_eq :
    k.mast = diagonal k.units *ᵥ shear *ᵥ Pi.single 3 1 := by
  ext i
  rw [mulVec_diagonal, shear_act, Pi.single_eq_same, Pi.add_apply]
  fin_cases i
  · exact (show k.units 0 * (0 + 1) = k.units 0 by rw [zero_add,mul_one]).symm
  · exact (show k.units 1 * (0 + 0) = 0 by rw [zero_add,mul_zero]).symm
  · exact (show k.units 2 * (0 + 0) = 0 by rw [zero_add,mul_zero]).symm
  · exact (show k.units 3 * (1 + 0) = k.units 3 by rw [add_zero,mul_one]).symm

end Keel

variable [Grain]

namespace Keel
variable (k : Keel K) (d : Ledger K)
variable [ArcTheory]

lemma launch_has [AxK.Theory] (l u : Launch K) :
    HasDifZ (k.guide d).q l u
      (AxK.polarJac (k.oval l) *ᵥ diagonal k.units *ᵥ pack u 0) := by
  rw [← AxK.difZ_polar]
  exact (k.oval_has _ _).comp ((AxK.hol_polar _).at_disc mem_disc_self)

lemma frame [AxK.Theory] (l : Launch K) :
    (k.guide d).frame l = AxK.polarJac (k.oval l) * diagonal k.units * shear := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [← col_apply (A := _ * shear), ← mulVec_single_one, ← mulVec_mulVec,
      ← mulVec_mulVec]
    change (AxK.polarJac _ *ᵥ k.mast) i = _
    rw [mast_eq]; rfl
  · rw [Guide.frame, basis4, of_apply, pack, Fin.snoc_castSucc, (k.launch_has d l _).difZ,
      ← col_apply (A := _ * shear), ← mulVec_single_one, ← mulVec_mulVec, ← mulVec_mulVec,
      shear_act, Pi.single_eq_of_ne (by fin_cases j <;> decide), Pi.single_zero, add_zero, pack_single]
end Keel

namespace Keel
variable (k : Keel K)

def anchor (q : K4) := AxK.polar (k.pier q)
def bow (q : K4) := AxK.polarJac (k.pier q) * diagonal k.units

/-- Actual radial pitch; this simple formula only near the slab. -/
def aim (q : K4) := k.pitch + k.spin * q 2 / 10^5

variable (d : Ledger K)

lemma point (q : K4) : (k.guide d).q (k.label q).1 = k.anchor q := by
  change AxK.polar _ = _
  rw [oval_label, anchor]

def gram (q : K4) := (k.bow q)ᵀ * d.nom (k.anchor q) * k.bow q

def socket (q : K4) := (k.guide d).target (k.label q)

def cylinder (q : K4) : Cylinder := ⟨(k.gram d q)⁻¹, (k.guide d).j (k.label q).1⟩

def seed (q : K4) : Phase K := (k.guide d).start (k.label q).1 ((k.guide d).j (k.label q).1)

lemma socket_basis [ArcTheory] [AxK.Theory] (q : K4) :
    (k.socket d q).E = k.bow q * shear := by
  change (k.guide d).frame _ = _
  rw [frame k d, oval_label, bow]

lemma socket_metric (q : K4) : (k.socket d q).g = d.nom (k.anchor q) :=
  congrArg d.nom (k.point d q)

lemma port [ArcTheory] [AxK.Theory] (q : K4) :
    (k.cylinder d q).Port (k.socket d q) (k.bow q) := by
  refine ⟨k.socket_basis d q, ?_, rfl⟩
  rw [socket_metric]
  rfl

lemma seed_anchor (q : K4) : (k.seed d q).1 = k.anchor q := k.point d q

lemma seed_p [ArcTheory] [AxK.Theory] (q : K4) :
    (k.seed d q).2 = (k.bow q)⁻¹ᵀ *ᵥ (k.cylinder d q).p := (k.port d q).root

lemma seed_vel [ArcTheory] [AxK.Theory] {q : K4} (o : (k.bow q).det ≠ 0) :
    Geod.vel d.nom (k.seed d q) = k.bow q *ᵥ (k.cylinder d q).w :=
  (k.port d q).velocity o

def yaw (q : K4) := k.angle d (k.label q).1

def ratio (q : K4) := k.tilt (k.label q).1

lemma diff_pos : 0 < k.diff := reserve_pos.trans_le k.diff_mem.1

lemma ratio_pos (q : K4) : 0 < k.ratio q :=
  div_pos (mul_pos (by karith) k.diff_pos) (k.gap_pos _)

lemma gap_aim {q : K4} (c : clear (k.label q).1) :
    k.gap (k.label q).1 = k.diff + k.spin * q 2 / 10^5 := by
  rw [gap, c _ mem_disc_self]
  change k.diff + (K.sqrt 3 / _) * (k.spin * q 2 / K.sqrt 3) = _
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ s3.ne']
  karith

lemma cylinder_j {q : K4} (c : clear (k.label q).1) :
    (k.cylinder d q).j = k.ratio q • vec3 1 (k.aim q) (k.yaw d q) := by
  have e : k.deck + k.gap (k.label q).1 = k.aim q := by
    rw [gap_aim k c, diff, aim]; karith
  rw [← e]; rfl

/-- Metric and velocity in physical polar coordinates at launch. -/
def G (q : K4) :=
  (AxK.polarJac (k.pier q))ᵀ * d.nom (k.anchor q) * AxK.polarJac (k.pier q)

def launchV (q : K4) := diagonal k.units *ᵥ (k.cylinder d q).w

omit [Grain] in
lemma gram_physical (q : K4) :
    k.gram d q = (diagonal k.units)ᵀ * k.G d q * diagonal k.units := by
  simp only [gram, G, bow, transpose_mul, mul_assoc]

theorem launchV_unique [ShootAPI] [ArcTheory] [AxK.Theory] {q : K4}
    (valid : (k.socket d q).Valid)
    (y : K4)
    (rest : ∀ i : Fin 3, k.units i.castSucc * (k.G d q *ᵥ y) i.castSucc = -(k.cylinder d q).j i)
    (null : y ⬝ᵥ k.G d q *ᵥ y = 0) (pos : 0 < k.σ * y 3) :
    k.launchV d q = y := by
  let v := (diagonal k.units)⁻¹ *ᵥ y
  have dy : diagonal k.units *ᵥ v = y := rightInv k.det_units_ne y
  suffices v = (k.cylinder d q).w from by rw [launchV, ← this, dy]
  have act : ((k.bow q)ᵀ * (k.socket d q).g * k.bow q) *ᵥ v =
      (diagonal k.units)ᵀ *ᵥ k.G d q *ᵥ y := by
    rw [socket_metric, ← gram, gram_physical, ← mulVec_mulVec, ← mulVec_mulVec, dy]

  apply (k.port d q).velocity_unique valid
  · intro i; rw [act, diagonal_transpose, mulVec_diagonal]; exact rest i
  · rw [act,dotProduct_comm,pullDot,dy,dotProduct_comm]; exact null
  · rw [← dy,mulVec_diagonal] at pos
    rwa [← k.σ_twice (v 3)]

theorem launchV_bridge [ShootAPI] [ArcTheory] [AxK.Theory] {q : K4}
    (valid : (k.socket d q).Valid)
    (c : clear (k.label q).1) (σ : k.σ = 1)
    (u : K4) (null : u ⬝ᵥ k.G d q *ᵥ u = 0) (pos : 0 < u 3)
    (ht : (k.G d q *ᵥ u) 0 = -1)
    (hz : (k.G d q *ᵥ u) 1 = -K.sqrt 27 * k.aim q)
    (hr : (k.G d q *ᵥ u) 2 = -3 * k.yaw d q) :
    k.launchV d q = (k.ratio q / K.sqrt 27) • u := by
  apply k.launchV_unique d valid
  · intro i
    rw [mulVec_smul, k.cylinder_j d c, units, σ]
    fin_cases i
    · change 1 * K.sqrt 27 * (_ * (k.G d q *ᵥ u) 0) = -(k.ratio q * 1)
      rw [ht]; field_simp [s27.ne']
    · change 1 * (_ * (k.G d q *ᵥ u) 1) = -(k.ratio q * k.aim q)
      rw [hz]; field_simp [s27.ne']
    · change K.sqrt 3 * (_ * (k.G d q *ᵥ u) 2) = -(k.ratio q * k.yaw d q)
      rw [hr,sqrt27]; field_simp [s3.ne']

  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, null, smul_zero, smul_zero]
  · rw [σ, one_mul]
    exact mul_pos (div_pos (k.ratio_pos q) s27) pos

/-! ## The two orientations at the bridge -/

omit [Grain] in
lemma lat_eq (h : k.g = .eq) : k.lat = 0 := by
  rw [lat,h]; exact map_zero K.real

def opp : Keel K := { k with e := !k.e }

section
omit [Grain]

lemma opp_sign : k.opp.σ = -k.σ := by
  unfold σ
  change Wing.sign (!k.e) = -(Wing.sign k.e : K)
  cases k.e <;> simp [Wing.sign]

lemma opp_units : diagonal k.opp.units = diagonal k.units * antipode := by
  rw [units, units, antipode, diagonal_mul_diagonal, opp_sign]
  congr 1
  funext i
  fin_cases i <;> simp

lemma pier_eq (h : k.g = .eq) (q : K4) :
    k.pier q = physical k.spin (vec4 (q 0) (q 1) (q 2) 0) := by
  rw [pier,slice,k.lat_eq h,mul_zero]

lemma opp_pier (h : k.g = .eq) (q : K4) : k.opp.pier (back q) = k.pier q := by
  rw [k.pier_eq h, k.opp.pier_eq h]; rfl

lemma opp_anchor (h : k.g = .eq) (q : K4) : k.opp.anchor (back q) = k.anchor q :=
  congrArg _ (k.opp_pier h q)

lemma opp_bow (h : k.g = .eq) (q : K4) : k.opp.bow (back q) = k.bow q * antipode := by
  rw [bow,bow,k.opp_pier h,opp_units,mul_assoc]

lemma opp_yaw (h : k.g = .eq) (s : k.spin ≠ 0) (q : K4) :
    k.opp.yaw d (back q) = -k.yaw d q := by
  rw [yaw,yaw,k.opp.angle_label _ _ s,k.angle_label _ _ s,ite_eq_left h,
    ite_eq_left (show k.opp.g = .eq from h), opp_sign, neg_mul, neg_neg, neg_div, neg_neg]
  rfl

lemma opp_t (q : K4) : (k.opp.label (back q)).1 0 = -(k.label q).1 0 := by
  change k.opp.σ * q 0 / K.sqrt 27 = -(k.σ * q 0 / K.sqrt 27)
  rw [opp_sign, neg_mul, neg_div]

lemma opp_z (q : K4) : (k.opp.label (back q)).1 1 = -(k.label q).1 1 := by
  change k.opp.σ * q 1 = -(k.σ * q 1)
  rw [opp_sign, neg_mul]

end

def tune (q : K4) := (k.fringe d).tile (k.label q).1

lemma opp_tune (h : k.g = .eq) (s : k.spin ≠ 0) (q : K4) :
    k.opp.tune d (back q) = -k.tune d q := by
  simp only [tune,fringe,song]
  rw [← yaw, opp_t,opp_z,k.opp_yaw d h s,mul_neg,← neg_add,neg_div,mul_neg,← neg_add,mul_neg]
  rfl

lemma opp_seed [ArcTheory] [AxK.Theory] (h : k.g = .eq) (s : k.spin ≠ 0) (q : K4) :
    k.opp.seed d (back q) = ((k.seed d q).1, -(k.seed d q).2) := by
  refine Prod.ext ?_ ?_
  · rw [seed_anchor]; exact (k.opp_anchor h q).trans (k.seed_anchor d q).symm
  change (k.opp.socket d (back q)).root = -(k.socket d q).root
  apply root_antipode
  · rw [k.socket_basis d, k.opp.socket_basis d, k.opp_bow h, mul_assoc,
      antipode_shear, mul_assoc]
  · rw [socket_metric, socket_metric, k.opp_anchor h]
  · ext i
    rw [antipode, mulVec_diagonal, Pi.neg_apply]
    fin_cases i
    · exact neg_one_mul ((k.socket d q).k 0)
    · exact neg_one_mul ((k.socket d q).k 1)
    · change 1 * (k.ratio q * k.opp.yaw d (back q)) = -(k.ratio q * k.yaw d q)
      rw [one_mul,k.opp_yaw d h s,mul_neg]
    · exact neg_one_mul 0

end Keel

/-! ## Symmetries of the basis -/

section
omit [Grain]
open AxK

lemma shift_eq (t z : K) (q : K4) : shift t z q = q + vec4 t z 0 0 := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact (add_zero _).symm
  · exact (add_zero _).symm

lemma polarRev_eq (q : K4) : polarRev q = antipode *ᵥ q := by
  ext i
  rw [antipode, mulVec_diagonal]
  fin_cases i <;> simp [polarRev]

variable [AxK.Theory]

lemma polar_shift (t z : K) (q : K4) :
    polar (shift t z q) = shiftT t (rot z (polar q)) := by
  rw [show shift t z q = shiftT t (shiftZ z q) from by ext i; fin_cases i <;> rfl,
    polar_shiftT, polar_shiftZ]

omit [AxK.Theory] in
lemma affine_has {X : Type} [Add X] [SMul K X] (A : Mat4 K) (b : K4)
    {x v : X} {w} {f : X → K4} (h : HasDifZ f x v w) :
    HasDifZ (fun y => A *ᵥ f y + b) x v (A *ᵥ w) := by
  rw [← add_zero (A *ᵥ w)]
  refine HasDifZ.add ?_ (.const _)
  refine hasDifZ_pi_iff.mpr fun i => ?_
  exact HasDifZ.sum (s:=Finset.univ) (f:=fun y j => A i j * f y j) (a:=fun j => A i j * w j)
    (fun j _ => dmul _ (h.apply j))

variable [ArcTheory]

lemma polar_has (q v : K4) : HasDifZ polar q v (polarJac q *ᵥ v) := by
  rw [← difZ_polar]
  exact ((hol_polar _).at_disc mem_disc_self).hasDifZ _

lemma polarJac_affine {A T : Mat4 K} {b c : K4}
    (h : ∀ q, polar (A *ᵥ q + b) = T *ᵥ polar q + c) (q : K4) :
    polarJac (A *ᵥ q + b) * A = T * polarJac q := by
  suffices ∀ v : K4, polarJac (A *ᵥ q + b) *ᵥ A *ᵥ v = T *ᵥ polarJac q *ᵥ v by
    apply ext_of_mulVec_single; intro i
    rw [← mulVec_mulVec, ← mulVec_mulVec,this]
  intro v
  have e := (affine_has A b HasDifZ.id (x := q) (v := v)).comp
    ((hol_polar _).at_disc mem_disc_self)
  simp only [difZ_polar, h] at e
  exact e.difZ.symm.trans (affine_has T c (polar_has q v)).difZ

lemma polarJac_shift (t z : K) (q : K4) :
    polarJac (shift t z q) = rotM z * polarJac q := by
  have h (x : K4) : polar ((1 : Mat4 K) *ᵥ x + vec4 t z 0 0) =
      rotM z *ᵥ polar x + t • AxK.dt := by
    rw [one_mulVec, ← shift_eq, polar_shift, rotM_mulVec, shiftT_eq_add_smul]
  simpa only [one_mulVec, ← shift_eq, mul_one] using polarJac_affine h q

lemma polarJac_rev (q : K4) :
    polarJac (polarRev q) * antipode = revM * polarJac q := by
  have h (x : K4) : polar (antipode *ᵥ x + 0) = revM *ᵥ polar x + 0 := by
    rw [add_zero, add_zero, ← polarRev_eq, polar_polarRev, revM_mulVec]
  simpa only [add_zero, ← polarRev_eq] using polarJac_affine h q

end

namespace Keel
open AxK
variable (k : Keel K)

section
omit [Grain]

lemma pier_shift (t z : K) (q : K4) : k.pier (shift t z q) = shift t z (k.pier q) := rfl

lemma anchor_shift [AxK.Theory] (t z : K) (q : K4) :
    k.anchor (shift t z q) = shiftT t (rot z (k.anchor q)) :=
  polar_shift _ _ (k.pier q)

lemma bow_shift [AxK.Theory] [ArcTheory] (t z : K) (q : K4) :
    k.bow (shift t z q) = rotM z * k.bow q := by
  rw [bow,pier_shift,polarJac_shift,mul_assoc,bow]

lemma oval_shift (t z : K) (l : Launch K) :
    k.oval (l + jump k.e t z) = shift t z (k.oval l) := by
  ext i; fin_cases i
  · change k.σ * K.sqrt 27 * (l 0 + k.σ * t / K.sqrt 27) = k.σ*K.sqrt 27*l 0 + t
    rw [mul_add, mul_assoc _ _ (_ / _),mul_div_cancel₀ _ s27.ne',σ_twice]
  · change k.σ * (l 1 + k.σ * z) = k.σ * l 1 + z
    rw [mul_add, σ_twice]
  · change 3 + K.sqrt 3 * (l 2 + 0) = _
    rw [add_zero]
    rfl
  · rfl

lemma oval_rev (l : Launch K) :
    k.opp.oval l = polarRev (k.oval l) := by
  rw [oval,k.opp_sign,neg_mul,neg_mul,neg_mul,neg_mul]
  rfl

lemma mast_rev : k.opp.mast = antipode *ᵥ k.mast := by
  ext i
  rw [mast, k.opp_sign, antipode,mulVec_diagonal,mast]
  fin_cases i <;> simp

end

variable [AxK.Theory] [ArcTheory]

lemma shift_launch (d d' : Ledger K) (t z : K) (l : Launch K) :
    (k.guide d').q (l + jump k.e t z) = shiftT t (rot z ((k.guide d).q l)) ∧
    (k.guide d').lead (l + jump k.e t z) = rotM z *ᵥ (k.guide d).lead l := by
  constructor
  · change polar _ = _
    rw [oval_shift,polar_shift]
    rfl
  · change polarJac _ *ᵥ _ = _
    rw [oval_shift,polarJac_shift,← mulVec_mulVec]
    rfl

lemma rev_launch (d d' : Ledger K) (l : Launch K) :
    (k.opp.guide d').q l = rev ((k.guide d).q l) ∧
    (k.opp.guide d').lead l = revM *ᵥ (k.guide d).lead l := by
  constructor
  · change polar _ = _
    rw [oval_rev,polar_polarRev]; rfl
  · change polarJac _ *ᵥ _ = _
    rw [oval_rev,mast_rev,mulVec_mulVec,polarJac_rev,←mulVec_mulVec]; rfl

end Keel

/-! ## Analyticity of launch -/

section
omit [Grain]
open AxK

lemma price4 {p : ℝ} {a b c d : K}
    (ha : Price p a) (hb : Price p b) (hc : Price p c) (hd : Price p d) :
    Price p (vec4 a b c d) := by intro i; fin_cases i <;> assumption

lemma priceRows {p : ℝ} {a b c d : K4}
    (ha : Price p a) (hb : Price p b) (hc : Price p c) (hd : Price p d) :
    Price p (rows4 a b c d) := by intro i; fin_cases i <;> assumption

lemma polarJac_price {q : K4} (h : Price 0 (q 2)) :
    Price 0 (polarJac q) := by
  apply priceRows <;> apply price4 <;> fprice [h]

lemma polar_price [AxK.Theory] {q u : K4}
    (h : Price 0 (q 2)) (h' : Price 0 (u 2)) (e : Price 0 (q 0 - u 0)) :
    Price 0 (polar q - polar u) := by
  rw [polar_eq, polar_eq]
  intro i
  fin_cases i
  · exact e
  all_goals simp; fprice [h,h']

lemma arcRows {a b c d : K → K4} (ha : Arc a) (hb : Arc b) (hc : Arc c) (hd : Arc d) :
    Arc (fun t => rows4 (a t) (b t) (c t) (d t)) := by intro i; fin_cases i <;> assumption

lemma polar_arcs [AxK.Theory] [ElemTheory] {q : K → K4} (h : Arc q)
    (hz : ∀ t ∈ delta, Price 0 (q t 1 - q 0 1))
    (hy : ∀ t ∈ delta, Price 0 (q t 3 - q 0 3)) :
    Arc (fun t => polar (q t)) ∧ Arc (fun t => polarJac (q t)) := by
  simp only [polar_eq, polarJac]
  constructor <;> zmove [arcRows,h] <;> assumption

end

namespace Keel
open AxK
variable (k : Keel K)

omit [Grain] in
lemma σ_exact : ExactPrice 0 k.σ := by unfold σ; cases k.e <;> simp only [Wing.sign] <;> fprice

omit [Grain] in
lemma mast_price : Price 0 k.mast := by
  change Price 0 (vec4 (_ * K.sqrt 27) _ _ _)
  apply price4 <;> fprice [k.σ_exact]

variable [AxK.Theory]

lemma launch_arcs [ElemTheory] (d : K → Ledger K) {l : K → Launch K} (hl : Arc l)
    (hz : ∀ t ∈ delta, Price 0 (l t 1 - l 0 1)) :
    Arc (fun t => (k.guide (d t)).q (l t)) ∧ Arc (fun t => (k.guide (d t)).lead (l t)) := by
  let q t := k.oval (l t)
  suffices Arc (fun t => polar (q t)) ∧ Arc (fun t => polarJac (q t)) by
    obtain ⟨a,b⟩ := this
    refine ⟨a,?_⟩
    change Arc (fun t => polarJac _ *ᵥ k.mast)
    intro i
    exact Arc.sum (s:=Finset.univ) (f:=fun t j => polarJac (k.oval (l t)) i j * k.mast j)
      (fun j _ => (b i j).mul (.const _))
  apply polar_arcs (by unfold q oval; zmove [hl])
  · intro t ht
    change Price _ (k.σ * _ - k.σ * _)
    rw [← mul_sub]
    fprice [k.σ_exact,hz t ht]
  · intro t _
    change Price _ (k.σ * k.lat - k.σ * k.lat)
    rw [sub_self]
    exact Price.zero

lemma launch_lifts (d : K → Ledger K) :
    Lifts (fun z : K × Launch K => (k.guide (d z.1)).q z.2) ∧
    Lifts (fun z : K × Launch K => (k.guide (d z.1)).lead z.2) := by
  have l : Lifts (fun z : K × Launch K => k.oval z.2) := by unfold oval; zmove
  exact ⟨model_polar.lifts.comp l (fun _ _ => trivial),
    (model_polarJac.lifts.comp l (fun _ _ => trivial)).mulVec (.const _)⟩

namespace Link
variable {k : Keel K} {s a : Hy ℝ} (w : k.Link s a) (d : Ledger K) (r : Hy (Ledger ℝ))
include w

lemma point : Models (k.guide d).q ((k.raw s a).guide r).q :=
  model_polar.comp w.oval (fun _ _ => trivial)

lemma lead : Models (k.guide d).lead ((k.raw s a).guide r).lead :=
  fun _ _ _ h => (model_polarJac (Set.mem_univ _) (w.oval (Set.mem_univ _) h)).mulVec w.mast

end Link

omit [Grain] [AxK.Theory] in
lemma radius_price {l : Launch K} (h : Price 0 (l 2)) : Price 0 (k.oval l 2) := by
  change Price _ (3 + K.sqrt 3 * _)
  fprice [h]

omit [AxK.Theory] in
lemma j_price (d : Ledger K) {l} (h : Price 0 (k.angle d l)) :
    Price 0 ((k.guide d).j l) := by
  have hp : Price 0 k.deck := Price.real _
  have hd : Price 0 k.diff := (Price.real _).sub hp
  have hg := k.gap_exact l
  have ht : Price 0 (k.tilt l) := by unfold tilt; fprice [k.gap_exact,hd]
  simp only [guide]
  have w : Price 0 (vec3 (1 : K) (k.deck + k.gap l) (k.angle d l)) := by
    intro i; fin_cases i
    · exact Price.one
    · exact hp.add hg.price
    · exact h
  fprice [w,ht]

lemma probe_price (d d' : Ledger K) {l l' : Launch K}
    (h : Price 0 (l 2)) (g : Price 0 (l'-l)) (w : Price 0 (k.angle d' l')) :
    Price 0 ((k.guide d').probe ((k.guide d).q l) l') := by
  have h' : Price 0 (k.oval l' 2) :=
    k.radius_price (by simpa using (g.apply 2).add h)
  refine Price.pair (polar_price h' (k.radius_price h) ?_)
    (Price.pair (by
      have u := (polarJac_price h').mulVec k.mast_price
      rw [zero_add] at u; exact u)
      (k.j_price _ w))

  change Price _ (k.σ * K.sqrt 27 * l' 0 - k.σ * K.sqrt 27 * l 0)
  rw [← mul_sub]
  have gd : Price 0 (l' 0 - l 0) := g.apply 0
  fprice [gd,k.σ_exact]

lemma Tuned.probe_fair [ElemTheory] [ArcTheory]
    {k : Keel K} {d : K → Ledger K} {r : ℝ} (o : k.Tuned d r)
    (v : K) {l : Launch K} (h : Price 0 (l 2)) :
    FairZ r (v,l) (fun z => (k.guide (d z.1)).probe ((k.guide (d v)).q l) z.2) where
  nonneg := o.nonneg
  hol := by
    intro z hz hm
    have dz (t) (ht : t ∈ delta) : Price 0 ((z t).2 1 - (z 0).2 1) := by
      have : Price 0 (z t - z 0) := by
        rw [← sub_sub_sub_cancel_right _ _ (v,l)]
        zprice [hm ht, hm zero_mem_delta,o.nonneg]
      exact this.snd.apply 1
    obtain ⟨a,b⟩ := k.launch_arcs (fun t => d (z t).1) hz.snd dz
    exact (a.sub (.const _)).pair (b.pair (o.sings (v,l) hz hm).j)
  bound z hz := by
    have g : Price 0 (z - (v,l)) := by zprice [hz,o.nonneg]
    have := k.probe_price (d v) (d z.1) h g.snd (o.bound _ _)
    zprice [this,o.nonneg]

end Keel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern
