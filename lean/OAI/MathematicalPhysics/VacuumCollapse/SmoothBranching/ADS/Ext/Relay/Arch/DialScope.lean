module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Performance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Jacket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Probe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Arch angles

The angle geometry of the arch. These are quantitative estimates
—for example, our guaranteed gap between intersecting rays of different
copies is very small, but still strong enough given the available
wavelengths.

We check many scale inequalities by interval
arithmetic on the zoom field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.DialScope

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Probe KArith

local macro "tiny " h:term:max " [" xs:term,* "]" : tactic =>
  `(tactic| rodprobe +scalar (id $h) [$[id ($xs)],*])

open ZoomCalc AxK Geod DSL Set
open ZoomCalc.Cart (size)

open scoped Matrix ZoomCalc.Fast

section
open scoped ZoomCalc.KRing

variable [Zoom] [Request] [Design] [Block]

/-! ## Momentum of the reference ray

Viewed as a function on the extended label space, the chart
intertwines longitude translation with rotation, and time shifts
with time shifts. Thus we can calculate two columns of its
differential directly. -/

variable {f : Forge K}

private def tick : Launch K := ![1, 0, 0]
private def step : Launch K := ![0, 1, 0]

lemma chart_tick (j) (a) :
    difZ (f.chart j) a (tick, 0) = dt := by
  refine (difZ_congr_line ?_).trans (difZ_id (f.chart j a) _)
  refine Filter.Eventually.of_forall fun t => ?_
  simp [Forge.chart, Forge.arc, Forge.clock, tick]
  apply ext4
  · change _ + _ = _ + t * 1
    rw [mul_one, add_sub_right_comm, ← add_assoc]
    rfl
  all_goals change _ = _ + t * 0; rw [mul_zero, add_zero]; rfl

lemma chart_step [AxK.Theory] (j) (a) :
    difZ (f.chart j) a (step, 0) = AxK.axis (f.chart j a) := by
  have h := difZ_rot (f.chart j a) 0
  rw [rot_zero] at h
  refine (difZ_congr_line ?_).trans h
  refine Filter.Eventually.of_forall fun t => ?_
  simp [Forge.chart, Forge.arc, Forge.clock, step, rot_shiftT, ← rot_add, add_comm]

variable {a : Coord K} {j : Copy}

lemma gain (h : f.Trajectory j a.1 a.2) :
    (f.arc j a.1 a.2).2 0 = (f.pendant j).gain (a.1 2) := by
  have H := h.pull tick
  rw [chart_tick, dotProduct, Fin.sum_univ_four] at H
  change _ * 1 + _ * 0 + _ * 0 + _ * 0 = _ * (1 + _ * 0) at H
  simpa only [mul_zero, add_zero, mul_one] using H

/-- Axial momentum. -/
def wheel (z : Phase K) := z.1 1 * z.2 2 - z.1 2 * z.2 1

lemma pitch [AxK.Theory] (h : f.Trajectory j a.1 a.2) :
    wheel (f.arc j a.1 a.2) =
      (f.arc j a.1 a.2).2 0 * (f.pendant j).cost (a.1 2) := by
  have H := h.pull step
  rw [chart_step, ← gain h, dotProduct, Fin.sum_univ_four] at H
  change _ * 0 + _ * (- (f.arc j a.1 a.2).1 2) + _ * ((f.arc j a.1 a.2).1 1) +
    _ * 0 = _ * (0 + _ * 1) at H
  unfold wheel
  kring +merge [H]

def flip : Bool → K
  | false => 1
  | true => -1

omit [Request] [Design] [Block] in
lemma flip_time (s x) : (sided s x) 0 = flip s * x 0 := by
  cases s
  · simp [flip, sided]
  · simp [flip]; rfl

lemma sided_pitch [AxK.Theory] (h : f.Trajectory j a.1 a.2) (s) :
    wheel (f.startLine j s a) =
      (f.startLine j s a).2 0 * (f.pendant j).cost (a.1 2) := by
  cases s
  · exact pitch h
  · change (f.arc j a.1 a.2).1 1 * (- (f.arc j a.1 a.2).2 2) -
        (- (f.arc j a.1 a.2).1 2) * (f.arc j a.1 a.2).2 1 =
      (- (f.arc j a.1 a.2).2 0) * _
    rw [neg_mul, neg_mul, ← pitch h]
    unfold wheel
    kring +merge

/-! ## Lines

Fix a point on a perturbed line and consider also the reference line
there (that is, with exactly the same input coordinates). The
reference phase is exactly the arc with the appropriate hemisphere
convention. Its momentum is already controlled. To recover the
reference velocity's time component we differentiate the agreement.
-/

variable {i : Beam}

def phase (f : Forge K) (i : Beam) (g : Background K) :=
  f.fly i.copy i.south g

/-- T rate in the northern reference. Not the optical rescaling factor. -/
def pace (f : Forge K) (i : Beam) (a : Coord K) :=
  Round.pace f.g (f.ray (f.bend i.copy (a.1 2)) a.2)

lemma ref_time [ArcTheory] (tr : f.Trajectory i.copy a.1 a.2)
    (h : f.Flight i.copy i.south f.g a) :
    (f.lineVelAt i f.g a) 0 =
      flip i.south * K.sqrt 27 * pace f i a := by
  have P : HolAt (phase f i f.g) a := h.hol.fst
  have e : (fun b => (phase f i f.g b).1 0) =ᶠ[nhdsZ a]
      fun b => flip i.south • (f.chart i.copy b) 0 := by
    refine (h.launches rfl).mono ?_
    intro b hb
    simp only [phase, hb]
    exact flip_time _ _
  have a1 : HolAt (f.chart i.copy) a := tr.hol
  have a2 : difZ (f.chart i.copy) a (0, 1) = f.tangent i.copy a := tr.deriv
  have v : (difZ (phase f i f.g) a (0, 1)).1 = f.lineVelAt i f.g a := h.time
  have H := difZ_congr e (0, 1)
  rw [P.fst.difZ_apply, P.difZ_fst, v, (a1.apply 0).difZ_const_smul,
      a1.difZ_apply, a2, smul_eq_mul] at H
  have ep : (f.tangent i.copy a) 0 / K.sqrt 27 = pace f i a := tr.pace
  rw [H, mul_assoc, ← ep, mul_div_cancel₀ _ (K.sqrt_pos.mpr (by karith)).ne']

open ZoomCalc.BigZ ZoomCalc.GenericAPI.SizeTheory

/-- A line at a specified label and point, with heading (possibly
rescaled) and with bounds for differentiating the meridian projection. -/
structure Visit (f : Forge K) (dw : ℝ) (C E : K) (i : Beam)
    (g : Background K) (a : Coord K) (x u : K4) : Prop where
  base : f.Strung dw C E
  light : f.Season C E g
  reads : f.reads i g x a
  along : ∃ k ∈ Icc (0.5 : K) 0.7, u = k • f.lineVelAt i g a
  bound (v) : size (difZ (f.folds i) x v) ≤ 4 * size v / f.S
  scale : f.S ∈ Icc (f.d ^ s 400) 1e-12

omit [Request] [Design] [Block] in
lemma entries [GenericTheory] {n} {v : KV n} {δ : K} (h : size v ≤ δ) (j) : |v j| ≤ δ := by
  rw [← size_k]
  exact (size_apply_le v j).trans h

namespace Visit

variable {dw : ℝ} {C E : K} {g : Background K} {x u : K4}
variable (h : Visit f dw C E i g a x u)
include h

lemma coins : 0 < f.d ∧ f.d ≤ 0.5 := ⟨h.base.d_pos, h.base.d_le⟩

lemma label : |a.1 2| ≤ f.breadth :=
  h.reads.1.1.trans h.base.range_breadth

lemma guide : f.Guidepost i.copy dw a.1 := h.base.guide h.label

lemma tr : f.Trajectory i.copy a.1 a.2 := h.base.traj h.label (h.base.runway_span h.reads.1.2)

lemma pace_bounds : pace f i a ∈ Icc 0.99 1.01 :=
  by rw [pace, ← h.tr.pace]; exact h.tr.frame.pace

lemma point : (phase f i g a).1 = x := h.reads.2

variable [SpoolTheory]

lemma fly : f.Flight i.copy i.south g a :=
  (h.base.usable _ _).flight h.light h.reads.1

lemma clock : |f.lineVelAt i g a 0| ∈ Icc 5 5.3 := h.fly.time_vel

lemma time : |u 0| ∈ Icc 2 4 := by
  obtain ⟨k, hk, e⟩ := h.along
  rw [e, Pi.smul_apply, smul_eq_mul, abs_mul]
  tiny h.coins [h.clock, hk]

lemma nz : u 0 ≠ 0 := abs_pos.mp (by tiny h.coins [h.time])

lemma band : x ∈ Round.band := by
  rw [← h.point]
  exact h.fly.radius.trans (by karith)

lemma slate : Round.Slate C f.m f.S g x :=
  h.light.medium.2.slate x h.band

lemma frame : Heng.Frame f.S x (g x) :=
  Heng.of_slate h.scale.2 h.band (h.light.medium.1.symm x h.band) h.slate

lemma frame' : Heng.Frame f.S (phase f i g a).1 (g (phase f i g a).1) := by
  rw [h.point]
  exact h.frame

lemma moving : f.lineVelAt i g a 0 ≠ 0 :=
  abs_pos.mp (by tiny h.coins [h.clock])

omit [SpoolTheory] in
lemma dir_eq : Heng.dir u = Heng.dir (f.lineVelAt i g a) := by
  obtain ⟨k, hk, e⟩ := h.along
  rw [e, Heng.dir, Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_smul,
      inv_smul_smul₀ (show k ≠ 0 by tiny h.coins [hk])]
  rfl

lemma ray [Geod.Theory] : Heng.Ray (g x) u := by
  refine ⟨h.nz, ?_⟩
  obtain ⟨_, _, r⟩ := h.fly.ready
  have e := h.frame'.null_vel (r.fire_laws _ mem_disc_self).null
  obtain ⟨k, -, eq⟩ := h.along
  rw [← h.point, eq]
  change Geod.bil _ (k • Geod.vel g (phase f i g a)) (k • Geod.vel g (phase f i g a)) = _
  unfold Geod.bil at *
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, e, smul_zero, smul_zero]

variable [GenericTheory]

lemma ref_fly : f.Flight i.copy i.south f.g a := by
  refine (h.base.usable _ _).flight ⟨h.base.base, ?_, _, h.base.width⟩ h.reads.1
  intro y _ k _ v _
  rw [sub_self]
  rw [show (0 : Background K) = (fun _ => 0) from rfl, iterZ_const_zero, size_zero]
  tiny h.coins []

lemma start : phase f i f.g a = f.startLine i.copy i.south a :=
  mem_of_mem_nhdsZ (x := a) (S := {b | phase f i f.g b = f.startLine i.copy i.south b})
    (h.ref_fly.launches rfl)

lemma near : size (phase f i g a - phase f i f.g a) ≤ f.d ^ s 648 :=
  (size_fst_le (f.pass i.copy i.south g a - f.pass i.copy i.south f.g a)).trans h.fly.close

lemma vnear : |f.lineVelAt i g a 0 - f.lineVelAt i f.g a 0| ≤ f.d ^ s 648 :=
  entries
    ((size_snd_le (f.pass i.copy i.south g a - f.pass i.copy i.south f.g a)).trans h.fly.close) 0

/-! ## The peg: axial divided by temporal momentum

It is convenient to express this by angle, as in Heng, using
the heading (a tangent vector) as the argument. -/

variable [AxK.Theory]

lemma ref_pulse :
    let z := phase f i f.g a
    |z.2 0| ∈ Icc 1.7 1.8 ∧
      wheel z = z.2 0 * (f.pendant i.copy).cost (a.1 2) := by
  dsimp only
  rw [h.start]
  refine ⟨?_, sided_pitch h.tr _⟩
  rw [Forge.startLine]
  dsimp only
  rw [flip_time, gain h.tr, abs_mul]
  have e : |flip i.south| = 1 := by cases i.south <;> simp [flip]
  rw [e, one_mul, abs_of_pos (by tiny h.coins [h.guide.gain])]
  exact h.guide.gain

omit [AxK.Theory] in
lemma coord :
    |(phase f i g a).1 1| ≤ 3.01 ∧ |(phase f i g a).1 2| ≤ 3.01 :=
  ⟨entries h.frame'.position 0, entries h.frame'.position 1⟩

lemma angle_value :
    wheel (phase f i g a) / (phase f i g a).2 0 ∈ Icc 0.41 0.42 := by
  have p := h.ref_pulse
  have c := h.guide.cost
  have b := h.coord
  have n := h.near
  have sz : size (phase f i f.g a).2 ≤ 11 := h.ref_fly.moment
  generalize (f.pendant i.copy).cost (a.1 2) = k at p c
  generalize phase f i f.g a = z at *
  generalize phase f i g a = y at *
  have d (j) : |y.1 j - z.1 j| ≤ f.d ^ s 648 :=
    entries ((size_fst_le (y - z)).trans n) _
  have e (j) : |y.2 j - z.2 j| ≤ f.d ^ s 648 :=
    entries ((size_snd_le (y - z)).trans n) _
  have err : |wheel y - wheel z| ≤ 1e-6 := by
    rw [show wheel y - wheel z =
        y.1 1 * (y.2 2 - z.2 2) + (y.1 1 - z.1 1) * z.2 2 -
        (y.1 2 * (y.2 1 - z.2 1) + (y.1 2 - z.1 2) * z.2 1) by unfold wheel; kring +merge]
    tiny h.coins [b, d 1, d 2, e 1, e 2, entries sz 1, entries sz 2]

  have l : 1 ≤ |y.2 0| := by
    tiny h.coins [abs_abs_sub_abs_le_abs_sub (y.2 0) (z.2 0), e 0, p.1]
  have nz : y.2 0 ≠ 0 := abs_pos.mp (by tiny h.coins [l])
  have t : |wheel y / y.2 0 - k| ≤ 1e-5 := by
    rw [div_sub' nz, abs_div,
      show wheel y - y.2 0 * k = (wheel y - wheel z) - (y.2 0 - z.2 0) * k by kring [p.2]]
    tiny h.coins [l, c, err, e 0]
  tiny h.coins [t, c]

lemma peg : Heng.peg x (g x) u ∈ Icc 0.41 0.42 := by
  rw [← Heng.peg_dir h.nz, h.dir_eq, Heng.peg_dir h.moving, ← h.point]
  change Heng.peg _ _ (Geod.vel g (phase f i g a)) ∈ _
  rw [h.frame'.peg_vel]
  exact h.angle_value

end Visit

/-! ## Projection of the velocity -/

def refHeading (f : Forge K) (i : Beam) (a : Coord K) :=
  f.heading (f.bend i.copy (a.1 2)) a.2

namespace Visit

variable {dw : ℝ} {C E : K} {g : Background K} {x u : K4}
variable (h : Visit f dw C E i g a x u)
include h

variable [SpoolTheory] [GenericTheory]

lemma gradient {grad : K4}
    (q : ∃ c ∈ Icc (0.99 : K) 1.01, size (c • grad + g x *ᵥ u) ≤ f.d ^ s 624) :
    ∃ c : K, |c| ∈ Icc 0.1 1 ∧ size (c • grad - g x *ᵥ Heng.dir u) ≤ f.d ^ s 623.9 := by
  obtain ⟨c, hc, e⟩ := q
  refine ⟨-((u 0)⁻¹ * c), ?_, ?_⟩
  · rw [abs_neg, abs_mul, abs_inv]
    tiny h.coins [hc, h.time]
  rw [neg_smul, mul_smul, Heng.dir, Matrix.mulVec_smul, ← neg_add', ← smul_add,
      size_neg, size_smul, abs_inv]
  tiny h.coins [e, h.time]

omit [GenericTheory] in
lemma stationary : (f.lineVelAt i g a 0) • Heng.dir u = f.lineVelAt i g a := by
  rw [h.dir_eq, Heng.dir_restore h.moving]

variable [CanvasTheory]

omit [GenericTheory] [SpoolTheory] in
lemma projected :
    HolAt (f.folds i) x ∧
      size (difZ (f.folds i) x (f.lineVelAt i g a) -
        f.lineVel i.copy (a.1 2) a.2) ≤ f.d ^ s 647 := by
  have p := (h.base.tickets.plain (i := i) h.light).merid h.reads.1
  rw [h.reads.2] at p
  exact ⟨p.1, p.2.2⟩

variable [ArcTheory]

/-- For each heading, the meridian projection of the normalized
velocity is given by the reference meridian heading, up to a very tiny
error (and the common time normalization and side switch). -/
lemma project [Geod.Theory] :
    size ((flip i.south * K.sqrt 27) • difZ (f.folds i) x (Heng.dir u) -
      refHeading f i a) ≤ f.d ^ s 640 := by
  let F := difZ (f.folds i) x (Heng.dir u)
  let V := f.lineVelAt i g a 0
  let B := (flip i.south * K.sqrt 27) • F
  have p : 0 < pace f i a := by tiny h.coins [h.pace_bounds]
  have ray : size (V • F - f.lineVel i.copy (a.1 2) a.2) ≤ f.d ^ s 647 := by
    dsimp only [V, F]
    rw [← h.projected.1.difZ_dir_smul, h.stationary]
    exact h.projected.2
  have b : pace f i a • B = f.lineVelAt i f.g a 0 • F := by
    rw [ref_time h.tr h.ref_fly, mul_comm _ (pace ..), mul_smul]
  have fr : pace f i a • refHeading f i a = f.lineVel i.copy (a.1 2) a.2 :=
    smul_inv_smul₀ p.ne' _
  change size (B - _) ≤ _
  apply le_of_mul_le_mul_left _ (abs_pos.mpr p.ne')
  rw [← size_smul, smul_sub, b, fr]
  refine (size_sub_le_size_sub_add_size_sub _ (V • F) _).trans ?_
  rw [← sub_smul, size_smul, abs_sub_comm]
  have z : size F ≤ 20 / f.d ^ s 400 :=
    (h.bound (Heng.dir u)).trans (by
      apply div_le_div₀ (by tiny h.coins []) (by tiny h.coins [h.frame.size_dir h.ray])
        (by tiny h.coins []) h.scale.1)
  have n : |V - f.lineVelAt i f.g a 0| ≤ f.d ^ s 648 := h.vnear
  tiny h.coins [ray, z, n, h.pace_bounds]

variable {i' : Beam} {a' : Coord K} {u' : K4} {g' : Background K}

omit [ArcTheory] [GenericTheory] [SpoolTheory] in
lemma side (h' : Visit f dw C E i' g' a' x u') : i.south = i'.south :=
  (h.base.tickets.compare h.light h'.light h.reads h'.reads).1

/-- At a meeting there's a common meridian projection. So the skew
angle gap of `Core` also gives a gap between the tangent directions.
This works even across changes of the perturbed metric. -/
lemma gap [Geod.Theory] (h' : Visit f dw C E i' g' a' x u') (ne : i.copy ≠ i'.copy) :
    f.d ^ s 623 ≤ size (Heng.dir u - Heng.dir u') := by
  have lower : f.d ^ s 622 ≤ size (refHeading f i a - refHeading f i' a') :=
    (h.base.tickets.compare h.light h'.light h.reads h'.reads).2.angle ne
  let k := flip i.south * K.sqrt 27
  let b := k • difZ (f.folds i) x (Heng.dir u)
  let b' := k • difZ (f.folds i) x (Heng.dir u')
  have e : size (refHeading f i a - b) ≤ f.d ^ s 640 := by
    rw [← size_neg, neg_sub]
    exact h.project
  have e' : size (b' - refHeading f i' a') ≤ f.d ^ s 640 := by
    have a : f.folds i = f.folds i' := by unfold Forge.folds; rw [h.side h']
    dsimp only [b', k]
    rw [a, h.side h']
    exact h'.project
  by_contra! small
  have bk : |k| ≤ 6 := by
    dsimp only [k]
    apply le_of_sq_le_sq _ (by karith)
    rw [sq_abs, mul_pow, K.sq_sqrt (by karith)]
    cases i.south <;> simp only [flip] <;> karith
  have close : size (b - b') ≤ f.d ^ s 622.5 := by
    dsimp only [b, b']
    rw [← smul_sub, size_smul, ← h.projected.1.difZ_dir_sub]
    tiny h.coins [bk, small, h.bound (Heng.dir u - Heng.dir u'), h.scale]
  revert lower
  apply not_le.mpr
  refine (size_sub_le_size_sub_add_size_sub _ b _).trans_lt ?_
  tiny h.coins [e, e', close, size_sub_le_size_sub_add_size_sub b b' (refHeading f i' a')]

end Visit
end

/-! ## The scanner apertures

On this layer we have a particularly simple avoidance mechanism:
the meridians that carry it stay in a narrow radial band; thus the
inclination in the N aperture is small enough to give a peg strictly
below the layer's range. For the D aperture it is instead large
enough to give a peg outside that range on either sign.
-/

open Silo

section
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

lemma narrow {p : Province} {b : Stagebill} (hp : p.OK) (hb : b.OK p) :
    0 < b.b.hall.s ∧ b.b.hall.coneWidth b.b.slip.X 0.03 ≤ 1e-7 := by
  rw [hb.hall]
  have m := Matinee.margin hp hb
  refine ⟨m.s_pos, ?_⟩
  have tall : 100000000 ≤ b.b.slip.X := by
    have h := ((Price.real 100000000).high (neg_neg_of_pos m.x_pos)).abs_lt m.X_exact.low
    rw [map_ofNat, abs_of_pos (by karith), abs_of_pos m.X_pos] at h
    exact h.le
  have pay : (2 - 0.03) / b.b.slip.X ≤ 2e-8 := (div_le_iff₀ m.X_pos).mpr (by karith [tall])
  unfold Hall.coneWidth Hall.aperture
  karith [pay, m.eta_tiny]

end

section
variable [Request] [Design] [Block] [Zoom] [GenericTheory]

lemma ap_gap {a : Hall K} {x u : K4} {g} {ξ : KV 3}
    (coins : 0 < a.d ∧ a.d ≤ 0.5) (hs : 0 < a.s) (hr : |a.R x| ≤ 0.052)
    (f : Heng.Frame a.s x g) (pitch : Heng.peg x g u ∈ Icc 0.41 0.42)
    (unit : ξ ⬝ᵥ ξ = 1) (signal : a.signal x ξ ≤ 1e-7) :
    0.01 ≤ |Heng.peg x g u - Heng.scanPeg x g ξ| := by
  have one : Hall.length ξ = 1 := by
    change K.sqrt (ξ ⬝ᵥ ξ) = _
    rw [unit, K.sqrt_one]
  have r : srad x ∈ Icc 2.99 3.01 := by tiny coins [f.band]
  have pos : 0 < srad x := by tiny coins [r]
  have t : |ksp x ⬝ᵥ ξ| ≤ 0.01 := by
    have b := (div_le_iff₀ hs).mp (max_le_iff.mp signal).1
    rw [Hall.radial, one, mul_one, abs_div] at b
    exact ((div_le_iff₀ (abs_pos.mpr pos.ne')).mp b).trans (by tiny coins [hs, r, f.small])
  have root := (f.scan_info unit).tangent t
  have e : Heng.scanPeg x g ξ = Hall.inclination x ξ * srad x / OpticK.root g ξ := by
    rw [Hall.inclination, one, mul_one, show Hall.radius x = srad x from rfl,
        div_mul_cancel₀ _ pos.ne', Heng.scanPeg, div_neg, neg_div]
    rfl
  rcases min_le_iff.mp (max_le_iff.mp signal).2 with h | h
  · rw [e]
    tiny coins [h, hr, r, root, pitch]
  · apply le_trans _ (abs_abs_sub_abs_le_abs_sub _ _)
    rw [e, abs_div, abs_mul]
    tiny coins [(max_le_iff.mp h).2, r, root, pitch]

end

variable [Request] [Design] [Forecast] [PiecerAll] [Block]

section
variable [Zoom]

/-- Angle estimates, at a visible point. -/
structure Direction (a : Take) (v : K) (x u grad : K4) : Prop where
  coins : 0 < a.b.hall.d ∧ a.b.hall.d ≤ 0.5
  frame : Heng.Frame a.b.hall.s x (a.b.nom v x)
  ray : Heng.Ray (a.b.nom v x) u
  time : |u 0| ∈ Icc 2 4
  peg : Heng.peg x (a.b.nom v x) u ∈ Icc 0.41 0.42
  gradient : ∃ c : K, |c| ∈ Icc 0.1 1 ∧
    size (c • grad - a.b.nom v x *ᵥ Heng.dir u) ≤ a.b.hall.d ^ s 623.9
  range : |a.b.hall.R x| ≤ 0.052

variable [GenericTheory]

lemma opened {a : Take} {v : K} {x u grad : K4} (h : Direction a v x u grad)
    (thin : 0 < a.b.hall.s ∧ a.b.hall.coneWidth a.b.slip.X 0.03 ≤ 1e-7)
    (band : |a.band v x| ≤ 1e-30) :
    Flare.Gap a 0 v x u ∧ Flare.Gap a 0 v x ((a.b.nom v x)⁻¹ *ᵥ grad) := by
  constructor <;> intro ξ unit _ cone _
  all_goals
    have sep := h.frame.scan_gap unit h.ray (by karith) (by karith)
      (ap_gap h.coins thin.1 h.range h.frame h.peg unit (cone.2.trans thin.2))
    have hi := (h.frame.scan_info unit).bound
    dsimp only
    rw [← Heng.scan]
  · rw [← sq_abs (_ ⬝ᵥ u)]
    tiny h.coins [hi, band, sep.hard, h.time]
  · obtain ⟨c, hc, e⟩ := h.gradient
    have lo := sep.tile (e.trans (by tiny h.coins []))
    rw [abs_mul] at lo
    have lo' := lo.trans (mul_le_of_le_one_left (abs_nonneg _) hc.2)
    rw [← sq_abs (_ ⬝ᵥ (_ *ᵥ grad))]
    tiny h.coins [hi, band, lo']

end

/-! ## Return to the venue and stage -/

variable [Aperture] [Vista] [Bell] [Rider] [Fit] [GenericTheory] [AxK.Theory] [ArcTheory]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {c : Ceiling} {a : Take}
variable (h : Guest p c a (rate a))
include h

lemma visit {e v b} (hb : (a.half e v).Visible b) :
    Visit (base p) Calendar.dw c.C c.E (beamOf a e) (a.b.nom v)
      (atLine p a b) ((a.half e v).win.pos b) ((a.half e v).guide.heading b) := by
  have r := h.reads hb
  have l := h.season v
  have m := h.toTheatre.place l r
  have q := h.ok.conditions
  refine ⟨h.strung, l, r, ⟨_, h.pace _, (h.glimpse hb).heading⟩,
    difZ_folds_bound _ _ m.radius ⟨q.coins.s.pos, q.s_le_one⟩, ?_⟩
  have t := h.toTheatre.tiny
  obtain ⟨d, a, pd, b', d1, w, -⟩ := t.dial
  have dial : KSolve.Dial (base p).d d := ⟨b', pd, a, d1.symm, t.d_le⟩
  have s := l.medium.1
  tiny dial [s.s_lo, s.s_hi, w]

variable [SpoolTheory] [Geod.Theory]

lemma direction {e v b} (hb : (a.half e v).Visible b) :
    Direction a v ((a.half e v).win.pos b) ((a.half e v).guide.heading b)
      ((a.half e v).grad b) := by
  have V := visit h hb
  refine ⟨?_, ?_, V.ray, V.time, V.peg, ?_, ?_⟩ <;> rw [h.hall]
  · exact V.coins
  · exact V.frame
  · exact V.gradient (h.glimpse hb).close
  · tiny V.coins [(h.toTheatre.place V.light V.reads).R]

variable [CanvasTheory]

lemma litmus (thin : 0 < a.b.hall.s ∧ a.b.hall.coneWidth a.b.slip.X 0.03 ≤ 1e-7) :
    Flare.Litmus a 0 := by
  have coin : 0 < p.hall.d ∧ p.hall.d ≤ 0.5 := h.toTheatre.tiny.dialSeed
  have band (v x) : |a.band v x| ≤ 1e-30 := by rw [h.band]; tiny coin []
  constructor
  · intro _ _ _ b
    exact (opened (direction h (h.visible_light b)) thin (band ..)).1
  · intro _ _ _ b
    exact (opened (direction h (h.visible_shows (.inr b))) thin (band ..)).2
  · intro _ _ _ _ _ ne b b' eq
    have t := visit h (h.visible_light b)
    rw [eq] at t
    cases ne (t.side (visit h (h.visible_light b')))
  · intro _ _ _ b
    rw [h.band]
    tiny coin [(direction h (h.visible_light b)).time]

end

variable [SpoolTheory] [Geod.Theory] [CanvasTheory] [House]

public theorem makeScope : Scope where
  ray hp hr ha _ _ _ hb := by
    obtain ⟨_, v⟩ := House.hire hp
    have h := v.valid hr ha
    have D := direction h (hb.elim id (fun t => h.visible_shows t))
    exact ⟨D.frame, D.ray, D.time, D.peg, D.gradient⟩
  skew hp r ha s hb ne _ _ _ _ _ h k eq := by
    obtain ⟨_, v⟩ := House.hire hp
    have t := visit (v.valid r ha) h
    rw [eq] at t
    exact t.gap (visit (v.valid s hb) k) ne

public theorem makeArcArc : Flare.ArcArc where
  ok := by
    intro _ _ _ _ _ hp _ hs _ _ hr _ eq _
    obtain ⟨_, v⟩ := House.hire hp
    apply litmus (v.guest hs hr eq)
    rw [eq]
    exact narrow hp hs

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Arch.DialScope.makeScope
  SmoothBranching.ADS.Ext.Relay.Arch.DialScope.makeArcArc

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.DialScope
