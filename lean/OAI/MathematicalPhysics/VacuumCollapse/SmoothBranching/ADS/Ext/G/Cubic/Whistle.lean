module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Charts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Box

/-!
# Whistle: solving for width controls jointly in ray labels

Given a target screen response in an angular patch, we use
the thread Volterra solver to determine controls as functions of radius.
This is the width synthesis step of `gfast`, including re-expression in
the diffraction coordinate. The work here is global parameter
bookkeeping: we want to use box Fourier inversion, so we need the functions
on a Cartesian space of labels, not just on the geometric patch.

This file:

* bounds in radial, chord-time and angular coordinates;
* global parametrization, clipping to stay in an angular chart and on
  the outgoing window;
* interpolation by the thread solver with analytic estimates;
* re-expression as functions of W rather than z;
* checking the predictions of the kernel, including zero return response.

`Request.concert` is the main result. Inputs include uniform
geometry controls (`Atlas`) and the solver. Output gives prescriptions
for the columns (`Part`, which is a tilt direction in chart coordinates
and one polarization for each leaf). For each column we will form
a space-time tensor contribution to the cubic source using
Fourier synthesis on its control; `sound` here predicts the YY part in
the chart. In particular, we're not yet verifying any physical response:
this is all on the kernel side.

We apply the Volterra solver with the desired target *already* multiplied
by an angular weight. The solver uses unwindowed polarizations.
On the central chord window, these are honest. Off it, the target along
the ray vanishes; we get only zero solver output there and don't care
about the precise slopes. On the return leg we use that W has the opposite
weak sign and so width profiles always give zero.

The ray parameters for the solver involve
smooth clipping (`Clip`), including a variant of the angular weight
which is everywhere regular and agrees with the partition on true labels.
For evaluation in the patch with nonzero weight (using a suitable
representative in time) clipping does nothing. Where the weight vanishes,
we know solver output vanishes. Thus we avoid the need to compare kernels
in different charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Set
open scoped Matrix

open scoped FastAdd ZoomCalc.Fast ZoomCalc.Fast.Table

variable [Zoom]

namespace Sun
variable {d : Day} (s : Sun d)

include s

theorem pitch : 0 < d.booth.pitch := s.ground.ticks.pitch_pos

theorem pitch_le : d.booth.pitch ≤ 1/4 :=
  s.ground.ticks.pitch_le.trans (by norm_num)

theorem pitch_price : Price 0 d.booth.pitch :=
  Price.one.of_le s.pitch.le (s.pitch_le.trans (by norm_num))

theorem windows [Bell.WindowTheory] : d.booth.Windows :=
  Bell.WindowTheory.rules s.ground.ticks

end Sun

namespace Clip

abbrev Label := K × KV 3

/-- Parameter space: chord and continuous labels. -/
abbrev Index := K × Label

def dial (r : ℝ) : Mesh Label := Mesh.disc r univ

def fal (x : K) : K :=
  K.smoothTransition (5 - 9*x^2) * x

variable (d : Day) (t : Tilt) (a : Axis)

def clamp (ℓ : Label) : K :=
  d.booth.pitch * fal (fold (ℓ.1 * d.booth.pitch⁻¹))

def cap (ℓ : Label) : KV 3 :=
  fun i => fold (ℓ.2 i)

def bend (y : KV 2) : KV 2 :=
  K.smoothTransition (18 - 20 * (y ⬝ᵥ y)) • y

def coords (ℓ : Label) : KV 2 :=
  bend (a.pick (cap ℓ))

def share (ℓ : Label) : K :=
  a.gate (cap ℓ) / ∑ b : Axis, b.gate (a.fill (coords a ℓ))

def ray (i : Index) : Ruling d :=
  ⟨t, true, a, i.1, d.booth.center i.1 + clamp d i.2, coords a i.2⟩

variable {d}

private theorem square {x y : K} (h : |x| ≤ y) : x^2 ≤ y^2 :=
  sq_abs x ▸ pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem sq_lb {x y : K} (h : y ≤ x) (hy : 0 ≤ y) : y^2 ≤ x^2 :=
  pow_le_pow_left₀ hy h 2

theorem abs_fal (x : K) : |fal x| ≤ 3/4 := by
  rcases le_total |x| (3/4) with h | h
  · rw [fal, abs_mul, abs_of_nonneg (K.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (K.smoothTransition.le_one _)).trans h
  · have e := sq_lb h (by norm_num)
    rw [sq_abs] at e
    rw [fal, K.smoothTransition.zero_of_nonpos (by linarith only [e]), zero_mul, abs_zero]
    norm_num

theorem fal_eq {x : K} (hx : |x| ≤ 2/3) : fal x = x := by
  rw [fal, K.smoothTransition.one_of_one_le (by linarith only [square hx]), one_mul]

theorem abs_clamp (s : Sun d) (ℓ : Label) :
    |clamp d ℓ| ≤ (3/4) * d.booth.pitch := by
  rw [clamp, abs_mul, abs_of_pos s.pitch, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_fal _) s.pitch.le

theorem clamp_eq (s : Sun d) {ℓ : Label}
    (h : |ℓ.1| ≤ (2/3) * d.booth.pitch) : clamp d ℓ = ℓ.1 := by
  have h' : |ℓ.1 / d.booth.pitch| ≤ 2/3 := by rwa [abs_div, abs_of_pos s.pitch, div_le_iff₀ s.pitch]
  rw [clamp, ← div_eq_mul_inv, fold_small (h'.trans (by norm_num)), fal_eq h', mul_div_cancel₀ _ s.pitch.ne']

theorem room_bend (y : KV 2) : Axis.Room (bend y) := by
  apply Axis.room
  rcases le_total (y ⬝ᵥ y) (9/10) with h | h
  · have k : 0 ≤ y ⬝ᵥ y :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [bend, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact le_trans (mul_le_of_le_one_left k ((mul_le_of_le_one_left
      (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)).trans (K.smoothTransition.le_one _))) h
  · rw [bend, K.smoothTransition.zero_of_nonpos (by linarith only [h]), zero_smul,
      zero_dotProduct]
    norm_num

theorem bend_eq {n : KV 3} (hn : n ⬝ᵥ n = 1) (ha : 2/5 ≤ a.face n) :
    bend (a.pick n) = a.pick n := by
  rw [a.split_dot] at hn
  have e := sq_lb ha (by norm_num)
  rw [bend, K.smoothTransition.one_of_one_le (by linarith only [e,hn]), one_smul]

theorem cap_eq {ℓ : Label} (h : ℓ.2 ⬝ᵥ ℓ.2 = 1) : cap ℓ = ℓ.2 :=
  funext fun i => fold_small ((Axis.entry_le h.le i).trans (by norm_num))

theorem coords_eq {ℓ : Label} (h : ℓ.2 ⬝ᵥ ℓ.2 = 1) (ha : a.weight ℓ.2 ≠ 0) :
    coords a ℓ = a.pick ℓ.2 := by
  rw [coords, cap_eq h]
  exact bend_eq a h (not_le.mp (fun b => ha (Axis.weight_zero b))).le

theorem room_coords (ℓ : Label) : Axis.Room (coords a ℓ) := room_bend _

theorem share_eq {ℓ : Label} (h : ℓ.2 ⬝ᵥ ℓ.2 = 1) :
    share a ℓ = a.weight ℓ.2 := by
  rw [share, coords, cap_eq h, Axis.weight]
  rcases le_total (2/5) (a.face ℓ.2) with e | e
  · rw [bend_eq a h e, Axis.fill_pick h (le_trans (by norm_num) e)]
  · have z : a.gate ℓ.2 = 0 :=
      K.smoothTransition.zero_of_nonpos (by linarith only [e])
    rw [z, zero_div, zero_div]

theorem ok [Bell.WindowTheory] (s : Sun d) {i : Index} (hi : IntK i.1) :
    (ray d t a i).OK := by
  refine ⟨room_coords a i.2, hi, s.windows.opal ⟨0, .zero, ?_⟩⟩
  simpa only [ray, zero_mul, sub_zero, add_sub_cancel_left] using abs_clamp s i.2

/-! ### Analytic clipping -/

def chords := Pad.loose {j : K | IntK j}

def pad (r : ℝ) : Pad Index := chords.prod (dial r).pad

variable [ElemTheory]

theorem fringe_cap :
    Fringe (dial 0).pad 0 cap :=
  .pi fun i =>
    .mesh (lifts_fold.comp ((LiftsOn.snd .id).apply i) (mapsTo_univ ..))
      (fun _ _ => price_fold _) (fun _ _ =>
        (hol_fold _).comp (Hol.id.snd.apply i) (fun _ h => (mem_disc.mp h).snd.apply i))

variable [ArcTheory]
variable {r : ℝ}

theorem fringe_coords :
    Fringe (dial 0).pad 0 (coords a) := by
  have h := a.fringe_pick fringe_cap
  exact (Fringe.smul (.smoothTransition (.sub (.const (.ofNat _))
    (((Fringe.const (.ofNat _)).mul (h.dot h)).mono (by simp)))) h).mono (zero_add _).ge

theorem fringe_share (hr : 0 ≤ r) :
    Fringe (dial r).pad 0 (share a) := by
  have h := a.fringe_fill (fringe_coords a) (fun ℓ _ => (room_coords a ℓ).good)
  exact (((a.fringe_gate fringe_cap).div (.sum fun b _ => Axis.fringe_gate b h)
    (fun ℓ _ => ExactPrice.one.low.of_abs_le ((abs_one (α := K)).le.trans
      ((Axis.one_le_sum_gate ((room_coords a ℓ).good.unit a)).trans (le_abs_self _))))).mono
       (sub_self _).ge).restrict (Mesh.pad_mono (Mesh.disc_mono hr Subset.rfl))

theorem fringe_clamp (s : Sun d) :
    Fringe (dial 0).pad 0 (clamp d) := by
  have h : Fringe (dial 0).pad 0 (fun ℓ => fold (ℓ.1 * d.booth.pitch⁻¹)) :=
    .mesh (lifts_fold.comp ((LiftsOn.fst .id).mul (.const _)) (mapsTo_univ ..))
      (fun _ _ => price_fold _) (fun x _ =>
        (hol_fold _).comp (Hol.id.fst.mul (.const _)) (fun y hy => by
          rw [mem_disc, ← sub_mul]
          exact ((mem_disc.mp hy).fst.mul_price s.ground.frugal.pitch).mono (zero_add _).ge))
  exact ((Fringe.const s.pitch_price).mul (Fringe.mul
    (.smoothTransition (.sub (.const (.ofNat _)) (((Fringe.const (.ofNat _)).mul (h.pow 2)).mono
      (by simp)))) h)).mono (by simp)

omit [ElemTheory] in
theorem sub {B S : Type} [Reps B S] [AddCommGroup B] [Module K B]
    [Prices B] [Arcs B] [Cart B] {f : Label → B}
    (hf : Fringe (dial 0).pad 0 f) (hr : 0 ≤ r) {x y} (h : y ∈ disc r x) :
    High r (f y - f x) :=
  ((hf.hol Mesh.cozy_disc_univ (mem_univ _)).high_sub_disc (fun _ _ => hf.price (mem_univ _))
    (disc_anti hr h) mem_disc_self (mem_disc.mp h)).mono (by simp)

omit [ElemTheory] [ArcTheory] in
theorem dial_mono (hr : 0 ≤ r) : (dial r).pad ≤ (dial 0).pad :=
  Mesh.pad_mono (Mesh.disc_mono hr Subset.rfl)

def table (r : ℝ) (Z : K) : Pad (Index × K) := Plane.strip (pad r) r Z

omit [ElemTheory] [ArcTheory] in
theorem lifts_pt {X R : Type} [Reps X R] {S : Set X} {q z : X → K} {y : X → KV 2}
    (hq : LiftsOn q S) (hz : LiftsOn z S) (hy : LiftsOn y S) :
    LiftsOn (fun t => point (q t) (z t) (y t)) S :=
  .pi (splitVec _ hq hz fun i => by simp only [pt_side]; exact hy.apply i)

omit [ElemTheory] [ArcTheory] in
theorem arc_pt {q z : K → K} {y : K → KV 2} (hq : Arc q) (hz : Arc z) (hy : Arc y) :
    Arc (fun t => point (q t) (z t) (y t)) :=
  arc_pi_iff.mpr (splitVec _ hq hz fun i => by simp only [pt_side]; exact hy.apply i)

theorem map [Bell.WindowTheory] (s : Sun d) (hr : 0 ≤ r)
    {Z} (hz : Icc 0 Z ⊆ Zs d) :
    (table r Z).Map (Mesh.disc r (Ruling.patch d)).pad
      (fun m => (ray d t a m.1).pt m.2) := by
  constructor
  · exact lifts_pt
      (.add (.add (.const _) ((LiftsOn.fst (.fst .id)).mul (.const _)))
        ((fringe_clamp s).lift.comp (.snd (.fst .id)) (mapsTo_univ ..)))
      (.snd .id) ((fringe_coords a).lift.comp (.snd (.fst .id)) (mapsTo_univ ..))
  · intro g hg
    refine ⟨⟨?_, ?_⟩, fun _ hx => (ok _ _ s (hg.maps hx).1.1).patch (hz (hg.maps hx).2)⟩
    · have h := hg.fst.snd.mono (dial_mono hr)
      have e : Arc (fun x => d.booth.center (g x).1.1) :=
        (Arc.const (d.booth.center (g 0).1.1)).congr fun _ hx => congrArg _ (hg.fst.fst.plot _ hx).symm
      exact arc_pt (e.add ((fringe_clamp s).arc h)) hg.snd.plot.1 ((fringe_coords a).arc h)
    · intro x hx
      have j := hg.fst.fst.plot x hx
      have h := hg.fst.snd.plot.2 hx
      dsimp only [Mesh.disc]
      rw [mem_disc, Ruling.pt, Ruling.pt, point_sub]
      apply point_high _ (hg.snd.plot.2 hx) (sub (fringe_coords a) hr h)
      dsimp only [ray]
      rw [j, add_sub_add_left_eq_sub]
      exact sub (fringe_clamp s) hr h

end Clip

/-! ## Site

Two apertures. We work with input on the larger and solve
exactly on the smaller. This gives room for tapering.
-/

structure Site (d : Day) where
  r : ℝ
  e : K
  e' : K

namespace Site
variable {d : Day} (u : Site d)

structure Ok : Prop extends Sun d where
  rate : u.r ∈ Icc σG wallFee
  ret : d.ret ≤ u.e
  step : u.e < u.e'
  gap : Low 0 (u.e'-u.e)
  last : u.e' ≤ 1

abbrev U := d.booth.Ice u.e
abbrev V := d.booth.Ice u.e'

abbrev Z := tip d.booth.toTicks u.e
abbrev Z' := tip d.booth.toTicks u.e'
def quarter := (u.Z - u.Z') / 4

abbrev I := Icc 0 u.Z
abbrev table := Clip.table u.r u.Z

def gate (x : K) : K :=
  K.smoothTransition ((u.Z - x) / u.quarter - 1)

/-- Working range (before tapering). -/
def Inner (x : K) : Prop :=
  Haze 0 x u.Z'

namespace Ok
variable {u} (h : u.Ok)
include h

theorem r_pos : 0 < u.r := lt_of_lt_of_le (by norm_num) h.rate.1

theorem width : u.r ∈ Ioc 0 1 :=
  ⟨h.r_pos,h.rate.2.trans (by unfold wallFee; norm_num)⟩

theorem rate_min : σG/2 ≤ u.r := le_trans (by norm_num) h.rate.1

theorem range : u.e ∈ Icc (-1) 1 :=
  ⟨(Zs.range h.toSound).1.trans h.ret,h.step.le.trans h.last⟩

theorem range' : u.e' ∈ Icc (-1) 1 :=
  ⟨h.range.1.trans h.step.le,h.last⟩

theorem sub : u.U ⊆ Sun.ice d := ice_mono h.ground.ticks h.ret

theorem nested : u.V ⊆ u.U := ice_mono h.ground.ticks h.step.le

theorem box : u.I ⊆ z '' u.U :=
  z_ice_box h.ground.ticks h.ground.frugal h.range

theorem domain : u.I ⊆ Zs d := h.box.trans (image_mono h.sub)

theorem enough : 2*mon u.r ≤ u.Z := by
  have t := ((Price.ofNat 4).mul (ExactPrice.mon u.r).price).high
    (show 0 < 0+u.r by simpa using h.r_pos)
  have e : 4*mon u.r ≤ 1 := le_trans (le_abs_self _) (by simpa using t.abs_lt_mon.le)
  refine le_trans ?_ (tip_mem h.ground.ticks h.range).1
  linarith only [e]

theorem pos : 0 < u.Z := lt_of_lt_of_le (mul_pos zero_lt_two (mon_pos _)) h.enough

theorem left : (0:K) ∈ u.I := ⟨le_rfl,h.pos.le⟩
theorem right : u.Z ∈ u.I := ⟨h.pos.le,le_rfl⟩
theorem tip : u.Z ∈ Zs d := h.domain h.right

theorem diff : u.Z' < u.Z ∧ Low 0 (u.Z - u.Z') :=
  tip_separation h.ground.ticks h.ground.frugal h.step h.gap

theorem quarter_pos : 0 < u.quarter := div_pos (sub_pos.mpr h.diff.1) (by norm_num)

theorem quarter_exact : ExactPrice 0 u.quarter := by
  have z := tip_price h.ground.ticks h.range
  have w := tip_price h.ground.ticks h.range'
  have n : ExactPrice 0 (4:K) :=
    ⟨.ofNat _, ExactPrice.one.low.of_abs_le (by norm_num)⟩
  exact (sub_self (0:ℝ)) ▸ ExactPrice.div ⟨z.sub w,h.diff.2⟩ n

theorem inner {x} (hx : x ∈ u.V) : u.Inner (z x) :=
  z_ice_tip h.ground.ticks h.ground.frugal h.range' ⟨x,hx,rfl⟩

theorem gate_zero {x} (hx : High u.r (x - u.Z)) : u.gate x = 0 := by
  have e := ((hx.mono h.r_pos.le).sub_symm).abs_lt h.quarter_exact.low
  rw [abs_of_pos h.quarter_pos] at e
  exact K.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one h.quarter_pos).mpr ((le_abs_self _).trans e.le)))

theorem gate_fringe [SpoolTheory] [ArcTheory] [ElemTheory] :
    Fringe (Mesh.disc u.r u.I).pad 0 u.gate :=
  .smoothTransition (.sub
    (((Fringe.sub (.const (Zs.price h.toSound h.tip))
      (.mesh .id (fun _ hx => Zs.price h.toSound (h.domain hx)) (fun _ _ => .id))).div
      (.const h.quarter_exact.price) (fun _ _ => h.quarter_exact.low)).mono (sub_self _).ge)
    (.const Price.one))

end Ok

namespace Inner
variable {u} {x : K} (hx : u.Inner x)
include hx

theorem mono {y} (hy : y ≤ x) : u.Inner y :=
  Haze.trans (.inl hy) hx

theorem disc (h : u.Ok) {y} (hy : y ∈ disc u.r x) : u.Inner y :=
  Haze.trans (.inr ((mem_disc.mp hy).mono h.r_pos.le)) hx

theorem lt (h : u.Ok) : x < u.Z := Haze.lt hx h.diff.1 h.diff.2

theorem mem (h : u.Ok) (hn : 0 ≤ x) : x ∈ u.I := ⟨hn,(hx.lt h).le⟩

theorem gate (h : u.Ok) : u.gate x = 1 := by
  have e : x < u.Z' + u.quarter :=
    Haze.lt hx (lt_add_of_pos_right _ h.quarter_pos)
      (by rw [add_sub_cancel_left]; exact h.quarter_exact.low)
  apply K.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ h.quarter_pos]
  linarith only [e, h.quarter_pos, show u.quarter = (u.Z - u.Z')/4 from rfl]

end Inner
end Site

/-! ## Atlas interface -/

abbrev Part := Plane.ColId Tilt

def direction (a : Axis) (c : Part) : KV 3 :=
  a.stitch 0 (Plane.direction c.1)

def wallAngle (d : Day) (x : KV 4) : K :=
  d.booth.yaw * x 0 / d.booth.lam

abbrev Sheet := KV 4 → Sq 4 K

def view (J T : Sq 4 K) : Sq 2 K :=
  yy (Jᵀ * T * J)

namespace Ruling
variable {d : Day} (r : Ruling d)

/-- Unwindowed palette. -/
def wheel : Plane.Palette Tilt :=
  fun i v => r.slope i (Polar.test (wallAngle d (r.x 0)) v)

def window : K :=
  d.booth.window r.chord (d.booth.qWall (r.x 0))

/-- Actual slopes (take into account the support window). -/
def colors : Plane.Palette Tilt :=
  fun i v => r.slope i (r.window • Polar.test (wallAngle d (r.x 0)) v)

def see (T : Sheet) (h : K) : Sq 2 K :=
  view (r.J h) (T (r.x h))

theorem colors_one (hw : r.window = 1) : r.colors = r.wheel := by
  funext i v
  rw [colors, hw, one_smul, wheel]

theorem tilt_direction (c : Part) :
    r.screenTilt (direction r.axis c) = Plane.direction c.1 :=
  r.axis.tilt_stitch ..

def wallPatch (d : Day) := {v ∈ patch d | v 1 = 0}

def paint (v : KV 4) : Plane.Palette Tilt :=
  (r.change v).wheel

theorem paint_pt : r.paint (r.pt 0) = r.wheel := by rw [paint, change_pt]

theorem line_paint (j q y) : (r.line j q y).paint = r.paint := rfl

end Ruling

def widthValue (d : Day) (t : Tilt) (s : Bool) (e : KV 3) (x : KV 4) : K :=
  e ⬝ᵥ (Bell.lens d.g (d.fleet.pen t) s x *ᵥ e)

open Ruling

/-- The extra uniform controls we will show for ruling geometry on a sound day.
`N` will be an absolute constant. -/
structure Atlas [PorchTheory] (d : Day) (N : ℕ) : Prop where
  allowance : threadCost ≤ N
  palette {r : Ruling d} : r.OK → ∀ i, Plane.Polar N (r.H 0) (r.wheel i)
  paint (r : Ruling d) {p} : σG ≤ p →
    Fringe (Mesh.disc p (wallPatch d)).pad 0 r.paint
  window {r : Ruling d} : r.OK → d.booth.Opal r.chord 0.1 r.q → r.window = 1
  width (t s) {p e} : σG ≤ p → Price 0 e →
    (Mesh.disc p (Sun.ice d)).pad.Map (Mesh.disc p {x : K | Price 0 x}).pad
      (widthValue d t s e)

/-! ## Targets -/

variable {d : Day}

/-- A speaking chord. -/
def Active (d : Day) (j : K) : Prop :=
  j ∈ d.booth.ringZ ∧ color j = false

def StageLit (d : Day) (t : Tilt) (s : Bool) (b : K) (x : KV 4) : Prop :=
  ∃ j, Active d j ∧ d.booth.Opal j b ((d.fleet.pen t).q s x)

/-- Input for width synthesis. Only the pullback of this tensor
on the screen actually matters here. -/
structure Request (u : Site d) (p : ℝ) (t : Tilt) (T : Sheet) : Prop where
  fringe : Fringe (Mesh.wall u.r u.U).pad p T
  symm {x} : x ∈ u.U → (T x).IsSymm
  early {x} : x ∈ u.U → z x ≤ mon u.r → T x = 0
  window {x} : x ∈ u.U → T x ≠ 0 → StageLit d t true 0.1 x

variable {u : Site d} {t : Tilt} {p : ℝ} {T : Sheet}

theorem uncover [SpoolTheory] {r} {x y : KV 4} (h : Low r (z x)) (hy : y ∈ disc r x) (S) :
    y ∈ (Mesh.wall r S).hood x := by
  refine ⟨hy, ?_⟩
  rw [div_eq_mul_inv]
  have e := z_high_sub (mem_disc.mp hy)
  have d : Low r (|z x| + mon wallFee) :=
    h.of_abs_le ((le_add_of_nonneg_right (mon_pos _).le).trans (le_abs_self _))
  exact (e.mul_price d.inv).mono (by simp)

theorem Request.clean [SpoolTheory] (k : Request u p t T) :
    Fringe (Mesh.disc u.r u.U).pad p T := by
  refine ⟨k.fringe.lift, k.fringe.price, fun {f} hf => ?_⟩
  by_cases l : High u.r (z (f 0))
  · refine (Arc.const 0).congr fun x hx => (k.early (hf.maps hx) ?_).symm
    have e : High u.r (z (f x)) := by
      simpa using (z_high_sub (hf.plot.2 hx)).add l
    exact le_trans (le_abs_self _) e.abs_lt_mon.le
  · exact k.fringe.arc ⟨⟨hf.plot.1,fun _ hx => uncover l (hf.plot.2 hx) _⟩,hf.maps⟩

theorem Site.Ok.ice [RulingTheory] (h : u.Ok) {r : Ruling d} (hr : r.OK) {x} (hx : x ∈ u.I) :
    r.x x ∈ u.U :=
  ice_of_z (by rw [(hr.point h.toSound (h.domain hx)).z_eq]; exact h.box hx)

theorem view_symm (J) {G} (h : (G : Sq 4 K).IsSymm) : (view J G).IsSymm :=
  (show (Jᵀ * G * J).IsSymm from by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, h.eq, mul_assoc]).submatrix yyIx

theorem view_zero (J) : view J 0 = 0 := by rw [view,mul_zero,zero_mul]; rfl

theorem view_fringe {X R : Type} [Reps X R] {P : Pad X} {J G}
    (h : Fringe P 0 J) (k : Fringe P p G) :
    Fringe P p (fun x => view (J x) (G x)) :=
  (((h.transpose.matMul k).matMul h).submatrix yyIx yyIx).mono (by simp)

theorem Request.inner_window [Bell.WindowTheory] [RulingTheory]
    (k : Request u p t T) (h : u.Ok) {r : Ruling d} (hr : r.OK)
    (ht : r.tilt = t) (ho : r.leg = true) (j : Active d r.chord)
    {x} (hx : x ∈ u.I) (hn : r.see T x ≠ 0) :
    d.booth.Opal r.chord 0.1 r.q := by
  have nt : T (r.x x) ≠ 0 := fun e => hn (by rw [see, e, view_zero])
  obtain ⟨j',hj',v⟩ := k.window (h.ice hr hx) nt
  have eq : (d.fleet.pen t).q true (r.x x) = r.q := by
    rw [← ht, ← ho]
    exact (hr.point h.toSound (h.domain hx)).q
  rw [eq] at v
  rw [h.windows.opal_unique (by norm_num) j.1 hj'.1 hr.window
    (h.windows.opal_mono (by norm_num) v)]
  exact v

/-! ## Calling the solver -/

structure Plate (d : Day) extends Site d where
  t : Tilt
  axis : Axis
  T : Sheet

namespace Plate
open Plane

variable (b : Plate d)

abbrev ray (i : Clip.Index) : Ruling d :=
  Clip.ray d b.t b.axis i

def target (i : Clip.Index) (z : K) :=
  Clip.share b.axis i.2 • (b.ray i).see b.T z

/-- Conditions on a plate, with input price. -/
structure Primed (p : ℝ) : Prop extends b.Ok where
  req : Request b.toSite p b.t b.T

theorem thread (i z) :
    (b.ray 0).patchThread ((b.ray i).pt z) = (b.ray i).thread :=
  (b.ray i).patchThread_pt z

namespace Primed
variable {b} (h : b.Primed p) [Bell.WindowTheory]
include h

theorem ray {i : Clip.Index} (hi : IntK i.1) :
    (b.ray i).OK := Clip.ok _ _ h.toSun hi

variable [ArcTheory] [ElemTheory]

theorem map :
    b.table.Map (Mesh.disc b.r (patch d)).pad (fun m => (b.ray m.1).pt m.2) :=
  Clip.map _ _ h.toSun h.r_pos.le h.domain

omit h [Bell.WindowTheory] [ArcTheory] [ElemTheory] in
theorem replace {X R Y S : Type} [Reps X R] [Reps Y S] [Prices Y] [Arcs Y] [AddCommGroup Y]
    [PriceGroup Y]
    {P : Pad X} {s t : Set Y} {r f}
    (m : P.Map (Mesh.disc r s).pad f) (k : MapsTo f P.s t) :
    P.Map (Mesh.disc r t).pad f :=
  ⟨m.lift,fun h => ⟨(m.path h).plot,k.comp h.maps⟩⟩

theorem wall_map :
    (Clip.pad b.r).Map (Mesh.disc b.r (wallPatch d)).pad (fun i => (b.ray i).pt 0) :=
  replace (h.map.comp (.pair .id (.const h.left)))
    (fun _ hi => ⟨(h.ray hi.1).patch (h.domain h.left),rfl⟩)

variable [RulingTheory]

theorem event_map :
    b.table.Map (Mesh.disc b.r (Sun.ice d)).pad (fun m => (b.ray m.1).x m.2) :=
  (RulingTheory.chart h.toSound (b.ray 0) h.rate_min).comp h.map

theorem event_map' :
    b.table.Map (Mesh.disc b.r b.U).pad (fun m => (b.ray m.1).x m.2) :=
  replace h.event_map (fun _ hm => h.ice (h.ray hm.1.1) hm.2)

variable [SpoolTheory]

theorem target : Fringe b.table p (Function.uncurry b.target) :=
  (((Clip.fringe_share b.axis h.r_pos.le).right.left).smul
    (view_fringe ((RulingTheory.jac h.toSound (b.ray 0) h.rate_min).comp h.map)
      (h.req.clean.comp h.event_map'))).mono (zero_add _).ge

variable [PorchTheory] [GenericAPI.SizeTheory] {N : ℕ}

theorem need (a : Atlas d N) {i : Clip.Index} (hi : IntK i.1) :
    Need N b.Z (mon b.r) (b.ray i).thread (b.ray i).wheel (b.target i) where
  span := ((h.ray hi).line h.toSound).span h.tip h.pos
  bound := (h.ray hi).bound h.toSun a.allowance h.tip
  polar := a.palette (h.ray hi)
  symm _ hx := (view_symm _ (h.req.symm (h.ice (h.ray hi) hx))).smul _
  early x hx he := by
    rw [Plate.target, see, h.req.early (h.ice (h.ray hi) hx), view_zero, smul_zero]
    rw [((h.ray hi).point h.toSound (h.domain hx)).z_eq]
    exact he

theorem calls (a : Atlas d N) :
    Calls N (Clip.pad b.r) b.r p b.Z (fun i => (b.ray i).thread)
      (fun i => (b.ray i).wheel) b.target where
  width := h.width
  ok := ⟨h.enough, Zs.lt h.toSound h.tip⟩
  sep := Zs.chi_exact h.toSound h.tip
  need _ hi := h.need a hi.1
  H := ((h.fringe_H (b.ray 0) h.rate_min).comp h.map).congr fun _ _ => by simp only [thread, pt_h]
  D := ((h.fringe_D (b.ray 0) h.rate_min).comp h.map).congr fun _ _ => by simp only [thread, pt_h]
  dH := ((h.fringe_dH (b.ray 0) h.rate_min h.rate.2).comp h.map).congr
    fun _ _ => by simp only [thread, pt_h]
  palette := ((a.paint (b.ray 0) h.rate.1).comp h.wall_map).congr
    fun i _ => (b.ray i).paint_pt
  target := h.target
end Primed

variable [KernelData]

structure Powder where
  f : Clip.Index → Width Tilt
  g : Clip.Index → Width Tilt

/-- An interpolating set of width controls, as functions of radius. -/
structure Loaded (p q : ℝ) (P : Powder) : Prop extends b.Primed p where
  fringe : Fringe b.table q (Function.uncurry P.f)
  fill {i : Clip.Index} : IntK i.1 →
    Fill b.Z (mon b.r) (b.ray i).thread (b.ray i).wheel (b.target i) (P.f i) (P.g i)

variable [Solver]

omit [Zoom] in
def cost (N : ℕ) : ℝ := (Solver.solve Tilt N).choose

omit [Zoom] in
theorem cost_nonneg (N : ℕ) : 0 ≤ cost N :=
  (Solver.solve Tilt N).choose_spec.1

theorem Primed.load [PorchTheory] [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
    [Bell.WindowTheory] [RulingTheory] [SpoolTheory]
    {b : Plate d} (h : b.Primed p) {N} (a : Atlas d N) :
    ∃ P, b.Loaded p (p-cost N) P := by
  obtain ⟨f,g,hf,_,hg⟩ := (Solver.solve Tilt N).choose_spec.2 _ _ _ _ _ _ _ (h.calls a)
  exact ⟨⟨f,g⟩, h, hf.mono (sub_le_sub le_rfl (mul_le_of_le_one_right (cost_nonneg N) h.width.2)),
    fun hi => hg _ ⟨hi,mem_univ _⟩⟩

end Plate

/-! ## Diffraction as a radial coordinate -/

theorem dir_mem (i k) : Plane.direction i k = 0 ∨ Plane.direction i k = 1 := by
  fin_cases i <;> fin_cases k <;> first | exact .inl rfl | exact .inr rfl

theorem direction_mem (a c k) : direction a c k = 0 ∨ direction a c k = 1 := by
  cases k using Axis.splitIndex a with
  | head => exact .inl (by rw [direction, Axis.stitch_head, mul_zero])
  | side => rw [direction, Axis.stitch_side]; exact dir_mem _ _

theorem dir_price (i) : Price 0 (Plane.direction i) := by
  intro k
  rcases dir_mem i k with h | h <;> rw [h]
  · exact Price.zero
  · exact Price.one

theorem direction_price (a c) : Price 0 (direction a c) := by
  intro k
  rcases direction_mem a c k with h | h <;> rw [h]
  · exact Price.zero
  · exact Price.one

private def perp (e : KV 2) : KV 2 := ![-e 1, e 0]

private theorem perp_dir (i) : 1 ≤ perp (Plane.direction i) ⬝ᵥ perp (Plane.direction i) := by
  fin_cases i <;> norm_num [perp, dotProduct, Fin.sum_univ_two, Plane.direction]

private theorem inv_form (H : Sq 2 K) (e) :
    e ⬝ᵥ (H⁻¹ *ᵥ e) = (perp e ⬝ᵥ (H *ᵥ perp e)) / H.det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
  congr 1
  simp [Matrix.mulVec, perp, dotProduct, Fin.sum_univ_two]
  ring

theorem exact_big {x : K} (p : Price 0 x) (h : 1 ≤ x) : ExactPrice 0 x :=
  ⟨p, ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact h.trans (le_abs_self _))⟩

private theorem form_price {H : Sq 2 K} {e : KV 2} (h : Price 0 H) (p : Price 0 e) :
    Price 0 (e ⬝ᵥ (H *ᵥ e)) :=
  .sum fun i _ => ((p i).mul (h.mulVec p i)).mono (by simp)

namespace Ruling.Cell
variable [ArcTheory] [ElemTheory] [PorchTheory] [SpoolTheory] [Bell.WindowTheory]
  {r : Ruling d} {x : K} (c : r.Cell x)
include c

theorem eta_nonneg (e) : 0 ≤ r.thread.eta x e := by
  rw [Plane.Thread.eta, thread, inv_form]
  refine div_nonneg (div_nonneg ?_ (le_trans (by norm_num) c.det_lower)) zero_le_two
  exact (mul_nonneg (by norm_num)
    (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))).trans (c.lower _)

omit [Bell.WindowTheory] in
theorem H_price : Price 0 (r.H x) := by
  have h := (c.s.fringe_H r half_wall).price c.patch
  rw [patchThread_pt, pt_h] at h
  exact h

theorem eta_exact (i) :
    ExactPrice 0 (r.thread.eta x (Plane.direction i)) := by
  rw [Plane.Thread.eta, thread, inv_form]
  let v := perp (Plane.direction i)
  have hv : Price 0 v := by
    intro k
    fin_cases k
    · exact (dir_price i 1).neg
    · exact dir_price i 0
  have e : 1 ≤ v ⬝ᵥ v := perp_dir i
  have n : Low 0 ((1:K)/10) :=
    (ExactPrice.one.low.div (.ofNat _) (by norm_num)).mono (sub_self _).le
  have ex : ExactPrice 0 (v ⬝ᵥ (r.H x *ᵥ v)) :=
    ⟨form_price c.H_price hv, n.of_abs_le (by
      rw [abs_of_nonneg (by norm_num)]
      exact le_trans (by linarith only [c.lower v,e]) (le_abs_self _))⟩
  have ed : ExactPrice 0 (r.H x).det :=
    ⟨(price_det c.H_price).mono (by simp),c.H_low⟩
  simpa only [sub_self] using (ex.div ed).div (exact_big (Price.ofNat 2) (by norm_num))

theorem width_exact (i) :
    ExactPrice 0 (r.thread.eta x (Plane.direction i) * r.thread.D x / chi x ^ 2) := by
  simpa only [mul_zero,zero_add,sub_self] using!
    ((c.eta_exact i).mul c.D_exact).div ((Zs.chi_exact c.s.toSound c.time).pow 2)

end Ruling.Cell

namespace Site.Ok
variable [RulingTheory] {u : Site d} (h : u.Ok) {r : Ruling d} (hr : r.OK)
include h hr

theorem lens (e) :
    r.thread.Lens u.Z (r.screenTilt e) (r.W e) :=
  (hr.line h.toSound).lens h.tip h.pos e

theorem lens_dir (c) :
    r.thread.Lens u.Z (Plane.direction c.1) (r.W (direction r.axis c)) :=
  r.tilt_direction c ▸ h.lens hr _

omit [RulingTheory] in
theorem cell {x} (hx : x ∈ u.I) :
    r.Cell x := hr.cell h.toSun (h.domain hx)

variable [ArcTheory] [ElemTheory] [PorchTheory] [SpoolTheory] [Bell.WindowTheory]
  [IntegrationTheory]

theorem glide (ho : r.leg = true) (c) :
    Wipe.Glide u.Z (r.W (direction r.axis c)) := by
  have l := h.lens_dir hr c
  apply Wipe.Glide.of_deriv h.pos l.zero l.gloss.lift
  intro x hx
  have hx := Ioo_subset_Icc_self hx
  refine ⟨_, ?_, ?_, (l.gloss.hol x hx).hasDifZ 1⟩ <;> rw [l.der x hx]
  · have k := h.cell hr hx
    exact lt_of_le_of_ne
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (k.eta_nonneg _) (k.D_neg ho).le)
        (sq_nonneg _))
      (k.width_exact _).ne_zero
  · exact (h.cell hr hx).width_exact _

theorem return_nonneg (hi : r.leg = false) (e) {x} (hx : x ∈ u.I) :
    0 ≤ r.W e x := by
  have l := h.lens hr e
  rcases eq_or_lt_of_le hx.1 with rfl|hx0
  · exact l.zero.ge
  have k : Icc 0 x ⊆ u.I := Icc_subset_Icc le_rfl hx.2
  obtain ⟨y,hy,ey⟩ := mean_valueZ hx0 (l.gloss.lift.mono k)
    (fun y hy => (l.gloss.hol y (k (Ioo_subset_Icc_self hy))).hasDifZ _)
  have hy := k (Ioo_subset_Icc_self hy)
  rw [l.zero,sub_zero,sub_zero,l.der y hy] at ey
  rw [ey]
  have c := h.cell hr hy
  exact mul_nonneg (div_nonneg (mul_nonneg (c.eta_nonneg _) (c.D_pos hi).le) (sq_nonneg _)) hx.1

end Site.Ok

namespace Wipe

/-- Joint regularity after unwinding the radial coordinate,
provided the function being rewritten vanishes near the endpoints. -/
theorem reply [ArcTheory] [IntegrationTheory]
    {A R : Type} [Reps A R] {P : Pad A} {Z : K} {p r : ℝ} {W f : A → K → K}
    (hp : 0 < Z)
    (g : ∀ x ∈ P.s, Glide Z (W x))
    (m : (Plane.strip P r Z).Map (Mesh.disc r {x : K | Price 0 x}).pad (Function.uncurry W))
    (tf : ∀ x ∈ P.s, Taper Z r (f x))
    (ff : Fringe (Plane.strip P r Z) p (Function.uncurry f)) :
    Fringe (P.prod (Mesh.disc r univ).pad) p
      (fun a => f a.1 (unwind Z (W a.1) a.2)) := by
  constructor
  · refine ff.lift.comp (.pair (.fst .id)
      (lift_unwind (S := P.s ×ˢ univ) (W := fun a : A × K => W a.1) hp (fun _ h => g _ h.1)
        (m.lift.comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ h => ⟨h.1.1,h.2⟩)) (.snd .id)))
      (fun _ h => ⟨h.1,((g _ h.1).spec _).1⟩)
  · intro a h
    exact ff.price (x := (a.1,unwind _ _ _)) ⟨h.1,((g _ h.1).spec _).1⟩
  · intro v hv
    have test (z) (s : disc r z ⊆ Ioo 0 Z) (w) (aw : Arc w) (mw : MapsTo w delta (disc r z)) :
        (Plane.strip P r Z).Path (fun t => ((v t).1,w t)) :=
      hv.fst.pair ⟨⟨aw, mw.mono Subset.rfl (disc_eq (mw zero_mem_delta)).ge⟩,
        fun _ h => Ioo_subset_Icc_self (s (mw h))⟩
    exact arc_reply (fun t h => g _ (hv.fst.maps h))
      (fun t h z hz => (m.path (hv.fst.pair (.const hz))).plot.2 h)
      (fun z s w a d => (m.path (test z s w a d)).plot.1)
      (fun t h => tf _ (hv.fst.maps h))
      (fun z s w a d => ff.arc (test z s w a d))
      hv.snd.plot.1 hv.snd.plot.2

end Wipe

/-! ## Playing the widths -/

/-- Controls for one Fourier column (`Part`), with extension off the
label manifold. First argument is chord index. -/
abbrev Stave := K → Box.X → K

structure Reed (r q : ℝ) (F : Stave) : Prop where
  fringe : Fringe (Clip.chords.prod (Mesh.disc r univ).pad) q (Function.uncurry F)
  neutral {j} : IntK j → ∀ u y, F j (0,u,y) = 0

theorem Reed.hol {r q F} (h : Reed r q F) {j} (hj : IntK j) (x) :
    Hol (F j) (disc r x) :=
  (h.fringe.fixLeft hj).hol Mesh.cozy_disc_univ (mem_univ _)

namespace Ruling
variable (r : Ruling d)

/-- Continuous box labels (time and angle). -/
def label : Clip.Label :=
  (d.booth.u r.q,r.n)

def index : Clip.Index :=
  (r.chord,r.label)

def readout (F : Stave) (w : K) : K :=
  F r.chord (w,r.label)

/-- The observation on the screen predicted by the kernel, including
the conformal factors. -/
def sound [Plane.KernelData] (a : Axis) (c : Part) (F : Stave) (x : K) : Sq 2 K :=
  let e := direction a c
  let m := Plane.kernel r.thread (r.screenTilt e) (Plane.ink r.colors c)
  (x.sin ^ 2 / Lt x ^ 2) •
    m.say (fun y => r.readout F (r.W e y)) (fun y => difZ (r.readout F) (r.W e y) 1) x

/-- We've taken the representative just at the designated center,
not a further time-period translate. -/
def Local : Prop :=
  |r.q - d.booth.center r.chord| ≤ (2/3)*d.booth.pitch

theorem readout_hol {p q F} (h : Reed p q F) (hi : IntK r.chord) (w) :
    HolAt (r.readout F) w :=
  ⟨p,(h.hol hi (w,r.label)).comp (.pair .id (.const _)) (fun _ hy => High.pair hy (by
    dsimp only; rw [sub_self]; exact .zero))⟩

theorem label_price [Bell.WindowTheory] (s : Sun d) (hr : r.OK) :
    Price 0 r.label :=
  .pair (s.windows.u_price _) (Axis.entry_price hr.n_unit.le)

end Ruling

/-- Successful interpolation. Only need to see each axis contribution
in its own chart if weight is nonzero. -/
structure Concert [Plane.KernelData] (u : Site d) (q : ℝ) (t : Tilt) (T : Sheet) (a : Axis)
    (F : Part → Stave) : Prop where
  reed : ∀ c, Reed u.r q (F c)
  play {r : Ruling d} :
    r.OK → Active d r.chord → r.Local → r.tilt = t → (a.weight r.n ≠ 0 → r.axis = a) →
    ∀ x, 0 < x → u.Inner x →
    (∑ c, r.sound a c (F c) x) =
      if r.leg then a.weight r.n • r.see T x else 0

namespace Plate
variable (b : Plate d)

def W (c : Part) (i : Clip.Index) : K → K :=
  (b.ray i).W (direction b.axis c)

/-- Taper in z at the far endpoint. The solver already vanishes near z=0. -/
def taper (P : Powder) (c : Part) (i : Clip.Index) (x : K) : K :=
  b.gate x * P.f i x c

def flute (P : Powder) (c : Part) (i : Clip.Index) (w : K) :=
  b.taper P c i (Wipe.unwind b.Z (b.W c i) w)

def stave (P : Powder) (c : Part) : Stave :=
  fun j z => b.flute P c (j,z.2) z.1

/-- Honest evaluation with an unclipped label. -/
theorem honest [Bell.WindowTheory] (s : Sun d)
    {r : Ruling d} (hr : r.OK) (hl : r.Local)
    (ht : r.tilt = b.t) (ho : r.leg = true) (ha : r.axis = b.axis)
    (hw : b.axis.weight r.n ≠ 0) :
    b.ray r.index = r := by
  have e := s.windows.u_eq hr.int
    (hl.trans ((mul_le_of_le_one_left s.pitch.le (by norm_num)).trans s.pitch_le))
  have h : |r.label.1| ≤ (2/3)*d.booth.pitch := by simp only [label, e]; exact hl
  unfold ray Clip.ray index
  dsimp only
  rewrite [Clip.clamp_eq s h, Clip.coords_eq b.axis (ℓ := r.label) hr.n_unit hw]
  simp only [label, e, add_sub_cancel]
  rw [← ha, n, Axis.pick_fill, ← ht, ← ho]

namespace Loaded
variable [Plane.KernelData] {b : Plate d} {q : ℝ} {P : Powder} (h : b.Loaded p q P)

include h

theorem taper (c : Part) {i} (hi : IntK i.1) :
    Wipe.Taper b.Z b.r (b.taper P c i) := by
  intro x hx e
  rcases e with e|e
  · have z := ((h.fill hi).early x hx ((le_abs_self _).trans e.abs_lt_mon.le)).1
    rw [Plate.taper, z, Pi.zero_apply, mul_zero]
  · rw [Plate.taper, h.gate_zero e, zero_mul]

variable [ArcTheory] [ElemTheory] [PorchTheory] [SpoolTheory] [Bell.WindowTheory]
  [IntegrationTheory] [RulingTheory]

theorem Glide (c : Part) {i} (hi : IntK i.1) :
    Wipe.Glide b.Z (b.W c i) :=
  h.glide (h.ray hi) rfl c

variable {N : ℕ}

theorem flute (a : Atlas d N) (c : Part) :
    Fringe ((Clip.pad b.r).prod (Mesh.disc b.r univ).pad) q
      (Function.uncurry (b.flute P c)) :=
  Wipe.reply h.pos (fun _ hi => h.Glide c hi.1)
    ((a.width b.t true h.rate.1 (direction_price _ _)).comp h.event_map)
    (fun _ hi => h.taper c hi.1)
    ((h.gate_fringe.right.mul (h.fringe.apply c)).mono (zero_add _).ge)

theorem hush (c : Part) {i} (hi : IntK i.1) {w} (hw : 0 ≤ w) :
    ∀ y ∈ disc b.r w, b.flute P c i y = 0 :=
  fun _ hy => Wipe.back_reply (h.Glide c hi) (h.taper c hi) hw hy

theorem reed (a : Atlas d N) (c : Part) : Reed b.r q (b.stave P c) where
  neutral {j} hj u y := h.hush c (i := (j,u,y)) hj le_rfl _ mem_disc_self
  fringe := by
    unfold Function.uncurry stave
    have h0 := h.flute a c
    unfold Function.uncurry at h0
    refine h0.comp (g := fun x : K × Box.X => ((x.1,x.2.2),x.2.1))
      ⟨.pair (.pair (.fst .id) (.snd (.snd .id))) (.fst (.snd .id)), ?_⟩
    intro f hf
    refine Pad.Path.pair (.pair hf.fst ⟨⟨hf.snd.plot.1.snd, ?_⟩,mapsTo_univ ..⟩)
      ⟨⟨hf.snd.plot.1.fst, ?_⟩,mapsTo_univ ..⟩
    · exact fun _ hx => (mem_disc.mp (hf.snd.plot.2 hx)).snd
    · exact fun _ hx => (mem_disc.mp (hf.snd.plot.2 hx)).fst

def Quiet (b : Plate d) (i : Clip.Index) : Prop :=
  ∀ x ∈ b.I, b.target i x = 0

theorem silent (c : Part) {i} (hi : IntK i.1) (k : Quiet b i) (w) :
    b.flute P c i w = 0 := by
  have e := ((h.fill hi).silent k _ ((h.Glide c hi).spec w).1).1
  rw [Plate.flute, Plate.taper, e, Pi.zero_apply, mul_zero]

open Filter
variable (c : Part) {i : Clip.Index} (hi : IntK i.1)
include hi

theorem recover {x} (hx : 0 ≤ x) (k : b.Inner x) :
    b.flute P c i (b.W c i x) = P.f i x c := by
  rw [Plate.flute, (h.Glide c hi).recover (k.mem h.toOk hx),
    Plate.taper, k.gate h.toOk, one_mul]

theorem hush_der {w} (hw : 0 ≤ w) :
    difZ (b.flute P c i) w 1 = 0 := by
  refine (difZ_congr ?_ _).trans (difZ_const 0 ..)
  filter_upwards [disc_mem_nhdsZ b.r] with y hy using h.hush c hi hw y hy

theorem recover_der (a : Atlas d N) {x} (hx : 0 ≤ x) (k : b.Inner x) :
    difZ (b.flute P c i) (b.W c i x) 1 = P.g i x c := by
  rcases eq_or_lt_of_le hx with rfl|hx
  · rw [(h.Glide c hi).zero, h.hush_der c hi le_rfl,
      ((h.fill hi).early _ h.left (mon_pos _).le).2]
    rfl
  have xt := k.mem h.toOk hx.le
  have e : (fun y => b.flute P c i (b.W c i y)) =ᶠ[nhdsZ x] (fun y => P.f i y c) := by
    obtain ⟨v,hv⟩ := exists_low hx.ne'
    filter_upwards [disc_mem_nhdsZ b.r, disc_mem_nhdsZ v] with y hy g
    have e := (mem_disc.mp g).abs_lt hv
    rw [abs_of_pos hx, abs_lt] at e
    exact h.recover c hi (by simpa using e.1.le) (k.disc h.toOk hy)
  let v := (b.ray i).thread.eta x (Plane.direction c.1) * (b.ray i).thread.D x / chi x ^ 2
  have hv : v ≠ 0 := ((h.cell (h.ray hi) xt).width_exact _).ne_zero
  have dw : HasDifZ (b.W c i) x 1 (v • (1:K)) := by
    have l := h.lens_dir (h.ray hi) c
    rw [smul_eq_mul,mul_one]
    exact ((l.gloss.hol x xt).hasDifZ 1).congr_value (l.der x xt)
  have hol : HolAt (b.flute P c i) (b.W c i x) :=
    ((h.flute a c).fixLeft (x := i) ⟨hi,mem_univ _⟩).holAt Mesh.cozy_disc_univ (mem_univ _)
  have g := ((dw.comp hol).congr e).difZ
  rw [(h.fill hi).der x ⟨hx, k.lt h.toOk⟩ c, hol.difZ_dir_smul, smul_eq_mul, mul_comm v] at g
  exact mul_right_cancel₀ hv g.symm

end Loaded
end Plate

theorem say_congr (m : Plane.Kernel) {f g F G} {x} (hx : 0 ≤ x)
    (h : ∀ y ∈ Icc 0 x, f y = F y ∧ g y = G y) :
    m.say f g x = m.say F G x := by
  have eq : (boxZ 0 x).set = Icc 0 x := by rw [boxZ_set_k, uIcc_of_le hx]
  obtain ⟨a,b⟩ := h x ⟨hx,le_rfl⟩
  rw [Plane.Kernel.say, Plane.Kernel.say, a, b]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  have r : (∫ᶻ y, m.h y j * f y ∂(boxZ 0 x)) = ∫ᶻ y, m.h y j * F y ∂(boxZ 0 x) :=
    integralZ_congr fun y hy => congrArg (_ * ·) (h y (eq ▸ hy)).1
  rw [r]
  exact congrArg (fun s : K => _ + s • _) (integralZ_congr fun y hy =>
    congrArg (_ * ·) (h y (eq ▸ hy)).2)

theorem say_zero [IntegrationTheory] (m : Plane.Kernel) (x) :
    m.say (fun _ => 0) (fun _ => 0) x = 0 := by
  simp [Plane.Kernel.say]

theorem Ruling.sound_zero [Plane.KernelData] [IntegrationTheory]
    (r : Ruling d) (a : Axis) (c : Part) (F : Stave) {x} (hx : 0 ≤ x)
    (h : ∀ y ∈ Icc 0 x, let w := r.W (direction a c) y
      r.readout F w = 0 ∧ difZ (r.readout F) w 1 = 0) :
    r.sound a c F x = 0 := by
  unfold sound
  dsimp only
  rw [say_congr _ hx h, say_zero, smul_zero]

namespace Plate.Loaded
variable [Plane.KernelData] [ArcTheory] [ElemTheory] [PorchTheory] [SpoolTheory]
  [Bell.WindowTheory] [IntegrationTheory] [RulingTheory]
  {b : Plate d} {q : ℝ} {P : Powder} (h : b.Loaded p q P) {N : ℕ}
  {r : Ruling d} (hr : r.OK) {x : K} (hx : 0 < x) (k : b.Inner x)
include h hr hx

theorem quiet (m : Quiet b r.index) :
    (∑ c, r.sound b.axis c (b.stave P c) x) = 0 := by
  refine Finset.sum_eq_zero fun c _ => r.sound_zero _ c _ hx.le (fun y _ => ?_)
  have e : r.readout (b.stave P c) = (fun _ => 0) :=
    funext (h.silent c (i := r.index) hr.int m)
  rw [e]
  exact ⟨rfl, difZ_const ..⟩

include k

theorem incoming (hi : r.leg = false) :
    (∑ c, r.sound b.axis c (b.stave P c) x) = 0 := by
  refine Finset.sum_eq_zero fun c _ => r.sound_zero _ c _ hx.le (fun y hy => ?_)
  have hw := h.return_nonneg hr hi (direction b.axis c) ((k.mono hy.2).mem h.toOk hy.1)
  exact ⟨h.hush c (i := r.index) hr.int hw _ mem_disc_self,
    h.hush_der c (i := r.index) hr.int hw⟩

theorem inner (a : Atlas d N)
    (hray : b.ray r.index = r) (hw : r.window = 1) :
    (∑ c, r.sound b.axis c (b.stave P c) x) = b.target r.index x := by
  have ha : r.axis = b.axis := congrArg Ruling.axis hray.symm
  have z := h.fill (i := r.index) hr.int
  rw [z.eqn x ⟨hx,(k.lt h.toOk).le⟩, Finset.smul_sum, hray]
  refine Finset.sum_congr rfl fun c _ => ?_
  have tilt : r.screenTilt (direction b.axis c) = Plane.direction c.1 := by
    rw [← ha, tilt_direction]
  unfold sound
  dsimp only
  rw [tilt, colors_one r hw]
  refine congrArg (_ • ·) (say_congr _ hx.le (fun y hy => ?_))
  have e : b.W c r.index = r.W (direction b.axis c) := by rw [Plate.W, hray]
  rw [← e]
  exact ⟨h.recover c (i := r.index) hr.int hy.1 (k.mono hy.2),
    h.recover_der c (i := r.index) hr.int a hy.1 (k.mono hy.2)⟩

omit hr hx k

theorem concert (a : Atlas d N) : Concert b.toSite q b.t b.T b.axis (b.stave P) where
  reed := h.reed a
  play {r} hr hj hl ht ha x hx k := by
    split
    next ho =>
      have sh : Clip.share b.axis r.index.2 = b.axis.weight r.n :=
        Clip.share_eq b.axis (ℓ := r.label) hr.n_unit
      by_cases hw : b.axis.weight r.n = 0
      · rw [hw, zero_smul]
        exact h.quiet hr hx (fun y _ => by rw [Plate.target, sh, hw, zero_smul])
      have hray := b.honest h.toSun hr hl ht ho (ha hw) hw
      have eq (y) : b.target r.index y = b.axis.weight r.n • r.see b.T y := by
        rw [Plate.target, sh, hray]
      rw [← eq]
      by_cases m : Quiet b r.index
      · rw [h.quiet hr hx m, m x (k.mem h.toOk hx.le)]
      apply h.inner hr hx k a hray
      apply a.window hr
      unfold Quiet at m
      push Not at m
      obtain ⟨y,hy,n⟩ := m
      exact h.req.inner_window h.toOk hr ht ho hj hy (fun e => n (by rw [eq, e, smul_zero]))
    next hi =>
      exact h.incoming hr hx k (Bool.eq_false_iff.mpr hi)

end Plate.Loaded

/-- There are profile controls in the diffraction coordinate which give
the desired screen observation, with joint regularity sufficient
for subsequent Fourier synthesis. -/
theorem Request.concert [Plane.KernelData] [Plane.Solver] [GenericAPI.SizeTheory]
    [ArcTheory] [ElemTheory] [PorchTheory] [SpoolTheory]
    [Bell.WindowTheory] [IntegrationTheory] [RulingTheory]
    (k : Request u p t T) (h : u.Ok) {N} (a : Atlas d N) (axis : Axis) :
    ∃ F, Concert u (p - Plate.cost N) t T axis F := by
  let b : Plate d := ⟨u,t,axis,T⟩
  have hb : b.Primed p := ⟨h,k⟩
  obtain ⟨P,hP⟩ := hb.load a
  exact ⟨_, hP.concert a⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic
