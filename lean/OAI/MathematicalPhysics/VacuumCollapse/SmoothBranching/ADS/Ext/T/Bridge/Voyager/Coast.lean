module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Gates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.VintageCurb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Waste sector geometry

Towards the sector conditions (Dawn & Curtain), this gives the
geometric criteria and routes. They work at any zoom, in particular
for arbitrary years in the main iteration.

* Breakwater: scale conditions hold all at once; applies whenever
  the block scale ε is small.
* Sun: criterion for a family of star neighborhoods in one belt.
  From a gradient condition only in a transition band it produces
  the actual Cartesian segment condition including its flare.
* Boardwalk: the main annulus furnishes this.
* Shoal: geometric hypotheses on the satellite system (including
  their own stars).
* Boardwalk.walk: detour from an exterior point to the axis.
  Thus constant currents are pinned to their axis values.

## Meridian breakwater
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Voyager

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
section

open ZoomCalc Ell J.Anchor Glide Stage

open ZoomCalc.Cart Ultra

variable [Request] [Design] [Block] [Ridge] [Loop]

/-- Fixed horizontal margin between main box and satellite limits. -/
def xMargin := min (min (Loop.xmin - Loop.padLeft) (Loop.padRight - Loop.xmax)) 1
def costR (l : Lane) := |Loop.r l| + 20 * Loop.L l

variable [Zoom]
abbrev gap (m : Magnitude) := m.pow (1.05*hVal)

/-- In every zoom we require a little absolute control of d.
`Breakwater.policy`: this works whenever ε is small enough. -/
structure Breakwater (m : Magnitude) (v : ℝ) : Prop extends
    MapKit m (v*DVal) where
  valid : m.Valid v
  little (l) : 4 * (m.D * K.real (costR l)) ≤ m.h
  narrow (l) : gap m ≤ 1e-6 * K.real xMargin * (Belt.mk m l).len

namespace Breakwater
variable [Loop.Layout]

omit [Request] [Design] [Block] [Zoom] in
lemma xMargin_pos : 0 < xMargin :=
  lt_min (lt_min (sub_pos.mpr Loop.padLeft_lt) (sub_pos.mpr Loop.lt_padRight)) zero_lt_one

omit [Request] [Design] [Block] [Zoom] in
lemma toll (l) : Loop.L l ≤ costR l := by
  unfold costR
  karith [Loop.Layout.L_pos l, abs_nonneg (Loop.r l)]

def tab (l) := min (1 / (4 * costR l)) (1e-6 * xMargin * Loop.L l)

omit [Request] [Design] [Block] [Zoom] in
lemma tab_pos (l) : 0 < tab l :=
  have h := Loop.Layout.L_pos l
  lt_min (one_div_pos.mpr (mul_pos (by norm_num) (h.trans_le (toll l))))
    (mul_pos (mul_pos (by norm_num) xMargin_pos) h)

lemma little_of {m : Magnitude} {v} (a : m.Valid v) {l} (h : m.ε ≤ K.real (tab l)) :
    4 * (m.D * K.real (costR l)) ≤ m.h := by
  have t := h.trans (K.real_strictMono.monotone (min_le_left ..))
  have c : 0 < K.real (costR l) := (Loop.real_L_pos l).trans_le
    (K.real_strictMono.monotone (toll l))
  rw [map_div₀, map_one, map_mul, map_ofNat, le_div_iff₀ (mul_pos (by karith) c)] at t
  change 4 * (m.pow (hVal+εVal) * _) ≤ m.pow hVal
  rw [a.add, mul_assoc, mul_left_comm, mul_left_comm _ (m.pow εVal)]
  exact mul_le_of_le_one_right (a.pos _).le t

omit [Loop.Layout] in
lemma narrow_of {m : Magnitude} {v} (a : m.Valid v) {l} (h : m.ε ≤ K.real (tab l)) :
    gap m ≤ 1e-6 * K.real xMargin * (Belt.mk m l).len := by
  have t := h.trans (K.real_strictMono.monotone (min_le_right ..))
  rw [map_mul, map_mul, show K.real 1e-6 = 1e-6 by norm_num [map_ofNat, one_div]] at t
  refine le_trans (a.anti.antitone (show DVal + εVal ≤ _ by price [])) ?_
  rw [a.add, Belt.len, mul_left_comm _ (m.D)]
  exact mul_le_mul_of_nonneg_left t (a.pos _).le

omit [Zoom] in
theorem policy [Belt.Geometry] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ [Zoom] m v, m.Valid v → m.ε ≤ K.real δ → Breakwater m v := by
  obtain ⟨d, p, r⟩ := Belt.Geometry.small
  let := Fintype.ofFinite Lane
  obtain ⟨l, -, e⟩ := Finset.exists_min_image Finset.univ tab ⟨.main, Finset.mem_univ _⟩
  refine ⟨min (tab l) d, lt_min (tab_pos _) p, ?_⟩
  intro _ m v a h
  have t j := h.trans (K.real_strictMono.monotone
    ((min_le_left ..).trans (e j (Finset.mem_univ _))))
  exact ⟨⟨a.pos _, fun _ => r _ _ a (h.trans (K.real_strictMono.monotone (min_le_right ..)))⟩,
    a, fun _ => little_of a (t _), fun _ => narrow_of a (t _)⟩

variable {m : Magnitude} {v : ℝ} (b : Breakwater m v)
include b

lemma low (l) : 4 * (Belt.mk m l).len ≤ m.h :=
  le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (K.real_strictMono.monotone (toll l)) b.pos.le)
    (by karith)) (b.little l)

omit [Loop.Layout]

lemma hle : m.h ≤ m.h.sqrt := by
  refine le_of_sq_le_sq ?_ (K.sqrt_nonneg _)
  rw [K.sq_sqrt (b.valid.pos _).le, sq, ←b.valid.add]
  exact b.valid.anti.antitone (by price [])

lemma fuzz : m.h^2 ≤ gap m := by
  rw [sq, ←b.valid.add]
  exact b.valid.anti.antitone (by price [])

lemma thin (l) : gap m ≤ 1e-6 * (Belt.mk m l).len :=
  (b.narrow l).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by karith) ((K.real_strictMono.monotone (min_le_right ..)).trans (map_one _).le))
    (b.reg l).len_pos.le)

lemma tiny {l x} [GenericTheory] (h : Halo ⟨m, l⟩ x) : Tiny m x := by
  let c : Belt := ⟨m, l⟩
  obtain ⟨t, y, e⟩ := h.send
  let z := c.find x
  let p := c.toPolar z
  have r : |p 0| ≤ 4 := by
    have q : |p 0 - 3| ≤ 0.5 := ((b.reg l).toPolar_mem h.fits).1
    obtain ⟨a, d⟩ := abs_le.mp q
    exact abs_le.mpr ⟨by karith [a], by karith [d]⟩
  have q := BigZ.size_vector_le_iff.mp ((b.reg l).toPolar_bound h.fits)
  rw [←e]
  constructor
  · rw [(b.reg l).srad_send t y h.fits]
    exact (q 0).trans ((show m.D * K.real (costR l) ≤ m.h by
      have u : 0 < m.h := b.valid.pos _
      karith [b.little l, u]).trans (by
        rw [←b.valid.add]
        exact b.valid.anti.antitone (by price [])))
  · have v : |p 1 - 0| ≤ m.D * K.real (costR l) := q 1
    change |p 0 * K.sin (p 1)| ≤ _
    rw [abs_mul]
    have u := K.abs_sin_sub_sin_le (p 1) 0
    rw [K.sin_zero, sub_zero] at u
    exact (mul_le_mul r (u.trans v) (abs_nonneg _) (by karith)).trans (b.little l)

end Breakwater

open ZoomCalc.BigZ
variable [GenericTheory]

section
omit [Request] [Design] [Block] [Ridge] [Loop]

lemma gold_le (y) (x : KV 4) : size (Belt.gold y x) ≤ 4 * size x := by
  apply size_vector_le_iff.mpr
  intro i; fin_cases i
  · have a : |K.real (√3)| ≤ 2 := by
      rw [← map_ofNat K.real, abs_le, ← map_neg]
      exact ⟨K.real_strictMono.monotone (le_trans (by norm_num) (Real.sqrt_nonneg _)),
        K.real_strictMono.monotone (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)⟩
    change |Belt.gold y x 0| ≤ _
    rw [Belt.gold, vec2_zero, abs_mul]
    have b (c : K) (h : |c| ≤ 1) j : |c * x j| ≤ size x := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (abs_apply_le_size x j)
    rw [show (4:K) = 2*2 by karith, mul_assoc, two_mul (size x)]
    exact mul_le_mul a ((abs_add_le ..).trans (add_le_add (b _ (K.abs_cos_le_one y) _)
      (b _ (K.abs_sin_le_one y) _))) (abs_nonneg _) (by karith)
  · exact (abs_apply_le_size x 3).trans (by karith [size_nonneg x])

lemma radial_adj [AxK.Theory] {q : KV 4} (h : q ∈ AxK.polarDom) {r : K} (hr : 0 < r) :
    ∃ x, AxK.srad x = r ∧ size (x - AxK.polar q) ≤ |r-AxK.srad (AxK.polar q)| := by
  let k := vec4 (q 0) (q 1) r (q 3)
  refine ⟨_, AxK.srad_polar (q:=k) ⟨hr, h.2⟩, ?_⟩
  rw [AxK.srad_polar h]
  have a j : |AxK.unit (q 1) (q 3) j| ≤ 1 := by
    fin_cases j
    · change |(q 3).cos * (q 1).cos| ≤ _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (K.abs_cos_le_one _)).trans (K.abs_cos_le_one _)
    · change |(q 3).cos * (q 1).sin| ≤ _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (K.abs_cos_le_one _)).trans (K.abs_sin_le_one _)
    · exact K.abs_sin_le_one _
  have b j := show |r * AxK.unit (q 1) (q 3) j - q 2 * AxK.unit (q 1) (q 3) j| ≤ |r-q 2| by
    rw [←sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (a j)
  apply size_vector_le_iff.mpr
  intro i; fin_cases i
  · change |q 0-q 0| ≤ _
    simp
  · exact b 0
  · exact b 1
  · exact b 2

end

section
variable {v : ℝ} {c : Belt} (r : c.Regular v) {x y : KV 4}
include r

lemma find_close (h : Halo c x) (d : size (y-x) ≤ 1000*c.len) :
    c.len * size (c.find y - c.find x) ≤ 5*size (y-x) := by
  obtain ⟨t, z, e⟩ := h.send
  have a := r.find_est t z h.fits d
  rw [e, add_sub_cancel] at a
  rw [←abs_of_pos r.len_pos, ←size_smul]
  exact (size_le_size_sub_add _ _).trans ((add_le_add a (gold_le ..)).trans
    (by karith [size_nonneg (y-x)]))

lemma from_srad [AxK.Theory] (h : Halo c x) (p : 0 < AxK.srad y)
    (d : |AxK.srad y - AxK.srad x| ≤ 1000*c.len) :
    c.len * |c.find y 0 - c.find x 0| ≤ 5*|AxK.srad y - AxK.srad x| := by
  obtain ⟨t, z, e⟩ := h.send
  obtain ⟨u, eu, hu⟩ := radial_adj (r.polar_mem t z h.fits) p
  unfold Belt.send at e; rw [e] at hu
  have a : c.find u 0 = c.find y 0 := by
    have b (x a b : K) : c.ofPolar (vec2 x a) 0 = c.ofPolar (vec2 x b) 0 := rfl
    unfold Belt.find
    rw [eu]
    exact b _ _ _
  rw [←a]
  exact le_trans (mul_le_mul_of_nonneg_left (abs_apply_le_size (c.find u - c.find x) 0) r.len_pos.le)
    ((find_close r h (hu.trans d)).trans (mul_le_mul_of_nonneg_left hu (by karith)))

end

abbrev jetty (m : Magnitude) : Belt := ⟨m, .main⟩
abbrev pier (m : Magnitude) (i : Center) : Belt := ⟨m, .disk i⟩

def Outlying (m : Magnitude) (x : KV 4) : Prop :=
  ∃ i, i ≠ 1 ∧ Halo (pier m i) x

lemma separated [Loop.Layout] [AxK.Theory] {m : Magnitude} {v} (b : Breakwater m v)
    {x y} (h : Halo (jetty m) x)
    (l : K.real Loop.xmin < (jetty m).find x 0)
    (u : (jetty m).find x 0 < K.real Loop.xmax)
    (k : Outlying m y) :
    gap m ≤ |AxK.srad x - AxK.srad y| := by
  obtain ⟨i, s, k⟩ := k
  let c := jetty m
  have a : K.real xMargin < |c.find y 0 - c.find x 0| := by
    rcases k.satellite b.toMapKit s with v|v
    · apply lt_of_lt_of_le _ (neg_le_abs _)
      rw [neg_sub]
      refine lt_of_le_of_lt (K.real_strictMono.monotone
        ((min_le_left ..).trans (min_le_left ..))) ?_
      rw [map_sub]
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_lt_add_of_lt_of_le l (neg_le_neg v)
    · apply lt_of_lt_of_le _ (le_abs_self _)
      refine lt_of_le_of_lt (K.real_strictMono.monotone
        ((min_le_left ..).trans (min_le_right ..))) ?_
      rw [map_sub]
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_lt_add_of_le_of_lt v (neg_lt_neg u)
  rw [abs_sub_comm]
  refine le_of_not_gt fun d => ?_
  have r : c.Regular _ := b.reg _
  have g : 0 < gap m := b.valid.pos _
  have h₀ := from_srad (y:=y) r h
    (lt_trans (by karith) (k.rad (b.reg _)).1)
    (d.le.trans ((b.thin _).trans (mul_le_mul_of_nonneg_right (by karith) r.len_pos.le)))
  apply (mul_lt_mul_of_pos_left a r.len_pos).not_ge
  refine h₀.trans ((mul_le_mul_of_nonneg_left d.le (by karith)).trans ?_)
  have p : gap m ≤ 1e-6 * K.real xMargin * c.len := b.narrow _
  karith [p, g]

end

/-!
## Star along a center ray
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open ZoomCalc.Cart Ultra

variable [Zoom] [GenericTheory]
open ZoomCalc.BigZ

omit [GenericTheory] in
lemma ore (z) (u v : KV 4) (a : K) :
    Belt.gold z (a • u + v) = a • Belt.gold z u + Belt.gold z v :=
  ext2 (by simp only [Belt.gold, vec2_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) rfl

section
open AxK
variable [AxK.Theory]

lemma tug {x y : KV 4} (p : 0 < srad y) : |srad x - srad y| ≤ 3 * size (x-y) := by
  have a (x : KV 4) (i) (h : i=1 ∨ i=2 ∨ i=3) : |x i| ≤ srad x := by
    refine le_of_sq_le_sq ?_ (srad_nonneg _)
    rw [srad_sq, sq_abs]
    rcases h with rfl|rfl|rfl <;> karith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have b (i) (h : i=1 ∨ i=2 ∨ i=3) :
      |x i ^ 2-y i ^ 2| ≤ (srad x + srad y)*size (x-y) := by
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul ((abs_add_le ..).trans (add_le_add (a _ _ h) (a _ _ h)))
      (abs_apply_le_size (x-y) i) (abs_nonneg _) (add_nonneg (srad_nonneg _) p.le)
  have c := add_pos_of_nonneg_of_pos (srad_nonneg x) p
  apply le_of_mul_le_mul_left _ c
  conv_lhs => rw [← abs_of_pos c, ← abs_mul, ← sq_sub_sq, srad_sq, srad_sq]
  obtain ⟨i, j⟩ := abs_le.mp (b 1 (by decide))
  obtain ⟨k, l⟩ := abs_le.mp (b 2 (by decide))
  obtain ⟨m, n⟩ := abs_le.mp (b 3 (by decide))
  exact abs_le.mpr ⟨by karith [i, k, m], by karith [j, l, n]⟩

end

variable [Request] [Design] [Block] [Ridge] [Loop]

/-- A fixed origin in the meridian Plane and a point in the corresponding halo. -/
structure Fan (b : Belt) (v : ℝ) (c x : KV 4) : Prop extends b.Regular v where
  root : ∃ t y, b.send t y 0 = c
  radius : size (x-c) ≤ 4*b.len
  find : size (b.find x) ≤ 2

namespace Fan

variable {b : Belt} {v : ℝ} {c x : KV 4}

omit [Request] [Design] [Block] [Ridge] [Loop] in
private lemma zero : size (0:KV 2) ≤ 20 := by rw [size_zero]; karith

lemma create (r : b.Regular v) (h : Halo b x) : ∃ c, Fan b v c x := by
  obtain ⟨t, y, e⟩ := h.send
  refine ⟨_, r, ⟨t, y, rfl⟩, ?_, h.box⟩
  have k := r.send_lip t y t y h.fits zero
  rw [sub_self, sub_self, max_self, abs_zero, mul_zero, zero_add, e, sub_zero] at k
  exact k.trans ((mul_le_mul_of_nonneg_left h.box (by karith [r.len_pos])).trans (by karith))

variable (f : Fan b v c x)
include f

lemma at_root : b.find c = 0 :=
  let ⟨t, y, e⟩ := f.root
  e ▸ f.find_send t y zero

lemma halo : Halo b c := by
  constructor <;> rw [f.at_root]
  · rw [size_zero]; karith
  · exact f.root

omit [GenericTheory] in
lemma equ : c 3 = 0 := by
  obtain ⟨t, y, e⟩ := f.root
  rw [←e]
  change b.toPolar 0 0 * K.sin (b.toPolar 0 1) = 0
  have : b.toPolar 0 1 = 0 := by
    rw [Belt.toPolar, Belt.x, smul_zero, add_zero, Magnitude.mer, vec2_one, Belt.origin, vec2_one, zero_div]
  rw [this, K.sin_zero, mul_zero]

variable {q : KV 4}

lemma patch [AxK.Theory] (h : size (q-c) ≤ 10*b.len) :
    |AxK.srad q-3| ≤ 0.001 ∧ |q 3| ≤ 0.001 := by
  have g := f.halo.close f.toRegular
  have r := tug (x:=q) (lt_of_lt_of_le (by karith) (f.halo.rad f.toRegular).1.le)
  have s : |q 3 - c 3| ≤ 10*b.len := (abs_apply_le_size (q-c) 3).trans h
  exact ⟨(abs_sub_le ..).trans ((add_le_add r g.1).trans (by karith [h, f.len_le])),
    by rw [←sub_zero (q 3), ←f.equ]; exact s.trans (by karith [f.len_le])⟩

lemma heart (d : size (q-c) ≤ 1e-5*b.len) : size (b.find q) ≤ 0.001 := by
  have i := find_close f.toRegular f.halo (d.trans (by karith [f.len_pos]))
  rw [f.at_root, sub_zero] at i
  exact le_of_mul_le_mul_left (i.trans (by karith [d, f.len_pos])) f.len_pos

/-- Segment from a near neighbor of x to near the center. -/
lemma shot {t} (ht : t ∈ Set.Icc (0:K) 1) {y z}
    (h : size (y-x) ≤ 1e-5*b.len) (g : size (z-c) ≤ 1e-5*b.len)
    (e : q = y + t • (z-y)) :
    size (q-c) ≤ 5*b.len ∧ size (b.find q) ≤ 4 := by
  let a := (1-t) • (y-x) + t • (z-c)
  have decomp : q-c = (1-t) • (x-c) + a := by
    rw [e]; dsimp only [a]; simp only [sub_smul, smul_sub, one_smul]; abel
  have sm (t u) (v : t ∈ Set.Icc (0:K) 1) : size (t • (u : KV 4)) ≤ size u := by
    rw [size_smul, abs_of_nonneg v.1]
    exact mul_le_of_le_one_left (size_nonneg _) v.2
  have k : 1-t ∈ Set.Icc (0:K) 1 := ⟨by karith [ht.2], by karith [ht.1]⟩
  have tiny : size a ≤ 2e-5*b.len :=
    (size_add_le ..).trans ((add_le_add ((sm _ _ k).trans h) ((sm _ _ ht).trans g)).trans
      (by karith))
  have rad : size (q-c) ≤ 5*b.len := by
    rw [decomp]
    exact (size_add_le ..).trans ((add_le_add ((sm _ _ k).trans f.radius) tiny).trans
      (by karith [f.len_pos]))
  refine ⟨rad, ?_⟩
  obtain ⟨s, j, o⟩ := f.root
  have p {w} (h : size (w-c) ≤ 5*b.len) :
      |b.len * size (b.find w) - size (Belt.gold j (w-c))| ≤ 0.01*b.len := by
    have u := f.find_est s j zero (h.trans (by karith [f.len_pos]))
    rw [o, add_sub_cancel, sub_zero] at u
    conv_lhs => rw [←abs_of_pos f.len_pos, ←size_smul]
    exact (abs_size_sub_size_le ..).trans (u.trans (by karith [f.len_pos, h]))
  have v : size (Belt.gold j (q-c)) ≤ size (Belt.gold j (x-c)) + 4 * size a := by
    rw [decomp, ore]
    refine (size_add_le ..).trans (add_le_add ?_ (gold_le ..))
    rw [size_smul, abs_of_nonneg k.1]
    exact mul_le_of_le_one_left (size_nonneg _) k.2
  have l := mul_le_mul_of_nonneg_left f.find f.len_pos.le
  exact le_of_mul_le_mul_left (by
    karith [(abs_le.mp (p (f.radius.trans (by karith [f.len_pos])))).1,
      (abs_le.mp (p rad)).2, v, tiny, l, f.len_pos]) f.len_pos

lemma dir [AxK.Theory] (d : size (q-c) ≤ 5*b.len) (p : size (b.find q) ≤ 4)
    {z} (g : size (z-c) ≤ 1e-5*b.len) :
    size (difZ b.find q (z-q) + b.find q) ≤ 0.002 := by
  obtain ⟨i, j⟩ := f.patch (d.trans (by karith [f.len_pos]))
  obtain ⟨t, y, o⟩ := room_send f.toRegular
    (f.room_of_near (i.trans (by karith)) (j.trans (by karith)))
  have k := p.trans (by karith : (4:K) ≤ 20)
  have h := f.find_difZ t y k (z-q)
  rw [o] at h
  have u : size (z-q) ≤ 6*b.len :=
    (size_sub_le_size_sub_add_size_sub _ c _).trans (by
      rw [size_sub_rev c q]
      karith [d, g, f.len_pos])
  have h' := f.find_est t y k (u.trans (by karith [f.len_pos]))
  rw [o, add_sub_cancel, size_sub_rev] at h'
  have r := (size_sub_le_size_sub_add_size_sub ..).trans (add_le_add h h')
  rw [← smul_sub, size_smul, abs_of_pos f.len_pos, sub_sub_eq_add_sub] at r
  refine (size_le_size_sub_add _ (b.find z)).trans ((add_le_add
    (show _ ≤ (0.001:K) from le_of_mul_le_mul_left
      (r.trans (by karith [f.len_pos, u])) f.len_pos)
    (f.heart g)).trans (by karith))

end Fan

end

/-!
## Star criterion
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open ZoomCalc.Cart Ultra

variable [Request] [Design] [Block] [Ridge] [Loop] [Zoom]

abbrev mer (b : Belt) (f : KV 4 → K) := f ∘ b.send 0 0

/-- Criterion. Here use a negative score at the heart.
A near-radial gradient is needed only in a transition band.
-/
structure Sun (b : Belt) (f : KV 4 → K) (k d low : K) : Prop where
  lifts : LiftsOn f Set.univ
  time (t x) : f (AxK.shiftT t x) = f x
  rot (y x) : f (AxK.rot y x) = f x
  kpos : 0 < k
  deep : low ≤ -d
  center {z} : size z ≤ 0.2 → mer b f z ≤ low
  slope {z} : size z ≤ 4 → |mer b f z| < d →
    HolAt (mer b f) z ∧
    ∀ i, |k * difZ (mer b f) z (Pi.single i 1) - z i| ≤ 0.01

namespace Sun

open ZoomCalc.BigZ Set

variable [GenericTheory] [ArcTheory]

section
omit [Request] [Design] [Block] [Ridge] [Loop]

lemma facing {g : KV 2 → K} {z} (h : HolAt g z) {k}
    (p : ∀ i, |k * difZ g z (Pi.single i 1) - z i| ≤ 0.01)
    (r : 0.2 < size z) {v} (a : size (v+z) ≤ 0.002) :
    k * difZ g z v ≤ -0.01 := by
  let e i := k * difZ g z (Pi.single i 1)
  have t (i) : v i * e i ≤ ((0.012)^2 - e i ^ 2)/2 := by
    have b := (abs_add_le ..).trans (add_le_add (size_vector_le_iff.mp a i) (p i))
    change |(v i + z i) + (e i - z i)| ≤ _ at b
    rw [add_assoc, add_sub_cancel] at b
    have c := sq_le_sq.mpr ((b.trans (by karith : _ ≤ (0.012:K))).trans (le_abs_self _))
    karith [c, sq_nonneg (v i)]
  have hr : 0.18^2 ≤ e 0 ^ 2 + e 1 ^ 2 := by
    have hz : ¬∀i, |z i| ≤ 0.2 := fun h => r.not_ge (size_vector_le_iff.mpr h)
    push Not at hz
    obtain ⟨i, b⟩ := hz
    have u : 0.18 ≤ |e i| := by
      have k' : |z i| - |e i| ≤ 0.01 :=
        (abs_sub_abs_le_abs_sub ..).trans (by rw [abs_sub_comm];exact p i)
      karith [b, k']
    have u' : 0.18^2 ≤ e i ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos (by karith : (0:K)<0.18)])
    refine u'.trans ?_
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have w : v = v 0 • (Pi.single 0 1) + v 1 • (Pi.single 1 1) := ext2 (by simp) (by simp)
  rw [w, h.difZ_dir_add, h.difZ_dir_smul, h.difZ_dir_smul]
  unfold e at *
  simp only [smul_eq_mul]
  karith [t 0, t 1, hr]
end

variable [AxK.Theory] {b : Belt} {f : KV 4 → K} {d k low : K}
  (s : Sun b f k d low) {c x : KV 4} {w} (u : Fan b w c x)
include s u

omit [ArcTheory] in
lemma read {q : KV 4} (h : size (q-c) ≤ 5*b.len) :
    q ∈ Belt.room ∧ mer b f (b.find q) = f q := by
  obtain ⟨i, j⟩ := u.patch (h.trans (by karith [u.len_pos]))
  have r := u.room_of_near (i.trans (by karith)) (j.trans (by karith))
  obtain ⟨t, y, e⟩ := room_send u.toRegular r
  have g := u.send_shift t y 0 0 (b.find q)
  rw [zero_add, zero_add, e] at g
  exact ⟨r, ((congrArg f g).trans ((s.rot ..).trans (s.time ..))).symm⟩

variable {y z : KV 4} (h : size (y-x) ≤ 1e-5*b.len) (g : size (z-c) ≤ 1e-5*b.len)
include h g
local notation "P" => (fun t : K => y+t • (z-y))
local notation "F" => mer b f ∘ b.find ∘ P

omit [ArcTheory] in
lemma along {t} (ht : t ∈ Icc (0:K) 1) : (F) t = f (P t) :=
  (s.read u (u.shot ht h g rfl).1).2

lemma band : Fill.Curb.Band 0 1 (-d) d (-0.01/k) (F) where
  nonpos := div_nonpos_of_nonpos_of_nonneg (by karith) s.kpos.le
  lift := (s.lifts.comp ((LiftsOn.const y).add (LiftsOn.id.smul (.const (z-y))))
    (mapsTo_univ ..)).congr (fun _ ht => (s.along u h g ht).symm)
  slope t ht d' := by
    let q := P t
    obtain ⟨i, j⟩ := u.shot (Ioo_subset_Icc_self ht) h g (show q = _ from rfl)
    obtain ⟨m, l⟩ := s.slope j (abs_lt.mpr d')
    have r : 0.2 < size (b.find q) :=
      lt_of_not_ge fun e => d'.1.not_ge ((s.center e).trans s.deep)
    have a : HasDifZ P t 1 (z-y) :=
      ((HasDifZ.const y).add (HasDifZ.id.smul (.const (z-y)))).congr_value (by simp)
    have p : HolAt b.find q := ⟨_, u.find_rate.hol _ (s.read u i).1⟩
    refine ⟨_, ?_, (a.comp p).comp m⟩
    rw [le_div_iff₀ s.kpos, mul_comm _ k]
    change k * difZ (mer b f) (b.find q) (difZ b.find q (z-y)) ≤ _
    refine le_of_mul_le_mul_left ?_ (sub_pos.mpr ht.2)
    have a := facing m l r (u.dir i j g)
    rw [show z-q = (1-t) • (z-y) by
          dsimp [q]; rw [sub_smul, one_smul]; abel,
        p.difZ_dir_smul, m.difZ_dir_smul, smul_eq_mul] at a
    karith [a, ht.1]

variable [IntegrationTheory] [ElemTheory]

lemma tip {a} (p : |a| < d) (k : f y ≤ a)
    {t} (ht : t ∈ Ioc (0:K) 1) : f (P t) < a := by
  have b := s.band u h g
  have i := left_mem_Icc.mpr (zero_le_one' K)
  have j := Ioc_subset_Icc_self ht
  have e₀ : (F) 0 ≤ a := (s.along u h g i).trans_le (by simpa using k)
  rw [←s.along u h g j]
  obtain ⟨l, r⟩ := abs_lt.mp p
  by_contra! n
  have q := b.compare (l.trans r) i j ht.1.le (l.trans_le n) (e₀.trans_lt r)
  exact (q.trans_lt (mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (by karith) s.kpos) (sub_pos.mpr ht.1))).not_ge
      (sub_nonneg.mpr (e₀.trans n))

omit h g

lemma star {a W L} (deep : 4*b.len ≤ L) (tiny : W ≤ 1e-6*b.len) (p : |a| < d) :
    Canals.Star W L {x | f x ≤ a} {x | f x < a} {x | f x ≤ low} x c where
  size := (size_sub_rev ..).trans_le (u.radius.trans deep)
  equ := u.equ
  heart := by
    intro q (m : size (q-c) ≤ W)
    rw [mem_ofPred, ←(s.read u (show size (q-c) ≤ _ by karith [m, tiny, u.len_pos])).2]
    exact s.center ((u.heart (by karith [m, tiny, u.len_pos])).trans (by karith))
  tip y k e t ht := by
    intro q r
    let v := q - (y + t • (c-x))
    let z := y-x + c + t⁻¹ • v
    have d : size (t⁻¹ • v) ≤ W := by
      rw [size_smul, abs_of_pos (inv_pos.mpr ht.1), inv_mul_le_iff₀ ht.1]
      exact r
    have a : size (z-c) ≤ 1e-5*b.len := by
      rw [show z-c = y-x + t⁻¹ • v by unfold z; abel]
      exact (size_add_le ..).trans (by karith [e, d, tiny, u.len_pos])
    rw [show q = y + t • (z-y) by
      rw [show z-y = c-x+t⁻¹ • v by unfold z; abel, smul_add, smul_inv_smul₀ ht.1.ne']
      unfold v; abel]
    exact s.tip u (e.trans (by karith [tiny, u.len_pos])) a p k ht

end Sun

variable [Loop.Layout] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] [AxK.Theory]

lemma Sun.shine {m : Magnitude} {l f k d low} (s : Sun ⟨m, l⟩ f k d low)
    {x} {v} (b : Breakwater m v) (h : Halo ⟨m, l⟩ x) {a} (p : |a| < d) :
    ∃ c, Canals.Star (m.h^2) m.h.sqrt {x | f x ≤ a} {x | f x < a} {x | f x ≤ low} x c :=
  let ⟨_, u⟩ := Fan.create (b.reg _) h
  ⟨_, s.star u ((b.low l).trans b.hle) (b.fuzz.trans (b.thin _)) p⟩

end

/-!
## Main geometry at one boardwalk
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open ZoomCalc.Cart Ultra

section
variable {F : Type} [Field F]
abbrev span (b : Ann F) := b.a * b.wide
end

variable [Request] [Design] [Block] [Ridge] [Loop] [Zoom]

structure Boardwalk (m : Magnitude) (v : ℝ) (b : Ann K) (w : ℝ) : Prop where
  coast : Breakwater m v
  pos : b.toSpine.Position (jetty m)
  reg : b.Regular w

namespace Boardwalk

variable {m : Magnitude} {v : ℝ} {b : Ann K} {w : ℝ}
    (p : Boardwalk m v b w) {x : KV 4}
include p

lemma span_pos : 0 < span b := mul_pos p.reg.a.pos p.reg.wide.pos

lemma orient : b.orient = -1 := p.pos.orient.trans (ite_eq_left rfl)

lemma deep : m.pow (s 579) < 0.1*span b := by
  have q : b.near < 0.1*b.wide := by karith [p.reg.near_small]
  have a : b.a = m.pow (1.9*hVal) := p.pos.depth.trans (ite_eq_left rfl)
  have h := p.coast.valid
  suffices m.pow (s 579) ≤ b.a*b.near by
    rw [span, mul_left_comm]
    exact this.trans_lt (mul_lt_mul_of_pos_left q p.reg.a.pos)
  rw [a, show b.near=m.h^4 from p.pos.near, show 4=2+2 from rfl, pow_add, sq,
    ← h.add, ← h.add, ← h.add]
  exact h.anti.antitone (by price [])

lemma drift : |b.pdag-b.p₀| ≤ 0.01*b.wide :=
  p.reg.pdag.trans (by karith [p.reg.quiet_small, p.reg.near_small, p.reg.wide.pos])

lemma upper (h : b.level x ≤ 0.2*span b) :
    b.pitch x-b.p₀ ≤ 1.25*b.wide := by
  rw [Ann.level, Ann.x, span, mul_left_comm (0.2:K), mul_le_mul_iff_right₀ p.reg.a.pos] at h
  karith [h, (abs_le.mp p.drift).2, p.reg.wide.pos]

lemma low_of_near (h : b.Near (b.pitch x)) : b.level x ≤ 0.2*span b := by
  rw [Ann.level, Ann.x, span, mul_left_comm (0.2:K), mul_le_mul_iff_right₀ p.reg.a.pos]
  karith [(abs_lt.mp h).2, (abs_le.mp p.drift).1, p.reg.near_small, p.reg.wide.pos]

lemma cup (h : b.pitch x-b.p₀ ≤ -(1.25*b.wide)) :
    b.level x < -span b := by
  rw [Ann.level, Ann.x, span, ←mul_neg, mul_lt_mul_iff_right₀ p.reg.a.pos]
  karith [h, (abs_le.mp p.drift).1, p.reg.wide.pos]

lemma neck (h : |b.level x| ≤ 0.2*span b) : x ∈ b.toSpine.tube := by
  rw [Ann.level, Ann.x, abs_mul, abs_of_pos p.reg.a.pos, span,
    mul_left_comm (0.2:K), mul_le_mul_iff_right₀ p.reg.a.pos] at h
  exact (abs_sub_le ..).trans_lt ((add_le_add h p.drift).trans_lt (by karith [p.reg.wide.pos]))

lemma inner (h : b.level x ≤ 0.2*span b) :
    -(1.25*b.wide) ≤ b.orient * (b.pitch x-b.p₀) := by
  rw [p.orient]
  karith [p.upper h]

lemma lifts : LiftsOn b.level Set.univ :=
  (LiftsOn.const b.a).mul (p.reg.pitch_lifts.sub (.const _))

variable [GenericTheory]

lemma halo (h : b.level x ≤ 0.2*span b) : Halo (jetty m) x :=
  halo_exterior p.pos (p.inner h)

lemma apart [Loop.Layout] [AxK.Theory] {y}
    (h : b.level x ≤ 0.2*span b) (k : Outlying m y) :
    gap m ≤ |AxK.srad x - AxK.srad y| :=
  let g := (p.pos.exterior (p.inner h)).2.2 rfl
  separated p.coast (p.halo h) g.1 g.2 k

lemma main_cup {z} (h : size z ≤ 0.2) :
    mer (jetty m) b.level z ≤ -span b := by
  have k := p.pos.center 0 0 (length_small (h.trans (by karith)))
  rw [p.orient] at k
  exact (p.cup (by karith [k])).le
end Boardwalk

section
variable [ArcTheory] {a : Belt} {v} (r : a.Regular v)
include r

lemma send_at {z} (h : size z ≤ 20) : HolAt (a.send 0 0) z := by
  have e (x) : a.send 0 0 x = a.send4 (stack2 0 x) := by
    rw [Belt.send4, bot2_stack2]
    rfl
  rw [funext e]
  have m : stack2 0 z ∈ Belt.patch := by
    change size (bot2 _) ≤ _
    rwa [bot2_stack2]
  have k : HolAt a.send4 _ := ⟨_, r.send_rate.hol _ m⟩
  exact k.comp ⟨0, hol_stack2 (.const _) .id⟩
end

namespace Boardwalk
variable [GenericTheory] [ArcTheory] {m : Magnitude} {v b w} (p : Boardwalk m v b w)
include p

lemma sun : Sun (jetty m) b.level b.a⁻¹ (0.2*span b) (-span b) where
  lifts := p.lifts
  time _ _ := by rw [Ann.level, Ann.level, p.reg.pitch_time]
  rot _ _ := by rw [Ann.level, Ann.level, p.reg.pitch_rot]
  kpos := inv_pos.mpr p.reg.a.pos
  deep := by karith [p.span_pos]
  center := p.main_cup
  slope := by
    intro z h n
    let a := jetty m
    let g := b.pitch ∘ a.send 0 0
    have d := p.neck n.le
    have hp : HolAt b.pitch _ := ⟨_, p.reg.pitch_reg.hol _ d⟩
    have u : HolAt g z := hp.comp (send_at (p.coast.reg _) (h.trans (by karith)))
    have eq (v) : b.a⁻¹ * difZ (mer a b.level) z v = difZ g z v := by
      have k := (((u.hasDifZ v).sub (.const b.pdag)).const_smul b.a).difZ
      change difZ (mer a b.level) z v = _ at k
      rw [k, smul_eq_mul, inv_mul_cancel_left₀ p.reg.a.pos.ne', sub_zero]
    exact ⟨(HolAt.const _).mul (u.sub (.const _)), fun i => by
      rw [eq]
      have k := p.pos.gradient h d i
      rw [p.orient, neg_one_mul, ←sub_eq_add_neg] at k
      exact k.trans (by karith)⟩

lemma stars [Loop.Layout] [AxK.Theory] [ElemTheory] [IntegrationTheory]
    (r) (h : |r| ≤ 0.1*span b) :
    Canals.Excellent (m.h^2) m.h.sqrt {x | b.level x ≤ r}
      {x | b.level x < r} {x | b.level x ≤ -span b} := by
  have r' := h.trans_lt (by karith [p.span_pos] : _ < 0.2*span b)
  intro x (hx : b.level x ≤ r)
  exact p.sun.shine p.coast (p.halo (hx.trans ((le_abs_self _).trans r'.le))) r'

end Boardwalk

structure Shoal (m : Magnitude) (off : KV 4 → K) : Prop where
  outside {x} : -1.8 ≤ off x → Outlying m x
  vertical {x y} : 1 ≤ off x → y ∈ Canals.stack x → off x ≤ off y + 0.01
  disk (i) : i ≠ 1 → ∃ k, Sun (pier m i) (-off) k 1.4 (-1.5)

namespace Shoal
variable [Loop.Layout] [GenericTheory] [AxK.Theory] {m : Magnitude} {v : ℝ}
  {off : KV 4 → K} (u : Shoal m off)
include u

lemma stars [ArcTheory] [ElemTheory] [IntegrationTheory] (q : Breakwater m v)
    (r) (h : |r| ≤ 1) :
    Canals.Excellent (m.h^2) m.h.sqrt {x | r ≤ off x} {x | r < off x} {x | 1.5 ≤ off x} := by
  intro x (t : r ≤ off x)
  obtain ⟨i, hi, d⟩ := u.outside (x:=x) (by karith [t, (abs_le.mp h).1])
  obtain ⟨k, a⟩ := u.disk i hi
  simpa only [Pi.neg_apply, neg_le_neg_iff, neg_lt_neg_iff] using
    a.shine q d (by rw [abs_neg]; exact h.trans_lt (by karith) : |-r| < 1.4)

variable {b : Ann K} {w : ℝ} (p : Boardwalk m v b w) {x : KV 4}
include p

lemma quiet (h : b.level x ≤ 0.2*span b) : off x ≤ -1.5 := by
  refine le_of_not_gt fun t => ?_
  have a := p.apart h (u.outside (show -1.8 ≤ off x by karith [t]))
  rw [sub_self, abs_zero] at a
  exact (p.coast.valid.pos _).not_ge a

omit [AxK.Theory]

lemma satellite (h : -1 ≤ off x) :
    Tiny m x ∧
    let a := jetty m
    (∃ t z, a.send t z (a.find x) = x) ∧
    (a.find x 0 ≤ K.real Loop.padLeft ∨ K.real Loop.padRight ≤ a.find x 0) :=
  let ⟨_, i, k⟩ := u.outside (le_trans (by karith) h)
  ⟨p.coast.tiny k, room_send (p.coast.reg _) (k.room (p.coast.reg _)), k.satellite p.coast.toMapKit i⟩

lemma tiny (h : 1.5 ≤ off x ∨ b.level x ≤ m.pow (s 579)) : Tiny m x :=
  h.elim (fun h => (u.satellite p (le_trans (by karith) h)).1) (fun h =>
    p.coast.tiny (p.halo (h.trans (p.deep.le.trans (by karith [p.span_pos])))))

end Shoal

end

/-!
## Route to the axis
-/

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra

open Set
variable [Zoom]

/-- A scalar constant on paths through the approved region. -/
structure Current (W : Set (KV 4)) (f : KV 4 → K) : Prop where
  lifts : LiftsOn f W
  hol {x} : x ∈ W → HolAt f x
  zero {x} : x ∈ W → ∀ v, difZ f x v = 0

namespace Current
variable [IntegrationTheory] [ArcTheory]
variable {W f} (u : Current W f)
include u

lemma freeze {a b} {g : K → KV 4} (l : LiftsOn g (uIcc a b))
    (h : ∀ t ∈ uIcc a b, HolAt g t)
    (k : MapsTo g (uIcc a b) W) : f (g a) = f (g b) := by
  wlog p : a ≤ b generalizing a b
  · symm; exact this ((uIcc_comm a b) ▸ l) ((uIcc_comm a b) ▸ h) ((uIcc_comm a b) ▸ k)
      (le_of_not_ge p)
  rcases p.eq_or_lt with rfl|p'
  · rfl
  rw [uIcc_of_le p] at l h k
  have d : ∀ t ∈ Ioo a b, HasDifZ (fun t => f (g t)) t 1 0 := fun t ht =>
    let s := Ioo_subset_Icc_self ht
    (((h t s).hasDifZ _).comp (u.hol (k s))).congr_value (u.zero (k s) _)
  obtain ⟨_, _, e⟩ := mean_valueZ p' (u.lifts.comp l k) d
  simpa only [zero_mul, sub_eq_zero, eq_comm (a:=f (g b))] using e

/-- Allow leaving the region if crossings are connected by an alternate route. -/
lemma gap [SolveAPI.Basic] {g : K → KV 4} (l : LiftsOn g (Icc 0 1))
    (h : ∀ t ∈ Icc 0 1, HolAt g t) {p : K → K} (m : LiftsOn p (Icc 0 1))
    (a : p 0 ≤ 0) (b : p 1 ≤ 0)
    (k : ∀ t ∈ Icc 0 1, p t ≤ 0 → g t ∈ W)
    (bridge : ∀ t, p t = 0 → ∀ v, p v = 0 → f (g t) = f (g v)) :
    f (g 0) = f (g 1) := by
  have along {x y : K} (i : uIcc x y ⊆ Icc 0 1) (s : ∀ t ∈ uIcc x y, p t ≤ 0) :=
    u.freeze (l.mono i) (fun t e => h t (i e)) (fun t e => k t (i e) (s t e))
  by_cases s : ∀ t ∈ Icc 0 1, p t ≤ 0
  · exact along (by rw [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one])
  push Not at s
  obtain ⟨t, ht, e⟩ := s
  have hit {v} (i : v ∈ Icc 0 1) (j : p v ≤ 0) :
      ∃ w, p w = 0 ∧ f (g v) = f (g w) := by
    have k := uIcc_subset_Icc i ht
    obtain ⟨w, r, pw, a⟩ := (m.mono k).first_exit j e.le
    exact ⟨w, pw, along (uIcc_subset_Icc i (k r)) a⟩
  obtain ⟨_, pv, h⟩ := hit (left_mem_Icc.mpr zero_le_one) a
  obtain ⟨_, pw, k⟩ := hit (right_mem_Icc.mpr zero_le_one) b
  exact h.trans ((bridge _ pv _ pw).trans k.symm)
end Current

namespace Climb
open AxK

variable [AxK.Theory]

lemma zle (x : KV 4) : |x 3| ≤ srad x :=
  le_of_sq_le_sq (by rw [srad_sq', sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))
    (srad_nonneg _)

lemma scale (x : KV 4) {r : K} (p : 0 ≤ r) : srad (r • x) = r * srad x := by
  apply (sq_eq_sq₀ (srad_nonneg _) (mul_nonneg p (srad_nonneg _))).mp
  rw [srad_sq, mul_pow, srad_sq]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma pole (x : KV 4) : ∃ z : K, |z| = srad x ∧ ∀ t ∈ Icc (0:K) 1,
    |(1-t) * x 3 + t*z| = (1-t)*|x 3| + t*|z| := by
  rcases le_total 0 (x 3) with h|h
  · refine ⟨srad x, abs_of_nonneg (srad_nonneg _), fun t ht => ?_⟩
    rw [abs_of_nonneg h, abs_of_nonneg (srad_nonneg _), abs_of_nonneg
      (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) h) (mul_nonneg ht.1 (srad_nonneg _)))]
  refine ⟨-srad x, by rw [abs_neg, abs_of_nonneg (srad_nonneg _)], fun t ht => ?_⟩
  rw [abs_of_nonpos h, abs_neg, abs_of_nonneg (srad_nonneg _)]
  rw [abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h)
    (mul_nonpos_of_nonneg_of_nonpos ht.1 (neg_nonpos.mpr (srad_nonneg _))))]
  ring

omit [AxK.Theory] in
lemma convex (x y : K) {t : K} (ht : t ∈ Icc (0:K) 1) :
    ((1-t)*x+t*y)^2 ≤ (1-t)*x^2 + t*y^2 := by
  karith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) (sq_nonneg (x-y))]

lemma ball {x y : KV 4} (e : srad y = srad x) {t} (ht : t ∈ Icc (0:K) 1) :
    srad ((1-t) • x + t • y) ≤ srad x := by
  refine le_of_sq_le_sq ?_ (srad_nonneg _)
  rw [srad_sq]
  have p := add_le_add (add_le_add (convex (x 1) (y 1) ht) (convex (x 2) (y 2) ht))
    (convex (x 3) (y 3) ht)
  refine p.trans ?_
  calc
    _ = (1-t)*srad x ^ 2 + t*srad y ^ 2 := by rw [srad_sq, srad_sq]; ring
    _ ≤ _ := by rw [e]; karith

variable [ArcTheory]

/-- A route going always over the start point in the stack order. -/
lemma leg {x} (p : 0 < srad x) :
    ∃ g : K → KV 4, LiftsOn g (Icc 0 1) ∧ (∀ t ∈ Icc (0:K) 1, HolAt g t) ∧
      g 0 = x ∧ cylrad (g 1) = 0 ∧ ∀ t ∈ Icc (0:K) 1, x ∈ Canals.stack (g t) := by
  obtain ⟨z, k, h⟩ := pole x
  let y := vec4 0 0 0 z
  have e : srad y = srad x := by
    rw [←k]
    apply (sq_eq_sq₀ (srad_nonneg _) (abs_nonneg _)).mp
    simp only [srad_sq, y, vec4_1, vec4_2, vec4_3, sq_abs]; ring
  let v (t : K) := (1-t) • x + t • y
  have a : v 0 = x := by simp [v]
  have b : v 1 = y := by simp [v]
  have eq (t) (m : t ∈ Icc (0:K) 1) :
      |v t 3| = (1-t) * |x 3| + t * srad x :=
    (h t m).trans (by rw [k])
  have pos (t) (m : t ∈ Icc (0:K) 1) : 0 < srad (v t) := by
    rcases m.1.eq_or_lt with q|q
    · rwa [←q, a]
    apply lt_of_lt_of_le _ (zle _)
    rw [eq t m]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr m.2) (abs_nonneg _)) (mul_pos q p)
  refine ⟨fun t => (srad x / srad (v t)) • v t, ?_, ?_, ?_, ?_, ?_⟩
  · have l : LiftsOn v (Icc 0 1) := (((LiftsOn.const _).sub .id).smul (.const _)).add
      (LiftsOn.id.smul (.const _))
    exact ((LiftsOn.const _).div (model_srad.lifts.comp l (mapsTo_univ ..))
      (fun t m => (pos t m).ne')).smul l
  · intro t m
    have l : HolAt v t := (((HolAt.const _).sub .id).smul (.const _)).add
      (HolAt.id.smul (.const _))
    obtain ⟨r, u⟩ := exists_low (pos t m).ne'
    exact ((HolAt.const _).div (HolAt.comp ⟨_, hol_srad u⟩ l) (pos t m).ne').smul l
  · beta_reduce; rw [a, div_self p.ne', one_smul]
  · beta_reduce; rw [b, e, div_self p.ne', one_smul]
    apply (sq_eq_sq₀ (cylrad_nonneg _) le_rfl).mp
    rw [cylrad_sq]
    simp [y]
  · intro t m
    have w := pos t m
    constructor
    · rw [scale _ (div_pos p w).le, div_mul_cancel₀ _ w.ne']
    · beta_reduce; rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos p w)]
      apply le_trans _ (le_mul_of_one_le_left (abs_nonneg _) ((one_le_div w).mpr (ball e m)))
      rw [eq t m]
      karith [mul_le_mul_of_nonneg_left (zle x) m.1]

end Climb

variable [Request] [Design] [Block] [Ridge] [Loop]

abbrev porch (m : Magnitude) : K := -m.pow (s 579.61)

def Pathway (m : Magnitude) (b : Ann K) (off : KV 4 → K) : Set (KV 4) :=
  {x | |AxK.srad x - 3| ≤ 0.386 ∧ off x ≤ 1.1 ∧ porch m ≤ b.level x}

namespace Boardwalk

variable {m : Magnitude} {v b w} (p : Boardwalk m v b w) {o : KV 4 → K}
include p

lemma threshold : |porch m| < 0.2*span b := by
  rw [porch, abs_neg, abs_of_pos (p.coast.valid.pos _)]
  exact (p.coast.valid.anti (by price [] : (s 579:ℝ) < s 579.61)).trans
    (p.deep.trans (by karith [p.span_pos]))

variable [GenericTheory] [AxK.Theory] [Loop.Layout]

omit [AxK.Theory] [Loop.Layout] in
lemma axis {x : KV 4} (h : AxK.cylrad x = 0) : porch m ≤ b.level x := by
  refine le_of_not_gt fun g => ?_
  have e := (p.halo (g.trans (abs_lt.mp p.threshold).2).le).room (p.coast.reg _)
  karith [e.2, h]

variable (q : Shoal m o) [ArcTheory] [IntegrationTheory]
  {f} (u : Current (Pathway m b o) f)
include q u

/-- The bordering annulus bypasses any excursion to quiet. -/
lemma ring {x y} (h : b.level x = porch m) (g : b.level y = porch m) :
    f x = f y := by
  obtain ⟨a, mx, rfl⟩ := p.reg.onto (p.neck (x:=x) (by rw [h];exact p.threshold.le))
  obtain ⟨d, my, rfl⟩ := p.reg.onto (p.neck (x:=y) (by rw [g];exact p.threshold.le))
  rw [Ann.level, p.reg.pitch_chart mx] at h
  rw [Ann.level, p.reg.pitch_chart my] at g
  have e := congrArg b.atDepth (g.trans h.symm)
  rw [b.atDepth_x p.reg.a.pos.ne', b.atDepth_x p.reg.a.pos.ne'] at e
  let z (t : K) := a + t • (d-a)
  have ez (t) : z t 2 = a 2 := by simp [z, e]
  have k (t) : z t ∈ b.toSpine.band := by change b.Wide _; rw [ez]; exact mx
  have l : LiftsOn z (uIcc 0 1) :=
    (LiftsOn.const _).add (LiftsOn.id.smul (.const _))
  rw [← show z 0=a by simp [z], ← show z 1=d by simp [z]]
  refine u.freeze (p.reg.chart_reg.lifts.comp l (fun t _ => k t)) ?_ ?_
  · exact fun t _ => HolAt.comp ⟨_, p.reg.chart_reg.hol _ (k t)⟩
      ((HolAt.const _).add (HolAt.id.smul (.const _)))
  intro t _
  have i : b.level (b.chart (z t)) = porch m := by rw [Ann.level, p.reg.pitch_chart (k t), ez, h]
  have n := i.trans_le (abs_lt.mp p.threshold).2.le
  exact ⟨((p.halo n).close (p.coast.reg _)).1.trans (by karith), (q.quiet p n).trans (by karith), i.ge⟩

lemma walk [SolveAPI.Basic] {x} (r : |AxK.srad x-3| ≤ 0.386)
    (a : o x ≤ 1) (d : porch m ≤ b.level x) :
    ∃ y, AxK.cylrad y = 0 ∧ f x = f y := by
  obtain ⟨g, l, h, e, t, k⟩ := Climb.leg (x:=x) (by karith [(abs_le.mp r).1])
  let n := fun t => porch m - b.level (g t)
  refine ⟨_, t, (congrArg f e.symm).trans (u.gap (p:=n) l h
    ((LiftsOn.const _).sub (p.lifts.comp l (mapsTo_univ ..)))
    (sub_nonpos.mpr (e.symm ▸ d)) (sub_nonpos.mpr (p.axis t)) ?_ ?_)⟩
  · intro t i s
    refine ⟨by rwa [←(k t i).1], ?_, sub_nonpos.mp s⟩
    rcases le_total 1 (o (g t)) with b|b
    · exact (q.vertical b (k t i)).trans (by karith [a])
    exact b.trans (by karith)
  · exact fun _ a _ k => p.ring q u (sub_eq_zero.mp a).symm (sub_eq_zero.mp k).symm

end Boardwalk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Voyager
