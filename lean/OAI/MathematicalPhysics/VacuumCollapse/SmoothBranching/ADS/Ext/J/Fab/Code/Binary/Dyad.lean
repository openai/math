module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Manifest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# Roots and dyadic fractions

For the binary presentation in ADS ("Phase relations"). We need
two roots: a pure temporal frequency, and another root with axial
charge. Their transverse and axial intensities will dictate the
spacing of cells.

The temporal root is dyadic. Every requested tone as a fraction
of that root is dyadic with long zero prefix. We'll use balanced
digits, so that the remainders are just centered fractional parts.

This file develops the dyadic arithmetic, chooses the two roots
and places experiments on the belt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Binary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped DPrice
open Det ZoomCalc

open Ultra

variable [Zoom]

/-! ## Powers of two -/

theorem step {i j : Zed} (h : i < j) : i+1 ≤ j := i.int.add_one_le j.int h

def two (i : Zed) : K := (i.val * K.log 2).exp

structure OK (i : Zed) : Prop where
  nonneg : 0 ≤ i
  exp : ExpOK (i.val * K.log 2)

variable {i j : Zed}

private theorem log_pos : 0 < K.log 2 :=
  K.log_one.symm.trans_lt (K.log_lt_log zero_lt_one (by norm_num))

private theorem arg_le (h : i ≤ j) : i.val * K.log 2 ≤ j.val * K.log 2 :=
  mul_le_mul_of_nonneg_right h log_pos.le

@[simp] theorem two_zero : two 0 = 1 := by simp [two]

namespace OK

variable (hj : OK j)
include hj

theorem down (hi : 0 ≤ i) (h : i ≤ j) : OK i :=
  ⟨hi,hj.exp.of_le (arg_le h)⟩

theorem mono (h : i ≤ j) : two i ≤ two j :=
  K.exp_le_exp hj.exp (arg_le h)

theorem pos : 0 < two j := zero_lt_one.trans_le (two_zero ▸ hj.mono hj.nonneg)

theorem double : two (j+1) = two j * 2 := by
  unfold two
  rw [Zed.val_add, Zed.val_one, add_mul, one_mul, K.exp_add hj.exp (.log _), K.exp_log]
  norm_num

theorem int : IntK (two j) := by
  obtain ⟨m,hm⟩ := exists_reads j
  refine ⟨2 ^ m.toNat, (((Zed.reads.mp hm).mul ((Reads.ofNat 2).log (by norm_num))).exp hj.exp).congr ?_⟩
  refine ((Zed.le_iff .zero hm).mp hj.nonneg).mono fun h => ?_

  have : (m : ℝ) = m.toNat := by exact_mod_cast (Int.toNat_of_nonneg h).symm
  change Real.exp ((m : ℝ) * Real.log 2) = ((2 ^ m.toNat : ℤ) : ℝ)
  rw [this, Real.exp_nat_mul, Real.exp_log (by norm_num), Int.cast_pow, Int.cast_ofNat]

theorem price : Price 0 j.val := by
  have h := Price.log (two j)
  rw [two, K.log_exp hj.exp hj.pos] at h
  have e : ExactPrice 0 (K.log 2) := by
    have := ExactPrice.real (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
    rwa [← K.log_real, map_ofNat] at this
  simpa only [sub_zero, mul_div_cancel_right₀ _ log_pos.ne'] using h.div e.low

end OK

theorem octave {x : K} (h : 1 ≤ x) :
    ∃ j : Zed, 0 < j ∧ OK j ∧ x ≤ two j ∧ two j ≤ x * 2 := by
  have hx := zero_lt_one.trans_le h
  let i := Zed.floor (x.log / K.log 2)
  have hi : 0 ≤ i :=
    Zed.le_floor.mpr (div_nonneg (K.log_one.symm.trans_le (K.log_le_log zero_lt_one h)) log_pos.le)
  have lo : i.val * K.log 2 ≤ x.log := (le_div_iff₀ log_pos).mp (K.floor_le _)
  have hi' : x.log < (i+1).val * K.log 2 := (div_lt_iff₀ log_pos).mp (K.lt_floor_add_one _)
  have oi : OK i := ⟨hi,(ExpOK.log _).of_le lo⟩
  have j := add_pos_of_nonneg_of_pos hi zero_lt_one
  have oj : OK (i+1) := by
    refine ⟨j.le,?_⟩
    rw [Zed.val_add, Zed.val_one, add_mul, one_mul]
    exact oi.exp.add (.log _)
  refine ⟨_,j,oj,(K.exp_log hx).symm.trans_le (K.exp_le_exp oj.exp hi'.le), ?_⟩
  rw [oi.double]
  exact mul_le_mul_of_nonneg_right
    ((K.exp_le_exp (.log _) lo).trans_eq (K.exp_log hx)) (by norm_num)

theorem two_lifts {A R : Type} [Reps A R] {j : A → Zed}
    (h : Lifts j) (ok : ∀ a, OK (j a)) : Lifts (fun a => two (j a)) :=
  ((Zed.lifts_val_iff.mpr h).mul (.const _)).exp (fun a _ => (ok a).exp)

/-! ## Centered fractional parts -/

def pick (x : K) := (x + 1/2).floor
def tail (x : K) := x - pick x

theorem picked (x) : IntK (pick x) := .floor _

private theorem pick_eq {x n} (hn : IntK n) (h : |x-n| < 1/2) : pick x = n := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  have l : n ≤ x + 1/2 := (sub_lt_iff_lt_add.mp (by linarith only [a])).le
  refine le_antisymm (le_of_not_gt fun nh => ?_) (hn.le_floor_iff.mpr l)
  exact ((hn.add_one_le (picked x) nh).trans (K.floor_le _)).not_gt (by linarith only [b])

theorem tail_tiny {x} (h : |x| < 1/2) : tail x = x := by
  rw [tail, pick_eq .zero (by rwa [sub_zero]), sub_zero]

theorem tail_int {x} (h : IntK x) : tail x = 0 := by
  rw [tail, pick_eq h (by rw [sub_self, abs_zero]; norm_num), sub_self]

theorem tail_bound (x) : |tail x| ≤ 1/2 := by
  unfold tail pick
  rw [abs_le]
  constructor
  · exact le_sub_comm.mpr ((K.floor_le _).trans_eq (sub_neg_eq_add ..).symm)
  · linarith only [K.lt_floor_add_one (x+1/2)]

private theorem two_int : IntK 2 := by rw [← one_add_one_eq_two]; exact .add .one .one

private theorem pick_margin {D x : K} (h : 0 < D) (d : IntK D) (g : IntK (x * D)) :
    x + (1/2 + 1/(4*D)) < pick x + 1 := by
  have a : IntK ((x + 1/2) * (2*D)) := by
    rw [show (x+1/2)*(2*D) = 2*(x*D)+D by ring]
    exact (two_int.mul g).add d
  have b := ((picked x).add .one).mul (two_int.mul d)
  have p : 0 < 2*D := by positivity
  replace a := a.add_one_le b (mul_lt_mul_of_pos_right (K.lt_floor_add_one _) p)
  rw [← add_assoc, ← mul_lt_mul_iff_of_pos_right p]
  apply lt_of_lt_of_le _ a
  rw [add_mul]
  exact add_lt_add_right (by field_simp; norm_num) _

/-- Tail lifts when applied at a common denominator. The small
positive bias in the floor handles ties. -/
theorem tail_lifts {A R : Type} [Reps A R] {f : A → K}
    {D : K} (h : 0 < D) (d : IntK D) (g : ∀ a, IntK (f a * D)) (hf : Lifts f) :
    Lifts (fun a => tail (f a)) := by
  apply hf.sub
  obtain ⟨F,hF⟩ := hf.add (.const (1/2 + 1/(4*D)))
  refine ⟨fun r => (⌊F r⌋ : ℝ), fun {a} ha {r} hr => ?_⟩
  have m := hF ha hr
  obtain ⟨n,hn⟩ := picked (f a)
  have e : pick (f a) < f a + (1/2 + 1/(4*D)) := by
    rw [← add_assoc]
    exact (K.floor_le _).trans_lt (lt_add_of_pos_right _ (by positivity))
  refine hn.congr (((hn.ev_lt m e).and
    (m.ev_lt (hn.add .one) (pick_margin h d (g a)))).mono fun t => ?_)
  exact congrArg (Int.cast : ℤ → ℝ) (Int.floor_eq_iff.mpr ⟨t.1.le,t.2⟩).symm

/-! ## Grid choices -/

structure Slow (x : K) : Prop where
  pos : 0 < x
  small : Shadows x 0
  atZero : ExactPrice 0 x

private theorem slow : ∃ x, Slow x := by
  refine ⟨K.logSize⁻¹, inv_pos.mpr K.logSize_pos, shadows_zero_iff.mpr ?_,
    by simpa only [neg_zero] using ExactPrice.logSize.inv⟩
  intro ε h
  rw [abs_of_pos (inv_pos.mpr K.logSize_pos)]
  have := inv_lt_inv₀ K.logSize_pos (show 0 < K.real (ε⁻¹) from (Shadows.real _).pos (inv_pos.mpr h))
  simpa only [map_inv₀, inv_inv] using this.mpr (K.real_lt_logSize _)

theorem octave_price {p : ℝ} {x y : K} (hp : 0 ≤ x) (hx : ExactPrice p x)
    (l : x ≤ y) (r : y ≤ x * 2) : ExactPrice p y := by
  have h := hx.price.mul (Shadows.ofNat 2 (A := K)).price
  rw [add_zero] at h
  exact ⟨h.of_le (hp.trans l) r, hx.low.of_abs_le ((abs_of_nonneg hp).trans_le (l.trans (le_abs_self y)))⟩

private theorem Slow.octave {x y : K} (hx : Slow x)
    (l : x ≤ y) (r : y ≤ x * 2) : Slow y := by
  refine ⟨hx.pos.trans_le l,hx.small.squeeze ?_ l r,octave_price hx.pos.le hx.atZero l r⟩
  simpa only [zero_mul] using hx.small.mul (Shadows.ofNat 2)

private theorem grid (w : K) {u a b : K} (hu : u ≠ 0) (h : |u| ≤ b-a) :
    ∃ i, IntK i ∧ a ≤ u*i + w ∧ u*i + w ≤ b := by
  have aux : ∃ i, IntK i ∧ a ≤ |u| * i + w ∧ |u| * i + w ≤ b := by
    let z := (a-w)/|u|
    refine ⟨z.floor + 1, (IntK.floor z).add .one, ?_, ?_⟩
    · exact sub_le_iff_le_add.mp ((div_le_iff₀' (abs_pos.mpr hu)).mp (K.lt_floor_add_one z).le)
    · have h' := (le_div_iff₀' (abs_pos.mpr hu)).mp (K.floor_le z)
      rw [mul_add, mul_one]
      linarith only [h,h']
  rcases lt_or_gt_of_ne hu with l|l
  · obtain ⟨i,hi,e⟩ := aux
    refine ⟨-i,hi.neg,?_⟩
    rw [mul_neg, ← neg_mul, ← abs_of_neg l]
    exact e
  · rwa [abs_of_pos l] at aux

theorem tiny {p : ℝ} {x y : K} (hy : 0 < y) (ly : Low p y) (hx : High p x) :
    |x| < y := (hx.abs_lt ly).trans_eq (abs_of_pos hy)

private theorem grid_slow {u : K} (hu : u ≠ 0) (h : High 0 u) :
    ∃ i, IntK i ∧ Slow (u*i) := by
  obtain ⟨x,hx⟩ := slow
  have e : |u| ≤ x*2-x := by
    rw [mul_two, add_sub_cancel_right]
    exact (tiny hx.pos hx.atZero.low h).le
  obtain ⟨i,hi,g⟩ := grid 0 hu e
  rw [add_zero] at g
  exact ⟨i,hi,hx.octave g.1 g.2⟩

private theorem octave_slow {B} (b : OK B) {u : K} (hu : 0 < u) (h : High 0 (u * two B)) :
    ∃ L, B < L ∧ OK L ∧ Slow (u * two L) := by
  obtain ⟨x,hx⟩ := slow
  have e : two B < x/u := (lt_div_iff₀' hu).mpr
    ((le_abs_self _).trans_lt (tiny hx.pos hx.atZero.low h))
  obtain ⟨L,_,o,l,r⟩ := octave (two_zero.symm.trans_le ((b.mono b.nonneg).trans e.le))
  refine ⟨L,lt_of_not_ge fun h => ((b.mono h).trans_lt e).not_ge l,o,hx.octave
    ((div_le_iff₀' hu).mp l) ?_⟩
  rw [div_mul_eq_mul_div] at r
  exact (le_div_iff₀' hu).mp r

/-! ## The two roots -/

variable [Request] [Design] [Forecast] (s : Stage)

abbrev Y := mon (-s.belt)

def lab (v : Freq) : Coord :=
  (s.α * s.ct * v.1 + s.α * s.cz * v.2, s.α^2 * s.cu * v.2)

theorem frame (v) : (s.frame.lab v).1 = lab s v := by
  unfold Frame.lab Stage.frame lab
  change (s.α * _, _) = _
  rw [mul_add, ← mul_assoc, ← mul_assoc]

theorem lab_add (u v) : lab s (u+v) = lab s u + lab s v := by
  simp only [lab, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, mul_add]
  rw [add_add_add_comm]

theorem lab_mul (x : K) (v) : lab s (x • v) = x • lab s v := by
  change (_,_) = (x * _, x * _)
  simp only [Prod.smul_fst, Prod.smul_snd, lab, smul_eq_mul, mul_add]
  rw [mul_left_comm _ x, mul_left_comm (s.α*s.cz) x, mul_left_comm (s.α^2*s.cu) x]

theorem lab_time (t) : lab s (t,0) = (s.α * s.ct * t,0) := by simp [lab]

theorem n_pos : 0 < s.n := mon_pos _
theorem n_price : ExactPrice (s.fy (-s.β)) s.n := .mon _

theorem q_price {h : Header s} (hh : h.Valid) : ExactPrice (s.fy (-s.β)) h.q := by
  simpa only [zero_add, div_mul_cancel₀ _ (n_pos s).ne'] using hh.price.mul (n_price s)

/-- Roots. Time transverse charge `gap * h.q`, spatial axial charge `h.q`.
Spacing `gap`, initial cell `origin`. Both the normalized axial charge and
the spacing are infinitesimal but have exact price zero.
`B` is the significant depth of the binary presentation. -/
structure Clock {s : Stage} (h : Header s) where
  hs : s.Valid
  hh : h.Valid
  L : Zed
  B : Zed
  time : K
  space : Freq
  gap : K
  origin : K
  gap_slow : Slow gap
  origin_mem : origin / Y s ∈ Set.Icc 0.453 0.455
  ok : OK L
  b_pos : 0 < B
  b_lt : B < L
  b_price : ExactPrice (s.fy (-0.05)) (two B)
  lab_time : lab s (time,0) = (gap * h.q,0)
  lab_space : lab s space = (origin * h.q,h.q)
  dyadic : time = s.mesh * two L ∨ time = -(s.mesh * two L)
  mesh : s.OnMesh space

variable {s}

private theorem slope_price (hs : s.Valid) :
    Price (s.fy 0.48) (s.α * s.ct) := by
  have p : Price (-(s.fy s.geom)) s.ct := hs.frame.drift.ct_price
  unfold Params.α
  dprice s.weight_pos [p]

private theorem slope_ne (hs : s.Valid) : s.α * s.ct ≠ 0 :=
  mul_ne_zero hs.frame.α_pos.ne' hs.frame.drift.ct_ne

private theorem axial (hs : s.Valid) :
    ∃ z : K, IntK (z / s.axial) ∧ Slow (s.α^2 * s.cu * z / s.n) := by
  have hp : High 0 (s.α^2 * s.cu * s.axial / s.n) := by
    have p : Price (-(s.fy s.geom)) s.cu := hs.frame.drift.cu_price
    unfold Params.α
    dprice s.weight_pos [p,n_price s,hs.clk.axial_price]
  have a := hs.clk.axial_pos.ne'
  obtain ⟨i,hi,h⟩ := grid_slow
      (div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs.frame.α_pos.ne')
        hs.frame.drift.cu_ne) a) (n_pos s).ne') hp
  refine ⟨s.axial*i,by rwa [mul_div_cancel_left₀ _ a],?_⟩
  rwa [← mul_assoc, ← div_mul_eq_mul_div]

variable {h : Header s}

private theorem norm_step (hs : s.Valid) (hh : h.Valid) :
    Price (s.fy 2) (s.α * s.ct * s.mesh / h.q) :=
  by dprice s.weight_pos [slope_price hs, q_price s hh, hs.clk.mesh_price]

private theorem norm_ne (hs : s.Valid) (hh : h.Valid) :
    s.α * s.ct * s.mesh / h.q ≠ 0 :=
  div_ne_zero (mul_ne_zero (slope_ne hs) hs.clk.mesh_pos.ne') hh.pos.ne'

private theorem space (hs : s.Valid) (hh : h.Valid)
    {z} (hz : IntK (z / s.axial)) (e : s.α^2 * s.cu * z = h.q) :
    ∃ y v, y / Y s ∈ Set.Icc 0.453 0.455 ∧
      lab s v = (y * h.q,h.q) ∧ s.OnMesh v := by
  have hp : High 0 (s.α * s.ct * s.mesh / h.q / Y s) := by dprice s.weight_pos [norm_step hs hh]
  have small : |s.α * s.ct * s.mesh / h.q / Y s| ≤ 0.455 - 0.453 := by
    refine (tiny (by norm_num) ?_ hp).le
    rw [show (0.455:K)-0.453 = 1/500 by norm_num]
    dprice []
  obtain ⟨i,hi,g⟩ := grid (s.α * s.cz * z / h.q / Y s)
    (div_ne_zero (norm_ne hs hh) (mon_pos _).ne') small
  refine ⟨(s.α * s.ct * (s.mesh*i) + s.α * s.cz * z)/h.q,(s.mesh*i,z),?_,?_,?_,hz⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc (s.α*s.ct) s.mesh,
      ← add_div, ← add_div] at g
    exact g
  · rw [div_mul_cancel₀ _ hh.pos.ne']
    exact Prod.ext rfl e
  · simpa only [mul_div_cancel_left₀ _ hs.clk.mesh_pos.ne']

private theorem prefix_depth (s : Stage) :
    ∃ B : Zed, 0 < B ∧ OK B ∧ ExactPrice (s.fy (-0.05)) (two B) := by
  have e : 1 ≤ mon (s.fy (-0.05)) :=
    (le_abs_self _).trans (High.abs_lt_mon (by dprice s.weight_pos [])).le
  obtain ⟨B,h,o,l,r⟩ := octave e
  exact ⟨_,h,o,octave_price (mon_pos _).le (.mon _) l r⟩

omit [Request] [Design] [Forecast] in
private theorem signed {x y : K} (d : K) :
    ∃ z, (z=d ∨ z= -d) ∧ x * z / y = |x * d / y| := by
  rcases le_total 0 (x*d/y) with l|l
  · exact ⟨_,.inl rfl,(abs_of_nonneg l).symm⟩
  · exact ⟨_,.inr rfl,by rw [abs_of_nonpos l, mul_neg, neg_div]⟩

theorem choose_clock (hs : s.Valid) (d : Deck s) :
    ∃ q, Nonempty (Clock (⟨d,q⟩ : Header s)) := by
  obtain ⟨z,hz,q⟩ := axial hs
  let h : Header s := ⟨d,s.α^2*s.cu*z⟩
  have hh : h.Valid := ⟨(div_pos_iff_of_pos_right (n_pos s)).mp q.pos,q.small,q.atZero⟩
  obtain ⟨y,Z,hy,labZ,hZ⟩ := space hs hh hz rfl
  obtain ⟨B,hB,okB,b⟩ := prefix_depth s
  obtain ⟨L,l,o,g⟩ := octave_slow okB (abs_pos.mpr (norm_ne hs hh))
    (by dprice s.weight_pos [b,norm_step hs hh])
  obtain ⟨μ,a,e⟩ := signed (x := s.α*s.ct) (y := h.q) s.mesh
  refine ⟨h.q,⟨hs,hh,L,B,μ*two L,Z,_,y,g,hy,o,hB,l,b,?_,labZ,?_,hZ⟩⟩

  · rw [lab_time, ← e, div_mul_eq_mul_div, div_mul_cancel₀ _ hh.pos.ne', ← mul_assoc]
  · rcases a with rfl|rfl
    · exact .inl rfl
    · exact .inr (neg_mul ..)

/-! ## Requested tones -/

private theorem width (s : Stage) (k : ℕ) (hk : k ≤ s.finale+1) :
    s.width k ≤ 2 * s.fy s.b' := by
  unfold Params.width
  apply mul_le_mul_of_nonneg_right
  · have : (k : ℝ) ≤ s.finale + 1 := by exact_mod_cast hk
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith only [this, Nat.cast_nonneg (α:=ℝ) s.finale]
  · have := s.weight_pos
    unfold Params.fy Params.b'
    positivity

private theorem index_price {k : ℕ} (hk : k ≤ s.finale) {z : Zed} (h : |z| ≤ s.cutoff k) :
    Price (-(2 * s.fy s.b')) z.val := by
  have l := Zed.le_floor.mp h
  rw [Zed.val_abs, ← abs_of_pos (mon_pos _)] at l
  refine ((Price.mon _).of_abs_le l).mono ?_
  rw [neg_le_neg_iff]
  linarith only [width s k (by omega), width s (k+1) (by omega)]

private theorem sound_price (hs : s.Valid) {k b} (hn : s.Need k b) :
    Price (s.fy (-0.01)) (s.sound b) := by
  obtain ⟨g,l⟩ := Beat.mem_box.mp hn.2.2.2
  change Price _ (b.1.val * s.fast + b.2.val * s.slow)
  dprice s.weight_pos [index_price hn.1 g,index_price hn.1 l,hs.clk.fast_price,hs.clk.slow_price]

private theorem sound_mesh (hs : s.Valid) (b : Beat) : IntK (s.sound b / s.mesh) := by
  unfold Stage.sound Clk.tone
  rw [add_div, mul_div_assoc, mul_div_assoc]
  exact (b.1.int.mul hs.clk.fast_mesh).add (b.2.int.mul hs.clk.slow_mesh)

namespace Clock

variable (c : Clock h)

def ratio (b : Beat) := s.sound b / c.time

def fraction (b : Beat) (j : Zed) := tail (two j * c.ratio b)

/-- Digit for a halving step. -/
def bit (b : Beat) (j : Zed) := 2 * c.fraction b j - c.fraction b (j+1)

theorem L_pos : 0 < c.L := c.b_pos.trans c.b_lt
theorem b_ok : OK c.B := c.ok.down c.b_pos.le c.b_lt.le

theorem time_eq : s.α*s.ct*c.time = c.gap*h.q :=
  congrArg Prod.fst ((Binary.lab_time ..).symm.trans c.lab_time)

theorem time_ne : c.time ≠ 0 :=
  (mul_ne_zero_iff.mp (c.time_eq.symm ▸ mul_ne_zero c.gap_slow.pos.ne' c.hh.pos.ne')).2

theorem time_int : IntK (c.time / s.mesh) := by
  rcases c.dyadic with l|l
  · rw [l, mul_div_cancel_left₀ _ c.hs.clk.mesh_pos.ne']
    exact c.ok.int
  · rw [l, neg_div, mul_div_cancel_left₀ _ c.hs.clk.mesh_pos.ne']
    exact c.ok.int.neg

include c in
theorem q_price : ExactPrice (s.fy (-s.β)) h.q := Binary.q_price s c.hh

theorem b_time_price : ExactPrice (s.fy (-s.β)) (c.gap*h.q) := by
  simpa only [zero_add] using c.gap_slow.atZero.mul c.q_price

theorem ratio_price {k b} (hn : s.Need k b) : Price (s.fy 0.46) (c.ratio b) := by
  rw [ratio, ← mul_div_mul_left _ _ (slope_ne c.hs), c.time_eq]
  dprice s.weight_pos [sound_price c.hs hn,slope_price c.hs,c.b_time_price]

theorem ratio_lifts : Lifts c.ratio :=
  (((Zed.lifts_val_iff.mpr (.fst .id)).mul (.const _)).add
    ((Zed.lifts_val_iff.mpr (.snd .id)).mul (.const _))).div (.const _) (fun _ _ => c.time_ne)

theorem ratio_int (b) : IntK (two c.L * c.ratio b) := by
  rw [ratio, ← mul_div_assoc, mul_comm]
  rcases c.dyadic with l|l
  · rw [l,mul_div_mul_right _ _ c.ok.pos.ne']
    exact sound_mesh c.hs b
  · rw [l,div_neg,mul_div_mul_right _ _ c.ok.pos.ne']
    exact (sound_mesh c.hs b).neg

theorem fraction_end (b) : c.fraction b c.L = 0 := tail_int (c.ratio_int b)

theorem fraction_bound (b j) : |c.fraction b j| ≤ 1/2 := tail_bound _

theorem fraction_lifts {A R : Type} [Reps A R] {f : A → Beat} {j : A → Zed}
    (hf : Lifts f) (hj : Lifts j) (ok : ∀ a, OK (j a)) :
    Lifts (fun a => c.fraction (f a) (j a)) := by
  refine tail_lifts c.ok.pos c.ok.int ?_
    ((two_lifts hj ok).mul (c.ratio_lifts.comp hf (Set.mapsTo_univ ..)))
  intro a
  rw [mul_assoc, mul_comm _ (two c.L)]
  exact (ok a).int.mul (c.ratio_int (f a))

theorem ratio_mul (b) : c.ratio b * c.time = s.sound b :=
  div_mul_cancel₀ _ c.time_ne

theorem fraction_mesh (b) (ok : OK j) : IntK (c.fraction b j * c.time / s.mesh) := by
  rw [fraction, tail, sub_mul, sub_div, mul_assoc, ratio_mul, mul_div_assoc, mul_div_assoc]
  exact (ok.int.mul (sound_mesh c.hs b)).sub ((picked _).mul c.time_int)

theorem bit_int (b) (o : OK j) : IntK (c.bit b j) := by
  simp only [bit, fraction, tail, o.double, mul_comm _ (2:K), mul_assoc]
  rw [mul_sub, sub_sub_sub_cancel_left]
  exact (picked _).sub (two_int.mul (picked _))

theorem bit_cases (b) (o : OK j) :
    c.bit b j = 0 ∨ c.bit b j = 1 ∨ c.bit b j = -1 := by
  have a : |c.bit b j| ≤ 1+1/2 := by
    rw [bit, two_mul, sub_eq_add_neg]
    apply (abs_add_le ..).trans
    rw [abs_neg]
    exact add_le_add ((abs_add_le ..).trans (by
      rw [← add_halves (1 : K)]
      exact add_le_add (c.fraction_bound ..) (c.fraction_bound ..))) (c.fraction_bound ..)
  have aux {x : K} (i : IntK x) (l : 0 < x) (u : x ≤ 1+1/2) : x = 1 :=
    le_antisymm
      (le_of_not_gt (fun p => (show (1:K)+1/2 < 1+1 by norm_num).not_ge
        ((IntK.one.add_one_le i p).trans u)))
      (by simpa only [zero_add] using IntK.zero.add_one_le i l)
  have h := c.bit_int b o
  rcases lt_trichotomy (c.bit b j) 0 with l|l|l

  · exact .inr (.inr (neg_eq_iff_eq_neg.mp (aux h.neg (neg_pos.mpr l) ((neg_le_abs _).trans a))))
  · exact .inl l
  · exact .inr (.inl (aux h l ((le_abs_self _).trans a)))

section

variable {k : ℕ} {b : Beat} (hn : s.Need k b)
include hn

private theorem small (l : 0 ≤ j) (r : j ≤ c.B) :
    Price (s.fy 0.4) (two j * c.ratio b) := by
  have p := c.b_price.price.of_le (c.b_ok.down l r).pos.le (c.b_ok.mono r)
  dprice s.weight_pos [p,c.ratio_price hn]

theorem fraction_start (l : 0 ≤ j) (r : j ≤ c.B) :
    c.fraction b j = two j * c.ratio b :=
  tail_tiny (tiny (p:=0) (by norm_num) (by dprice [])
    (by dprice s.weight_pos [c.small hn l r]))

theorem fraction_price (l : 0 ≤ j) (r : j ≤ c.B) :
    Price (s.fy 0.4) (c.fraction b j) := by
  rw [c.fraction_start hn l r]
  exact c.small hn l r

theorem fraction_zero : c.fraction b 0 = c.ratio b := by
  rw [c.fraction_start hn le_rfl c.b_pos.le, two_zero, one_mul]

theorem bit_zero (l : 0 ≤ j) (r : j < c.B) : c.bit b j = 0 := by
  rw [bit, c.fraction_start hn l r.le,
    c.fraction_start hn (add_nonneg l zero_le_one) (step r),
    (c.b_ok.down l r.le).double, mul_comm _ (2:K), mul_assoc, sub_self]

end
end Clock

/-! ## Placing cells and scheduling the experiments -/

section
open scoped ZoomCalc.Tablet
omit [Request] [Design] [Forecast]

def within (b i : Zed) : Prop := 0 ≤ i ∧ i < b

/-- Zero-based segment of indices, stopping before `b`. -/
abbrev Seg (b : Zed) := {i // within b i}

variable {b : Zed} {k : Hy ℤ}

private theorem seg_reads (h : Reads b k) :
    Reads (max b.val 0) (↑(Finset.Ico 0 k).card) := by
  have aux (n : ℤ) : (n.toNat : ℝ) = max (n : ℝ) 0 := by
    exact_mod_cast (show (n.toNat : ℤ) = max n 0 by omega)
  simp only [Int.card_Ico, sub_zero, aux]
  exact (Zed.reads.mp h).max .zero

private theorem seg_tab (h : Reads b k) :
    Tabulates (Seg b) (Finset.Ico 0 k) where
  moderate := (seg_reads h).moderate
  complete {a z} hz := by
    change Reads a.val z at hz
    simp only [Finset.mem_Ico]
    exact ((Zed.le_iff .zero hz).mp a.property.1).and ((Zed.lt_iff hz h).mp a.property.2)
  sound {z} hz := by
    simp only [Finset.mem_Ico] at hz
    obtain ⟨a,ha⟩ := (Zed.tabulates_set h).sound (hz.mono fun e => Finset.mem_Icc.mpr
      ⟨(neg_nonpos.mpr (e.1.trans e.2.le)).trans e.1, e.2.le⟩)

    change Reads a.val z at ha
    exact ⟨⟨a.val,(Zed.le_iff .zero ha).mpr (hz.mono And.left),
      (Zed.lt_iff ha h).mpr (hz.mono And.right)⟩, ha⟩

instance (b : Zed) : Tabular (Seg b) :=
  let ⟨_,h⟩ := exists_reads b
  (seg_tab h).tabular

theorem card_seg (h : 0 ≤ b) : tabCard (Seg b) = b.val := by
  obtain ⟨k,g⟩ := exists_reads b
  exact (Reps.unique (seg_tab g).reads_tabCard (seg_reads g)).trans (max_eq_left h)
end

open scoped ZoomCalc.Tablet

namespace Clock
variable (c : Clock h)

def point (i : Zed) := c.origin + i.val * c.gap

def tick := c.gap / Y s

theorem tick_pos : 0 < c.tick := div_pos c.gap_slow.pos (mon_pos _)

theorem tick_price : ExactPrice s.belt c.tick := by
  simpa only [zero_sub, neg_neg] using! c.gap_slow.atZero.div (.mon (-s.belt))

def binAt (x : K) := Zed.floor ((x - c.origin / Y s) / c.tick)

def count := c.binAt 0.546 + 1

abbrev Cell := Seg c.count

theorem count_pos : 0 < c.count :=
  add_pos_of_nonneg_of_pos
    (Zed.le_floor.mpr (div_nonneg (sub_nonneg.mpr (c.origin_mem.2.trans (by norm_num))) c.tick_pos.le))
    zero_lt_one

theorem point_div (i) : c.point i / Y s = c.origin / Y s + i.val * c.tick := by
  rw [point, add_div, mul_div_assoc]; rfl

theorem le_bin {x} : i ≤ c.binAt x ↔ c.point i / Y s ≤ x := by
  rw [binAt, Zed.le_floor, le_div_iff₀ c.tick_pos, le_sub_iff_add_le', c.point_div]

theorem lt_count : i < c.count ↔ c.point i / Y s ≤ 0.546 := by
  rw [← c.le_bin, count]
  exact ⟨fun l => le_of_not_gt fun g => l.not_ge (step g),
    fun l => l.trans_lt (lt_add_one _)⟩

theorem location (i : c.Cell) : |c.point i.val / Y s - 0.5| ≤ 0.048 := by
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  refine ⟨?_, (c.lt_count.mp i.property.2).trans (by norm_num)⟩
  rw [point_div]
  exact (le_trans (by norm_num) c.origin_mem.1).trans
    (le_add_of_nonneg_right (mul_nonneg i.property.1 c.tick_pos.le))

theorem count_price : Price (-s.belt) c.count.val := by
  have h : c.count.val ≤ 1/c.tick + 1 := by
    change _ + (1:K) ≤ _
    rw [add_le_add_iff_right]
    apply (K.floor_le _).trans
    exact div_le_div_of_nonneg_right
      (sub_le_iff_le_add.mpr (le_trans (by norm_num) (add_le_add le_rfl c.origin_mem.1))) c.tick_pos.le
  exact Price.of_le (by dprice s.weight_pos [c.tick_price]) c.count_pos.le h

theorem cell_price (i : c.Cell) : Price (-s.belt) i.val.val :=
  c.count_price.of_le i.property.1 (Zed.val_le.mpr i.property.2.le)

theorem diff (i j) : c.point i - c.point j = (i.val-j.val) * c.gap := by
  rw [point, point, add_sub_add_left_eq_sub, sub_mul]

theorem close (i j : Zed) : Price 0 (i.val-j.val) ↔ Price 0 (c.point i - c.point j) := by
  rw [diff]
  have h := c.gap_slow.atZero
  refine ⟨fun l => ?_,fun g => ?_⟩
  · simpa only [add_zero] using l.mul h.price
  · simpa only [sub_zero, mul_div_cancel_right₀ _ c.gap_slow.pos.ne'] using g.div h.low

theorem tick_off (x) : |c.point (c.binAt x) / Y s - x| ≤ c.tick := by
  rw [abs_of_nonpos (sub_nonpos.mpr (c.le_bin.mp le_rfl)), neg_sub, sub_le_iff_le_add']
  have l : x < c.point (c.binAt x + 1) / Y s :=
    lt_of_not_ge fun g => (lt_add_one _).not_ge (c.le_bin.mpr g)
  simpa only [point_div,Zed.val_add,Zed.val_one,add_mul,one_mul,← add_assoc] using l.le

end Clock

/-- Place every experiment in a cell. -/
structure Plan (t : Ticket h) extends Clock h where
  seat : t.Ex → toClock.Cell
  ht : t.Valid
  lifts : Lifts seat
  venue (x) : Price (s.ny (s.v 230.206))
    (toClock.point (seat x).val / Y s - station s (t.place x.1))
  far {x y} : x ≠ y → Low (-s.ny 10) (toClock.point (seat x).val - toClock.point (seat y).val)

variable {t : Ticket h}

theorem ex_price (ht : t.Valid) : Price (-s.ny (s.v 230.23)) (tabCard t.Ex) := by
  rw [tabCard_prod, tabCard_fintype (A := Line × Fin 3)]
  dprice s.weight_pos [ht.size]

private theorem pad (s : Stage) :
    ∃ i : Zed, 0 ≤ i ∧ ExactPrice (-s.ny 20) i.val := by
  obtain ⟨x,o⟩ : ∃ x, x = mon (-s.ny 20) := ⟨_,rfl⟩
  have l : 1 ≤ x := by
    subst x
    exact (le_abs_self _).trans (High.abs_lt_mon (by dprice s.weight_pos [])).le
  have u := (K.lt_floor_add_one x).le
  have v := zero_le_one.trans l
  exact ⟨Zed.floor x + 1,v.trans u,octave_price v (o ▸ ExactPrice.mon _) u
    ((add_le_add (K.floor_le x) l).trans_eq (mul_two _).symm)⟩

namespace Clock
variable (c : Clock h)

private theorem membership {i : Zed} {k : Pin s}
    (p : Price (s.ny (s.v 230.206)) (c.point i / Y s - station s k)) : within c.count i := by
  obtain ⟨l,r⟩ := venue_range s k
  have h : |c.point i / Y s - station s k| < 1/1000 :=
    tiny (p:=0) (by norm_num) (by dprice []) (by dprice s.weight_pos [p])
  rw [abs_lt] at h
  have l' : 46/100 ≤ station s k := by
    simpa only [map_div₀,map_ofNat,station] using
      K.real_strictMono.monotone (show 46/100 ≤ venue s k from le_trans (by norm_num) l)
  have r' : station s k ≤ 54/100 := by
    simpa only [map_div₀,map_ofNat,station] using
      K.real_strictMono.monotone (show venue s k ≤ 54/100 from r.trans (by norm_num))
  refine ⟨?_,c.lt_count.mpr (by linarith only [h.2,r'])⟩
  rw [c.point_div] at h
  have hi : 0 < i.val * c.tick := by linarith only [h.1,l',c.origin_mem.2]
  exact (pos_of_mul_pos_left hi c.tick_pos.le).le

private theorem venue_error (x : K) {i pad : Zed}
    (hi : Price (-s.ny (s.v 230.23)) i.val)
    (hp : Price (-s.ny 20) pad.val) :
    Price (s.ny (s.v 230.206))
      (c.point (c.binAt x + pad*i) / Y s - x) := by
  have g := c.tick_price.price.of_abs_le ((c.tick_off x).trans (le_abs_self _))
  rw [point_div] at g
  rw [point_div, Zed.val_add, Zed.val_mul, add_mul, ← add_assoc, add_sub_right_comm]
  dprice s.weight_pos [g,hi,hp,c.tick_price]

private theorem apart {pad i j : Zed} {x y : K} (h : x ≤ y) (ij : i < j)
    (hp : 0 ≤ pad) (ep : ExactPrice (-s.ny 20) pad.val) :
    Low (-s.ny 10) (c.point (c.binAt y + pad*j) - c.point (c.binAt x + pad*i)) := by
  rw [diff]
  have a := c.le_bin.mpr ((c.le_bin.mp (le_refl (c.binAt x))).trans h)
  have g : pad ≤ c.binAt y + pad*j - (c.binAt x + pad*i) := by
    rw [le_sub_iff_add_le',add_assoc,← mul_add_one]
    exact add_le_add a (mul_le_mul_of_nonneg_left (step ij) hp)
  have g' := ep.low.of_abs_le
    ((abs_of_nonneg (show 0 ≤ pad.val from hp)).trans_le ((Zed.val_le.mpr g).trans (le_abs_self _)))
  rw [Zed.val_sub] at g'
  dprice s.weight_pos [g', c.gap_slow.atZero]

include c in
theorem plan (ht : t.Valid) : Nonempty (Plan t) := by
  have k : Lifts (fun x : t.Ex => t.place x.1) := ht.place.comp (.fst .id) (Set.mapsTo_univ ..)
  obtain ⟨r,hr,inj,rg,mo⟩ := exists_tab_rank (k.standard (station s))
  obtain ⟨pad,hp,ep⟩ := pad s
  let index (x : t.Ex) := c.binAt (station s (t.place x.1)) + pad * r x

  have hi : Lifts index :=
    (k.standard (fun p => c.binAt (station s p))).add ((LiftsOn.const _).mul hr)
  have v (x) : Price (s.ny (s.v 230.206))
      (c.point (index x) / Y s - station s (t.place x.1)) := by
    have a : r x ∈ Set.range r := ⟨_,rfl⟩
    rw [rg] at a
    exact c.venue_error _ ((ex_price ht).of_le a.1 a.2.le) ep.price
  refine ⟨⟨c,fun x => ⟨index x,c.membership (v x)⟩,ht,hi.subtype_mk _,v, fun {x y} hn => ?_⟩⟩
  rcases (inj.ne hn).lt_or_gt with l|l
  · rw [← neg_sub]
    exact (c.apart (mo x y l.le) l hp ep).neg
  · exact c.apart (mo y x l.le) l hp ep

end Clock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Binary
