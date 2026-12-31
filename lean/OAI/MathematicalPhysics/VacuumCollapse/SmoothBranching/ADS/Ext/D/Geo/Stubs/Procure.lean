module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs.Shop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Raster

/-!
# Ordering the coil materials

ADS dann. Periodic seat mesh via triangular basis and frequency
rounding; switch settings; sector scan and rendering. Build `Shop`s
meeting the specifications.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZRead
open Ultra ZoomCalc T.Glide DSL

open scoped Matrix
variable [Zoom]

/-! ## Periodizing the label mesh

In each sector use the first two coordinates

* t = first label - q z
* z = second label / bz

They increase diagonally under the stationary slides. Use mesh
frequencies in these coordinates rounded up for periodicity. The third
coordinate doesn't move at all. Also round frequencies for the mask.
The zoom rounding is chosen to render the raw one (not an exact ceiling).
-/

namespace Spool

/-- Periodic rounded frequency g in [x,x+f], where 1/f
is the period. -/
structure Rounded (f x g : K) : Prop where
  index : IntK (g / f)
  lo : x ≤ g
  hi : g ≤ x + f

def wind (f x : ℝ) := (⌈x / f⌉ : ℝ) * f

variable {f x g : K} {u v : Hy ℝ}

lemma wind_exists (hf : 0 < f) (rf : Reads f u) (rx : Reads x v) :
    ∃ g, Rounded f x g ∧ Reads g (wind u v) := by
  have d := rx.div rf hf.ne'
  have m : Moderate ((⌈v / u⌉ : ℝ) - v / u) :=
    (Moderate.const 1).of_bound (.of_le
      (.of_forall (sub_nonneg.mpr (Int.le_ceil _)))
      (.of_forall (sub_le_iff_le_add'.mpr (Int.ceil_lt_add_one _).le)))
  have n : Moderate ↑⌈v / u⌉ := by simpa only [sub_add_cancel] using m.add d.moderate
  obtain ⟨i, ri⟩ := n.exists_value
  refine ⟨i * f, ⟨?_, ?_, ?_⟩, ri.mul rf⟩
  · rw [mul_div_cancel_right₀ _ hf.ne']
    exact ⟨_, ri⟩
  · exact (div_le_iff₀ hf).mp (d.le ri (.of_forall (Int.le_ceil _)))
  · rw [← le_div_iff₀ hf, add_div, div_self hf.ne']
    exact ri.le (d.add .one) (.of_forall (Int.ceil_lt_add_one _).le)

lemma Rounded.period (h : Rounded f x g) {t} (hf : 0 < f) (ht : IntK (t * f)) :
    IntK (g * t) := by
  rw [show g * t = g / f * (t * f) by field_simp]
  exact h.index.mul ht

lemma Rounded.cost (h : Rounded f x g) {p} (hf : Price p f) :
    Price p (g - x) :=
  hf.of_le (sub_nonneg.mpr h.lo) (sub_le_iff_le_add'.mpr h.hi)

structure Lines (R : Type) where
  t : R
  z : R
  dt : R
  dz : R

section
variable {R : Type} [Field R]

def ft (b : Ann R) (circle : R) : R := b.pocketUnit * b.red / circle

def fz (b : Ann R) (r : Thread R) (circle : R) : R :=
  b.pocketUnit / 3 * r.mz / circle

def desired (r : Thread R) : R := r.ratio * r.scale ^ 2

def loom (l : Lines R) (r : Thread R) (c : Chord R) : Mat3 R :=
  !![l.t, -(l.t * c.q / c.bz), 0; 0, l.z / c.bz, 0; 0, 0, r.mesh]

def hem (l : Lines R) (c : Chord R) : Launch R :=
  ![l.dt, (l.dz - l.dt * c.q) / c.bz, 0]

end

def wrap (b : Ann ℝ) (r : Thread ℝ) (c : Chord ℝ) : Lines ℝ :=
  let i := ft b (2 * Real.pi)
  let j := fz b r (2 * Real.pi)
  let x := desired r
  ⟨wind i r.mesh, wind j r.mesh, wind i x - x, wind j (x * c.q) - x * c.q⟩

abbrev F (p : Pattern) := ft p.b (2 * K.pi)
abbrev G (p : Pattern) (r : Thread K) := fz p.b r (2 * K.pi)

structure Wound (p : Pattern) (r : Thread K) (c : Chord K) (l : Lines K) : Prop where
  t : Rounded (F p) r.mesh l.t
  z : Rounded (G p r) r.mesh l.z
  dt : Rounded (F p) (desired r) (desired r + l.dt)
  dz : Rounded (G p r) (desired r * c.q) (desired r * c.q + l.dz)

end Spool

variable {p : Pattern} {r : Thread K}

lemma circle_pos : 0 < 2 * K.pi := mul_pos (by norm_num) K.pi_pos

lemma circle_reads : Reads (2 * K.pi) (2 * Real.pi) :=
  (Reads.ofNat 2).mul (Reads.real _)

lemma budget (h : p.Valid) :
    0 < p.cost ∧ 1e12 * p.cost ≤ p.buffer ∧ 1e13 * p.buffer ≤ p.fee :=
  ⟨h.cost_pos, h.buffer_ge, by price [h.room_ge, h.pitch_ge, h.fee_ge]⟩

namespace Spool

section
variable (h : p.Valid) (k : r.Good p)
include h

lemma fpos : 0 < F p :=
  div_pos (mul_pos h.regular.pocketUnit_pos h.regular.red_pos) circle_pos

lemma fprice : Price (-(2 * p.fee)) (F p) := by
  unfold F ft
  zprice [budget h, (unit_pos h.regular).val, red_price h.regular]

include k

lemma gpos : 0 < G p r :=
  div_pos (mul_pos (div_pos h.regular.pocketUnit_pos (by norm_num))
    (zero_lt_one.trans_le k.mz_ge)) circle_pos

lemma gprice : Price (-(2 * p.fee)) (G p r) := by
  unfold G fz
  zprice [budget h, (unit_pos h.regular).val, k.mz]

variable {c : Chord K}

lemma wound_exists {y : K} (hc : c.Safe p y r.k)
    {a : Hy (Ann ℝ)} {d : Hy (Thread ℝ)} {e : Hy (Chord ℝ)}
    (ra : p.b.Link a) (rd : r.Renders d) (rc : c.Renders p y e) :
    ∃ l, Wound p r c l ∧
      Reads (loom l r c) (loom (wrap a d e) d e) ∧
      Reads (hem l c) (hem (wrap a d e) e) := by
  have u := unit_reads h.regular ra
  have rf : Reads (F p) (ft a (2 * Real.pi)) :=
    (u.mul ra.red).div circle_reads circle_pos.ne'
  have rg : Reads (G p r) (fz a d (2 * Real.pi)) :=
    ((u.div (.ofNat 3) (by norm_num)).mul rd.mz).div circle_reads circle_pos.ne'
  have rx : Reads (desired r) (desired d) := rd.ratio.mul (rd.scale.pow 2)
  obtain ⟨t, ht, rt⟩ := wind_exists (fpos h) rf rd.mesh
  obtain ⟨z, hz, rz⟩ := wind_exists (gpos h k) rg rd.mesh
  obtain ⟨i, hi, ri⟩ := wind_exists (fpos h) rf rx
  obtain ⟨j, hj, rj⟩ := wind_exists (gpos h k) rg (rx.mul rc.q)
  have nz := (bz_price hc).low.ne_zero
  refine ⟨⟨t, z, i - desired r, j - desired r * c.q⟩,
    ⟨ht, hz, by simpa only [add_sub_cancel] using hi,
      by simpa only [add_sub_cancel] using hj⟩, ?_, ?_⟩
  · simp only [loom, wrap]
    zread [rt, rz, rd.mesh, rc.q, rc.bz] <;> exact nz
  · simp only [hem, wrap]
    zread [ri, rj, rx, rc.q, rc.bz]
    exact nz

variable {l : Lines K} (w : Wound p r c l) (bz : ExactPrice 0 c.bz)
include w bz

lemma knit {t z} (ht : IntK (t * F p)) (hz : IntK (z * G p r)) (i) :
    IntK ((loom l r c *ᵥ c.shift t z) i) := by
  have n := bz.low.ne_zero
  fin_cases i <;> simp [loom, Chord.shift, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · convert w.t.period (fpos h) ht using 1
    field_simp
    ring
  · convert w.z.period (gpos h k) hz using 1
    field_simp

lemma mask {t z} (ht : IntK (t * F p)) (hz : IntK (z * G p r)) :
    IntK (r.ratio * (r.scale ^ 2 * c.shift t z 0) + hem l c ⬝ᵥ c.shift t z) := by
  have n := bz.low.ne_zero
  convert (w.dt.period (fpos h) ht).add (w.dz.period (gpos h k) hz) using 1
  simp [hem, Chord.shift, dotProduct, Fin.sum_univ_three, desired]
  field_simp
  ring

variable {j : ℝ} (m : ExactPrice (-j) r.mesh)

omit h bz in
include m in
lemma diag_low : Low (-j) l.t ∧ Low (-j) l.z := by
  constructor
  · zprice +sign [k.mesh, m, w.t.lo]
  · zprice +sign [k.mesh, m, w.z.lo]

variable (q : Price 0 c.q)

include q in
lemma hem_price : Price (-(2 * p.fee)) (hem l c) := by
  have dt := w.dt.cost (fprice h)
  have dz := w.dz.cost (gprice h k)
  rw [add_sub_cancel_left] at dt dz
  unfold hem
  zprice [q, bz, dt, dz]

include m

omit h in
lemma det : Low (-(3 * j)) (loom l r c).det := by
  simp [loom, Matrix.det_fin_three]
  zprice [diag_low k w m, m, bz]

include q

lemma loom_price : Price (-j - 2 * p.fee) (loom l r c) := by
  have n : 0 ≤ j := by zprice +sign [m, k.mesh]
  have t : Price (-j - 2 * p.fee) l.t := by zprice [m, n, h.fee_pos, w.t.cost (fprice h)]
  have z : Price (-j - 2 * p.fee) l.z := by zprice [m, n, h.fee_pos, w.z.cost (gprice h k)]
  unfold loom
  zprice [t, z, q, m, bz, h.fee_pos]

omit h in
lemma inverse : Price j (loom l r c)⁻¹ := by
  obtain ⟨t, z⟩ := diag_low k w m
  have a := t.ne_zero
  have b := z.ne_zero
  have d := bz.low.ne_zero
  have e := m.low.ne_zero
  let M : Mat3 K :=
    !![l.t⁻¹, c.q / l.z, 0; 0, c.bz / l.z, 0; 0, 0, r.mesh⁻¹]
  have inv : M * loom l r c = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, loom, Matrix.mul_apply, Fin.sum_univ_three, a, e]
    all_goals field_simp
    simp
  rw [Matrix.inv_eq_left_inv inv]
  unfold M
  zprice [t, z, bz, m, q]

end

lemma period {s : Shop K} {t z} (d : s.Period t z) :
    IntK (t * F s.pat) ∧ IntK (z * G s.pat s.toThread) := by
  simp only [Shop.Period, F, G, ft, fz, Shop.pat, ← mul_div_assoc, ← mul_assoc] at *
  exact d

lemma mesh {s : Shop K} (h : s.pat.Valid) (k : s.toThread.Good s.pat)
    {y : K} {l : Lines K} (w : Wound s.pat s.toThread (s.chord y) l)
    (bz : ExactPrice 0 (s.chord y).bz) (q : Price 0 (s.chord y).q)
    (e : s.loom y = loom l s.toThread (s.chord y))
    (g : s.hem y = hem l (s.chord y)) :
    s.Mesh y where
  prices m := {
    loom := e.symm ▸ loom_price h k w bz m q
    inv := e.symm ▸ inverse k w bz m q
    det := e.symm ▸ det k w bz m
    hem := g.symm ▸ hem_price h k w bz q }
  knit d := e.symm ▸ knit h k w bz (period d).1 (period d).2
  mask d := g.symm ▸ mask h k w bz (period d).1 (period d).2

end Spool

/-! ## Switch settings -/

namespace PorchLight

open Meridian

section
variable (h : p.Valid)
include h

lemma band {u : K4} (hu : High p.broad (u 2)) : u ∈ p.b.pocketBand := by
  apply h.regular.near_wide
  apply h.regular.quiet_near
  change |p.b.pdag + u 2 / p.b.a - p.b.p₀| < p.b.quiet
  have z : |u 2 / p.b.a| < p.b.quiet / 2 := by
    unfold Pattern.broad at hu
    zprice +sign [budget h, hu, pos_low h.regular.a, pos_low h.regular.quiet, h.regular.quiet.pos]
  rw [add_sub_right_comm]
  exact lt_of_le_of_lt (abs_add_le ..)
    (by linarith only [z, h.regular.pdag, h.regular.quiet.pos])

omit h in
private lemma mink_keta : (mink : Mat K) = keta 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma close {u} (hu : u ∈ p.b.pocketBand) : Close (p.b.gPocket u) :=
  ⟨h.regular.pocket_symm hu, fun i j => by
    rw [mink_keta]; exact (h.regular.close hu i j).trans (by norm_num)⟩

lemma close_center (y) : Close (p.centerMetric y) :=
  close h (band h (show High _ (0 : K) from High.zero))

variable [MeridianTheory] (k : r.Good p)

lemma det {u} (hu : u ∈ p.b.pocketBand) : (p.b.gPocket u).det ≠ 0 :=
  (MeridianTheory.isFrame (close h hu) false).g_det

include k

lemma start_dir (y) : IsDirection (p.centerMetric y) false (r.k * p.d.pi) :=
  MeridianTheory.isDirection (close_center h y) _ (by
    zprice +sign [k.k.1, k.k.2, h.pi, h.pitch_pos])

lemma start_price (y) : ExactPrice 0 (p.start y r.k 3) := by
  have b : |p.start y r.k 3 - 1| ≤ 0.01 := (start_dir h k y).forward_bound 3
  obtain ⟨lo, hi⟩ := abs_le.mp b
  have d : p.start y r.k 3 ∈ Set.Icc 0.99 1.01 :=
    ⟨by linarith only [lo], by linarith only [hi]⟩
  zprice +sign [d.1, d.2]

lemma angles {y} {c : Chord K} (hc : c.Safe p y r.k) :
    Price 0 c.q ∧ Price 0 c.θ := by
  have d := start_dir h k y
  have a : |c.q| ≤ 0.01 := by
    rw [hc.q, ← d.axial]
    simpa only [show (stdHeading false : Vec K) 1 = 0 by rfl, sub_zero] using d.bound 1
  have b : |c.θ| ≤ 0.01 := by
    rw [hc.θ]
    simpa only [show (stdHeading false : Vec K) 2 = 0 by rfl, sub_zero] using d.bound 2
  exact ⟨by zprice +sign [a], by zprice +sign [b]⟩

end

section
variable {R : Type} [Field R] [Pulse R]

def endMark (on : Bool) (x step y : R) : R :=
  if on then gate (2 * ((y - x) / step)) else 0

def side (d : Ribbon R) (y : R) : R :=
  let l := endMark d.west d.first d.step y;
  (-l) + (1 - l) * endMark d.east d.last d.step y

end

lemma mark_reads {b : Bool} {x s y : K} {d : Hy Bool} {u v z : Hy ℝ}
    (rb : Reads b d) (rx : Reads x u) (rs : Reads s v) (ry : Reads y z) (ns : s ≠ 0) :
    Reads (endMark b x s y) (endMark d u v z) :=
  choose_reads rb (gate.reads ((Reads.ofNat 2).mul ((ry.sub rx).div rs ns))) .zero

lemma side_reads {d : Ribbon K} {y : K} {e : Hy (Ribbon ℝ)} {z : Hy ℝ}
    (rd : d.Renders e) (ry : Reads y z) (ns : d.step ≠ 0) :
    Reads (side d y) (side e z) := by
  have l := mark_reads rd.west rd.first rd.step ry ns
  have t : Reads d.last e.last := rd.first.add ((rd.count.sub .one).mul rd.step)
  exact l.neg.add ((Reads.one.sub l).mul (mark_reads rd.east t rd.step ry ns))

lemma mark_price (b : Bool) (x s y : K) : Price 0 (endMark b x s y) := by
  unfold endMark
  split
  · exact gate.price _
  · exact .zero

lemma side_price (d : Ribbon K) (y) : Price 0 (side d y) := by
  simp only [side]
  zprice [mark_price d.west d.first d.step y, mark_price d.east d.last d.step y]

open Classical in
lemma mark_eq (b : Bool) {x s y : K} (h : IntK ((y - x) / s)) (ns : s ≠ 0) :
    endMark b x s y = if b ∧ y = x then 1 else 0 := by
  unfold endMark
  cases b
  · rfl
  simp only [↓reduceIte, true_and]
  split
  · rename_i e
    rw [e, sub_self, zero_div, mul_zero]
    exact gate.one (by simp)
  · rename_i e
    have n : (y - x) / s ≠ 0 := div_ne_zero (sub_ne_zero.mpr e) ns
    apply gate.zero
    rcases lt_or_gt_of_ne n with j|j
    · exact le_abs.mpr (Or.inr (by linarith only [h.add_one_le .zero j]))
    · exact le_abs.mpr (Or.inl (by linarith only [IntK.zero.add_one_le h j]))

lemma side_eq {d : Ribbon K} (hd : IntK d.count) {y} (hy : d.Center y) (ns : d.step ≠ 0) :
    side d y = Ribbon.side d y := by
  obtain ⟨i, hi, _, _, e⟩ := hy
  have l : IntK ((y - d.first) / d.step) := by
    rwa [e, add_sub_cancel_left, mul_div_cancel_right₀ _ ns]
  have g : IntK ((y - d.last) / d.step) := by
    rw [e, Ribbon.last, add_sub_add_left_eq_sub, ← sub_mul, mul_div_cancel_right₀ _ ns]
    exact hi.sub (hd.sub .one)
  simp only [side, mark_eq _ l ns, mark_eq _ g ns, Ribbon.side]
  split
  · simp
  · simp

def set (p : Pattern) (r : Thread K) (y : K) : K :=
  side r.ribbon y * p.ℓ * K.sqrt (0.98 / bend p.b y) / (p.start y r.k 3)

def raw (m : Porch) (a : Ann ℝ) (d : Dial ℝ) (l : ℝ) (v : Thread ℝ) (z : ℝ) : ℝ :=
  side v.ribbon z * l * Real.sqrt (0.98 / m.curvature a l z) /
    forward (m.metric a l ![0, 0, 0, z]) false (v.k * d.pi) 3

variable (h : p.Valid) (k : r.Good p) {y : K} (hy : r.ribbon.Center y)
include h k

lemma step_pos : 0 < r.ribbon.step :=
  (mul_pos (by norm_num) h.ℓ_pos).trans_le k.ribbon.spacing

include hy

lemma set_switch (x) :
    set p r y * up push x = Signals.switch p r y x := by
  rw [set, side_eq k.ribbon.count_int hy (step_pos h k).ne']
  rfl

variable [Locate]

lemma bend_price : ExactPrice 0 (bend p.b y) := by
  have d := (Locate.bend_ok h.regular).range (k.ribbon.pocket hy)
  zprice +sign [d.1, d.2]

variable [MeridianTheory]

lemma set_price : Price p.fee (set p r y) := by
  unfold set
  zprice [side_price r.ribbon y, h.length, bend_price h k hy, start_price h k y]

lemma set_reads {m : Porch} (hm : m.Valid)
    {a : Hy (Ann ℝ)} {d : Hy (Dial ℝ)} {l : Hy ℝ} {v : Hy (Thread ℝ)} {z : Hy ℝ}
    (ra : p.b.Link a) (rd : p.d.Renders d) (rl : Reads p.ℓ l) (rv : r.Renders v) (ry : Reads y z) :
    Reads (set p r y) (raw m a d l v z) := by
  have e := hm.renders h.regular ra rl h.length h.fee_pos (by price [budget h])
  have g : Reads (p.centerMetric y) (m.metric a l ![0, 0, 0, z]) :=
    e.metric (show High _ (0 : K) from High.zero) (by zread [ry])
  have t := (MeridianTheory.reads_forward g (close_center h y) false (rv.k.mul rd.pi)).apply 3
  have b := (scientific_reads 98 true 2).div (e.curvature.reads_univ ry)
    (bend_price h k hy).low.ne_zero
  have s := side_reads rv.ribbon ry (step_pos h k).ne'
  exact ((s.mul rl).mul b.sqrt).div t (start_price h k y).low.ne_zero

end PorchLight

/-! ## Ordering -/

open Spool

def fill (ray : RayRenderer) (porch : Porch)
    (a : Ann ℝ) (d : Dial ℝ) (l : ℝ) (v : Thread ℝ) (cam : Cam ℝ) : Shop ℝ :=
  let c z := ray.raw a d l z v.k
  { toThread := v, b := a, d := d, ℓ := l, cost := 0, buffer := 0, room := 0, pitch := 0, fee := 0
    cam := cam
    chord := c
    loom := fun z => loom (wrap a v (c z)) v (c z)
    hem := fun z => hem (wrap a v (c z)) (c z)
    set := PorchLight.raw porch a d l v
    circle := 2 * Real.pi }

def shop (p : Pattern) (r : Thread K) (cam : Cam K) (c : K → Chord K) (wire : K → Lines K) :
    Shop K where
  toThread := r
  b := p.b
  d := p.d
  ℓ := p.ℓ
  cost := p.cost
  buffer := p.buffer
  room := p.room
  pitch := p.pitch
  fee := p.fee
  cam := cam
  chord := c
  loom y := loom (wire y) r (c y)
  hem y := hem (wire y) (c y)
  set := PorchLight.set p r
  circle := 2 * K.pi

local instance : Nonempty (Chord K) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
local instance : Nonempty (Lines K) := ⟨⟨0, 0, 0, 0⟩⟩

lemma order [Locate] [MeridianTheory]
    {ray : RayRenderer} {porch : Porch} (hray : ray.Valid) (hporch : porch.Valid)
    (h : p.Valid) (k : r.Good p)
    {a : Hy (Ann ℝ)} {d : Hy (Dial ℝ)} {l : Hy ℝ} {v : Hy (Thread ℝ)}
    (ra : p.b.Link a) (rd : p.d.Renders d) (rl : Reads p.ℓ l) (rv : r.Renders v)
    {cam : Cam K} {raw : Hy (Cam ℝ)} {ρ : K → Hy ℝ}
    (hc : cam.Right r.ribbon.Center (2 * p.fee - p.buffer))
    (rc : cam.Render r.ribbon.Center raw ρ) :
    ∃ c wire, (shop p r cam c wire).Sound (fill ray porch a d l v raw) ρ := by
  have make y (hy : r.ribbon.Center y) :
      ∃ c : Chord K, c.Safe p y r.k ∧ c.Renders p y (ray.raw a d l (ρ y) v.k) := by
    obtain ⟨c, sc, rr⟩ := hray p h y r.k (k.ribbon.pocket hy) k.k
    exact ⟨c, sc, rr ra rd rl (rc.read hy) rv.k⟩
  choose! c sc rr using make
  choose! wire w rlom rhem using fun y hy => wound_exists h k (sc y hy) ra rv (rr y hy)
  refine ⟨c, wire, ?_⟩
  exact {
    ord := {
      pattern := h
      thread := k
      cam := hc
      safe := sc _
      period := fun {y} hy =>
        mesh (s := shop p r cam c wire) (y := y) h k (w _ hy) (bz_price (sc _ hy))
          (PorchLight.angles h k (sc _ hy)).1 rfl rfl
      switch := PorchLight.set_switch h k
      set := fun hy => PorchLight.set_price h k hy
      circle := rfl
      band := fun hu => PorchLight.band h hu.1
      det := PorchLight.det h }
    link := {
      thread := rv
      ann := ra
      ℓ := rl
      χ := rd.χ
      circle := circle_reads
      cam := rc
      ray := rr _
      loom := rlom _
      hem := rhem _
      set := fun hy => PorchLight.set_reads h k hy hporch ra rd rl rv (rc.read hy) } }

/-! ## Snap rendering

The raw sector supplies a particular representative of the center.
The representative is fixed for each center (and raw ribbon): scans
giving the same center agree eventually even as integer indices.
-/

def snap (r : Ribbon ℝ) (b : ℝ) : Cam ℝ :=
  ⟨b, fun x => (r.scan false 1 (4 * b) x).map (fun w => r.first + (w.1 : ℝ) * r.step)⟩

variable [Scanner]

lemma snap_render {r : Ribbon K} {d : Hy (Ribbon ℝ)} {B : K} {b : Hy ℝ}
    (hr : r.Renders d) (hc : IntK r.count) (gs : r.step ≠ 0)
    (rb : Reads B b) (pos : 0 < B) :
    ∃ ρ, (Cam.find B r.Center).Render r.Center (snap d b) ρ := by
  have ready y (hy : r.Center y) :
      ∃ z : Hy ℝ, Reads y z ∧ ∀ (j : K) (jj : Hy ℤ), y = r.first + j * r.step →
        Reads j (↑jj) → Ev (d.first + (jj : ℝ) * d.step = z) := by
    obtain ⟨i, ⟨ii, ri⟩, _, _, rfl⟩ := hy
    refine ⟨_, hr.first.add (ri.mul hr.step), fun j jj e rj => ?_⟩
    have a := (ri.eq_int_iff rj).mp (mul_right_cancel₀ gs (add_left_cancel e))
    filter_upwards [a] with _ h
    rw [h]
  choose! ρ rρ uq using ready
  refine ⟨ρ, rb, rρ _, fun {x v} rx => ?_⟩
  rcases Scanner.scan hr hc false Reads.one zero_lt_one ((Reads.ofNat 4).mul rb) rx with
    ⟨i, n, ii, nn, ri, rn, hi, dst, e⟩|⟨e, dst⟩
  · rw [Ribbon.loc, hi.zero rfl, zero_mul, add_zero] at dst
    have hy : r.Center (r.first + i * r.step) := ⟨_, hi.index, hi.nonneg, hi.lt, rfl⟩
    refine Or.inl ⟨_, hy, dst, ?_⟩
    filter_upwards [e, uq _ hy i _ rfl ri] with _ h g
    simp only [snap]
    rw [h, Option.map_some, g]
  · refine Or.inr ⟨?_, ?_⟩
    · rintro y ⟨i, hi, h0, hlt, rfl⟩
      have t : 4 * B ≤ _ := dst i 0 ⟨hi, .zero, h0, hlt, fun _ => rfl⟩
      rw [Ribbon.loc, zero_mul, add_zero] at t
      exact le_trans (show 3 * B ≤ 4 * B by linarith only [pos]) t
    · filter_upwards [e] with _ h
      simp only [snap]
      rw [h, Option.map_none]

def raw (ray : RayRenderer) (porch : Porch)
    (a : Ann ℝ) (d : Dial ℝ) (l : ℝ) (v : Thread ℝ) : Shop ℝ :=
  fill ray porch a d l v (snap v.ribbon (l ^ 2 / d.χ))

lemma procure [Locate] [MeridianTheory]
    {ray : RayRenderer} {porch : Porch} (hray : ray.Valid) (hporch : porch.Valid)
    (h : p.Valid) (k : r.Good p)
    {a : Hy (Ann ℝ)} {d : Hy (Dial ℝ)} {l : Hy ℝ} {v : Hy (Thread ℝ)}
    (ra : p.b.Link a) (rd : p.d.Renders d) (rl : Reads p.ℓ l) (rv : r.Renders v) :
    ∃ s : Shop K, ∃ ρ, s.pat = p ∧ s.toThread = r ∧ s.Sound (raw ray porch a d l v) ρ := by
  let B := p.ℓ ^ 2 / p.d.χ
  have pos : 0 < B := div_pos (pow_pos h.ℓ_pos 2) h.χ_pos
  have val : ExactPrice (2 * p.fee - p.buffer) B := by
    unfold B; zprice [h.length, h.χ]
  obtain ⟨ρ, rc⟩ := snap_render rv.ribbon k.ribbon.count_int (PorchLight.step_pos h k).ne'
    ((rl.pow 2).div rd.χ h.χ_pos.ne') pos
  have sep {y z} (hy : r.ribbon.Center y) (hz : r.ribbon.Center z) (d : |y - z| ≤ 8 * B) : y = z :=
    (Scanner.separate h k.ribbon hy hz (show Turn 0 by rw [Turn, zero_div]; exact .zero) (by
      rw [mul_zero, add_zero]
      exact d.trans_lt (lt_of_lt_of_le (by zprice +sign [val, h.length, h.ℓ_pos, budget h])
        k.ribbon.spacing))).1
  obtain ⟨c, wire, hs⟩ := order hray hporch h k ra rd rl rv (Cam.right_find pos val sep) rc
  exact ⟨_, _, rfl, rfl, hs⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Stubs
