module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Window calculations

Includes a compactly supported periodization argument for lifts + Hol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

noncomputable section
section

open ZoomCalc Ultra
open scoped FastInstances

namespace Glass

variable [Zoom] {P x y : K}

theorem tiny (h : High 0 x) : |x| ≤ 0.001 := by
  have t := h.mul_price (Price.ofNat 1000)
  rw [add_zero] at t
  have s := t.abs_lt ExactPrice.one.low
  norm_num [abs_mul] at s
  linarith

/-- Two integer offsets cannot be closer than one period. -/
theorem gap (h : 0 < P) {i j : K} (hi : IntK i) (hj : IntK j)
    (d : |i*P - j*P| < P) : i = j := by
  obtain ⟨d₁, d₂⟩ := abs_lt.mp d
  rcases lt_trichotomy i j with e|e|e
  · linarith [mul_le_mul_of_nonneg_right (hi.add_one_le hj e) h.le]
  · exact e
  · linarith [mul_le_mul_of_nonneg_right (hj.add_one_le hi e) h.le]

/-! ### Periodization -/

def wind (P : K) (f : K → K) (x : K) : K := f (remainder P x)

def Spot (P : K) (f : K → K) : Prop :=
  0 < P ∧ ∀ x, f x ≠ 0 → |x| ≤ P / 4

theorem slice_bound (h : 0 < P) {i : K}
    (l : i ≤ x / P + 1/2) (r : x / P + 1/2 ≤ i+1) : |x - i*P| ≤ P/2 := by
  replace l := (le_div_iff₀ h).mp (sub_le_iff_le_add.mpr l)
  replace r := (div_le_iff₀ h).mp (le_sub_iff_add_le.mpr r)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem slice (h : 0 < P) (x : K) :
    ∃ i, IntK i ∧ |x-i*P| ≤ P/2 ∧ remainder P x = x-i*P :=
  ⟨_, .floor _, slice_bound h (K.floor_le _) (K.lt_floor_add_one _).le, rfl⟩

variable {f : K → K}

theorem Spot.showAt (h : Spot P f) {i : K} (hi : IntK i) (d : |x - i*P| ≤ 2*P/3) :
    wind P f x = f (x-i*P) := by
  obtain ⟨j, hj, s, r⟩ := slice h.1 x
  rw [wind, r]
  by_cases ok : |i*P - j*P| < P
  · rw [gap h.1 hi hj ok]
  have g : P ≤ |x-i*P| + |x-j*P| := calc
    P ≤ |i*P - j*P| := not_lt.mp ok
    _ ≤ _ := by simpa only [abs_sub_comm (i*P) x] using abs_sub_le (i*P) x (j*P)
  have a : f (x-j*P) = 0 := by
    by_contra n
    linarith [h.1, h.2 _ n]
  have b : f (x-i*P) = 0 := by
    by_contra n
    linarith [h.1, h.2 _ n]
  exact a.trans b.symm

theorem Spot.period (h : Spot P f) (x : K) {i : K} (hi : IntK i) :
    wind P f (x+i*P) = wind P f x := by
  obtain ⟨j, hj, s, r⟩ := slice h.1 x
  have e : x+i*P - (i+j)*P = x-j*P := by ring
  rw [h.showAt (hi.add hj) (by rw [e]; linarith [h.1]), e, wind, r]

/-- Read a floor into the closed (rather than half-open) interval.
Cf. `IntK.exists_floor`. -/
theorem read_floor {x : Hy ℝ} {a : K} (hx : Reads a x) :
    ∃ i, IntK i ∧ i ≤ a ∧ a ≤ i+1 ∧ Reads i (↑⌊x⌋) := by
  have hm : Moderate ↑⌊x⌋ := by
    have : Moderate (x - ↑⌊x⌋) :=
      (Moderate.const 1).of_bound (.of_le
        (.of_forall (sub_nonneg.mpr (Int.floor_le _)))
        (.of_forall (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)))
    simpa only [sub_sub_cancel] using hx.moderate.sub this
  obtain ⟨i, hi⟩ := hm.exists_value
  exact ⟨i, ⟨_, hi⟩, hi.le hx (.of_forall (Int.floor_le _)),
    hx.le (hi.add .one) (.of_forall (Int.lt_floor_add_one _).le), hi⟩

theorem Spot.lifts (h : Spot P f) (hf : Lifts f) : Lifts (wind P f) := by
  obtain ⟨g, hg⟩ := hf
  let c : K := 1/2
  refine ⟨fun x => g (x - ↑⌊x / rep P + rep c⌋ * rep P), ?_⟩
  intro x _ y hy
  obtain ⟨i, hi, l, r, k⟩ := read_floor ((hy.div (.rep P) h.1.ne').add (.rep c))
  have bound := slice_bound h.1 l r
  rw [h.showAt hi (by linarith [h.1])]
  exact hg (Set.mem_univ _) (hy.sub (k.mul (.rep P)))

theorem Spot.hol (h : Spot P f) {p : ℝ} (hf : ∀ x, Hol f (disc p x))
    (wide : ∀ x : K, High p x → |x| ≤ P/6) (x : K) : Hol (wind P f) (disc p x) := by
  obtain ⟨i, hi, s, -⟩ := slice h.1 x
  apply ((hf (x-i*P)).comp (.sub .id (.const (i*P))) ?_).congr
  · intro y hy
    symm
    apply h.showAt hi
    linarith [abs_sub_le y x (i*P), wide _ hy]
  · intro y hy
    change High p ((y-i*P)-(x-i*P))
    rwa [sub_sub_sub_cancel_right]

/-! ### Bumps -/

theorem bump_mem (x : K) : smallBump x ∈ Set.Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem bump_one (h : |x| ≤ 1/4) : smallBump x = 1 := by
  apply K.smoothTransition.one_of_one_le
  linarith [sq_le_sq.mpr (h.trans (le_abs_self _))]

theorem bump_support (h : smallBump x ≠ 0) : |x| ≤ 2/5 := by
  by_contra! hx
  apply h
  apply K.smoothTransition.zero_of_nonpos
  have t : |(2:K)/5| ≤ |x| := by rw [abs_of_pos (by norm_num)]; exact hx.le
  linarith [sq_le_sq.mpr t]

theorem bump_lifts : Lifts smallBump :=
  ((LiftsOn.const _).sub ((LiftsOn.const _).mul (LiftsOn.id.pow 2))).smoothTransition

theorem bump_hol [ElemTheory] (x : K) : Hol smallBump (disc 0 x) := by
  by_cases h : |x| ≤ 1
  · have px : Price 0 x := Price.one.of_abs_le (h.trans (le_abs_self _))
    apply (hol_smoothTransition (2-16*x^2)).comp ((Hol.const 2).sub
      ((Hol.const 16).mul (Hol.id.pow 2)))
    intro y hy
    change High 0 (y-x) at hy
    change High 0 (_ - _)
    have py : Price 0 y := by simpa using hy.price.add px
    have t := (hy.mul_price (py.add px)).mul_price (Price.ofNat 16)
    rw [add_zero, add_zero] at t
    convert t.neg using 1
    ring
  · apply (Hol.const 0).congr
    intro y hy
    symm
    by_contra d
    apply h
    linarith [bump_support d, tiny hy, abs_sub_abs_le_abs_sub x y, abs_sub_comm x y]

def line (x : K) := x * smallBump x

theorem line_spot (hp : 3 ≤ P) : Spot P line := by
  refine ⟨by linarith, fun x h => ?_⟩
  linarith [bump_support (right_ne_zero_of_mul h)]

theorem price_line (x : K) : Price 0 (line x) := by
  by_cases h : smallBump x = 0
  · rw [line, h, mul_zero]
    exact .zero
  have px : Price 0 x :=
    Price.one.of_abs_le (by rw [abs_one]; linarith [bump_support h])
  have t := px.mul (Price.smoothTransition (2-16*x^2))
  rwa [add_zero] at t

/-! ### Spacing -/

variable {b : Ticks K}

theorem beats_pos (g : b.Good) : 0 < b.beats := by linarith [g.beats_ge]

theorem step_mem (g : b.Good) : b.step ∈ Set.Icc 3 4 := by
  rw [Ticks.step, g.period_eq, mul_left_comm, mul_div_cancel_left₀ _ (beats_pos g).ne']
  have t := K.real_strictMono (show 314/100 < Real.pi by linarith [Real.pi_gt_d2])
  have u := K.real_strictMono (show Real.pi < 315/100 by linarith [Real.pi_lt_d2])
  rw [map_div₀, map_ofNat, map_ofNat] at t u
  have lo : 314/100 < K.pi := t
  have hi : K.pi < 315/100 := u
  exact ⟨le_trans (by norm_num) (mul_le_mul g.lam_mem.1 lo.le
    (by norm_num) (by linarith [g.lam_mem.1])),
    (mul_le_mul g.lam_mem.2 hi.le (by linarith) (by norm_num)).trans (by norm_num)⟩

theorem beats_int (g : b.Good) : IntK b.beats := by
  simpa using g.beats_int.add g.beats_int

theorem step_beats (g : b.Good) : b.step * b.beats = b.period :=
  div_mul_cancel₀ _ (beats_pos g).ne'

theorem period_ge (g : b.Good) : 3 ≤ b.period := by
  rw [← step_beats g]
  exact le_trans (by norm_num)
    (mul_le_mul (step_mem g).1 g.beats_ge (by norm_num) (by linarith [(step_mem g).1]))

theorem center_period (g : b.Good) (j i : K) :
    b.center (j+i*b.beats) = b.center j + i*b.period := by
  rw [Ticks.center, Ticks.center, ← step_beats g]
  ring

variable {j j' q d d' e : K}

theorem ring : j ∈ b.ringZ ↔ IntK j ∧ j ∈ Set.Icc 0 (b.beats-1) :=
  mem_gridBoxZ_set_k

theorem wrap (g : b.Good) (hj : IntK j) :
    ∃ j' ∈ b.ringZ, ∃ i, IntK i ∧ j = j' + i*b.beats := by
  obtain ⟨i, hi, l, r⟩ := IntK.exists_floor (j/b.beats)
  replace l := (le_div_iff₀ (beats_pos g)).mp l
  replace r := (div_lt_iff₀ (beats_pos g)).mp r
  have k := hj.sub (hi.mul (beats_int g))
  exact ⟨_, ring.mpr ⟨k, sub_nonneg.mpr l,
    le_sub_iff_add_le.mpr (k.add_one_le (beats_int g) (by linarith))⟩, i, hi, by ring⟩

theorem near_mono (g : b.Good) (h : d ≤ d') : b.Near j d q → b.Near j d' q
  | ⟨i, hi, t⟩ => ⟨i, hi, t.trans (mul_le_mul_of_nonneg_right h g.pitch_pos.le)⟩

theorem near_period (j d q : K) {i : K} (hi : IntK i) :
    b.Near j d (q+i*b.period) ↔ b.Near j d q := by
  constructor
  · rintro ⟨k, hk, t⟩
    refine ⟨_, hk.sub hi, ?_⟩
    convert t using 2
    ring
  · rintro ⟨k, hk, t⟩
    refine ⟨_, hk.add hi, ?_⟩
    convert t using 2
    ring

theorem near_beats (g : b.Good) (j d q : K) {i : K} (hi : IntK i) :
    b.Near (j+i*b.beats) d q ↔ b.Near j d q := by
  rw [← near_period j d q hi.neg]
  simp only [Ticks.Near, center_period g, neg_mul,
    show q+ -(i*b.period)-b.center j = q-(b.center j + i*b.period) by ring]

theorem close (g : b.Good) (hj : IntK j) (hn : b.Near j d q) (h : d ≤ 1.5-e/2) :
    b.Close e q := by
  obtain ⟨i, hi, t⟩ := near_mono g h hn
  exact ⟨_, hj.add (hi.mul (beats_int g)), by rwa [center_period g, ← sub_sub]⟩

theorem close_iff (g : b.Good) (e q : K) :
    b.Close e q ↔ ∃ j ∈ b.ringZ, b.Near j (1.5-e/2) q := by
  constructor
  · rintro ⟨j, hj, t⟩
    obtain ⟨k, hk, i, hi, rfl⟩ := wrap g hj
    rw [center_period g, ← sub_sub] at t
    exact ⟨k, hk, i, hi, t⟩
  · rintro ⟨j, hj, t⟩
    exact close g (ring.mp hj).1 t le_rfl

theorem opal_stable_one (g : b.Good) (h : High 0 ((y-x)/b.pitch)) :
    b.Opal j d x → b.Opal j d y := by
  rintro ⟨δ, hδ, i, hi, t⟩
  refine ⟨_, hδ.add h.abs, i, hi, ?_⟩
  rw [← add_assoc, add_mul, abs_div, abs_of_pos g.pitch_pos, div_mul_cancel₀ _ g.pitch_pos.ne']
  rw [sub_sub] at t ⊢
  exact (abs_sub_le y x _).trans (by linarith)

theorem opal_near (g : b.Good) (h : d + 0.001 ≤ d') : b.Opal j d q → b.Near j d' q := by
  rintro ⟨δ, hδ, t⟩
  exact near_mono g (by linarith [(abs_le.mp (tiny hδ)).2]) t

theorem opal_radius (g : b.Good) (h : d ≤ 10) (a : b.Opal j d q) :
    ∃ i, IntK i ∧ |q-b.center (j+i*b.beats)| ≤ 1 := by
  obtain ⟨i, hi, t⟩ := opal_near g (show d+0.001 ≤ 11 by linarith) a
  exact ⟨i, hi, by rw [center_period g, ← sub_sub]; linarith [g.pitch_le]⟩

theorem opal_unique (g : b.Good) (h : d ≤ 10) (k : j ∈ b.ringZ) (k' : j' ∈ b.ringZ)
    (a : b.Opal j d q) (a' : b.Opal j' d q) : j = j' := by
  obtain ⟨hj, l, u⟩ := ring.mp k
  obtain ⟨hj', l', u'⟩ := ring.mp k'
  obtain ⟨i, hi, t⟩ := opal_radius g h a
  obtain ⟨i', hi', t'⟩ := opal_radius g h a'
  have p := (step_mem g).1
  have z : j+i*b.beats = j'+i'*b.beats := by
    apply gap (P := b.step) (by linarith) (hj.add (hi.mul (beats_int g)))
      (hj'.add (hi'.mul (beats_int g)))
    rw [Ticks.center, abs_le] at t t'
    apply abs_lt.mpr
    constructor <;> linarith only [p, t.1, t.2, t'.1, t'.2]
  have s : i = i' := by
    apply gap (beats_pos g) hi hi'
    apply abs_lt.mpr
    constructor <;> linarith only [z, l, u, l', u']
  subst i'
  exact add_right_cancel z

/-! ### The u phase -/

theorem u_step (g : b.Good) (q : K) {i : K} (hi : IntK i) :
    b.u (q+i*b.step) = b.u q := by
  change wind b.step line (_ - b.start) = _
  rw [add_sub_right_comm]
  exact (line_spot (step_mem g).1).period _ hi

theorem u_eq (g : b.Good) (hj : IntK j) (h : |q - b.center j| ≤ 1/4) :
    b.u q = q - b.center j := by
  change wind b.step line (q-b.start) = _
  have t := (step_mem g).1
  rw [Ticks.center, ← sub_sub] at h ⊢
  rw [(line_spot t).showAt hj (by linarith), line, bump_one h, mul_one]

theorem u_affine (g : b.Good) (he : -10 ≤ e) (h : b.Close e q)
    (x : K) (hx : x ∈ disc 0 q) : b.u x = b.u q + (x-q) := by
  obtain ⟨j, hj, t⟩ := h
  have p := mul_le_mul (show 1.5-e/2 ≤ 10 by linarith) g.pitch_le
    g.pitch_pos.le (by norm_num)
  rw [u_eq g hj (by linarith [abs_sub_le x q (b.center j), tiny hx]),
    u_eq g hj (by linarith)]
  ring

/-- Hol of a shifted periodic bump. -/
theorem Spot.shift (h : Spot P f) {p : ℝ} (hf : ∀ x, Hol f (disc p x))
    (wide : ∀ x : K, High p x → |x| ≤ P/6) (c x : K) :
    Hol (fun y => wind P f (y-c)) (disc p x) := by
  apply (h.hol hf wide (x-c)).comp (Hol.id.sub (.const _))
  intro y hy
  change High _ ((y-c)-(x-c))
  rwa [sub_sub_sub_cancel_right]

theorem u_hol [ElemTheory] (g : b.Good) (q : K) : Hol b.u (disc 0 q) := by
  have t := (step_mem g).1
  exact (line_spot t).shift (fun x => Hol.id.mul (bump_hol x))
    (fun x h => by linarith [tiny h]) b.start q

/-! ### Window bump -/

def glint (b : Ticks K) (x : K) := smallBump (x/b.pitch)

theorem glint_small (g : b.Good) (h : glint b x ≠ 0) :
    |x| ≤ 2/5*b.pitch := by
  have t := bump_support h
  rwa [abs_div, abs_of_pos g.pitch_pos, div_le_iff₀ g.pitch_pos] at t

theorem glint_spot (g : b.Good) : Spot b.period (glint b) := by
  have t := period_ge g
  exact ⟨by linarith, fun x h => by linarith [glint_small g h, g.pitch_le]⟩

theorem glint_lifts (b : Ticks K) : Lifts (glint b) := by
  simp only [div_eq_mul_inv, show glint b = fun x => smallBump (x/b.pitch) by rfl]
  exact (LiftsOn.id.mul (.const _)).post bump_lifts

theorem window_hol [ElemTheory] (g : b.Good) (j q : K) {p : ℝ} (hp : Low p b.pitch) :
    Hol (b.window j) (disc p q) := by
  refine (glint_spot g).shift ?_ ?_ (b.center j) _
  · intro x
    apply (bump_hol (x/b.pitch)).comp (f := fun y => y/b.pitch)
    · simp only [div_eq_mul_inv]
      exact Hol.id.mul (.const _)
    intro y hy
    change High p (y-x) at hy
    change High 0 (y/b.pitch-x/b.pitch)
    simpa only [sub_div, sub_self] using hy.div hp
  · intro x h
    have d := h.div hp
    rw [sub_self] at d
    have t := tiny d
    rw [abs_div, abs_of_pos g.pitch_pos, div_le_iff₀ g.pitch_pos] at t
    linarith [g.pitch_le, period_ge g]

theorem window_in (g : b.Good) : b.Near j (1/4) q → b.window j q = 1 := by
  rintro ⟨i, hi, t⟩
  change wind b.period (glint b) _ = _
  rw [(glint_spot g).showAt hi (by linarith [g.pitch_le, period_ge g])]
  apply bump_one
  rwa [abs_div, abs_of_pos g.pitch_pos, div_le_iff₀ g.pitch_pos]

theorem window_out (g : b.Good) (h : b.window j q ≠ 0) : b.Near j (2/5) q := by
  obtain ⟨i, hi, -, e⟩ := slice (glint_spot g).1 (q-b.center j)
  refine ⟨i, hi, ?_⟩
  rw [← e]
  exact glint_small g h

theorem window_center (g : b.Good) (j : K) {t : K} (h : |t| ≤ 100) :
    b.window j (b.center j + b.pitch*t) = smallBump t := by
  have hm : |b.pitch*t-0*b.period| ≤ 2*b.period/3 := by
    rw [zero_mul, sub_zero, abs_mul, abs_of_pos g.pitch_pos]
    exact (mul_le_mul g.pitch_le h (abs_nonneg _) (by norm_num)).trans
      (by linarith [period_ge g])
  change wind b.period (glint b) (_ - b.center j) = _
  rw [add_sub_cancel_left, (glint_spot g).showAt .zero hm, zero_mul, sub_zero, glint,
    mul_div_cancel_left₀ _ g.pitch_pos.ne']

theorem rules [ElemTheory] (g : b.Good) : b.Windows where
  period_pos := (glint_spot g).1
  beats_int := beats_int g
  step_mem := step_mem g
  step_beats := step_beats g
  center_period := center_period g
  ring := ring
  wrap := wrap g
  near_mono := near_mono g
  near_period := near_period
  near_beats := near_beats g
  close := close g
  close_iff := close_iff g
  opal h := ⟨0, .zero, by rwa [add_zero]⟩
  opal_stable _ _ _ _ h := ⟨opal_stable_one g (by simpa [← neg_div] using h.neg),
    opal_stable_one g h⟩
  opal_period j _ q _ hi := by simp only [Ticks.Opal, near_period j _ q hi]
  opal_near := opal_near g
  opal_mono h
    | ⟨δ, hδ, t⟩ => ⟨δ, hδ, near_mono g (by gcongr) t⟩
  opal_unique := opal_unique g
  u_price _ := price_line _
  u_lifts := (LiftsOn.id.sub (.const b.start)).post
    ((line_spot (step_mem g).1).lifts (LiftsOn.id.mul bump_lifts))
  u_hol := u_hol g
  u_step := u_step g
  u_period q _ hi := by
    rw [← step_beats g, mul_comm b.step, ← mul_assoc]
    exact u_step g q (hi.mul (beats_int g))
  u_eq := u_eq g
  u_affine := u_affine g
  window_mem _ _ := bump_mem _
  window_lifts := (LiftsOn.id.snd.sub ((LiftsOn.const b.start).add
      (LiftsOn.id.fst.mul (.const b.step)))).post ((glint_spot g).lifts (glint_lifts b))
  window_hol := window_hol g
  window_period j q _ hi := by
    change wind b.period (glint b) (_ - b.center j) = _
    rw [add_sub_right_comm]
    exact (glint_spot g).period _ hi
  window_in := window_in g
  window_out := window_out g
  window_center := window_center g

end Glass

theorem makeWindow [ElemTheory] : WindowTheory := ⟨Glass.rules⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Bell.makeWindow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell
