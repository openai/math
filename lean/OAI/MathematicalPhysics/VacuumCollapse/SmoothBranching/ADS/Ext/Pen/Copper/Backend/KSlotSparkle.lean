module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Copper.Backend.KSlotStock

/-!
# Operating the slot machine

Slot ingredients of `CopperTheory`; see `K.Slot.Tower` for setup,
`Stock` for supplies from the chart.

We can multiply waves by

* readings of the micro pattern,
* paired profiles, **shifted to sampled coordinates**,
* real payments (from combining all the high-frequency species),
* program factors from permitted pigments.

We can also get the seed wave started (`ignite`), apart from
hard representative and twist.

Grade and debt accounting is integral to these statements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Copper.Backend

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We work in one context throughout.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open DSL ZoomCalc ChirpPair Context

variable [Zoom] [Context]

open SlotAperture Stave

theorem mill (x : Point) : x.snap.mill = o.mill := sound.mill x.c

namespace Port
variable (p : Port) (i : Lane)

/-! ## Regions -/

abbrev badge (x : Point) : Badge := x.snap.badge p.e i x.sp

theorem laws (x : Point) : x.snap.SpotBadge r.key p.e i x.sp :=
  (spot x.c).badge _ _ _

def read (x : Point) : K := (lane i).read x.t

/-- Live slot; the region for hard waves. -/
def live : Set Point := {x | x.snap.live p.e i x.sp}

/-- A larger region; slope dummy is in the lane. -/
def pool : Set Point := {x | p.Face x ∧ |read i x| ≤ 4}

theorem pool_face : p.pool i ⊆ p.face := fun _ h => h.1

theorem live_face : p.live i ⊆ p.face := fun _ h => h.1

variable {p i} {x : Point}

theorem read_eq {v : K} (hv : |v| < 8) (ht : IntK (x.t - (lane i).time v)) :
    read i x = v := by
  obtain ⟨ha,hb⟩ := (lane_ok i).inner (show (lane i).time v ∈ _ from ⟨_,hv,rfl⟩)
  have e : x.t.floor = x.t - (lane i).time v := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (ht.le_floor_iff.mpr (sub_le_self _ ha.le))
    linarith only [ht.add_one_le (IntK.floor _) h, x.t.floor_le, hb]
  rw [read, Interval.read, e, sub_sub_cancel, Interval.time, add_sub_cancel_left]
  exact mul_div_cancel_left₀ v step_pos.ne'

theorem live_read (h : x ∈ p.live i) : |read i x| ≤ 2.5 := by
  have l := p.laws i x
  have k := l.on ((l.taper_one h.2).trans_ne one_ne_zero)
  suffices e : read i x = (p.badge i x).v from e.symm ▸ k.v
  refine read_eq (k.v.trans_lt (by norm_num)) ?_
  have ht := int_sub_cfrac (x.sp.t - Badge.center i)
  rw [k.v_eq, mul_comm, sub_sub] at ht
  exact ht

theorem live_pool : p.live i ⊆ p.pool i :=
  fun _ h => ⟨h.1, (live_read h).trans (by norm_num)⟩

theorem pool_read (h : x ∈ p.pool i) :
    trust (x.t - Badge.center i) = 1 ∧ read i x = (p.badge i x).v := by
  set y := x.t - x.t.floor - Badge.center i
  have e : y = read i x * Badge.step staff.lanes := (div_mul_cancel₀ _ step_pos.ne').symm
  have hy : |y| ≤ 0.43 := by
    rw [e, abs_mul, abs_of_pos step_pos]
    exact (mul_le_mul h.2 step_le step_pos.le (by norm_num)).trans (by norm_num)
  have cf : cfrac (x.t - Badge.center i) = y := by
    apply cfrac_eq' (hy.trans_lt (by norm_num))
    rw [show x.t - Badge.center i - y = x.t.floor by unfold y; abel]
    exact IntK.floor _
  rw [← cf] at hy
  refine ⟨trust_eq_one hy, ?_⟩
  change _ = trim (x.t - _) / _
  rw [trim_eq (hy.trans (by norm_num)), cf]; rfl

theorem Face.payment (h : p.Face x) (i) : x.snap.SpotPayment r.key p.e i x.sp :=
  (spot x.c).payment h.lit i

/-! ## Calling up a slot

The badge slope and lane reading agree in the pool. So to use
a multiplier there from a paired profile (or just a key),
it's enough to cushion it a little to get an actual slot waveform.
We run this mostly with a neutral debt, but crucially with nonzero
debt as well (e.g., `fires_charge`, `fires_angle`, `fires_leg`).
-/

variable (p i)
abbrev PairF := FieldOn β Double

theorem closed : p.req.Closed p.req.Paired := p.pair.closed

theorem pair_pre {d μ} {F G : PairF} (hd : d ∈ B.D)
    (hf : p.req.Paired 0 0 F) (hg : p.req.Paired d μ G) :
    p.req.Paired d μ (F*G) := by
  simpa only [zero_add] using p.closed.mul (by rw [zero_add]; exact hd) hf hg

def cushion (a b : K) : PairF := fun _ z => (cap 1 2 z.1.2 : KC) * cap a b z.2

theorem pair_cushion {a b : K} (h : Low 0 (b-a)) :
    p.req.Paired 0 0 (cushion a b) := by
  have c : UniformZ 0 (cap 1 2) := uniform_cap (Bright.milli (by norm_num)).low
  exact p.pair_pre zeroD
    (p.closed.atW zeroD (p.setup.shape (c.ofK.mono' p.setup.u_nonneg)))
    (p.closed.shape ((uniform_cap h).ofK.mono' p.setup.u_nonneg))

theorem cushion_small {a b : K} (h : a < b) {c z} (hn : cushion a b c z ≠ 0) :
    Price 0 z.1.2 ∧ |z.2| < b := by
  simp only [cushion, mul_ne_zero_iff, ne_eq, KC.ofK_eq_zero] at hn
  have j := lt_of_cap hn.1 (by norm_num)
  exact ⟨(by zprice [] : Price 0 (2 : K)).of_abs_le (j.le.trans (le_abs_self _)),
    lt_of_cap hn.2 h⟩

def cut (a b : K) (x : Point) : KC :=
  cushion a b x.1 (p.single x, read i x)

variable {p i}

theorem cut_one {a b} (h : a < b) (hx : p.Face x) (ht : |read i x| ≤ a) :
    p.cut i a b x = 1 := by
  simp only [cut, cushion]
  rw [cap_eq_one h ht, cap_eq_one (by norm_num) (p.slope_abs hx.lit), KC.ofK_one, mul_one]

variable {d : Deg} {μ : ℤ} {Y : PairF}

theorem wave_slot {a b} (h : Bright (b-a)) (hb : b ≤ 7) {k} (hk : k ∈ p.Keys i)
    (hd : d ∈ B.D) (hy : p.req.Paired d μ Y) :
    p.Wave d (k.weight - μ) (printAt fun x =>
      k.wave x.1 ((p.single x).1, read i x) *
        (p.cut i a b x * Y x.1 (p.single x, read i x))) := by
  have hp : p.cloud.q.Paired d μ (cushion a b * Y) := p.pair_pre hd (p.pair_cushion h.low) hy
  refine wave_affine (p.works.of_atom hd (.slot ⟨i,rfl⟩ (p.key_mem hk) hp ?_))
  have hab : a < b := sub_pos.mp h.pos
  refine ⟨fun _ _ he => (cushion_small hab (left_ne_zero_of_mul he)).1, 0, fun _ _ he => ?_⟩
  exact (cushion_small hab (left_ne_zero_of_mul he)).2.le.trans (hb.trans (by norm_num))

theorem fires_slot {k} (hk : k ∈ p.Keys i) (hy : p.req.Paired d μ Y) :
    p.Fires d (k.weight - μ) (p.pool i) (fun x =>
      k.wave x.1 ((p.single x).1, (p.badge i x).v) *
      Y x.1 (p.single x, (p.badge i x).v)) := by
  refine fires_of_degree fun hd => ?_
  have w := wave_slot (show Bright (6-4) from .milli (by norm_num)) (by norm_num) hk hd hy
  refine w.fires.congr fun x hx => ?_
  simp only [Point.see, printAt, ← (pool_read hx).2,
    cut_one (by norm_num : (4:K) < 6) hx.1 hx.2, one_mul]

theorem wave_zero_key (b z) : (0 : Freq).wave b z = 1 := by
  change KC.wave (0 + 0 * _) = 1
  rw [zero_mul, zero_add, KC.wave_zero]

theorem keys_zero (p : Port) (i) : 0 ∈ p.Keys i :=
  ⟨0,0,0,.zero,fun _ => .zero,p.key_zero i⟩

variable (i)

def sockets (p : Port) (i : Lane) (x : Point) : Double := (p.single x, (p.badge i x).v)

theorem fires_pair (hy : p.req.Paired d μ Y) :
    p.Fires d (-μ) (p.pool i) (fun x => Y x.1 (p.sockets i x)) := by
  have h := fires_slot (p.keys_zero i) hy
  simp only [show (0 : Freq).weight = 0 from rfl, zero_sub, wave_zero_key, one_mul] at h
  exact h

variable (p)

theorem pair_one : p.req.Paired 0 0 (fun _ _ => 1) :=
  p.closed.shape (.const 1)

theorem fires_key {k l} (hk : Modest k) (hl : ∀ j, Modest (l j)) (n) :
    p.Fires 0 n (p.pool i) (fun x =>
      (p.key i k l n).wave x.1 ((p.single x).1, (p.badge i x).v)) := by
  have h := fires_slot (show p.key i k l n ∈ p.Keys i from ⟨_,_,_,hk,hl,rfl⟩) p.pair_one
  simp only [sub_zero, mul_one] at h
  exact h

theorem wave_cut : p.Wave 0 0 (printAt (p.cut i 2.5 4)) := by
  have h := wave_slot (show Bright (4-2.5) from .milli (by norm_num)) (by norm_num)
    (p.keys_zero i) zeroD p.pair_one
  simp only [sub_zero, mul_one, wave_zero_key, one_mul] at h
  exact h

/-! ## Mesh frequencies and readings

We want fine-scale slot pattern readings as multipliers. E.g.,
in mesh coordinate `j`, the slot position is the trimmed fraction of

```
 y = knit j + (off j) * v₀
```

A key can see this with v in place of v₀. But the difference is
tiny, and we can get that difference as a multiplier because it's
itself encoded by a finer-scale key, using the trimmed fraction of
`slot * v`. So we get the frequencies in `y`, and recover the patterns
by Fourier synthesis. The extra angle is similar but has debt and a
rotation to remember.
-/

theorem glows_shape {χ : K → K} (h : UniformZ 0 χ) :
    p.Glows (p.pool i) (fun x => χ (p.badge i x).v) := by
  have f := fires_pair i (p.closed.shape (h.ofK.mono' p.setup.u_nonneg))
  rw [neg_zero] at f
  exact f

theorem glows_v : p.Glows (p.pool i) (fun x => (p.badge i x).v) :=
  p.glows_shape i .id

structure Micro (y : Point → K) : Prop where
  lifts (b) : Lifts (fun z => y (b,z))
  wave {k} : Modest k → p.Fires 0 0 (p.pool i) (fun x => KC.wave (k*y x))

namespace Micro
variable {p i} {y} (h : p.Micro i y)
include h

theorem glows_trim : p.Glows (p.pool i) (fun x => trim (y x)) :=
  periodic_glows h.lifts uniform_trim
    (fun _ _ hi => trim_int (by rw [add_sub_cancel_left]; exact cartInt_k.mp hi))
    (fun _ => h.wave)

theorem glows_trust : p.Glows (p.pool i) (fun x => trust (y x)) :=
  periodic_glows h.lifts uniform_trust
    (fun _ _ hi => trust_int (by rw [add_sub_cancel_left]; exact cartInt_k.mp hi))
    (fun _ => h.wave)

theorem glows_on_trim {χ : K → K} (hu : UniformZ 0 χ) :
    p.Glows (p.pool i) (fun x => χ (trim (y x))) :=
  periodic_glows (χ := fun t => χ (trim t)) h.lifts
    (hu.comp uniform_trim (fun x => (uniform_trim.hol x).mapsTo_disc (fun _ _ => price_trim _)))
    (fun _ _ hi => congrArg χ (trim_int (by rw [add_sub_cancel_left]; exact cartInt_k.mp hi)))
    (fun _ => h.wave)

end Micro

def spin (x : Point) : K := o.mill.slot * (p.badge i x).v

def y (j : Fin 3) (x : Point) : K :=
  (p.wing x.c).knit x.l j + o.mill.off j * (p.badge i x).v0

theorem lifts_v (b) : Lifts (fun z => (p.badge i (b,z)).v) :=
  LiftsOn.id.snd.post ((family b).lifts.v ..)

theorem micro_spin : p.Micro i (p.spin i) where
  lifts b := (LiftsOn.const _).mul (p.lifts_v i b)
  wave h :=
    (p.fires_key i (l := 0) h (fun _ => .zero) 0).congr fun _ _ => by
      simp [key, ChirpPair.Key.wave, spin, mul_assoc]

def Δv (x : Point) : K := (p.badge i x).v0 - (p.badge i x).v

theorem glows_Δv : p.Glows (p.pool i) (p.Δv i) := by
  refine (((p.micro_spin i).glows_trim.mul (.const o.mill.slot⁻¹)).neg).congr fun x _ => ?_
  let v := (p.badge i x).v
  change -(trim (o.mill.slot * v) * o.mill.slot⁻¹) =
    v - trim (x.snap.mill.slot * v) / x.snap.mill.slot - v
  rw [mill, div_eq_mul_inv, sub_right_comm, sub_self, zero_sub]

theorem glows_v0 : p.Glows (p.pool i) (fun x => (p.badge i x).v0) :=
  ((p.glows_Δv i).add (p.glows_v i)).congr fun _ _ => sub_add_cancel _ _

theorem fires_spin_shift {k} (hk : Modest k) {ω} (hp : Price (-fee 80000) ω) :
    p.Fires 0 0 (p.pool i) (fun x => KC.wave (k * ω * p.Δv i x)) :=
  ((Glows.const _).mul (p.glows_Δv i)).wave (show 0 < fee 99999 by penfee []) fun x _ =>
    ((hk.2.mul hp).mul (p.laws i x).v0_sub).mono (by penfee [])

theorem price_off (j) : Price (-fee 80000) (o.mill.off j) := by
  refine (badged.off j).price.mono ?_
  fin_cases j
  · exact le_rfl
  · change _ ≤ -fee 70000; penfee []
  · change _ ≤ -fee 60000; penfee []

theorem micro_y (j) : p.Micro i (p.y i j) where
  lifts b :=
    ((loom_easy.lifts.post (p.thread_uniform b).lifts).apply j).add <|
      (LiftsOn.const _).mul (LiftsOn.id.snd.post ((family b).lifts.v0 ..))
  wave {k} h := by
    have hl : ∀ n, Modest ((Pi.single j k : Fin 3 → K) n) := by
      intro n; rw [Pi.single_apply]; split; exact h; exact .zero
    refine ((p.fires_key i .zero hl 0).post (p.fires_spin_shift i h (price_off j))).congr ?_
    intro x _
    simp [key, ChirpPair.Key.wave, Pi.single_apply, ← KC.wave_add]
    congr 1
    change k * (p.wing x.c).knit x.l j + _ + _ = _
    unfold y Δv
    ring

/-- Extra angle including rotation. -/
def angle (x : Point) : K := (p.badge i x).psi + rotation i x.1

theorem fires_angle (n : ℤ) :
    p.Fires 0 n (p.pool i) (fun x => KC.wave (n * p.angle i x)) := by
  have hp : Price (-fee 80000) o.mill.ψ := badged.ψ.price.mono (by penfee [])
  refine ((p.fires_key i (l := 0) .zero (fun _ => .zero) n).post
    (p.fires_spin_shift i (.int n) hp)).congr fun x _ => ?_
  simp [key, ChirpPair.Key.wave, ← KC.wave_add, angle]
  congr 1
  rw [show (p.badge i x).psi = x.snap.mill.ψ * (p.badge i x).v0 from rfl, mill]
  unfold Δv
  ring

theorem badge_trust (x) :
    (p.badge i x).trust =
      trust (x.t - Badge.center i) * trust (p.spin i x) * ∏ j, trust (p.y i j x) := by
  unfold spin y
  rw [← mill x]
  rfl

theorem badge_r (x) :
    (p.badge i x).r = Fin.cons (trim (p.spin i x)) (fun j => trim (p.y i j x)) := by
  unfold spin y
  rw [← mill x]
  rfl

theorem Glows.prod {p : Port} {S} {ι : Type} {s : Finset ι} {f : Point → ι → K}
    (h : ∀ j ∈ s, p.Glows S (fun x => f x j)) :
    p.Glows S (fun x => ∏ j ∈ s, f x j) := by
  simp only [Glows, KC.ofK_prod]
  exact Fires.prod h

theorem glows_trust : p.Glows (p.pool i) (fun x => (p.badge i x).trust) := by
  simp only [badge_trust]
  exact (((Glows.const 1).congr (fun _ hx => (pool_read hx).1.symm)).mul
    (p.micro_spin i).glows_trust).mul (Glows.prod (fun j _ => (p.micro_y i j).glows_trust))

theorem glows_r (j) {χ : K → K} (h : UniformZ 0 χ) :
    p.Glows (p.pool i) (fun x => χ ((p.badge i x).r j)) := by
  simp only [badge_r]
  cases j using Fin.cases with
  | zero => exact (p.micro_spin i).glows_on_trim h
  | succ n => simp only [Fin.cons_succ]; exact (p.micro_y i n).glows_on_trim h

theorem glows_glow : p.Glows (p.pool i) (fun x => (p.badge i x).glow) := by
  have h : UniformZ 0 (cap 1.5 1.9) := uniform_cap (Bright.milli (by norm_num)).low
  have k : UniformZ 0 (cap 0.10 0.20) := uniform_cap (Bright.milli (by norm_num)).low
  unfold Badge.glow
  exact ((p.glows_trust i).mul (p.glows_shape i h)).mul (Glows.prod fun j _ => p.glows_r i j k)

/-- Sample displacement in launch. -/
def Δl (x : Point) : Launch K := (p.badge i x).l0 - x.l

theorem Δl_eq (x : Point) :
    p.Δl i x = - (clipMat x.snap.mill.clip ((p.wing x.c).mesh x.l)).mulVec
      (fun j => trim (p.y i j x)) := by
  unfold y
  rw [← mill x]
  unfold Δl
  rw [← zero_sub, ← sub_self x.l, sub_right_comm x.l]
  rfl

theorem glows_Δl (j) : p.Glows (p.pool i) (fun x => p.Δl i x j) := by
  have h : p.Glows (p.pool i) (fun x => ∑ k,
      ((p.wing x.c).mesh x.l)⁻¹ j k * trim (p.y i k x)) :=
    Glows.sum (fun k _ => ((p.mesh_inv_crops j k).glows.mono (p.pool_face i)).mul
      (p.micro_y i k).glows_trim)
  refine h.neg.congr fun x hx => ?_
  have e := (hx.1.payment i).mesh
  change clipMat x.snap.mill.clip ((p.wing x.c).mesh x.l) = _ at e
  rw [p.Δl_eq, e]
  rfl

/-! ## Starting wave

Make the aperture factor (`glow`) for a seed as an actual wave,
first using a cushion to locate it in the pool so we have access
to all the multipliers needed.
-/

def spark (x : Point) : KC :=
  ((p.wing x.c).fringe x.a : KC) * (stave x.c).glow p.e x.z x.l

def glow (x : Point) : KC := p.spark x * (p.badge i x).glow

theorem spark_face (h : p.spark x ≠ 0) : p.Face x := by
  simp only [spark, mul_ne_zero_iff, ne_eq, KC.ofK_eq_zero] at h
  exact (Stave.open_of_glow h.2).fringe h.1

theorem glow_live (h : p.glow i x ≠ 0) : x ∈ p.live i := by
  simp only [glow, mul_ne_zero_iff, ne_eq, KC.ofK_eq_zero] at h
  exact ⟨p.spark_face h.1, (p.laws i x).glow_ok h.2⟩

theorem Wave.mul_zero {p : Port} {f g} (h : p.Wave d μ f) (k : p.Wave 0 0 g) (hd : d ∈ B.D) :
    p.Wave d μ (f*g) :=
  k.fires.run (S := Set.univ) h (fun _ _ => trivial) hd

theorem Wave.congr {p : Port} {f g} (h : p.Wave d μ f) (e : ∀ x : Point, x.see f = x.see g) :
    p.Wave d μ g := via_point e ▸ h

theorem wave_glow : p.Wave 0 0 (printAt (p.glow i)) := by
  have s : p.Wave 0 0 (printAt p.spark) :=
    (p.ret_fringe.wave zeroD).mul_zero (p.ret_glow.wave zeroD) zeroD
  have k := (p.wave_cut i).mul_zero s zeroD
  refine ((p.glows_glow i).fires.run k ?_ zeroD).congr ?_
  · intro x hx
    change p.cut i 2.5 4 x * p.spark x ≠ 0 at hx
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hx
    unfold cut at a
    exact ⟨p.spark_face b, (cushion_small (by norm_num) a).2.le⟩
  · intro x
    change p.cut i 2.5 4 x * p.spark x * _ = p.glow i x
    rw [mul_assoc]
    change _ * p.glow i x = _
    by_cases hx : p.glow i x = 0
    · rw [hx, mul_zero]
    · have hl := p.glow_live i hx
      rw [cut_one (by norm_num) hl.1 (live_read hl), one_mul]

/-! ## Tiny displacements

For a paired profile we can read with a tiny displacement in
offset / launch / dummy slope which itself glows. This is crucial:
the micro weave causing the displacement needn't itself be of
reasonable width for the pairing.

Really we control increments if the *derivatives* are paired.
We'll use this also to make the offset displacement itself.
-/

abbrev Tweaks := K × Launch K × K

def tweak : Tweaks →ₗ[K] Double where
  toFun v := (((0,0,v.1,v.2.1),0),v.2.2)
  map_add' := by intros; simp
  map_smul' := by intros; simp

theorem tweak_price {c v} (h : Price c v) : Price c (tweak v) :=
  .pair (.pair (.pair .zero (.pair .zero (h.fst.pair h.snd.fst))) .zero) h.snd.snd

theorem tweak_dirs (u) : (tweak u).1.1 ∈ p.req.dirs := ⟨rfl, rfl⟩

abbrev radius := fee 1000 + 2 * fee 300

structure Swing (V : Point → Tweaks) : Prop where
  lifts (b) : Lifts (fun z => V (b,z))
  price (x : Point) : x ∈ p.pool i → Price (fee 44999) (V x)
  glows (j) : p.Glows (p.pool i) (fun x => Cart.coord (V x) j)

structure Reactive (d : Deg) (μ : ℤ) (Y : PairF) : Prop where
  good : Hull.Good Y
  hol (x : Point) : x ∈ p.pool i → Hol (Y x.1) (disc radius (p.sockets i x))
  dif (u) : p.req.Paired d μ (fun b z => difZ (Y b) z (tweak u))

theorem sockets_lifts (b) : Lifts (fun z => p.sockets i (b,z)) :=
  (p.bend_uniform b).lifts.fst.pair (p.lifts_v i b)

theorem reactive (hd : d ∈ B.D) (hy : p.req.Paired d μ Y) : p.Reactive i d μ Y where
  good := (p.closed.stable hd).good hy
  hol x hx := p.pair.hol hd hy _ _ (p.slope_price hx.1.lit) (p.laws i x).v_price
  dif u := p.closed.dif hd hy (p.tweak_dirs u)

theorem iter_pair (hd : d ∈ B.D) (hy : p.req.Paired d μ Y) {n} (v : Fin n → Tweaks) :
    p.req.Paired d μ (fun b z => iterZ n (Y b) z (fun k => tweak (v k))) := by
  induction n with
  | zero => simp only [iterZ_zero]; exact hy
  | succ n ih =>
    simp only [iterZ_succ]
    exact p.closed.dif hd (ih (fun k => v k.succ)) (p.tweak_dirs _)

variable {p i} {V : Point → Tweaks}

def shoot (f : Double → KC) (z : Double) (a : KC) (v : Tweaks) : KC :=
  a * (f (z + tweak v) - f z)

theorem shoot_hol {f : Double → KC} {z a} (h : a ≠ 0 → Hol f (disc radius z)) :
    Hol (shoot f z a) (disc radius 0) := by
  unfold shoot
  by_cases ha : a = 0
  · simp only [ha, zero_mul]; exact .const 0
  refine (Hol.const a).mul (((h ha).comp ((Hol.const z).add (Hol.id.linear tweak)) ?_).sub
    (.const _))
  intro v hv
  rw [mem_disc, add_sub_cancel_left]
  rw [mem_disc, sub_zero] at hv
  obtain ⟨q,hq,hv⟩ := hv
  exact (tweak_price hv).high hq

theorem iter_shoot {f : Double → KC} {z a} (h : a ≠ 0 → Hol f (disc radius z))
    {n} (v : Fin (n+1) → Tweaks) :
    iterZ _ (shoot f z a) 0 v = a * iterZ _ f z (fun k => tweak (v k)) := by
  by_cases ha : a = 0
  · unfold shoot; simp only [ha, zero_mul, iterZ_const_zero]
  let g (y) := a * (f y - f z)
  have hf : HolAt f z := ⟨_, h ha⟩
  rw [show shoot f z a = fun u => g (z + tweak u) from rfl]
  rw [iterZ_change (P := fun u => z + tweak u) (w := fun k => tweak (v k))
    (fun _ _ _ => by rw [map_add, map_smul, add_assoc]), map_zero, add_zero]
  have hc : HolAt (fun _ => f z) z := .const _
  refine ((hf.sub hc).iterZ_linear (LinearMap.mul K KC a) _ _).trans ?_
  rw [hf.iterZ_sub hc, iterZ_const_succ, sub_zero]
  rfl

theorem Reactive.fires (hy : p.Reactive i d μ Y) (hv : p.Swing i V) :
    p.Fires d (-μ) (p.pool i) (fun x =>
      Y x.1 (p.sockets i x + tweak (V x)) - Y x.1 (p.sockets i x)) := by
  constructor
  intro d' μ' f hf hl hd
  -- Multiply the wave by an increment, with displacement parameter.
  let F (b z) := shoot (Y b) (p.sockets i (b,z)) (f b z)
  have hyh (b z) : f b z ≠ 0 → Hol (Y b) (disc radius (p.sockets i (b,z))) :=
    fun ne => hy.hol _ (hl (b,z) ne)
  have hh (b z) : Hol (F b z) (disc radius 0) := shoot_hol (hyh b z)
  -- We have ample radius: to have a wave for this particular
  -- displacement, it's enough to have the Taylor terms.
  refine Wave.congr ((p.wave_stable _ _).taylor_shift (F := F)
    (u := fun _ _ => 0) (v := fun b z => V (b,z)) (h := -fee 2000) (by penfee [])
    (fun b z => ⟨_, hh b z⟩) ?_ ?_ ?_) (fun x => by simp only [Point.see, zero_add]; rfl)
  · intro b
    have hs : Lifts (fun z : Cell × K => p.sockets i (b,z.1)) :=
      LiftsOn.id.fst.post (p.sockets_lifts i b)
    have ht : Lifts (fun z : Cell × K => 0 + z.2 • V (b,z.1)) :=
      (LiftsOn.const _).add (LiftsOn.id.snd.smul (LiftsOn.id.fst.post (hv.lifts b)))
    exact (LiftsOn.id.fst.post (hf.good b)).mul
      (((hs.add (ht.linear tweak)).post (hy.good b)).sub (hs.post (hy.good b)))
  · intro b z
    by_cases hz : f b z = 0
    · simp only [F, shoot, hz, zero_mul]; exact .const _
    simp only [zero_add]
    refine (hh b z).comp (Hol.id.smul (.const _)) ?_
    intro t ht
    rw [mem_disc, sub_zero] at ht ⊢
    exact (ht.price.smul (hv.price _ (hl (b,z) hz))).high (by unfold radius; penfee [])
  · intro n j
    cases n with
    | zero =>
      simp only [iterZ_zero, F, shoot, map_zero, add_zero, sub_self, mul_zero, zero_mul]
      exact (p.wave_stable _ _).zero
    | succ n =>
      -- Positive-order term: differentiated profile is paired;
      -- its reading fires; also the displacement monomial glows.
      let v k := Cart.unit (j k)
      have it : p.req.Paired d μ (fun b z => iterZ _ (Y b) z (fun k => tweak (v k))) := by
        simp only [iterZ_succ']
        exact p.iter_pair (down.mem hd le_add_self) (hy.dif _) (fun k => v k.castSucc)
      have prod : p.Fires 0 0 (p.pool i)
          (fun x => ∏ k, (Cart.coord (V x) (j k) : KC)) :=
        Fires.prod fun k _ => (hv.glows (j k)).fires
      refine (((fires_pair i it).post prod).apply hf hl hd).congr fun x => ?_
      simp only [Point.see, F, iter_shoot (hyh x.1 x.2), mul_assoc]
      rfl

theorem fires_shift (hy : p.req.Paired d μ Y) (hv : p.Swing i V) :
    p.Fires d (-μ) (p.pool i) (fun x => Y x.1 (p.sockets i x + tweak (V x))) :=
  fires_of_degree fun hd =>
    (((p.reactive i hd hy).fires hv).add (fires_pair i hy)).congr fun _ _ => sub_add_cancel _ _

/-! ## Sampling -/

variable (p i)

def Δz (x : Point) : K := (p.badge i x).z0 - x.z

theorem swing {z : Point → K} (hl : ∀ b, Lifts (fun y => z (b,y)))
    (hp : ∀ x ∈ p.pool i, Price (fee 44999) (z x)) (hg : p.Glows (p.pool i) z) :
    p.Swing i (fun x => (z x, p.Δl i x, p.Δv i x)) where
  lifts b := (hl b).pair <|
    ((LiftsOn.id.snd.post ((family b).lifts.l0 ..)).sub loom_easy.snd.snd.snd.lifts).pair
      ((LiftsOn.id.snd.post ((family b).lifts.v0 ..)).sub (p.lifts_v i b))
  price x hx := (hp x hx).pair <|
    (hx.1.payment i).l0_sub.pair ((p.laws i x).v0_sub.mono (by penfee []))
  glows j := by
    rcases j with _ | (⟨j,_⟩ | _)
    · exact hg
    · exact p.glows_Δl i j
    · exact p.glows_Δv i

theorem reactive_theta :
    p.Reactive i 0 0 (fun b z => (p.wing (b,z.1.1.2.1)).theta z.1.1.2.2.2) := by
  have h (b) : UniformZ radius
      (fun z : Double => ((p.wing (b,z.1.1.2.1)).theta z.1.1.2.2.2 : KC)) := by
    have he : Easy (fun z : Double => (z.1.1.2.1,z.1.1.2.2.2)) :=
      easyId.fst.fst.snd.fst.pair easyId.fst.fst.snd.snd.snd
    exact (he.pre (p.wing_qual b).theta.ofK).mono' (by unfold radius; penfee [badged.b])
  refine ⟨fun b => (h b).lifts, fun x _ => (h x.1).hol _, fun u => ?_⟩
  refine Eq.mpr (congrArg (p.req.Paired 0 0) ?_) (p.closed.atW zeroD (p.ret_theta u.2.1))
  funext b z
  let c := (b,z.1.1.2.1)
  have hh := (p.wing_rich c).smooth.theta.holAt z.1.1.2.2.2
  refine (((hh.hasDifZ u.2.1).linear (Algebra.linearMap K KC)).congr_line ?_).difZ
  exact Filter.Eventually.of_forall fun s => by
    change _ = ((p.wing (b,z.1.1.2.1 + s • 0)).theta _ : KC)
    rw [smul_zero, add_zero]
    rfl

theorem glows_Δz : p.Glows (p.pool i) (p.Δz i) := by
  have h := (p.reactive_theta i).fires (p.swing i (z := fun _ => 0)
    (fun _ => .const 0) (fun _ _ => .zero) (.const 0))
  rw [neg_zero] at h
  refine h.congr fun x _ => ?_
  let w := p.wing x.c
  let l₀ := (p.badge i x).l0
  change ((p.wing (x.1,x.c.2+0)).theta (x.l + (l₀ - x.l)) : KC) - w.theta x.l =
    ((x.z + (w.theta l₀ - w.theta x.l) - x.z : K) : KC)
  rw [add_zero, add_sub_cancel, add_sub_cancel_left, KC.ofK_sub]
  rfl

/-- Sampled sockets: the real slope stays frozen. -/
def samples (x : Point) : Double :=
  let b := p.badge i x
  (((x.θ,x.c.2,b.z0,b.l0),(p.single x).2),b.v0)

theorem fires_samples (hy : p.req.Paired d μ Y) :
    p.Fires d (-μ) (p.pool i) (fun x => Y x.1 (p.samples i x)) := by
  have hl (b) : Lifts (fun z => p.Δz i (b,z)) :=
    (LiftsOn.id.snd.post ((family b).lifts.z0 ..)).sub loom_easy.snd.snd.fst.lifts
  have swing := p.swing i hl (fun x hx => (hx.1.payment i).z0_sub) (p.glows_Δz i)
  refine (fires_shift hy swing).congr fun x _ => congrArg (Y x.1) ?_
  change (((x.θ+0,x.c.2+0,x.z + p.Δz i x,x.l + p.Δl i x),(p.single x).2+0),
    (p.badge i x).v + p.Δv i x) = _
  simp only [Δz, Δl, Δv, add_zero, add_sub_cancel, samples]

/-! ## Real payment -/

/-- Retarded launch data read at the sample. -/
theorem glows_at_l0 {f : Case → Launch K → K}
    (h : p.Ret 0 (fun c _ _ a => f c a.1)) :
    p.Glows (p.pool i) (fun x => f x.c (p.badge i x).l0) := by
  have h := p.fires_samples i (p.closed.atW zeroD h)
  rw [neg_zero] at h
  exact h

abbrev mix (x : Point) := x.snap.mix p.e i x.sp

theorem glows_mix (j k) : p.Glows (p.pool i) (fun x => p.mix i x j k) := by
  have hp : p.Glows (p.pool i) (fun x => (p.wing x.c).p (p.badge i x).l0 j k) :=
    p.glows_at_l0 i (f := fun c l => (p.wing c).p l j k) (p.ret_p j k)
  have hq := p.glows_at_l0 i (f := fun c l => (p.wing c).q l j k) (p.ret_q j k)
  refine (((Glows.const o.mill.B).mul (hp.sub ((p.glows_v0 i).mul hq))).add
    (.const ((o.mill.paint i).D j k))).congr fun x _ => ?_
  rw [← mill x]
  rfl

theorem Glows.contract {p : Port} {S} {f g : Point → Mat K}
    (h : ∀ j k, p.Glows S (fun x => f x j k))
    (l : ∀ j k, p.Glows S (fun x => g x j k)) :
    p.Glows S (fun x => contract (f x) (g x)) := by
  unfold Pen.contract
  exact Glows.sum fun j _ => Glows.sum fun k _ => (h j k).mul (l j k)

theorem glows_weights (j) :
    p.Glows (p.pool i) (fun x => x.snap.weights p.e i x.sp j) := by
  let m := o.mill.paint i
  refine ((Glows.const (m.wt j)).add ((Glows.contract (f := fun _ => m.solve j)
    (fun _ _ => .const _) (p.glows_mix i)).mul (.const o.mill.n⁻¹))).congr fun x _ => ?_
  dsimp only [m, Snap.weights]
  rw [mill, div_eq_mul_inv]
  rfl

theorem glows_at_single {f : β → Single → K}
    (h : p.req.Ret 0 (fun b z => f b z)) :
    p.Glows (p.pool i) (fun x => f x.1 (p.single x)) := by
  have h := fires_pair i (p.closed.atW zeroD h)
  rw [neg_zero] at h
  exact h

/-- The simple payment phase. -/
def charge (x : Point) : K := o.mill.B * p.req.P x.1 (p.sockets i x)

theorem glows_charge : p.Glows (p.pool i) (p.charge i) :=
  have w := p.glows_at_single i (f := fun _ z => z.2) (p.setup.shape UniformZ.id.ofK)
  have g := p.glows_at_single i p.setup.ret_g
  have l := p.glows_at_single i p.setup.ret_L
  (Glows.const _).mul (((w.sub (p.glows_v i)).mul g).sub l)

theorem fires_charge (hp : ¬o.noPay) (n : ℤ) :
    p.Fires 0 (-n) (p.pool i) (fun x => KC.phase (n * p.charge i x)) :=
  (fires_pair i (p.closed.payment n hp)).congr fun _ _ => congrArg KC.phase (mul_assoc ..)

/-- The actual soft phase in payment. -/
def fare (x : Point) : K := contract ((p.wing x.c).w x.z x.a) (p.mix i x)

theorem glows_fare : p.Glows (p.pool i) (p.fare i) :=
  Glows.contract (fun j k => (p.w_crops j k).glows.mono (p.pool_face i)) (p.glows_mix i)

theorem Face.rates {p : Port} (h : p.Face x) : x.snap.SpotRates r.key p.e i x.sp :=
  (spot x.c).rates h.lit ((rich x.c).face_port h).2.2 i

theorem fare_price (h : p.Face x) : Price (fee 149) (p.fare i x - p.charge i x) := by
  let back := (p.wing x.c).w 0 x.a
  let rem := contract back (o.mill.paint i).D
  have pose := h.info.posed
  have wb : Price (-o.gear.b) back := by
    have w := pose.w.sub (pose.w_small.mono (by penfee [badged.pitch]))
    rw [sub_sub_cancel] at w; exact w
  have rp : Price (fee 149) rem :=
    (price_contract wb (badged.D i)).mono (by penfee [badged.b])
  have e : Price (fee 19999) (p.fare i x - (p.charge i x + rem)) := by
    have k := (Face.rates i h).approximate
    rw [mill] at k
    exact k
  rw [← sub_sub] at e
  simpa only [sub_add_cancel] using (e.mono (by penfee [])).add rp

/-- Correct the nominal payment charge; this is a tiny phase change. -/
theorem fires_fare (hp : ¬o.noPay) (n : ℤ) :
    p.Fires 0 (-n) (p.pool i) (fun x => KC.phase (n * p.fare i x)) := by
  have h := (Glows.const (n : K)).mul ((p.glows_fare i).sub (p.glows_charge i))
  have k := h.phase (show 0 < fee 149 by penfee []) fun x hx =>
    ((Price.intCast n).mul (p.fare_price i hx.1)).mono (zero_add _).ge
  refine ((p.fires_charge i hp n).post k).congr fun x _ => ?_
  rw [← KC.phase_add, mul_sub, add_sub_cancel]

/-! ## Pigment permission

A solo drive uses an ink factor from right here, available in
the one-point grammar. Transaction pigment enters with

    (angle factor) × (Legendre factor × ink at sample).

The second part uses `program` then the shift lemma. The resulting
debt matches with that of the angle factor, for neutrality.
In no-payment mode the ink here vanishes.
-/

abbrev Jar := Pigment t β ρ
abbrev Permit := r.Permitted o B.D

/-- One ink factor in patch coordinates (before sampling). -/
def stain (j : Bool) (P : Jar) : Panel :=
  fun c θ z a =>
    let C := (p.wing c).chart
    flare 1 (C.light a) * P c θ i p.e j (z,C.pos a)

variable (j : Bool) {P : Jar}

theorem stain_ret (hp : Permit P) (hd : r.mark i j ∈ B.D) :
    p.Ret (r.mark i j) (p.stain i j P) := by
  refine p.ret_supported hd ?_ ?_ ?_ ?_
  · intro z n
    let f : Sheets := fun b x => flare 1 ((p.wing (b,x.2.1)).chart.pad x.2.2)
    have a : p.G 0 f := p.access.marked 1
    have g := booked p.q hd (hp.booked i p.e j hd z)
    refine ⟨_, p.good.coeff_mul hd a g, fun b θ v y hy => ?_⟩
    have v' : Visible ((p.wing (b,v)).chart.light y) := ⟨n,hy⟩
    exact congrArg (fun l => flare 1 l * _) ((p.wing_rich _).chart.pad_at v'.pos).symm
  · intro b
    exact ((LiftsOn.id.snd.snd.post (p.wing_qual b).chart.light.lifts).post
      (flare_uniform 1).lifts).mul <|
      (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
        (LiftsOn.id.snd.snd.post (p.vision.chart b).embark.lifts))).post
          (hp.legible.lifts i p.e j b)
  · intro c θ z y hy
    exact visible_iff.mp ⟨1,left_ne_zero_of_mul hy⟩
  · intro c θ z y _
    let x := (θ,c.2,(p.wing c).chart.pos y)
    exact (Hol.const _).mul <| (hp.legible.hol i p.e j c.1 z x).comp
      (Hol.id.pair (.const x)) (fun _ h => ⟨disc_anti p.base_le h, mem_disc_self⟩)

theorem stain_program (hp : Permit P) (hd : r.mark i j ∈ B.D) (hs : staff.solo i = false) :
    p.req.Program (r.mark i j) (p.unpack (p.stain i j P)) := by
  refine ⟨p.stain_ret i j hp hd, or_iff_not_imp_left.mpr fun hx side => ?_⟩
  refine ⟨p.pal.fence side 2, ⟨2,rfl⟩, ?_⟩
  rintro b ⟨⟨θ,v,z,l⟩,y⟩ hz
  let w := p.wing (b,v)
  let a := w.warp.unbend (l,y)
  change flare 1 (w.chart.light a) * P (b,v) θ i p.e j (z,w.chart.pos a) ≠ 0 at hz
  obtain ⟨hne,ink⟩ := mul_ne_zero_iff.mp hz
  have h := hp.guards i p.e j hd hs hx (b,v) θ z a hne ink
  have e : w.warp.limit side (l,y) = 1 := by
    rw [← show w.warp.bend a = (l,y) from (p.wing_rich _).warp.bend_unbend _]
    cases side; exact h.1; exact h.2
  change flare (1+1) (w.chart.light a) * flare 2 (w.warp.limit side (l,y)) = 1
  rw [flare_next hne, e, one_mul, flare_one (by norm_num)]

abbrev glyph (x : Point) := x.snap.record p.e i x.sp
abbrev fog (x : Point) := r.veil x.c x.θ

theorem glyph_angle (x) : (fog x).angle i (p.glyph i x).psi = p.angle i x :=
  congrArg (fun f => (p.glyph i x).psi + f (staff.batch i).2) (veiled.ψ x.1 x.c.2 x.θ 0 0)

abbrev dye (P : Jar) (x : Point) : KC :=
  (p.glyph i x).flare * P x.c x.θ i p.e j (p.glyph i x).take

theorem dye_eq (x) :
    let a := x.snap.sample p.e i x.sp
    p.dye i j P x = p.stain i j P x.c x.θ a.1 a.2 := by
  simp only [dye, glyph, Snap.record, stain, flare, KC.ofK_re]
  rfl

theorem fires_dye (hp : Permit P) (hs : staff.solo i = true) :
    p.Fires (r.mark i j) 0 (p.pool i) (p.dye i j P) := by
  refine fires_of_degree fun hd => (p.stain_ret i j hp hd).fires.congr fun x _ => ?_
  rw [dye_eq, Snap.sample]
  simp only [hs, ↓reduceIte]; rfl

theorem fires_leg (hp : Permit P) (hs : staff.solo i = false) :
    p.Fires (r.mark i j) (sign j) (p.pool i) (fun x =>
      KC.phase (sign j * (p.glyph i x).leg) * p.dye i j P x) := by
  refine fires_of_degree fun hd => ?_
  by_cases dry : o.noPay
  · refine Fires.zero.congr fun x _ => ?_
    rw [dye, hp.dry i p.e j hd hs dry, Pi.zero_apply, mul_zero, mul_zero]
  have h := p.fires_samples i (p.closed.program hd (show p.req.pay from dry)
    (by cases j <;> decide : -sign j ≠ 0) (p.stain_program i j hp hd hs))
  rw [neg_neg] at h
  refine h.congr fun x _ => congrArg₂ (· * ·) (congrArg KC.phase ?_) ?_
  · let L := (p.wing x.c).leg ((p.badge i x).l0, (p.badge i x).v0)
    change -((-sign j : ℤ) : K) * o.mill.B * L = _ * (x.snap.mill.B * L)
    rw [Int.cast_neg, neg_neg, mul_assoc, mill]
  · rw [dye_eq, Snap.sample]
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem fires_mark (hp : Permit P) (hs : staff.solo i = false) :
    p.Fires (r.mark i j) 0 (p.pool i) (fun x =>
      (p.glyph i x).mark (fog x) i p.e (P x.c x.θ) j) := by
  have h := (p.fires_leg i j hp hs).mul (p.fires_angle i (-sign j))
  rw [add_zero, add_neg_cancel] at h
  refine ((Fires.const (sign j)).pre h).congr fun x _ => ?_
  rw [Glyph.mark, glyph_angle, dye, Int.cast_neg]
  ac_rfl

/-! ## Ignition

After leaving out the hard representative and the twist, we can
make the seed as a wave, with debt from the extra-angle dial.
-/

abbrev PenNib := Nib staff
variable (n : PenNib)

theorem fires_spot (he : n.wing = p.e) (hp : Permit P) (s : Bool) :
    p.Fires (r.mark n.lane s) 0 (p.pool n.lane) (fun x =>
      (p.glyph n.lane x).spot (fog x) n (P x.c x.θ) s) := by
  simp only [Glyph.spot, Nib.solo, he]
  cases hs : staff.solo n.lane with
  | true =>
    simp only [↓reduceIte]
    exact p.fires_dye _ _ hp hs
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (Fires.const _).pre (p.fires_mark _ _ hp hs)

theorem Fires.product {p : Port} {S} {ι : Type} {s : Finset ι}
    {f : Point → ι → KC} {d : ι → Deg}
    (h : ∀ j ∈ s, p.Fires (d j) 0 S (fun x => f x j)) :
    p.Fires (∑ j ∈ s, d j) 0 S (fun x => ∏ j ∈ s, f x j) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact const 1
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable (jobs : Bool → ℕ)

abbrev extra (P : Jar) (x : Point) : KC :=
  (p.glyph n.lane x).extra (fog x) n (P x.c x.θ) jobs

theorem fires_extra (he : n.wing = p.e) (hp : Permit P) :
    p.Fires (∑ s, jobs s • r.mark n.lane s) 0 (p.pool n.lane) (p.extra n jobs P) := by
  unfold extra Glyph.extra
  refine Fires.product fun s _ => ?_
  have h := (p.fires_spot n he hp s).pow (jobs s)
  rw [smul_zero] at h
  simp only [div_eq_mul_inv]
  exact h.post (Fires.const _)

theorem fires_drum : p.Fires (r.point n.leaf) 0 (p.pool n.lane)
    (fun _ => r.drum n.lane n.wing n.i n.neg) := by
  refine fires_of_degree fun hd => ?_
  have s := booked p.q hd (sound.wave n.leaf hd (Coin.wave_leaf ..))
  have one : p.Ret (r.point n.leaf) (fun _ _ _ _ => 1) :=
    p.ret_intro (fun _ _ => ⟨1, s, fun _ _ _ _ _ => rfl⟩)
      (fun _ => .const 1) (fun _ _ _ => .const 1)
  exact (one.fires.post (Fires.const _)).congr fun _ _ => one_mul _

def spinDebt : ℤ := if !n.solo && n.i == 0 then sign n.neg else 0

def modulate (P : Jar) (x : Point) : KC :=
  (r.drum n.lane n.wing n.i n.neg * p.extra n jobs P x) *
    KC.wave (spinDebt n * p.angle n.lane x)

def ignite (P : Jar) (x : Point) : KC :=
  p.glow n.lane x * p.modulate n jobs P x

theorem modulate_twist (x) :
    let g := p.glyph n.lane x
    let f := fog x
    p.modulate n jobs P x * g.twist f n.lane n.wing n.label =
      g.dial f n r.drum * g.extra f n (P x.c x.θ) jobs := by
  simp only [modulate, extra, Glyph.dial, glyph_angle, spinDebt]
  split
  · ac_rfl
  · rw [Int.cast_zero, zero_mul, KC.wave_zero]; ac_rfl

theorem ignite_live (h : p.ignite n jobs P x ≠ 0) : x ∈ p.live n.lane :=
  p.glow_live _ (left_ne_zero_of_mul h)

theorem wave_ignite (he : n.wing = p.e) (hp : Permit P)
    (hd : n.degree r.stamp jobs ∈ B.D) :
    p.Wave (n.degree r.stamp jobs) (spinDebt n) (printAt (p.ignite n jobs P)) := by
  have m : p.Fires (n.degree r.stamp jobs) (spinDebt n) (p.pool n.lane)
      (p.modulate n jobs P) := by
    have h := ((p.fires_drum n).mul (p.fires_extra n jobs he hp)).mul
      (p.fires_angle n.lane (spinDebt n))
    rw [add_zero, zero_add, zero_add] at h
    exact h
  have h := m.apply (p.wave_glow n.lane) (fun _ hx => live_pool (p.glow_live _ hx))
    (by rwa [zero_add])
  rw [zero_add, zero_add] at h
  exact h

end Port

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Copper.Backend
