module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorDEPlaceChirpEval

/-!
# Opening an atlas: the stage

This begins the construction in `Maker`. The first step is to choose
the calendar sheet and the clock, before placing individual rays.
More particularly, given a sheet, the dilation can be selected, so
as to clear dilation probes; the clock and patch maps can be set;
and we get the guarantees about prices (`Tariff`) and the pocket vs
Penrose measurements (`Meter`).

* `stage` at the end: given program data, arrange the stage. Cf. ADS
  `dann` and F chapter D.
* `Stage.tariff`, `Stage.meter`.
* `Visible`: stages with the bare minimum of readability and degree
  bounds on the lines; `Visible.view` and other lift lemmas.
* The second part (calendar sheets) builds the calendar itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.KGrow
open ZoomCalc T.Glide G.Head

variable [Request] [Design] [Forecast] [Zoom]

open Atlas

/-! ## Working setting -/

/-- Inputs, bundled to simplify quantification. -/
structure Program (b : Book) where
  r : Roll b.page K
  tests : List Touch.Test
  tc : KV 4 → Touch.Chart
  s : Sprite b r
  o : Assay

variable {b : Book}

structure Data (i : Program b) : Prop where
  ready : b.Ready
  family : b.Family i.tests i.tc
  sprite : i.s.Clear
  assay : i.o.Ready b i.tc

/-- We use the same slow-growth number both for stretching the calendar
and calibrating the mask digits. -/
def span : K := K.logSize

def field (l : Lamp) (g : K → Glass) : FieldData :=
  ⟨span, span, l, g⟩

/-- A calendar before even lighting and magnification are known. -/
structure Calendar (i : Program b) (u : Sheet b.page) : Prop where
  read : u.Readable
  sheet (l g) (t : u.Cell → Turf b.page) :
    SheetOK (b := b) ⟨field l g, u, t⟩
  active (l g) (t : u.Cell → Turf b.page) :
    Active (b := b) ⟨field l g, u, t⟩ i.s

/-- Discard any previous rays and use `t`. -/
def update (a : Atlas b) (t : a.Cell → Turf b.page) : Atlas b :=
  { a with roll := t }

def void (m : Menu) : Line m :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def blank (m : Menu) : Turf m := ⟨0, 0, fun _ => void m⟩

def dummy (i : Program b) (_ : K) : Glass := ⟨0, i.tc 0, 0, 0, 0, 0⟩

section

variable [FrameTheory] {i : Program b} {a : Atlas b}

/-- Preliminary placement. Rays need not yet be chosen. -/
structure Stage (i : Program b) (a : Atlas b) : Prop extends
    Data i, a.FieldOK, a.SheetOK, a.Active i.s where
  read : a.toSheet.Readable
  array : Glass.ArrayOK b.ann b.w b.d b.lam i.tc a.lamp
    FrameTheory.pattern FrameTheory.copattern a.lens
  light (c) : (i.o.storm (a.lensAt c).tc).Lit b a.lamp.τ

namespace Stage

variable (h : Stage i a)
include h

lemma update (t) : Stage i (Maker.update a t) := by
  constructor
  · exact h.toData
  · exact { h.toFieldOK with }
  · exact { h.toSheetOK with }
  · exact { h.toActive with }
  · exact h.read
  · exact h.array
  · exact h.light

lemma lit (c) : (a.lensAt c).Lit b.ann b.w b.d a.lamp :=
  h.array.lit _ (h.eye c)

lemma y_eq (c) : (a.lensAt c).y = a.y c :=
  h.array.at_eye _ (h.eye c)

lemma readable : Glass.Readable b.ann b.w b.lam i.tc :=
  FrameTheory.read h.ready.regular h.family

end Stage
end

/-! ## Rates and some prices -/

lemma f_pos : 0 < b.f := by eprice [b.yr.pos]

lemma w_pos (h : b.Ready) : 0 < b.w := by
  rw [h.width, Book.fare]
  eprice [b.yr.pos]

lemma small (h : b.Ready) : 10^8 * b.w < b.d := by
  rw [h.width, Book.fare]
  eprice [b.yr.pos]

lemma d_pos : 0 < b.d := mul_pos f_pos (db_pos _)

lemma clock_pos : 0 < b.clock := by eprice [b.yr.pos]

lemma clock_le : b.clock ≤ b.d/100 := by eprice [b.yr.pos]

lemma narrow_pos : 0 < b.narrow := by eprice [b.yr.pos]

lemma boost_range (d : Date b.page) :
    b.i 16 ≤ ((d.val : ℝ) + 1) * b.i 16 ∧
    ((d.val : ℝ) + 1) * b.i 16 ≤ b.i 19 := by
  have hd : (d.val : ℝ) ≤ Rung.steps b.page := by exact_mod_cast Nat.le_of_lt_succ d.isLt
  eprice [b.yr.pos, hd, Rung.steps_bound b.page]

lemma boost (d : Date b.page) :
    Price (-b.i 19) (b.boost d) ∧ Low (-b.i 16) (b.boost d) := by
  rw [Book.boost, neg_mul]
  exact ⟨(ExactPrice.mon _).price.mono (neg_le_neg (boost_range d).2),
    (ExactPrice.mon _).low.mono (neg_le_neg (boost_range d).1)⟩

lemma delta_pos : 0 < b.δ := mon_pos b.d

lemma delta : ExactPrice b.d b.δ := ExactPrice.mon b.d

lemma i_pos (k : ℕ) : 0 < b.i k := by
  have hr : (1 : ℝ) < b.page.ratio := by eprice []
  exact mul_pos f_pos (div_pos (pow_pos (Real.log_pos hr) _) (zero_lt_one.trans hr))

lemma scale_price : b.i 40 ≤ b.d - Depth.pitch b.yr.x := by
  eprice [b.yr.pos]

section
variable {x y : K} {p : ℝ}

omit [Request] [Design] [Forecast] in
lemma low_of_le (h : Low p x) (hx : 0 ≤ x) (e : x ≤ y) : Low p y :=
  h.of_abs_le ((abs_of_nonneg hx).le.trans (e.trans (le_abs_self _)))

omit [Request] [Design] [Forecast] in
lemma moderate (hx : 0.1 ≤ x) (hx' : x ≤ 10) : ExactPrice 0 x :=
  ⟨(Price.ofNat 10).of_le ((by norm_num : (0:K) ≤ 0.1).trans hx) hx',
    low_of_le (by zprice []) (by norm_num) hx⟩

omit [Request] [Design] [Forecast] in
lemma sandwich (h : ExactPrice p x) (hx : 0 ≤ x) (hy : x ≤ y) (hy' : y ≤ 2 * x) :
    ExactPrice p y :=
  ⟨((Price.ofNat 2).mul h.price |>.mono (zero_add p).symm.le).of_le
    (hx.trans hy) hy', low_of_le h.low hx hy⟩

omit [Request] [Design] [Forecast] in
lemma low (h : Pos p x) : Low p x := by
  simpa using h.inv.inv (inv_ne_zero h.pos.ne')

end

section

variable (h : b.Ready)
include h

lemma red_pos : 0 < b.ann.red := h.regular.red ▸ K.sqrt_pos.mpr (by norm_num)

lemma red : ExactPrice 0 b.ann.red := by
  rw [h.regular.red]
  zprice []

lemma pocket_pos : 0 < b.ann.pocketUnit :=
  div_pos h.regular.len.pos h.regular.a.pos

lemma pocket_price : Price (-(2*b.w)) b.ann.pocketUnit :=
  (h.regular.len.val.div (low h.regular.a)).mono (by linarith only)

lemma pocket_low : Low (2*b.w) b.ann.pocketUnit :=
  ((low h.regular.len).div h.regular.a.val h.regular.a.pos.ne').mono (by linarith only)

lemma time_pos : 0 < b.timeUnit := mul_pos (mul_pos h.time_pos (pocket_pos h)) (red_pos h)

lemma time_price : Price (-(2*b.w)) b.timeUnit := by
  simpa only [zero_add, add_zero] using (h.time.mul (pocket_price h)).mul (red h).price

lemma mz : Low 0 b.mz := by
  apply low_of_le ExactPrice.one.low zero_le_one
  simpa using IntK.zero.add_one_le h.mz_int h.mz_pos

lemma cash : Price (-b.i 0) (b.mz * unit b) ∧ Low (b.i 0) (b.mz * unit b) := by
  have three := moderate (by norm_num : (0.1:K) ≤ 3) (by norm_num)
  refine ⟨(h.mz.mul ((pocket_price h).div three.low)).mono ?_,
    ((mz h).mul ((pocket_low h).div three.price three.low.ne_zero)).mono ?_⟩ <;>
    rw [h.width, Book.fare] <;> eprice [b.yr.pos]

end

/-! ## Lighting -/

omit [Request] [Design] [Forecast] in
lemma rounded {p : ℝ} {u : K} (hu : 0 < u) (hs : High p u) :
    ∃ x, 0 < x ∧ ExactPrice p x ∧ IntK (x/u) := by
  obtain ⟨n, hn, h1, h2⟩ := IntK.exists_floor (mon p / u)
  have h := (div_lt_iff₀ hu).mp h2
  refine ⟨_, (mon_pos p).trans h, sandwich (ExactPrice.mon _) (mon_pos p).le h.le ?_,
    by rw [mul_div_cancel_right₀ _ hu.ne']; exact hn.add .one⟩
  linarith only [(le_div_iff₀ hu).mp h1, (le_abs_self _).trans hs.abs_lt_mon.le]

omit [Request] [Design] [Forecast] in
lemma circle_price : ExactPrice 0 (2*K.pi) := by zprice []

private lemma choose_M (h : b.Ready) {τ : K} (hp : 0 < τ) (ht : ExactPrice (b.d/5) τ) :
    ∃ M, Lamp.Rates b.w b.d τ M ∧ ExactPrice (-b.clock) (M * τ^12) ∧
      IntK (2*K.pi*M/b.timeUnit) := by
  let p := -b.clock - (↑(12:ℕ) : ℝ) * (b.d/5)
  have hu : High p (b.timeUnit / (2*K.pi)) :=
    ((time_price h).div circle_price.low).high (by
      unfold p
      norm_num
      linarith only [small h, clock_pos (b:=b), w_pos h])
  obtain ⟨M, hM, eM, hN⟩ := rounded (div_pos (time_pos h) (mul_pos (by norm_num) K.pi_pos)) hu
  have hL := eM.mul (ht.pow 12)
  rw [show p + _ = -b.clock from sub_add_cancel ..] at hL

  refine ⟨M, ⟨(w_pos h).le, small h, hp, ht, hM,
    hL.price.mono (by linarith only [clock_le (b:=b)]),
    hL.low.mono (neg_nonpos.mpr clock_pos.le)⟩, hL, ?_⟩
  rwa [mul_comm _ M, ← div_div_eq_mul_div]

private lemma fifth {τ : K} (lo : mon (b.d/5) ≤ τ) (hi : τ ≤ 1.00001*mon (b.d/5)) :
    b.δ ≤ τ^5 ∧ τ^5 ≤ 1.0001*b.δ := by
  have he : b.δ = (mon (b.d/5))^5 := by
    let p := b.d/5
    calc
      mon b.d = mon (p + p + p + p + p) := congrArg _ (by unfold p; ring)
      _ = mon p ^ 5 := by simp only [mon_add]; ring
  constructor
  · exact he.trans_le (pow_le_pow_left₀ (mon_pos _).le lo _)
  refine (pow_le_pow_left₀ ((mon_pos _).le.trans lo) hi _).trans ?_
  rw [mul_pow, ← he]
  exact mul_le_mul_of_nonneg_right (by norm_num) delta_pos.le

omit [Request] [Design] [Forecast] in
lemma span_long : (1:K) ≺ₖ span := by unfold span; kgrow []

lemma set_stage [FrameTheory] [Test] {i : Program b} (h : Data i)
    {u : Sheet b.page} (k : Calendar i u) : ∃ a, Stage i a := by
  let storm (c : u.Cell) := i.o.storm (i.tc (Glass.center (u.y c)))
  have sheet := k.sheet ⟨0, 0, 0⟩ (dummy i) (fun _ => blank _)
  have eye (c) : u.y c ∈ Glass.eyes b.ann := sheet.eye _

  have sz : Price (-(3*b.d)) (tabCard u.Cell) := by rw [← neg_mul]; exact sheet.size
  obtain ⟨τ, lo, hi, hτ⟩ := Test.light b f_pos _ (mon_pos _) (ExactPrice.mon _)
    u.Cell sz (fun _ => True) (.const _) storm (h.assay.readable u.y k.read.y eye)
    (fun _ _ => h.assay.storm _ (eye _))
  obtain ⟨M, rates, hL, hT⟩ := choose_M h.ready ((mon_pos _).trans_le lo)
    (sandwich (ExactPrice.mon _) (mon_pos _).le lo (hi.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (mon_pos _).le)))
  obtain ⟨l, rfl, rfl, clear, g, array⟩ := FrameTheory.furnish h.ready.regular h.family rates
  have stretch := @K.logSize_pos ‹_›
  exact ⟨⟨field l g, u, fun _ => blank _⟩, h,
    ⟨stretch, span_long, ExactPrice.logSize.price, stretch, span_long, ExactPrice.logSize.price,
      clear, (fifth lo hi).1, (fifth lo hi).2, hL, hT⟩,
    k.sheet .., k.active .., k.read, array,
    fun c => show (i.o.storm (g (u.y c)).tc).Lit b l.τ from
      (array.tc _ (eye c)).symm ▸ hτ c trivial⟩

/-! ## Meter and tariff -/

omit [Request] [Design] [Forecast] in
lemma long_low {x : K} (h : (1:K) ≺ₖ x) : Low 0 x :=
  ExactPrice.one.low.of_abs_le h.lt.le

variable [FrameTheory] {i : Program b} {a : Atlas b} {c : a.Cell}

namespace Stage
variable (h : Stage i a)
include h

lemma diag (c j) : |(a.lensAt c).tc.frame j j - 1| ≤ 1/100 := by
  simpa using (h.lit c).fair.frame j j

lemma ortho (c j) : ExactPrice 0 ((a.lensAt c).tc.frame j j) :=
  have ⟨hl, hu⟩ := abs_le.mp (h.diag c j)
  moderate (by linarith only [hl]) (by linarith only [hu])

lemma tariff : a.Tariff := by
  have D := h.clear.price.pow 5
  rw [show (↑(5:ℕ) : ℝ) * (b.d/5) = b.d by push_cast; ring] at D
  refine
    { f := f_pos
      w := w_pos h.ready
      d := d_pos
      δ_pos := delta_pos
      δ := delta
      dilation := D
      base := ?_
      stretch := ⟨h.stretch, long_low h.long⟩
      hush := ⟨h.hush, long_low h.hush_long⟩
      time_pos := time_pos h.ready
      scale := D.div (ExactPrice.mon _)
      boost_price := fun d => (boost d).1
      boost_low := fun d => (boost d).2.mono (neg_nonpos.mpr (i_pos _).le)
      a_low := low h.ready.regular.a
      red := red h.ready
      unit_price := pocket_price h.ready
      unit_low := pocket_low h.ready
      mz := mz h.ready
      cash_price := (cash h.ready).1
      cash_low := (cash h.ready).2
      ax := fun c => ?_
      α := fun c => h.ortho c 2
      β := fun c => ?_
      κ := fun c => ?_
      A := fun c => h.ortho c 0
      B := fun c => ?_
      C := fun c => h.ortho c 1 }
  · rw [← mul_neg]
    exact D.inv.pow _
  · rw [show 13*b.d/5 = 0 + (↑(13:ℕ) : ℝ)*(b.d/5) by push_cast; ring]
    exact (h.ortho c 1).mul (h.clear.price.pow 13)
  · obtain ⟨hl, hu⟩ := abs_le.mp (h.lit c).β_bound
    exact moderate (by linarith only [hl]) (by linarith only [hu])
  · obtain ⟨hl, hu⟩ := abs_le.mp (h.lit c).κ_bound
    exact moderate (by linarith only [hl]) (by linarith only [hu])
  · have hf : |(a.lensAt c).B| ≤ 1/100 := by simpa [Glass.B] using (h.lit c).fair.frame 1 0
    exact Price.one.of_abs_le (hf.trans (by norm_num))

end Stage

section
omit [Request] [Design] [Forecast] [FrameTheory]

lemma slide0 (t z q) : slide t z q 0 = q 0 + t := rfl
lemma slide1 (t z q) : slide t z q 1 = q 1 + z := rfl
lemma slide2 (t z q) : slide t z q 2 = q 2 := add_zero _
lemma slide3 (t z q) : slide t z q 3 = q 3 := add_zero _

attribute [local simp] slide0 slide1 slide2 slide3

lemma slide_zero (q) : slide 0 0 q = q := by
  funext i; fin_cases i <;> simp

lemma slide_slide (u v t z q) : slide u v (slide t z q) = slide (t + u) (z + v) q := by
  funext i; fin_cases i <;> simp [add_assoc]

lemma slide_patch {q} (hq : q ∈ Glass.patch) (t z) : slide t z q ∈ Glass.patch := by
  simpa [Glass.patch] using hq

lemma slide_window {d y p} (hp : p ∈ Glass.window d y) (t z) :
    slide t z p ∈ Glass.window d y := by
  simpa [Glass.window] using hp

lemma hol_slide {X : Type} [Arcs X] {D : Set X} {f g : X → K} {v : X → KV 4}
    (hf : Hol f D) (hg : Hol g D) (hv : Hol v D) :
    Hol (fun x => slide (f x) (g x) (v x)) D :=
  hv.add (hol_pi_iff.mpr (by
    intro i; fin_cases i
    · exact hf
    · exact hg
    all_goals exact .const _))

end

attribute [local simp] slide0 slide1 slide2 slide3

section
omit [Request] [Design] [Forecast] [FrameTheory]

variable {s x y : K} {p q w : ℝ}

lemma high_iff (h : High p (x - y)) : High p x ↔ High p y := by zprice [h]

lemma high_transfer (hs : ExactPrice p s) (h : High w (x - s*y)) (he : w = p + q) :
    High w x ↔ High q y := by zprice [hs, h, he]

lemma price_transfer (hs : ExactPrice p s) (h : Price w (x - s*y)) (he : w = p + q) :
    Price w x ↔ Price q y := by zprice [hs, h, he]

end

namespace Stage
variable (h : Stage i a)
include h

lemma window : a.window c = Glass.window b.d (a.lensAt c).y := by rw [h.y_eq]

lemma ref_slide (c j p t z) :
    a.reference c j (slide t z p) = a.reference c j p + t * a.lamp.M := by
  simp only [reference, Lamp.χ, h.clear.slide_eq]
  ring

lemma time_slide (c j ξ p t z) :
    a.time c j ξ (slide t z p) = a.time c j ξ p + t := by
  rw [time, h.ref_slide, add_sub_right_comm, add_div, mul_div_cancel_right₀ _ h.clear.freq.ne']
  rfl

lemma tram_port (c z q) :
    (a.lensAt c).port (a.tram c z q) = slide 0 z ((a.lensAt c).port q) := by
  let v := z / a.ax c
  have e : z = a.ax c * v := (mul_div_cancel₀ z (h.tariff.ax c).low.ne_zero).symm
  rw [tram, (h.lit c).slide_eq]
  congr 1
  · unfold Glass.stepT; ring
  · apply Eq.trans _ e.symm
    unfold Glass.stepZ v ax; ring

lemma day {q : KV 4} {p : KV 4}
    (he : Price (2.9*b.d) (p 2 - a.deep c q)) :
    Price (0.2*b.d) (a.day p - a.penDay c q) := by
  unfold Atlas.day penDay FieldData.day
  rw [sub_sub_sub_cancel_left, ← sub_div]
  exact (he.sub_symm.div (h.tariff.stretch.low.mul (h.tariff.δ.low.pow 2))).mono
    (by push_cast; linarith only [h.tariff.d])

lemma depth {q} (u : K) (hq : q ∈ Glass.patch) :
    Price (2.9*b.d) (a.send c u q 2 - a.deep c q) := by
  have f := h.tariff.dilation.pow 2
  have hh := f.price.mul ((h.lit c).depth hq)
  rw [mul_sub, mul_div_cancel₀ _ f.low.ne_zero] at hh
  rw [send, slide2]
  exact hh.mono (by push_cast; linarith only)

lemma angle_send {q} (u : K) (hq : q ∈ Glass.patch) :
    Price (1.9*b.d)
      (a.send c u q 3 - a.y c - a.lamp.D * (a.lensAt c).β * q 3) := by
  have f := h.tariff.dilation
  have hh := f.price.mul ((h.lit c).angle hq)
  rw [mul_sub, mul_div_cancel₀ _ f.low.ne_zero, h.y_eq] at hh
  rw [send, slide3, mul_assoc]
  exact hh.mono (by linarith only)

lemma pulse_price (c j) : Price 0 (a.pulse c j) :=
  Price.one.of_le ((by norm_num : (0:K) ≤ 0.2).trans (h.pulse c j).1)
    ((h.pulse c j).2.trans (by norm_num))

lemma scale_clock (c) : ExactPrice (-b.clock) (-((a.lensAt c).A * a.lamp.L)) := by
  simpa only [zero_add] using ((h.tariff.A c).mul h.clock).neg

lemma slip {q} (c j) (hq : q ∈ Glass.patch) :
    Price (0.25*b.d)
      (a.mark c j q - a.pulse c j + (a.lensAt c).A * a.lamp.L * a.vert q) := by
  have e := h.clock.price.mul ((h.lit c).slip hq)
  rw [mul_sub, mul_div_cancel₀ _ h.clock.low.ne_zero, h.y_eq] at e
  convert e.mono (show 0.25*b.d ≤ _ by linarith only [clock_le (b:=b), h.tariff.d]) using 1
  unfold mark reference vert
  ring

lemma vert_price {q} (c j) (hq : q ∈ Glass.patch) {x} (hx : x ≤ 0.2*b.d) :
    Price x (a.mark c j q - a.pulse c j) ↔ Price (b.clock + x) (a.vert q) := by
  refine price_transfer (h.scale_clock c) ?_ (by ring)
  rw [neg_mul, sub_neg_eq_add]
  exact (h.slip c j hq).mono (by linarith only [hx, h.tariff.d])

def Tracks (a : Atlas b) (c : a.Cell) (p : KV 4) (u : K) (q : KV 4) : Prop :=
  Price (0.9*b.d) (p 0 - u - (a.lensAt c).stepT a.lamp (q 0) (q 1)) ∧
  Price (0.9*b.d) (p 1 - (a.lensAt c).stepZ a.lamp (q 0) (q 1))

lemma track {q} (c u) (hq : q ∈ Glass.patch) : Tracks a c (a.send c u q) u q := by
  let zero : KV 4 := ![0, 0, q 2, q 3]
  have h0 : Price 0 zero := by
    intro j
    fin_cases j
    · exact Price.zero
    · exact Price.zero
    · exact hq.1
    · exact hq.2
  have eq : slide (q 0) (q 1) zero = q := by
    funext j; fin_cases j <;> simp [zero]
  have drift := (h.lit c).drift h0
  have hp := (h.lit c).slide_eq zero (q 0) (q 1)
  rw [eq] at hp
  simp only [Tracks, send, slide0, slide1, add_zero, add_sub_cancel_right, hp]
  constructor
  · simpa [Glass.center] using drift.apply 0
  · simpa [Glass.center] using drift.apply 1

lemma drift {q p u} (hp : Tracks a c p u q) (hv : Price 0 (a.vert q)) :
    Price (0.8*b.d) (p 0 - u) ∧ Price (0.8*b.d) (p 1 - a.ax c * q 0) := by
  have d := h.tariff.d
  have lt : 0.8*b.d ≤ 0.9*b.d := by linarith only [d]
  have e : Price (0.8*b.d) (a.lamp.τ^15 * q 0 - a.lamp.τ^12 * q 1) := by
    rw [show _ - _ = a.lamp.τ^12 * (-a.vert q) by unfold vert; ring]
    exact ((h.clear.price.price.pow 12).mul hv.neg).mono (by push_cast; linarith only [d])
  have t := (h.tariff.A c).price.mul e
  have z := (h.tariff.B c).mul e
  rw [zero_add] at t z
  constructor
  · simpa [Glass.stepT] using (hp.1.mono lt).add t
  have y : Price (0.8*b.d) ((a.lensAt c).C * a.lamp.τ^10 * a.vert q) :=
    (((h.tariff.C c).price.mul (h.clear.price.price.pow 10)).mul hv).mono
      (by push_cast; linarith only [d])
  convert (hp.2.mono lt).add (z.add y) using 1
  unfold ax Glass.stepZ vert
  ring

/-- Direction from Penrose coordinates to pocket and clock. -/
lemma write (c j u) {q} (hq : q ∈ Glass.patch) :
    a.Link c j (a.mark c j q) (a.send c u q) u q := by
  have tm : a.time c j (a.mark c j q) (a.send c u q) = u := by
    rw [send, h.time_slide, time, mark, sub_self, zero_div, zero_add]
  have dp := h.depth (c:=c) u hq
  have step := h.track c u hq
  refine ⟨?_, hq, tm, ?_, rfl, rfl, h.slip c j hq, h.drift step, step, h.vert_price c j hq,
    ?_, dp, h.angle_send u hq, h.day dp⟩
  · rw [send, h.window]
    exact slide_window ((h.lit c).into hq) ..
  · rw [unroll, tm, send, slide_slide, add_neg_cancel, add_zero, slide_zero]
    exact (h.lit c).left hq
  · intro hξ
    exact ((h.vert_price c j hq (by linarith only [h.tariff.d] : 0 ≤ 0.2*b.d)).mp
      (hξ.sub (h.pulse_price c j))).mono (by rw [add_zero]; exact clock_pos.le)

/-- Conversely, read off cover time and Penrose coordinates. -/
lemma readout (j ξ) {p} (hp : p ∈ a.window c) :
    a.Link c j ξ p (a.time c j ξ p) (a.unroll c j ξ p) := by
  let u := a.time c j ξ p
  rw [h.window] at hp
  have hw := slide_window hp (-u) 0
  have hq : a.unroll c j ξ p ∈ Glass.patch := (h.lit c).into_back hw
  have ep : (a.lensAt c).port (a.unroll c j ξ p) = slide (-u) 0 p := (h.lit c).right hw
  have link := h.write c j u hq
  have em : a.mark c j (a.unroll c j ξ p) = ξ := by
    rw [mark, ep, h.ref_slide, neg_mul]
    unfold u time
    rw [div_mul_cancel₀ _ h.clear.freq.ne']
    ring
  rw [em, send, ep, slide_slide, neg_add_cancel, add_zero, slide_zero] at link
  exact link

lemma gauge_spatial {j ξ p u q ξ' p' u' q' x} (l : a.Link c j ξ p u q)
    (r : a.Link c j ξ' p' u' q') (hx : x ≤ 0.2*b.d) :
    High (2*b.d + x) (p 2 - p' 2) ∧ High (b.d + x) (p 3 - p' 3) ↔
      High x (q 2 - q' 2) ∧ High x (q 3 - q' 3) := by
  have hd := h.tariff.d
  have D := h.tariff.dilation
  have angle : High (b.d + x) (p 3 - p' 3) ↔ High x (q 3 - q' 3) := by
    refine high_transfer (D.mul (h.tariff.β c)) ?_ (by ring)
    apply Price.high (q := _) (p := 1.9*b.d) _ (by linarith only [hd, hx])
    convert l.angle.sub r.angle using 1
    ring
  rw [angle, and_congr_left_iff]
  intro h3
  have D2 : ExactPrice (2*b.d) (a.lamp.D^2) := by simpa using D.pow 2
  have hsq : High x (q 3 ^ 2 - q' 3 ^ 2) := by
    rw [sq_sub_sq]
    simpa only [zero_add] using (l.patch.2.add r.patch.2).mul_high h3
  refine high_transfer (D2.mul (h.tariff.α c)) ?_ (by ring)
  have he := (l.depth.sub r.depth).high
    (show 2*b.d + x < _ by linarith only [hd, hx])
  have hf := (D2.mul (h.tariff.κ c)).price.mul_high hsq
  rw [add_zero] at hf
  convert he.sub hf using 1
  unfold deep
  ring

lemma gauge {j ξ p u q ξ' p' u' q' x} (l : a.Link c j ξ p u q)
    (r : a.Link c j ξ' p' u' q') (hx : x ≤ 0.2*b.d) :
    a.Gauge c ξ p u q ξ' p' u' q' x := by
  have d := h.tariff.d
  refine ⟨h.gauge_spatial l r hx, high_transfer (h.scale_clock c) ?_ (by ring), fun hv => ?_⟩
  · refine Price.high (p := 0.25*b.d) ?_ (by linarith only [d, hx])
    convert l.slip.sub r.slip using 1
    ring
  have step : Tracks a c (p - p') (u - u') (q - q') := by
    constructor
    · convert l.step.1.sub r.step.1 using 1
      simp only [Pi.sub_apply, Glass.stepT]
      ring
    · convert l.step.2.sub r.step.2 using 1
      simp only [Pi.sub_apply, Glass.stepZ]
      ring
  have v : a.vert (q - q') = a.vert q - a.vert q' := by
    simp only [vert, Pi.sub_apply]
    ring
  obtain ⟨t, z⟩ := h.drift step (v.symm ▸ hv)
  have e : x < 0.8*b.d := by linarith only [d, hx]
  exact ⟨high_iff (t.high e), high_iff (z.high e)⟩

lemma hol_time (c j) : Hol (Function.uncurry (a.time c j)) (Set.univ ×ˢ a.window c) := by
  have g := h.lit c
  have χ : Hol a.lamp.χ (a.window c) := by
    rw [h.window]
    exact (g.hol_clock.comp g.hol_back g.into_back).congr fun _ hp =>
      congrArg _ (g.right hp)
  unfold time Function.uncurry
  simp only [div_eq_mul_inv]
  exact (((((Hol.const _).add χ).sub (.const _)).comp Hol.id.snd
    (fun _ hp => hp.2)).sub Hol.id.fst).mul (.const _)

lemma hol_unroll (c j) : Hol (Function.uncurry (a.unroll c j)) (Set.univ ×ˢ a.window c) := by
  refine (h.lit c).hol_back.comp (hol_slide (h.hol_time c j).neg (.const _) Hol.id.snd) ?_
  intro x hx
  rw [← h.window]
  exact slide_window hx.2 ..

lemma meter : a.Meter := by
  refine ⟨h.readout, h.write, h.time_slide, ?_, ?_, ?_, ?_, h.gauge, h.hol_time, h.hol_unroll,
    ?_, ?_⟩
  · intro c j ξ p hp t z
    rw [h.window] at hp
    have hw := slide_window hp (-a.time c j ξ p) 0
    let q := (a.lensAt c).back (slide (-a.time c j ξ p) 0 p)
    have hq : q ∈ Glass.patch := (h.lit c).into_back hw
    calc
      _ = (a.lensAt c).back ((a.lensAt c).port (a.tram c z q)) := by
        unfold q
        rw [h.tram_port, (h.lit c).right hw, unroll, h.time_slide, slide_slide, slide_slide]
        congr 2 <;> ring
      _ = _ := (h.lit c).left (slide_patch hq ..)
  · intro c j z q
    rw [mark, h.tram_port, h.ref_slide, zero_mul, add_zero]
    rfl
  · intro c u q t z
    rw [send, send, h.tram_port, slide_slide, slide_slide, zero_add, add_zero, zero_add]
  · intro c z q
    rw [tram, vert, vert, slide0, slide1]
    ring
  · exact fun c j => ((Hol.const _).add (h.lit c).hol_clock).sub (.const _)
  · exact fun c => hol_slide Hol.id.fst (.const _)
      ((h.lit c).hol.comp Hol.id.snd (fun _ hp => hp.2))

end Stage

/-! ## Lift bookkeeping

Some consequences once ray data are also available.
-/

section
omit [Request] [Design] [Forecast] [FrameTheory]
variable {A R : Type} [Reps A R] {U : Set A}

omit [Zoom] in
@[elab_without_expected_type]
lemma lift_ap {ι B S : Type} [Reps ι ι] [StandardZ ι] [Reps B S]
    {f : A → ι → B} {j : A → ι}
    (hf : LiftsOn f U) (hj : LiftsOn j U) :
    LiftsOn (fun x => f x (j x)) U := by
  refine ⟨fun x => hf.model x (hj.model x), fun a ha x hx => ?_⟩
  exact ((hf.models ha hx).apply (j a)).congr
    ((hj.models ha hx).ev_standard.mono fun e => congrArg (hf.model x) e.symm)

lemma lift4 {t z x y : A → K} (ht : LiftsOn t U) (hz : LiftsOn z U)
    (hx : LiftsOn x U) (hy : LiftsOn y U) :
    LiftsOn (fun a => ![t a, z a, x a, y a]) U := by
  refine .pi (fun j => ?_)
  fin_cases j
  · exact ht
  · exact hz
  · exact hx
  · exact hy

lemma lift_slide {t z : A → K} {p : A → KV 4}
    (ht : LiftsOn t U) (hz : LiftsOn z U) (hp : LiftsOn p U) :
    LiftsOn (fun a => slide (t a) (z a) (p a)) U :=
  hp.add (lift4 ht hz (.const _) (.const _))

lemma lift_dot {ι : Type} [Fintype ι] {x y : A → ι → K}
    (hx : LiftsOn x U) (hy : LiftsOn y U) :
    LiftsOn (fun a => x a ⬝ᵥ y a) U :=
  .sum (fun j _ => (hx.apply j).mul (hy.apply j))

lemma lift_div {f : A → K} (hf : LiftsOn f U) (s : K) :
    LiftsOn (fun x => f x / s) U := by
  simp only [div_eq_mul_inv]
  exact hf.mul (.const _)

end

variable {A R : Type} [Reps A R] {U : Set A}

namespace Stage
variable (h : Stage i a)
include h

lemma frame : Lifts (fun c => (a.lensAt c).tc.frame) :=
  (h.readable.frame.comp h.read.y (fun _ _ => h.eye _)).congr (fun _ _ =>
    congrArg _ (h.array.tc _ (h.eye _)).symm)

lemma ratio : Lifts (fun c => (a.lensAt c).tc.ratio) :=
  (h.family.ratio.comp (lift4 (.const 0) (.const 0) (.const 0) h.read.y)
    (fun _ _ => ⟨rfl, rfl, High.zero, h.eye _⟩)).congr (fun _ _ =>
      congrArg _ (h.array.tc _ (h.eye _)).symm)

lemma β : Lifts (fun c => (a.lensAt c).β) :=
  h.array.β.comp h.read.y (fun _ _ => h.eye _)

lemma κ : Lifts (fun c => (a.lensAt c).κ) :=
  h.array.κ.comp h.read.y (fun _ _ => h.eye _)

lemma germ (k) : Lifts (fun c => (a.lensAt c).tc.germ b.ann b.lam k) :=
  ((h.readable.germ k).comp h.read.y (fun _ _ => h.eye _)).congr (fun _ _ =>
    congrArg (fun tc : Touch.Chart => tc.germ b.ann b.lam k) (h.array.tc _ (h.eye _)).symm)

variable {cell : A → a.Cell} {job : A → Job b.page} {ξ : A → K} {p : A → KV 4}

lemma port (c : LiftsOn cell U) (hp : LiftsOn p U) (m : Set.MapsTo p U Glass.patch) :
    LiftsOn (fun z => (a.lensAt (cell z)).port (p z)) U :=
  h.array.port.comp ((c.post h.read.y).pair hp) (fun _ hz => ⟨h.eye _, m hz⟩)

lemma back (c : LiftsOn cell U) (hp : LiftsOn p U)
    (m : ∀ z ∈ U, p z ∈ a.window (cell z)) :
    LiftsOn (fun z => (a.lensAt (cell z)).back (p z)) U :=
  h.array.back.comp ((c.post h.read.y).pair hp) (fun _ hz => ⟨h.eye _, m _ hz⟩)

lemma chi (hp : LiftsOn p U) : LiftsOn (fun z => a.lamp.χ (p z)) U :=
  (LiftsOn.const _).mul (hp.post h.clear.lifts)

lemma lift_ref (c : LiftsOn cell U) (j : LiftsOn job U) (hp : LiftsOn p U) :
    LiftsOn (fun z => a.reference (cell z) (job z) (p z)) U :=
  ((lift_ap (c.post h.read.pulse) j).add (h.chi hp)).sub
    (h.chi (lift4 (.const _) (.const _) (.const _) (c.post h.read.y)))

lemma lift_time (c : LiftsOn cell U) (j : LiftsOn job U) (t : LiftsOn ξ U) (hp : LiftsOn p U) :
    LiftsOn (fun z => a.time (cell z) (job z) (ξ z) (p z)) U :=
  lift_div ((h.lift_ref c j hp).sub t) _

lemma lift_unroll (c : LiftsOn cell U) (j : LiftsOn job U) (t : LiftsOn ξ U)
    (hp : LiftsOn p U) (m : ∀ z ∈ U, p z ∈ a.window (cell z)) :
    LiftsOn (fun z => a.unroll (cell z) (job z) (ξ z) (p z)) U :=
  h.back c (lift_slide (h.lift_time c j t hp).neg (.const _) hp)
    (fun _ hz => slide_window (m _ hz) ..)

lemma lift_frequency {x : A → K} (c : LiftsOn cell U) (hx : LiftsOn x U) :
    LiftsOn (fun z => (a.lensAt (cell z)).tc.frequency b.ann (x z)) U :=
  (hx.mul (.const _)).mul ((c.post h.frame).entry 1 1)

lemma frequency_ne (c) : (a.lensAt c).tc.frequency b.ann 1 ≠ 0 :=
  mul_ne_zero (mul_ne_zero one_ne_zero (div_ne_zero h.tariff.unit_low.ne_zero (by norm_num)))
    (h.tariff.C c).low.ne_zero

end Stage

structure Visible (i : Program b) (a : Atlas b) : Prop extends Stage i a where
  ray : a.Readable
  cap (c u) {k} : 1 ≤ k → k ≤ height →
    ((a.line c u).curve k).totalDegree ≤ Song.cap k

section
omit [FrameTheory]

/-- Lifts and degree caps for a family of lines. -/
structure LineOK {m : Menu} (v : A → Line m) (U : Set A) : Prop where
  x : LiftsOn (fun z => (v z).vX) U
  z : LiftsOn (fun z => (v z).vZ) U
  pilot : LiftsOn (fun z => (v z).pilot) U
  curve (k x) : LiftsOn (fun z => ((v z).curve k).coeff x) U
  level : LiftsOn (fun z => (v z).level) U
  shearA : LiftsOn (fun z => (v z).shearA) U
  shearX : LiftsOn (fun z => (v z).shearX) U
  extra : LiftsOn (fun z => (v z).extra) U
  tick : LiftsOn (fun z => (v z).tick) U
  cap (z) : z ∈ U → ∀ {k}, 1 ≤ k → k ≤ height →
    ((v z).curve k).totalDegree ≤ Song.cap k

open MvPolynomial

omit [Request] [Design] [Forecast] in
lemma degree_pderiv (f : Glass.XS K) (k) : (pderiv k f).totalDegree ≤ f.totalDegree := by
  refine Finset.sup_le fun v hv => ?_
  rw [mem_support_iff, coeff_pderiv] at hv
  have hn := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hv))
  unfold Finsupp.sum at hn ⊢
  rw [← Finsupp.degree_apply, map_add] at hn
  rw [← Finsupp.degree_apply]
  exact (Nat.le_add_right _ _).trans hn

omit [Request] [Design] [Forecast] in
lemma lift_xs {q : A → KV 4} (h : LiftsOn q U) :
    LiftsOn (fun z => Glass.xs (q z)) U := by
  refine .pi (fun j => ?_)
  fin_cases j
  · exact h.apply 2
  · exact h.apply 3

namespace LineOK
variable {m : Menu} {v : A → Line m} (h : LineOK v U) {q : A → KV 4}
include h

lemma cost : LiftsOn (fun z => (v z).cost) U :=
  lift_div ((h.z.pow 2).add (h.x.pow 2)) _

lemma momentum : LiftsOn (fun z => (v z).momentum) U :=
  lift4 (.const _) h.z.neg h.x.neg h.cost

lemma shearS : LiftsOn (fun z => (v z).shearS) U :=
  .pi (fun j => (h.cost.neg.mul (h.shearA.apply j)).sub (h.x.mul (h.shearX.apply j)))

lemma degree (τ) (z) (hz : z ∈ U) : ((v z).chirp τ).totalDegree ≤ Song.cap height := by
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun k hk => ?_)
  have hk' : k + 1 ≤ height := Finset.mem_range.mp hk
  exact (totalDegree_smul_le ..).trans
    ((h.cap z hz (by omega) hk').trans (by unfold Song.cap; omega))

lemma chirp (τ x) : LiftsOn (fun z => ((v z).chirp τ).coeff x) U := by
  simp only [Line.chirp, coeff_sum, coeff_smul]
  exact .sum (fun k _ => (LiftsOn.const _).smul (h.curve (k + 1) x))

lemma grad (τ) (hq : LiftsOn q U) (k) :
    LiftsOn (fun z => eval (Glass.xs (q z)) (pderiv k ((v z).chirp τ))) U :=
  .mv_eval_family ((lift_xs hq).apply) (.mv_coeff_pderiv (h.chirp τ) k)
    (fun z hz => (degree_pderiv ..).trans (h.degree τ z hz))

lemma notes {ω u : A → K} (τ) (hw : LiftsOn ω U) (hu : LiftsOn u U) (hq : LiftsOn q U) :
    LiftsOn (fun z => (v z).notes τ (ω z) (u z) (q z)) U := by
  have pat : LiftsOn (fun z => (v z).pattern τ (q z)) U :=
    (lift_dot h.momentum hq).add
      (.mv_eval_family ((lift_xs hq).apply) (h.chirp τ) (h.degree τ))
  exact .pi fun j =>
    (((h.extra.apply j).add ((h.tick.apply j).mul hu)).add
      ((hw.mul (h.level.apply j)).mul pat)).add
        ((LiftsOn.const _).mul ((((h.shearA.apply j).mul (hq.apply 0)).add
          ((h.shearX.apply j).mul (hq.apply 2))).add ((h.shearS.apply j).mul (hq.apply 3))))

end LineOK
end

namespace Visible
variable (h : Visible i a) {cell : A → a.Cell} {r : A → Ray b.page}
    {x : A → Chit b.page K} {y : A → Slate b.page K}
    {ξ : A → K} {p : A → KV 4}
include h

lemma line (c : LiftsOn cell U) (hr : LiftsOn r U) :
    LineOK (fun z => a.line (cell z) (r z)) U :=
  ⟨lift_ap (c.post h.ray.vX) hr, lift_ap (c.post h.ray.vZ) hr, lift_ap (c.post h.ray.pilot) hr,
    fun k x => lift_ap (c.post (h.ray.curve k x)) hr, lift_ap (c.post h.ray.level) hr,
    lift_ap (c.post h.ray.shearA) hr, lift_ap (c.post h.ray.shearX) hr,
    lift_ap (c.post h.ray.extra) hr, lift_ap (c.post h.ray.tick) hr,
    fun _ _ => h.cap _ _⟩

lemma weight (c : LiftsOn cell U) (hr : LiftsOn r U) (hx : LiftsOn x U) :
    LiftsOn (fun z => a.weight (cell z) (r z) (x z)) U :=
  lift_dot hx (h.line c hr).level

lemma note (c : LiftsOn cell U) (hr : LiftsOn r U) (hx : LiftsOn x U)
    (t : LiftsOn ξ U) (hp : LiftsOn p U) (m : ∀ z ∈ U, p z ∈ a.window (cell z)) :
    LiftsOn (fun z => a.note (cell z) (r z) (x z) (ξ z) (p z)) U :=
  have j := hr.standard (fun u => u.node.job)
  lift_dot hx ((h.line c hr).notes _ (hr.standard (fun u => a.freq u.node))
    (h.lift_time c j t hp) (h.lift_unroll c j t hp m))

lemma theme (c : LiftsOn cell U) (hy : LiftsOn y U)
    (t : LiftsOn ξ U) (hp : LiftsOn p U) (m : ∀ z ∈ U, p z ∈ a.window (cell z)) :
    LiftsOn (fun z => a.theme (cell z) (y z) (ξ z) (p z)) U :=
  .sum (fun r _ => h.note c (.const r) (hy.apply r) t hp m)

lemma bar {job : A → Job b.page} {k : A → K}
    (c : LiftsOn cell U) (j : LiftsOn job U) (hk : LiftsOn k U)
    (t : LiftsOn ξ U) (hp : LiftsOn p U) (m : ∀ z ∈ U, p z ∈ a.window (cell z)) :
    LiftsOn (fun z => a.bar (cell z) (job z) (k z) (ξ z) (p z)) U :=
  ((LiftsOn.const _).mul (h.lift_frequency c hk)).mul ((h.lift_unroll c j t hp m).apply 0)

lemma blade (c : LiftsOn cell U) (hy : LiftsOn y U) :
    LiftsOn (fun z => a.blade (cell z) (y z)) U :=
  .sum (fun r _ =>
    ((LiftsOn.const _).mul (h.weight c (.const r) (hy.apply r))).smul
      (h.line c (.const r)).momentum)

lemma coins (c : LiftsOn cell U) (hr : LiftsOn r U) :
    LiftsOn (fun z => a.coins (cell z) (r z)) U :=
  have l := h.line c hr
  have f := hr.standard (fun u => a.freq u.node)
  .pi (fun j =>
    ((lift_div ((f.mul (l.level.apply j)).mul
      ((LiftsOn.const _).sub ((LiftsOn.const _).mul l.z))) _).add (l.shearA.apply j)).div
        (h.lift_frequency c (.const _)) (fun _ _ => h.frequency_ne _))

lemma coin (c : LiftsOn cell U) (hr : LiftsOn r U) (hx : LiftsOn x U) :
    LiftsOn (fun z => a.coin (cell z) (r z) (x z)) U :=
  lift_dot hx (h.coins c hr)

lemma toll (c : LiftsOn cell U) (hy : LiftsOn y U) :
    LiftsOn (fun z => a.toll (cell z) (y z)) U :=
  .sum (fun r _ => h.coin c (.const r) (hy.apply r))

lemma view : a.View where
  frame := h.frame
  ratio := h.ratio
  α := h.frame.entry _ _
  β := h.β
  κ := h.κ
  A := h.frame.entry _ _
  B := h.frame.entry _ _
  C := h.frame.entry _ _
  port := h.port LiftsOn.id.fst LiftsOn.id.snd (fun _ hz => hz.2)
  back := h.back LiftsOn.id.fst LiftsOn.id.snd (fun _ hz => hz)
  time := h.lift_time LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd.fst
    LiftsOn.id.snd.snd.snd
  unroll := h.lift_unroll LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd.fst
    LiftsOn.id.snd.snd.snd (fun _ hz => hz)
  mark := h.lift_ref LiftsOn.id.fst LiftsOn.id.snd.fst
    (h.port LiftsOn.id.fst LiftsOn.id.snd.snd (fun _ hz => hz.2.2))
  send := lift_slide LiftsOn.id.snd.fst (.const _)
    (h.port LiftsOn.id.fst LiftsOn.id.snd.snd (fun _ hz => hz.2.2))
  note := h.note LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd.fst
    LiftsOn.id.snd.snd.snd.fst LiftsOn.id.snd.snd.snd.snd (fun _ hz => hz)
  theme := h.theme LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd.fst
    LiftsOn.id.snd.snd.snd (fun _ hz => hz)
  bar := h.bar LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd.fst
    LiftsOn.id.snd.snd.snd.fst LiftsOn.id.snd.snd.snd.snd (fun _ hz => hz)
  blade := h.blade LiftsOn.id.fst LiftsOn.id.snd
  coins := .pi (fun r => h.coins .id (.const r))
  coin := h.coin LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd
  toll := h.toll LiftsOn.id.fst LiftsOn.id.snd

lemma graver (c : LiftsOn cell U) (hr : LiftsOn r U) (hx : LiftsOn x U)
    (hp : LiftsOn p U) :
    LiftsOn (fun z => a.graver (cell z) (r z) (x z) (p z)) U :=
  have l := h.line c hr
  have dpi := l.grad a.lamp.τ hp
  (((hr.standard (fun u => a.freq u.node)).mul (h.weight c hr hx)).smul
    (l.momentum.add (lift4 (.const _) (.const _) (dpi 0) (dpi 1)))).add
      ((LiftsOn.const _).smul (lift4 (lift_dot hx l.shearA) (.const _)
        (lift_dot hx l.shearX) (lift_dot hx l.shearS)))

lemma bell (c : LiftsOn cell U) (hy : LiftsOn y U) (hp : LiftsOn p U) :
    LiftsOn (fun z => a.bell (cell z) (y z) (p z)) U :=
  .sum (fun r _ => h.graver c (.const r) (hy.apply r) hp)

lemma tel (c : LiftsOn cell U) (hy : LiftsOn y U) (hp : LiftsOn p U) :
    LiftsOn (fun z => a.tel (cell z) (y z) (p z)) U :=
  .sum (fun r _ => lift_dot (hy.apply r)
    ((h.line c (.const r)).notes _ (.const _) (.const _) hp))

end Visible
end

/-!
# Calendar sheets

The local coloring uses mixed-radix angles. Repetitions along
the annulus are kept apart by the coarse digit, so only the fine
digit has to be included in the color.

Work on four aperture strips (even on a full ring we don't need
anything more complicated). Use a two-digit mixed radix fraction
to place the cells on that strip. The first digit is fairly coarse,
ensuring separation beyond an entire packet, for fixed second digit.
Just the second digit has to be included in the lane color along
with other local data. `mesh` is the desired precision in the
calendar day and in angle (scaled); we use significantly finer grids.
`postage` puts an upper bound on the number of lane colors.
All selections/discretizations need care, in order to give maps
that lift; cells and colors themselves are tables.
-/

open ZoomCalc T.Glide G.Head

open Atlas

section
variable [Zoom]

/-! ## Mixed radix digits -/

structure Radix where
  d : Tablet
  val : d → K

namespace Radix

abbrev n (r : Radix) := tabCard r.d

structure OK (r : Radix) (p : ℝ) : Prop where
  pos : 0 < r.n
  size : ExactPrice (-p) r.n
  lift : Lifts r.val
  inj : Function.Injective r.val
  range : Set.range r.val = {x | IntK x ∧ 0 ≤ x ∧ x < r.n}

open scoped ZoomCalc.Tablet in
lemma make (p : ℝ) (hp : 0 < p) : ∃ r : Radix, r.OK p := by
  have one : Price 0 (1:K) := ExactPrice.one.price
  obtain ⟨z, hz, h, k⟩ := rounded (by norm_num) (one.high (neg_neg_of_pos hp))
  let b : J.Zed := ⟨z, by simpa using k⟩
  obtain ⟨f, hf, hi, hr⟩ := TableTheory.enumerate (A := b.set)
  have e : tabCard b.set = z + z + 1 := (J.Zed.card_set _).trans
    (max_eq_left (by change 0 ≤ z + z + 1; positivity))
  refine ⟨⟨.of b.set, f⟩, show 0 < tabCard b.set by rw [e]; positivity,
    ?_, hf, hi, hr⟩
  change ExactPrice _ (tabCard b.set)
  rw [e]
  exact ⟨(h.price.add h.price).add (one.mono (neg_neg_of_pos hp).le),
    low_of_le h.low hz.le (by linarith only [hz])⟩

namespace OK
variable {r : Radix} {p : ℝ} (h : r.OK p)
include h

lemma mem (i) : IntK (r.val i) ∧ 0 ≤ r.val i ∧ r.val i < r.n :=
  Set.ext_iff.mp h.range _ |>.mp ⟨i, rfl⟩

lemma floor {x : K} (hx : x ∈ Set.Icc 0 r.n) :
    ∃ i, x - r.val i ∈ Set.Icc 0 1 := by
  rcases hx.2.lt_or_eq with lt|rfl
  · obtain ⟨n, hn, hl, hu⟩ := IntK.exists_floor x
    have h0 : 0 ≤ n := le_of_not_gt fun e =>
      (hn.add_one_le .zero e).not_gt (hx.1.trans_lt hu)
    obtain ⟨i, rfl⟩ := Set.ext_iff.mp h.range _ |>.mpr ⟨hn, h0, hl.trans_lt lt⟩
    exact ⟨i, sub_nonneg.mpr hl, by linarith only [hu]⟩
  · have hn : IntK r.n := int_tabCard
    have h0 : 0 ≤ r.n - 1 := by linarith only [IntK.zero.add_one_le hn h.pos]
    obtain ⟨i, hi⟩ := Set.ext_iff.mp h.range _ |>.mpr ⟨hn.sub .one, h0, sub_lt_self _ zero_lt_one⟩
    exact ⟨i, by rw [hi, sub_sub_cancel]; exact ⟨zero_le_one, le_rfl⟩⟩

end OK

def chunk (r : Radix) (i) (x) := (r.val i + x)/r.n

namespace OK
variable {r : Radix} {p : ℝ} (h : r.OK p)
include h

lemma chunk (i) {x} (hx : x ∈ Set.Icc 0 1) :
    r.chunk i x ∈ Set.Icc 0 1 := by
  obtain ⟨hi, h0, hlt⟩ := h.mem i
  exact ⟨div_nonneg (add_nonneg h0 hx.1) h.pos.le,
    (div_le_one h.pos).mpr ((add_le_add le_rfl hx.2).trans (hi.add_one_le int_tabCard hlt))⟩

lemma cover {x} (hx : x ∈ Set.Icc 0 1) :
    ∃ i, ∃ y ∈ Set.Icc 0 1, x = r.chunk i y := by
  obtain ⟨i, hi⟩ := h.floor (x:=x*r.n) ⟨mul_nonneg hx.1 h.pos.le,
    mul_le_of_le_one_left h.pos.le hx.2⟩
  exact ⟨i, _, hi, (eq_div_iff h.pos.ne').mpr (by ring)⟩

lemma diff (i) {x y q} (hx : Price q (x - y)) :
    Price (p + q) (r.chunk i x - r.chunk i y) := by
  rw [Radix.chunk, Radix.chunk, ← sub_div, add_sub_add_left_eq_sub]
  exact (hx.div h.size.low).mono (by linarith only)

lemma fine {x} (hx : x ∈ Set.Icc 0 1) : ∃ i, Price p (x - r.chunk i 0) := by
  obtain ⟨i, y, hy, rfl⟩ := h.cover hx
  have hp : Price 0 (y - 0) := by rw [sub_zero]; exact ExactPrice.one.price.of_le hy.1 hy.2
  exact ⟨i, (h.diff i hp).mono (by simp)⟩

lemma read {A R : Type} [Reps A R] {f : A → r.d} {g : A → K}
    (hf : Lifts f) (hg : Lifts g) :
    Lifts (fun a => r.chunk (f a) (g a)) :=
  ((hf.post h.lift).add hg).div (.const _) (fun _ _ => h.pos.ne')

end OK
end Radix

/-! ## Segments -/

structure Strip where
  left : K
  right : K

namespace Strip

def set (s : Strip) := Set.Icc s.left s.right
def len (s : Strip) := s.right - s.left
def atPt (s : Strip) (x : K) := s.left + s.len*x

variable {s : Strip}

lemma mem (h : 0 ≤ s.len) {x} (hx : x ∈ Set.Icc 0 1) : s.atPt x ∈ s.set :=
  ⟨le_add_of_nonneg_right (mul_nonneg h hx.1), (add_le_add le_rfl
    (mul_le_of_le_one_right h hx.2)).trans (by simp [len])⟩

lemma cover {y} (hy : y ∈ s.set) : ∃ x ∈ Set.Icc 0 1, y = s.atPt x := by
  rcases (hy.1.trans hy.2).lt_or_eq with lt|e
  · have p : 0 < s.len := sub_pos.mpr lt
    exact ⟨(y - s.left)/s.len,
      ⟨div_nonneg (sub_nonneg.mpr hy.1) p.le,
        (div_le_one p).mpr (sub_le_sub hy.2 le_rfl)⟩,
      by rw [atPt, mul_div_cancel₀ _ p.ne']; ring⟩
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
      rw [atPt, mul_zero, add_zero]
      exact le_antisymm (hy.2.trans e.ge) hy.1⟩

lemma diff (s : Strip) (x y) : s.atPt x - s.atPt y = s.len*(x - y) := by unfold atPt; ring

end Strip

lemma sep {x y : K} (hx : IntK x) (hy : IntK y) (e : x ≠ y) :
    1 ≤ |x - y| := by
  rcases lt_or_gt_of_ne e with l|l
  · rw [abs_of_neg (sub_neg.mpr l)]; linarith only [hx.add_one_le hy l]
  · rw [abs_of_pos (sub_pos.mpr l)]; linarith only [hy.add_one_le hx l]

lemma turn_zero : Turn 0 := by simp [Turn]

lemma pi_lo : (2:K) ≤ K.pi := by
  simpa only [map_ofNat, K.pi] using K.real_strictMono.monotone Real.two_le_pi

lemma pi_hi : K.pi ≤ (4:K) := by
  simpa only [map_ofNat, K.pi] using K.real_strictMono.monotone Real.pi_le_four

lemma short_turn {t} (h : Turn t) (e : |t| ≤ 3) : t = 0 := by
  have p : (3:K) < 2*K.pi := by linarith only [pi_lo]
  have pos : 0 < 2*K.pi := lt_trans (by norm_num) p
  by_contra ne
  have q := sep h .zero (div_ne_zero ne pos.ne')
  rw [sub_zero, abs_div, abs_of_pos pos] at q
  exact q.not_gt ((div_lt_one pos).mpr (e.trans_lt p))

lemma oneCircle (x : K) :
    ∃ t, Turn t ∧ 0 ≤ x - t ∧ x - t ≤ 2*K.pi := by
  have pos : (0:K) < 2*K.pi := mul_pos (by norm_num) K.pi_pos
  obtain ⟨n, hn, hl, hu⟩ := IntK.exists_floor (x/(2*K.pi))
  exact ⟨_, by rw [Turn, mul_div_cancel_right₀ _ pos.ne']; exact hn,
    sub_nonneg.mpr ((le_div_iff₀ pos).mp hl),
    by linarith only [(div_lt_iff₀ pos).mp hu]⟩

end

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {i : Program b}

lemma mesh_pos : 0 < b.mesh := by eprice [b.yr.pos]

lemma times (h : b.Ready) :
    100*b.w < b.mesh ∧ 20*b.mesh < b.postage ∧ b.postage < b.d := by
  rw [h.width, Book.fare]
  eprice [b.yr.pos]

/-! ## Angular apertures -/

/-- Four segments in the s coordinate (turn period 2π). -/
structure Apertures (b : Book) (g : Fin 4 → Strip) : Prop where
  len (j) : (g j).len ∈ Set.Icc 0 2
  low (j) : Low b.w (g j).len
  mem {j x} : x ∈ (g j).set →
    b.ann.a*x ∈ Glass.eyes b.ann ∧ b.dial.Ap b.ann 600 (b.ann.a*x)
  cover {y} : b.dial.Ap b.ann 601 y →
    ∃ j t, Turn t ∧ y/b.ann.a - t ∈ (g j).set

private def four (j : Fin 4) : Strip := ⟨2*j.val, 2*j.val + 2⟩

omit [Request] [Design] [Forecast] in
private lemma four_cover {x : K} (hl : 0 ≤ x) (hu : x ≤ 8) :
    ∃ j, x ∈ (four j).set := by
  simp only [four, Strip.set, Set.mem_Icc]
  rcases le_total x 2 with h|h
  · exact ⟨0, by simp [hl, h]⟩
  rcases le_total x 4 with k|k
  · exact ⟨1, by norm_num; exact ⟨h, k⟩⟩
  rcases le_total x 6 with l|l
  · exact ⟨2, by norm_num; exact ⟨k, l⟩⟩
  exact ⟨3, by norm_num; exact ⟨l, hu⟩⟩

private lemma private_case (h : b.Ready) (ho : b.ann.orient = 1) : Apertures b four := by
  have e (j) : (four j).len = (2:K) := by simp [Strip.len, four]
  constructor
  · simp [e]
  · intro j
    rw [e]
    exact Low.mono (by zprice []) (w_pos h).le
  · rintro j x ⟨hl, hu⟩
    refine ⟨⟨Or.inl ho, ?_⟩, Or.inl ho⟩
    rw [mul_div_cancel_left₀ _ h.regular.a.pos.ne']
    have hb : (j.val : K) < 4 := by exact_mod_cast j.isLt
    exact abs_le.mpr ⟨(by norm_num : (-100:K) ≤ 0).trans
        (le_trans (by dsimp only [four]; positivity) hl),
      hu.trans (by dsimp only [four]; linarith only [hb])⟩
  · intro y _
    obtain ⟨t, ht, hl, hu⟩ := oneCircle (y/b.ann.a)
    obtain ⟨j, hj⟩ := four_cover hl (hu.trans (by linarith only [pi_hi]))
    exact ⟨j, t, ht, hj⟩

lemma centers (h : b.Ready) (j) : b.ann.center j ∈ Set.Icc (-10) 10 := by
  obtain ⟨l, r⟩ := h.regular.offL
  obtain ⟨s, t⟩ := h.regular.offR
  fin_cases j <;> simp [Ann.center] <;>
    constructor <;> linarith only [l, r, s, t, pi_lo, pi_hi, h.regular.door.pos]

lemma aperture_width (h : b.Ready) :
    b.ann.door/4 < b.dial.edge b.ann 600 / b.ann.a ∧
    b.dial.edge b.ann 600 / b.ann.a < b.ann.door := by
  have hp : 0 < b.dial.Δ := mon_pos _
  have e : ExactPrice (b.f * Dial.room b.page) b.dial.Δ := ExactPrice.mon _
  have p : High (b.w + b.w) (2400*b.dial.Δ) := ((Price.ofNat 2400).mul e.price).high (by
    rw [h.width, Book.fare]
    eprice [b.yr.pos])
  have d := p.abs_lt ((low h.regular.a).mul (low h.regular.door))
  rw [abs_of_pos (mul_pos (by norm_num) hp), abs_of_pos
    (mul_pos h.regular.a.pos h.regular.door.pos)] at d
  rw [lt_div_iff₀ h.regular.a.pos, div_lt_iff₀ h.regular.a.pos, Dial.edge]
  constructor <;> linarith only [d, hp]

lemma apertures (h : b.Ready) : ∃ g, Apertures b g := by
  by_cases ho : b.ann.orient = 1
  · exact ⟨_, private_case h ho⟩
  let r := b.dial.edge b.ann 600 / b.ann.a
  let g (j) : Strip := ⟨b.ann.center j - r, b.ann.center j + r⟩
  have ha := h.regular.a.pos
  have hd := h.regular.door.pos
  obtain ⟨lr, ur⟩ : b.ann.door/4 < r ∧ r < b.ann.door := aperture_width h
  have h1 : r ≤ 1 := by linarith only [ur, h.regular.offL.1, h.regular.offL.2]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [Strip.len, g]
    constructor <;> linarith only [lr, hd, h1]
  · intro j
    have l : Low b.w (b.ann.door/2) := by
      simpa using (low h.regular.door).div (Price.ofNat 2) (by norm_num)
    exact low_of_le l (by positivity) (by dsimp only [Strip.len, g]; linarith only [lr])
  · rintro j x ⟨hl, hu⟩
    dsimp only [g] at hl hu
    have e : |x - (b.ann.center j + 0)| ≤ r := by
      rw [abs_le]; constructor <;> linarith only [hl, hu]
    constructor
    · unfold Glass.eyes
      rw [Set.mem_ofPred, mul_div_cancel_left₀ _ ha.ne']
      obtain ⟨l, u⟩ := centers h j
      exact ⟨.inr ⟨j, 0, turn_zero, e.trans_lt ur⟩, by
        rw [abs_le]; constructor <;> linarith only [hl, hu, h1, l, u]⟩
    refine .inr ⟨j, 0, turn_zero, fun z hz => ?_⟩
    have p : 0 < K.real z := by simpa only [map_zero] using K.real_strictMono hz
    rw [← mul_sub, abs_mul, abs_of_pos ha, mul_comm]
    exact ((le_div_iff₀ ha).mp e).trans (le_add_of_nonneg_right
      (mul_nonneg p.le (mon_pos _).le))
  · intro y hy
    obtain ⟨j, t, ht, hj⟩ := hy.resolve_left ho
    have e : |y/b.ann.a - t - b.ann.center j| ≤ r := by
      rw [show _ - _ - _ = (y - b.ann.a*(b.ann.center j + t))/b.ann.a by field_simp; ring,
        abs_div, abs_of_pos ha]
      exact div_le_div_of_nonneg_right ((hj 1 zero_lt_one).trans
        (by rw [map_one]; unfold Dial.edge; exact le_of_eq (by ring))) ha.le
    obtain ⟨l, u⟩ := abs_le.mp e
    exact ⟨j, t, ht, by
      constructor <;> dsimp only [g] <;> linarith only [l, u]⟩

/-! ## Days -/

/-- The cut purpose also serves as fallback for a dummy loom slot. -/
def rectify : Purpose b.page → Purpose b.page
  | .loom j => if j.val = 0 then .cut else .loom j
  | p => p

def last (b : Book) : K := Rung.steps b.page + 2 - 0.125/span

def run : Purpose b.page → Strip
  | .cut => ⟨-0.20, 0.20⟩
  | .star j => ⟨j.val - 0.33,
      if j.val = Rung.steps b.page then last b else j.val + 0.73⟩
  | .loom j => ⟨j.val, j.val⟩

omit [Request] [Design] [Forecast] in
lemma span_large : (1:K) < span := by
  simpa only [abs_of_pos (show 0 < span from K.logSize_pos), abs_one] using span_long.lt

lemma last_range : last b ∈
    Set.Icc (Rung.steps b.page + 1 : K) (Rung.steps b.page + 2) := by
  have l : (0:K) ≤ 0.125/span := div_nonneg (by norm_num) K.logSize_pos.le
  have u : (0.125:K)/span ≤ 1 :=
    (div_le_one K.logSize_pos).mpr (le_trans (by norm_num) span_large.le)
  unfold last
  constructor <;> linarith only [l, u]

lemma run_len (p : Purpose b.page) : (run p).len ∈ Set.Icc 0 3 := by
  cases p with
  | cut => norm_num [run, Strip.len]
  | loom => simp [run, Strip.len]
  | star j =>
    obtain ⟨l, u⟩ := last_range (b:=b)
    dsimp only [run, Strip.len]
    split
    · rename_i e; rw [e]; constructor <;> linarith only [l, u]
    · constructor <;> linarith only

lemma idempotent (p : Purpose b.page) : rectify (rectify p) = rectify p := by
  cases p with
  | cut | star => rfl
  | loom j => by_cases h : j.val = 0 <;> simp [rectify, h]

lemma zone {a : Atlas b} (hs : a.stretch = span) (p d) :
    a.Zone p d ↔ rectify p = p ∧ d ∈ (run p).set := by
  cases p with
  | cut => simp [Zone, rectify, run, Strip.set, abs_le]
  | loom j =>
    by_cases h : j.val = 0 <;> simp [Zone, rectify, run, Strip.set, h]
  | star j =>
    simp only [Zone, rectify, run, Strip.set, true_and, Set.mem_Icc]
    refine and_congr (by constructor <;> intro e <;> linarith only [e]) ?_
    split
    · rw [depth, FieldData.depth, hs, last, le_sub_comm, div_le_iff₀
        (show 0 < span from K.logSize_pos), ← mul_assoc,
        mul_le_mul_iff_left₀ (pow_pos delta_pos 2)]
    · constructor <;> intro e <;> linarith only [e]

/-! ## Choosing active jobs -/

lemma packet (h : b.Ready) {y} : Glass.window b.d y ⊆ b.ann.pocketBand := by
  intro p hp
  have k := h.regular
  have up := (hp.1.div (low k.a)).high (show b.w < _ by
    linarith only [small h, w_pos h])
  have l := up.abs_lt (low k.quiet)
  rw [abs_of_pos k.quiet.pos] at l
  change |b.ann.pdag + p 2 / b.ann.a - b.ann.p₀| < b.ann.wide
  rw [add_sub_right_comm]
  refine (abs_add_le ..).trans_lt ?_
  linarith only [k.pdag, l, k.quiet_small, k.near_small, k.quiet.pos]

omit [Request] [Design] [Forecast] in
lemma center (d y) : Glass.center y ∈ Glass.window d y := by
  change Price _ 0 ∧ Price _ (y - y)
  rw [sub_self]
  exact ⟨.zero, .zero⟩

open Ultra

/- Branch on the sign, with either choice possible at exact zero. -/

omit [Request] [Design] [Forecast] in
lemma branch {A R : Type} [Reps A R] [DiscreteZ A] {f : A → K} {u}
    (h : LiftsOn f u) :
    ∃ k, LiftsOn k u ∧ ∀ a ∈ u, (k a → 0 ≤ f a) ∧ (0 < f a → k a) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨fun a => Ev (0 < g (rep a)), ⟨fun x => 0 < g x, ?_⟩, fun a ha =>
    let hx := hg ha (.rep a)
    ⟨fun e => hx.nonneg (e.mono fun h => h.le), hx.ev_pos⟩⟩
  intro a _ x hx
  refine (Reads.congr (reads_prop_iff.mpr Iff.rfl) ?_)
  filter_upwards [(Reads.rep a).ev_eq hx] with j e
  rw [e]

omit [Request] [Design] [Forecast] in
lemma lift_center : Lifts Glass.center := by
  apply LiftsOn.pi
  intro j
  fin_cases j
  · exact .const 0
  · exact .const 0
  · exact .const 0
  · exact .id

lemma activate (h : Data i) {C : Tablet} {y : C → K}
    (hy : Lifts y) (he : ∀ c, y c ∈ Glass.eyes b.ann)
    (g : G.Hue b.page) :
    ∃ flag : C → Prop, Lifts flag ∧
      (∀ c, flag c → i.s.Tone (y c) g) ∧
      (∀ c, flag c → ∀ p ∈ Glass.window b.d (y c), 0.75 ≤ Sprite.pad b i.r g p) ∧
      (∀ c, ∀ p ∈ Glass.window b.d (y c), 0.78 ≤ Sprite.pad b i.r g p → flag c) := by
  have k := h.sprite
  have hp := (k.pad g).comp (hy.post lift_center)
    (fun _ _ => packet h.ready (center b.d _))
  obtain ⟨f, hf, hg⟩ := branch (hp.sub (.const 0.76))
  have hi c (hc : f c) := sub_nonneg.mp ((hg c trivial).1 hc)
  refine ⟨f, hf, fun c e => k.tone (he c)
    (le_trans (by norm_num) (hi c e)), ?_, ?_⟩
  · intro c e p hp
    have h1 := hi c e
    obtain ⟨l, _⟩ := abs_le.mp (k.approx (he c) p hp (.inr (le_trans (by norm_num) h1)))
    linarith only [l, h1]
  · intro c p hp e
    obtain ⟨_, u⟩ := abs_le.mp (k.approx (he c) p hp (.inl (le_trans (by norm_num) e)))
    exact (hg c trivial).2 (by linarith only [u, e])

def enable (f : G.Hue b.page → Prop) : Job b.page → Prop
  | .cut t => f t.1
  | _ => True

/-! ## The mixed grid -/

structure Grid (b : Book) where
  strips : Fin 4 → Strip
  coarse : Radix
  fine : Radix

namespace Grid
variable (g : Grid b)

/-- Fine address (excluding the job itself). -/
abbrev Key := Purpose b.page × g.fine.d × Fin 4 × g.fine.d

local instance : Nonempty (Purpose b.page) := ⟨.cut⟩

abbrev cells : Tablet := .of (g.coarse.d × g.Key)

def purpose (c : g.cells) := rectify c.2.1
def rho (c : g.cells) := (run (g.purpose c)).atPt (g.fine.chunk c.2.2.1 0)
def abscissa (c : g.cells) := g.coarse.chunk c.1 (g.fine.chunk c.2.2.2.2 0)
def theta (c : g.cells) := (g.strips c.2.2.2.1).atPt (g.abscissa c)
def y (c : g.cells) := b.ann.a * g.theta c

def sheet (rank : g.Key × Job b.page → K) (flag : G.Hue b.page → g.cells → Prop) :
    Sheet b.page where
  Cell := g.cells
  purpose := g.purpose
  rho := g.rho
  y := g.y
  lane c j := rank (c.2, j)
  pulse c j := 0.21 + mon b.postage * rank (c.2, j)
  works c j := g.purpose c = j.purpose ∧ enable (fun t => flag t c) j

structure Suitable : Prop where
  ready : b.Ready
  apertures : Apertures b g.strips
  coarse : g.coarse.OK (b.d - b.mesh)
  fine : g.fine.OK (4*b.mesh)

variable {g}

lemma make (h : b.Ready) : ∃ g : Grid b, g.Suitable := by
  obtain ⟨_, hr, hd⟩ := times h
  have hm := mesh_pos (b:=b)
  obtain ⟨a, ha⟩ := apertures h
  obtain ⟨c, hc⟩ := Radix.make (b.d - b.mesh) (by linarith only [hr, hd, hm])
  obtain ⟨f, hf⟩ := Radix.make (4*b.mesh) (by positivity)
  exact ⟨⟨a, c, f⟩, h, ha, hc, hf⟩

omit [Request] [Design] [Forecast] [Zoom] in
lemma zero_mem {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    0 ∈ Set.Icc (0:R) 1 := ⟨le_rfl, zero_le_one⟩

namespace Suitable

variable (h : g.Suitable)
include h

lemma turn_data (c) : g.theta c ∈ (g.strips c.2.2.2.1).set :=
  Strip.mem (h.apertures.len _).1 (h.coarse.chunk _ (h.fine.chunk _ zero_mem))

lemma eye (c) : g.y c ∈ Glass.eyes b.ann := (h.apertures.mem (h.turn_data c)).1

lemma angle (c) : b.dial.Ap b.ann 600 (g.y c) := (h.apertures.mem (h.turn_data c)).2

lemma zone (c) {a : Atlas b} (hs : a.stretch = span) : a.Zone (g.purpose c) (g.rho c) :=
  (Maker.zone hs ..).mpr
    ⟨idempotent _, Strip.mem (run_len _).1 (h.fine.chunk _ zero_mem)⟩

lemma cover {a : Atlas b} (hs : a.stretch = span) {p d y}
    (hz : a.Zone p d) (hy : b.dial.Ap b.ann 601 y) :
    ∃ c, g.purpose c = p ∧ Price b.mesh (g.rho c - d) ∧
      ∃ t : K, Turn t ∧ Price (b.d + b.mesh) (y - (g.y c + b.ann.a * t)) := by
  obtain ⟨hp, hd⟩ := (Maker.zone hs ..).mp hz
  obtain ⟨x, hx, rfl⟩ := Strip.cover hd
  obtain ⟨n, hn⟩ := h.fine.fine hx
  obtain ⟨j, t, ht, hj⟩ := h.apertures.cover hy
  obtain ⟨z, hz, ez⟩ := Strip.cover hj
  obtain ⟨m, w, hw, rfl⟩ := h.coarse.cover hz
  obtain ⟨k, hk⟩ := h.fine.fine hw
  refine ⟨⟨m, p, n, j, k⟩, hp, ?_, t, ht, ?_⟩
  · change Price _ ((run (rectify p)).atPt _ - _)
    rw [hp, Strip.diff]
    obtain ⟨l, u⟩ := run_len p
    have hn' := hn.neg
    rw [neg_sub] at hn'
    exact (((Price.ofNat 3).of_le l u).mul hn').mono
      (by linarith only [mesh_pos (b:=b)])
  · let c : g.cells := ⟨m, p, n, j, k⟩
    rw [show y - (g.y c + b.ann.a*t) = b.ann.a*(y/b.ann.a - t - g.theta c) by
      unfold Grid.y; rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ready.regular.a.pos.ne']; ring,
      ez]
    change Price _ (_ * (_ - (g.strips j).atPt (g.abscissa c)))
    rw [Strip.diff]
    obtain ⟨l, u⟩ := h.apertures.len j
    exact (h.ready.regular.a.val.mul (((Price.ofNat 2).of_le l u).mul
      (h.coarse.diff m hk))).mono
        (by linarith only [(times h.ready).1, w_pos h.ready])

omit h [Request] [Design] [Forecast] in
lemma short {s : Strip} {x y : K} (hx : x ∈ s.set) (hy : y ∈ s.set) :
    |x - y| ≤ s.len :=
  abs_sub_le_iff.mpr ⟨sub_le_sub hx.2 hy.1, sub_le_sub hy.2 hx.1⟩

lemma unique {c c' t} (ht : Turn t)
    (hy : Price b.d (g.y c - (g.y c' + b.ann.a*t)))
    (hk : c.2 = c'.2) : c = c' := by
  have l := short (h.turn_data c)
    (show g.theta c' ∈ _ from hk.symm ▸ h.turn_data c')
  have k := hy.div (low h.ready.regular.a)
  rw [Grid.y, Grid.y, ← mul_add, ← mul_sub, mul_div_cancel_left₀ _ h.ready.regular.a.pos.ne',
    ← sub_sub] at k
  have tz : t = 0 := by
    have e := (k.high (show 0 < _ by
      linarith only [small h.ready, w_pos h.ready])).abs_lt_mon
    rw [mon_zero] at e
    obtain ⟨l1, u1⟩ := abs_le.mp (l.trans (h.apertures.len _).2)
    obtain ⟨l2, u2⟩ := abs_lt.mp e
    apply short_turn ht
    rw [abs_le]
    constructor <;> linarith only [l1, l2, u1, u2]
  subst t
  rw [sub_zero] at k
  unfold theta abscissa Radix.chunk at k
  rw [hk, Strip.diff] at k
  have low := h.apertures.low c'.2.2.2.1
  have diff := k.div low
  rw [mul_div_cancel_left₀ _ low.ne_zero, ← sub_div,
    add_sub_add_right_eq_sub] at diff
  have digit := diff.mul h.coarse.size.price
  rw [div_mul_cancel₀ _ h.coarse.pos.ne'] at digit
  have e := (digit.high (show 0 < _ by
    linarith only [(times h.ready).1, w_pos h.ready])).abs_lt_mon
  rw [mon_zero] at e
  exact Prod.ext (h.coarse.inj (by
    by_contra ne
    exact e.not_ge (sep (h.coarse.mem _).1 (h.coarse.mem _).1 ne))) hk

lemma key_price : Price (-8*b.mesh) (tabCard g.Key) := by
  unfold Key
  rw [tabCard_prod, tabCard_prod, tabCard_prod, tabCard_fintype, tabCard_fin]
  have p := h.fine.size.price
  exact ((Price.natCast _).mul (p.mul ((Price.natCast 4).mul p))).mono (by linarith only)

lemma rank_price : Price (-8*b.mesh) (tabCard (g.Key × Job b.page)) := by
  rw [tabCard_prod, tabCard_fintype (A:=Job b.page)]
  simpa using h.key_price.mul (Price.natCast (A:=K) (Fintype.card (Job b.page)))

lemma size : Price (-3*b.d) (tabCard g.cells) := by
  change Price _ (tabCard (g.coarse.d × g.Key))
  rw [tabCard_prod]
  obtain ⟨_, hp, hd⟩ := times h.ready
  exact (h.coarse.size.price.mul h.key_price).mono (by
    linarith only [hp, hd, mesh_pos (b:=b)])

omit h in
lemma purpose_read : Lifts g.purpose :=
  LiftsOn.id.snd.fst.standard rectify

lemma rho_read : Lifts g.rho :=
  (purpose_read.standard (fun p => (run p).left)).add
    ((purpose_read.standard (fun p => (run p).len)).mul
      (h.fine.read LiftsOn.id.snd.snd.fst (.const 0)))

lemma y_read : Lifts g.y := by
  have x : Lifts g.abscissa := h.coarse.read (.fst .id)
    (h.fine.read (LiftsOn.id.snd.snd.snd.snd) (.const 0))
  have j : Lifts (fun c : g.cells => c.2.2.2.1) := LiftsOn.id.snd.snd.snd.fst
  exact (LiftsOn.const _).mul ((j.standard (fun i => (g.strips i).left)).add
    ((j.standard (fun i => (g.strips i).len)).mul x))

lemma readable {rank flag} (hr : Lifts rank) (hf : ∀ t, Lifts (flag t)) :
    (g.sheet rank flag).Readable := by
  have l (j) : Lifts (fun c : g.cells => rank (c.2, j)) :=
    (LiftsOn.id.snd.pair (.const j)).post hr
  refine ⟨purpose_read, h.y_read, h.rho_read, LiftsOn.pi (fun j => ?_),
    LiftsOn.pi l, LiftsOn.pi (fun j =>
      (LiftsOn.const _).add ((LiftsOn.const _).mul (l j)))⟩
  apply LiftsOn.and (purpose_read.eq (.const _))
  cases j with
  | cut t => exact hf _
  | loom | star => exact .const True

lemma postage {x} (hx : Price (-8*b.mesh) x) :
    Price (-b.postage) x ∧
    0.21 + mon b.postage * x ∈ Set.Icc (0.2:K) 0.3 := by
  have p : -b.postage < -8*b.mesh := by
    linarith only [(times h.ready).2.1, mesh_pos (b:=b)]
  obtain ⟨l, u⟩ := abs_lt.mp ((((ExactPrice.mon _).price.mul hx).high
    (show 0 < b.postage + _ by linarith only [p])).abs_lt
      (show Low 0 (0.01 : K) by zprice []))
  rw [abs_of_pos (by norm_num : (0:K)<0.01)] at l u
  refine ⟨hx.mono p.le, ?_⟩
  constructor <;> linarith only [l, u]

omit h in
lemma pulse {x y} (hx : IntK x) (hy : IntK y)
    (e : High b.postage (0.21 + mon b.postage*x - (0.21 + mon b.postage*y))) : x = y := by
  by_contra ne
  have e := e.abs_lt_mon
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (mon_pos _)] at e
  exact e.not_ge (le_mul_of_one_le_right (mon_pos _).le (sep hx hy ne))

lemma calendar (d : Data i) : ∃ u, Calendar i u := by
  obtain ⟨r, hr, hi, hg⟩ := TableTheory.enumerate (A := g.Key × Job b.page)
  choose f hf ht hp hs using activate d h.y_read h.eye
  refine ⟨g.sheet r f, h.readable hr hf, ?_, fun _ _ _ =>
    ⟨fun t e => ht _ _ e.2, fun t e => hp _ _ e.2,
     fun t e _ h k => ⟨e, hs _ _ _ h k⟩⟩⟩
  intro l w t
  let a : Atlas b := ⟨field l w, g.sheet r f, t⟩
  change SheetOK a
  have mem x := Set.ext_iff.mp hg (r x) |>.mp ⟨x, rfl⟩
  have int c j : IntK (a.lane c j) := (mem _).1
  have post (c : g.cells) j :=
    h.postage (h.rank_price.of_le (mem (c.2, j)).2.1 (mem _).2.2.le)
  have uniq {c c' j j'} (hn : a.Neighbors c c') (e : a.lane c j = a.lane c' j') :
      c = c' ∧ j = j' := by
    obtain ⟨_, ht, hy⟩ := hn
    obtain ⟨ek, ej⟩ := Prod.mk.inj (hi e)
    exact ⟨h.unique ht hy ek, ej⟩
  exact ⟨h.eye, h.angle, fun c => h.zone c rfl,
    fun e => e.1, fun _ e => ⟨e, trivial⟩, fun e => ⟨e, trivial⟩,
    h.size, int, fun c j => (post c j).1, fun c j => (post c j).2,
    uniq, fun hn e => uniq hn (pulse (int ..) (int ..) e), h.cover rfl⟩

end Suitable
end Grid

/-- Set the stage. -/
lemma stage [FrameTheory] [Test] (h : Data i) : ∃ a, Stage i a := by
  obtain ⟨_, k⟩ := Grid.make h.ready
  obtain ⟨_, g⟩ := k.calendar h
  exact set_stage h g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
