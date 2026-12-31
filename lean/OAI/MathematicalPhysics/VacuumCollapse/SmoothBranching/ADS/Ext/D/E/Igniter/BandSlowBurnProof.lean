module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Igniter.BandSlowMask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Igniter.BandSlowIgniter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowPurse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bands
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# Cut shots

Construction for `Igniter.Law` (ADS `dann`, F.D10). We use
`Paint` for mask factors (weak slowness on the unmarked badges,
strong given slowness on the marker). Combine with the
`Microwave` two-intercept synthesis (free letters carried by the
marker; cash and echoed frequencies).

See `Bench.shot` for assignments; then local budget tests,
motion along mask probes, opening the receipt and applying
the mask and two-intercept identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Igniter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc Place G.Head Engine Engine.Aurora Engine.Microwave
open scoped FastAdd Classical

section
variable [Zoom]

private lemma little_abs {x y : K} (h : x ≺ₖ₀ y) : |x| ≤ |y| := by
  simpa using klittle_base_iff.mp h 1 zero_lt_one

private lemma taper_small {x y : K} (h : x ≺ₖ₀ y) (ne : y ≠ 0) :
    taper (x/y) = 1 := by
  apply taper_one
  rw [abs_div, div_le_one (abs_pos.mpr ne)]
  exact little_abs h

private lemma taper_knot {x y : K} (h : taper (x/y) ≠ 0) (ne : y ≠ 0) :
    x ≲ₖ y := by
  refine kbound_iff.mpr ⟨2,by norm_num, ?_⟩
  rw [map_ofNat, ← div_le_iff₀ (abs_pos.mpr ne), ← abs_div]
  exact taper_bound h

end

variable [Request] [Design] [Forecast] [Zoom]

private lemma lone {m : Menu} {t : Target m} {x y : K}
    (h : ∀ p r, t.embed x p r ≺ₖ₀ y) :
    x ≺ₖ₀ y := by
  specialize h t.pool
  simp only [Purse.embed_self, Label.single, Label.ofCounts] at h
  generalize t.vertex = v at h
  cases v using Fin.lastCases with
  | last =>
    simpa [Ne.symm (Fin.castSucc_ne_last _)] using (h 0).neg
  | cast i =>
    simpa only [ite_eq_left, ite_eq_right i.castSucc_ne_last, sub_zero] using h i

structure Bench (b : Book) where
  j : Jar b
  install : Board j.a
  supply : Supply j install
  s : ℝ
  ok : s ∈ Set.Ioc 0 0.75

variable {b : Book}

namespace Bench

variable (B : Bench b)

abbrev a := B.j.a
abbrev g := B.j.g
abbrev stage := agenda B.j B.s
abbrev level := B.stage.program.level
abbrev day := Widths.day b B.s
abbrev time := vintage 0 B.level

include B
lemma pos : 0 < b.f := B.supply.pane.pos

lemma valid : (Age.cut B.s).Valid b := Age.cut_valid b ⟨B.ok.1.le,B.ok.2⟩

lemma lev : B.level ∈ Set.Icc 0 1 := B.valid.level

lemma lev_pos : 0 < B.level := div_pos B.ok.1 (by positivity)

lemma future : B.s < B.time := B.valid.vintage_new le_rfl B.lev.1

lemma finite : B.time ∈ Set.Icc 0 (Rung.steps b.page + 1 : ℝ) := by
  refine ⟨(B.ok.1.trans B.future).le, ?_⟩
  unfold time vintage
  linarith only [B.lev.2, Nat.cast_nonneg (α := ℝ) (Rung.steps b.page)]

lemma gentle : Gentle b B.day :=
  ⟨(B.valid.width_x B.pos).1, (B.valid.width_x B.pos).2, (B.valid.width_time B.pos).2⟩

lemma knob_ne : knob B.g.limit 0 ≠ 0 :=
  (knob_huge B.supply.limit ⟨le_rfl,zero_le_one⟩).pos.ne'

lemma tick_ne (t) : tickKnob B.g 0 t ≠ 0 :=
  mul_ne_zero (B.supply.mesh t) B.knob_ne

lemma knob_step : knob B.g.limit 0 ≺ₖ₀ knob B.g.limit B.level :=
  (knob_strict B.supply.limit le_rfl B.lev_pos B.lev.2).little

lemma tick_step (t) : tickKnob B.g 0 t ≺ₖ₀ tickKnob B.g B.level t := by
  unfold tickKnob
  rw [mul_comm, mul_comm _ (knob _ B.level)]
  exact B.knob_step.mul_bound .rfl

lemma knob_price : Price 0 (knob B.g.limit B.level) :=
  B.supply.price.of_abs_le (little_abs (knob_lt B.supply.limit B.lev).little)

lemma tick_price (t) : Price (-(b.f * t.band.grid)) (tickKnob B.g B.level t) := by
  simpa using (B.supply.tick t).mul B.knob_price

lemma cost0 : 0 ≤ cost b B.level :=
  le_trans (by eprice [B.pos]) ((cost_strict B.pos).monotone B.lev.1)

lemma costCash : b.dayT B.time + b.i 1 ≤ cost b B.level :=
  calc
    _ ≤ b.tz + b.i 1 := by gcongr; exact (Book.dayT_range B.pos B.finite).2
    _ ≤ cost b 0 := by eprice [B.pos]
    _ ≤ _ := (cost_strict B.pos).monotone B.lev.1

lemma costEcho : b.dayX B.time ≤ cost b B.level :=
  calc
    _ ≤ b.band := (Book.dayX_range B.pos B.finite).2
    _ ≤ cost b 0 := by eprice [B.pos]
    _ ≤ _ := (cost_strict B.pos).monotone B.lev.1

lemma costCap (t : G.Hue b.page) : cap b.f B.level t ≤ cost b B.level :=
  calc
    _ ≤ cap b.f 1 t := (cap_strict B.pos t).monotone B.lev.2
    _ ≤ cost b 0 := by eprice [B.pos, t.band.gap_bounds]
    _ ≤ _ := (cost_strict B.pos).monotone B.lev.1

lemma costTick (t : G.Hue b.page) : b.f * t.band.grid ≤ cost b B.level :=
  le_trans (by eprice [B.pos, t.band.gap_bounds]) ((cost_strict B.pos).monotone B.lev.1)

/-! ## Public charge taper -/

section
variable (t : Target b.page)

def shade (k h : K) (z : K × K) : KC :=
  (taper (k / knob B.g.limit 0) * taper (h / tickKnob B.g 0 t.hue)) *
  (taper (mon (b.dayT B.time) * (z.1 * b.cashUnit)) *
   taper (mon (b.dayX B.time) * z.2))

lemma shade_price (k h z) : Price 0 (B.shade t k h z) := by
  rw [← zero_add (0:ℝ)]
  apply Price.mul <;>
    rw [← zero_add (0:ℝ)] <;>
    exact (taper_price _).mul (taper_price _)

lemma lifts_shade {A R : Type} [Reps A R] {s : Set A}
    {k h : A → K} {z : A → K × K}
    (hk : LiftsOn k s) (hh : LiftsOn h s) (hz : LiftsOn z s) :
    LiftsOn (fun i => B.shade t (k i) (h i) (z i)) s := by
  simp only [shade, div_eq_mul_inv]
  exact ((lifts_taper (hk.mul (.const _))).mul (lifts_taper (hh.mul (.const _)))).mul
    ((lifts_taper ((LiftsOn.const _).mul (hz.fst.mul (.const _)))).mul
      (lifts_taper ((LiftsOn.const _).mul hz.snd)))

lemma shade_one {k h y} (raw : Raw b.f B.g 0 t.hue (tone t k h y)) {z : K × K}
    (cash : Price (-B.day.time) (z.1 * b.cashUnit))
    (echo : Price (-B.day.x) z.2) :
    B.shade t k h z = 1 := by
  have c : High (-b.dayT B.time) (z.1 * b.cashUnit) :=
    cash.high (neg_lt_neg (dayT_strict B.pos B.future))
  have d : High (-b.dayX B.time) z.2 :=
    echo.high (neg_lt_neg (dayX_strict B.pos B.future))
  have k1 := taper_small (lone (t := t) (x := k) raw.knot) B.knob_ne
  have h1 := taper_small (lone (t := t) (x := h) raw.tick) (B.tick_ne _)
  rw [shade, k1, h1, ← neg_neg (b.dayT B.time), ← neg_neg (b.dayX B.time),
    taper_high c, taper_high d, one_mul, one_mul]

structure Fits (k h : K) (z : K × K) : Prop where
  knot : k ≺ₖ₀ knob B.g.limit B.level
  tick : h ≺ₖ₀ tickKnob B.g B.level t.hue
  cash : Price (-b.dayT B.time) (z.1 * b.cashUnit)
  echo : Price (-b.dayX B.time) z.2

lemma fits {k h z} (ne : B.shade t k h z ≠ 0) :
    B.Fits t k h z := by
  simp only [shade, mul_ne_zero_iff] at ne
  exact ⟨(taper_knot ne.1.1 B.knob_ne).trans_little B.knob_step,
    (taper_knot ne.1.2 (B.tick_ne _)).trans_little (B.tick_step _),
    taper_support (by rw [neg_neg]; exact ne.2.1), taper_support (by rw [neg_neg]; exact ne.2.2)⟩

section
variable {B t} {k h : K} {z : K × K} (u : B.Fits t k h z)
include u

lemma Fits.price : Price 0 k := B.knob_price.of_abs_le (little_abs u.knot)

lemma Fits.tickPrice : Price (-cost b B.level) h :=
  ((B.tick_price t.hue).of_abs_le (little_abs u.tick)).mono (neg_le_neg (B.costTick _))

lemma Fits.price_z : Price (-cost b B.level) z := by
  refine ⟨?_, u.echo.mono (neg_le_neg B.costEcho)⟩
  have hu := u.cash.div B.supply.pane.cash
  rw [mul_div_cancel_right₀ _ B.supply.pane.cash.ne_zero, sub_eq_add_neg, ← neg_add] at hu
  exact hu.mono (neg_le_neg B.costCash)

end

section
variable {m : Menu} (x : Chit m K)

abbrev kn := x (0,.knot)
abbrev ti := x (0,.tick)
abbrev freq : K × K := (x (0,.cash), x (0,.echo))
abbrev foils (γ) := x (0,.foil γ)

end

lemma budget {x : Chit b.page K}
    (dated : (Node.root (.cut t)).Dated x)
    (int : CartInt x) (head : x (0,.head) = 1)
    (u : B.Fits t (kn x) (ti x) (freq x))
    (fo : ∀ γ, Price (-cap b.f B.level t.hue) (foils x γ)) :
    Aurora.Budget B.a B.g B.level (.cut t) x := by
  intro idx
  by_cases h : (Node.root (.cut t)).Live idx
  · rcases idx with ⟨d,r⟩
    have : d = 0 := le_antisymm h (Fin.zero_le _)
    subst d
    refine ⟨int ⟨_,()⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases r with
      | head => rw [head]; exact Price.one.mono (neg_nonpos.mpr B.cost0)
      | cash => exact u.price_z.1
      | echo => exact u.price_z.2
      | knot => exact u.price.mono (neg_nonpos.mpr B.cost0)
      | tick => exact u.tickPrice
      | foil γ => exact (fo γ).mono (neg_le_neg (B.costCap _))
    · rintro (e : r = _); subst r; exact u.cash
    · rintro (e : r = _); subst r; exact u.echo
    · rintro ⟨⟩
    · rintro _ ⟨⟩
    · rintro _ ⟨⟩ ⟨⟩; exact u.knot
    · rintro _ ⟨⟩ ⟨⟩; exact u.tick
    · rintro _ _ ⟨⟩ ⟨⟩; exact fo _
  · rw [dated idx h]
    exact .zero

/-! ## Mask payment -/

def weak (b : Book) (t : Target b.page) := b.f * t.hue.band.gap * 256.99
abbrev strong (b : Book) (t : Target b.page) := b.f * t.hue.band.pulse

abbrev screen := cap b.f B.level t.hue

def paint (k h : K) : Paint where
  fee := weak b t
  screen := B.screen t
  a := k
  b := h / B.g.mesh t.hue
  center := B.g.pool t.pool

lemma weak_pos : 0 < weak b t :=
  mul_pos (mul_pos B.pos t.hue.band.gap_pos) (by norm_num)

lemma weak_lt : weak b t < strong b t := by
  unfold weak strong G.Band.pulse G.Band.grid
  linarith only [mul_pos B.pos t.hue.band.gap_pos]

lemma strong_lt : strong b t < cap b.f 0 t.hue := by
  unfold strong cap G.Band.pulse G.Band.grid
  linarith only [mul_pos B.pos t.hue.band.gap_pos]

lemma cap_lt : cap b.f 0 t.hue < B.screen t :=
  cap_strict B.pos t.hue B.lev_pos

lemma paint_valid {k h z} (u : B.Fits t k h z) (hi : IntK k) :
    (B.paint t k h).Valid :=
  ⟨B.weak_pos t, ((B.weak_lt t).trans (B.strong_lt t)).trans (B.cap_lt t), hi, u.price⟩

lemma visit (c) (hit : B.install c t) (e) : Visit B.a c (ask t e) :=
  ⟨B.supply.works hit,rfl⟩

lemma blink [BlinkLaw] : Blink B.a := B.supply.pane.blink

/-! ## Shots -/

end

section
variable (i : Part) (c : B.a.Cell) (t : Target b.page) (e : Bool) (x : Chit b.page K)

def Gate : Prop :=
  CartInt x ∧ B.install c t ∧ ((ask t e).hit i).Visible x ∧ x (0,.head) = 1 ∧ kn x ≠ 0

/-- Main letter or reserve pulse. -/
def torch (L : Letter B.a) (k h y : K) (z : K × K) : Light :=
  lamps B.a c (ask t e) (L c t e k h y) z i

/-- Launch at these digits, ignoring Gate. -/
def tint (L : Letter B.a) (k h : K) (z : K × K) (v : Tag → K) : Light :=
  (B.shade t k h z * (B.paint t k h).coat dims i v) • B.torch i c t e L k h (v dims.stamp) z

def lamp (L : Letter B.a) : Light :=
  if B.Gate i c t e x then B.tint i c t e L (kn x) (ti x) (freq x) (foils x) else 0

end

def shot (L : Letter B.a) (i : Part) : Shot B.a := fun k =>
  if h : ∃ t e, k.r = (ask t e).hit i then
    B.lamp i k.c h.choose h.choose_spec.choose k.x L
  else 0

lemma shot_hit (L : Letter B.a) (i c t e x) :
    B.shot L i (c,(ask t e).hit i,x) = B.lamp i c t e x L := by
  unfold shot
  split
  · next h =>
    have uniq {t' e'} (he : (ask t e).hit i = (ask t' e').hit i) : t' = t ∧ e' = e := by
      have ha := (Purse.hit_root (.inl rfl) he.symm).1
      have ej : Job.cut t' = Job.cut t := congrArg (fun a => a.node.job) ha
      cases ej
      exact ⟨rfl, eq_of_heq (Ask.mk.inj ha).2⟩
    obtain ⟨a,d⟩ := uniq h.choose_spec.choose_spec
    rw [d,a]
  · next h => exact (h ⟨t,e,rfl⟩).elim

lemma shot_off (L : Letter B.a) (i c r x)
    (h : ¬ ∃ t e, r = (ask t e).hit i) :
    B.shot L i (c,r,x) = 0 := dite_eq_right h

lemma shot_spare {i} (ne : i ≠ dims.mark) (L : Letter B.a) :
    B.shot L i = B.shot 0 i := by
  funext k; simp only [shot,lamp,tint,torch,lamps,ite_eq_right ne]

lemma lamp_mark_add (c t e x) (L L' : Letter B.a) :
    B.lamp dims.mark c t e x (L + L') =
    B.lamp dims.mark c t e x L + B.lamp dims.mark c t e x L' := by
  unfold lamp
  split
  · simp only [tint, torch, lamps, ite_true, Pi.add_apply, msg_add, smul_add]
  · exact (zero_add _).symm

lemma lamp_mark_smul (c t e x) (a : KC) (L : Letter B.a) :
    B.lamp dims.mark c t e x (a • L) = a • B.lamp dims.mark c t e x L := by
  unfold lamp
  split
  · simp only [tint, torch, lamps, ite_true, Pi.smul_apply, msg_smul]
    rw [smul_comm]
  · exact (smul_zero _).symm

def kit : Kit B.a where
  spare := B.shot 0
  draw :=
    { toFun := fun L => B.shot L dims.mark
      map_add' := by
        intro L L'
        funext k
        simp only [Pi.add_apply, shot]
        split
        · exact B.lamp_mark_add ..
        · exact (zero_add _).symm
      map_smul' := by
        intro r L
        funext k
        simp only [Pi.smul_apply, shot, RingHom.id_apply]
        split
        · exact B.lamp_mark_smul ..
        · exact (smul_zero _).symm }

lemma load_draw (L : Letter B.a) :
    load B.kit.spare (B.kit.draw L) = B.shot L := by
  funext i
  by_cases e : i = dims.mark
  · rw [load,e,Function.update_self]; rfl
  rw [load,Function.update_of_ne e, shot_spare B e L]; rfl

/-! ## Liftability -/

variable {i : Part} {t : Target b.page} {e : Bool}

section
variable {α β : Type} [Reps α β] {s : Set α}
  {c : α → B.a.Cell} {x : α → Chit b.page K} {u : α → KV 4}

lemma lifts_gate (hc : LiftsOn c s) (hx : LiftsOn x s)
    (ix : ∀ z ∈ s, CartInt (x z)) :
    LiftsOn (fun z => B.Gate i (c z) t e (x z)) s := by
  let r := (ask t e).hit i
  have hr : LiftsOn (fun z => r.cap (x z)) s := by
    apply LiftsOn.pi
    intro d
    by_cases hd : r.Sees d
    · simp only [Ray.cap_at, ite_eq_left hd]; exact hx.apply d
    · simp only [Ray.cap_at, ite_eq_right hd]; exact .const _
  have ir : ∀ z ∈ s, CartInt (r.cap (x z)) := by
    intro z hz
    refine cartInt_pi.mpr fun d => ?_
    rw [Ray.cap_at]
    split
    · exact cartInt_pi.mp (ix z hz) d
    · exact .zero
  refine LiftsOn.and ((LiftsOn.const True).congr fun z hz => (eq_true (ix z hz)).symm) ?_
  refine (hc.post (B.supply.lift t)).and (.and ?_ (.and ?_ ?_))
  · exact (hr.eq_cartInt hx ir ix).congr fun z _ => propext
      ⟨fun he => he ▸ r.visible _, fun hv => hv.eq⟩
  · exact (hx.apply _).eq_cartInt (.const _) (fun z hz => cartInt_pi.mp (ix z hz) _)
      (fun _ _ => cartInt_k.mpr .one)
  · exact ((hx.apply _).eq_cartInt (.const _) (fun z hz => cartInt_pi.mp (ix z hz) _)
      (fun _ _ => .zero)).not

abbrev Verified (p : ℝ) (L : Letter B.a) := Letter.Valid B.j B.install B.s p L

variable {p : ℝ} {L : Letter B.a} (v : B.Verified p L)
include v

lemma lifts_text {k h y : α → K} {d : α → K} {q : α → KV 4}
    (hc : LiftsOn c s) (hk : LiftsOn k s) (hh : LiftsOn h s) (hy : LiftsOn y s)
    (hd : LiftsOn d s) (hq : LiftsOn q s)
    (hi : ∀ r ∈ s, CartInt (k r,h r,y r)) :
    LiftsOn (fun r => L (c r) t e (k r) (h r) (y r) (d r) (q r)) s :=
  (v.lift t e).comp (hc.pair ((hk.pair (hh.pair hy)).pair (hd.pair hq)))
    (fun _ a => hi _ a)

variable [BlinkLaw]

lemma lifts_torch {k h y : α → K} {z : α → K × K}
    (hc : LiftsOn c s) (hk : LiftsOn k s) (hh : LiftsOn h s) (hy : LiftsOn y s)
    (hz : LiftsOn z s) (hu : LiftsOn u s)
    (hi : ∀ r ∈ s, CartInt (k r,h r,y r))
    (job : ∀ r ∈ s, B.install (c r) t) :
    LiftsOn (fun r => B.torch i (c r) t e L (k r) (h r) (y r) (z r) (u r)) s := by
  by_cases m : i = dims.mark
  · simp only [torch,lamps,ite_eq_left m]
    refine B.blink.msg_liftsOn hc (.const (ask t e)) (fun r a => B.visit t _ (job r a) e)
      ?_ hz hu
    exact B.lifts_text v (hc.comp LiftsOn.id.fst (fun _ a => a.1))
      (hk.comp LiftsOn.id.fst (fun _ a => a.1)) (hh.comp LiftsOn.id.fst (fun _ a => a.1))
      (hy.comp LiftsOn.id.fst (fun _ a => a.1)) LiftsOn.id.snd.fst LiftsOn.id.snd.snd
      (fun r a => hi r.1 a.1)
  simp only [torch,lamps,ite_eq_right m]
  have he : LiftsOn (fun r => if i = dims.mate then (z r).2 else 0) s := by
    by_cases h : i = dims.mate
    · simp only [ite_eq_left h]; exact hz.snd
    · simp only [ite_eq_right h]; exact .const _
  exact (he.pair hu).post B.blink.still_lift

lemma lifts_tint [FourierTheory] (hc : LiftsOn c s) (hx : LiftsOn x s) (hu : LiftsOn u s)
    (ix : ∀ z ∈ s, CartInt (x z))
    (job : ∀ z ∈ s, B.install (c z) t) :
    LiftsOn (fun z =>
      B.tint i (c z) t e L (kn (x z)) (ti (x z)) (freq (x z)) (foils (x z)) (u z)) s := by
  have hz : LiftsOn (fun z => freq (x z)) s := (hx.apply _).pair (hx.apply _)
  refine LiftsOn.mul ((B.lifts_shade t (hx.apply _) (hx.apply _) hz).mul ?_)
    (B.lifts_torch v hc (hx.apply _) (hx.apply _) (hx.apply _) hz hu
      (fun z a => by
        have ci := cartInt_pi.mp (ix z a)
        exact cartInt_prod.mpr ⟨ci _, cartInt_prod.mpr ⟨ci _, ci _⟩⟩) job)
  simp only [paint, div_eq_mul_inv]
  exact Paint.lifts_coat dims i (hx.apply _) ((hx.apply _).mul (.const _))
    (.pi (fun _ => hx.apply _)) _ _ _

lemma lifts_lamp [FourierTheory] (hc : LiftsOn c s) (hx : LiftsOn x s) (hu : LiftsOn u s)
    (ix : ∀ z ∈ s, CartInt (x z)) :
    LiftsOn (fun z => B.lamp i (c z) t e (x z) L (u z)) s := by
  refine (B.lifts_gate (t := t) (e := e) (i := i) hc hx ix).split ?_ ?_
  · refine (B.lifts_tint (i := i) (t := t) (e := e) v
      (hc.mono fun _ a => a.1) (hx.mono fun _ a => a.1) (hu.mono fun _ a => a.1)
      (fun z a => ix z a.1) (fun _ a => a.2.2.1)).congr ?_
    intro z a; simp only [lamp, ite_eq_left a.2]
  · refine (LiftsOn.const 0).congr ?_
    intro z a; simp only [lamp, ite_eq_right a.2]; rfl

end

lemma lifts_shot [FourierTheory] [BlinkLaw] {p L} (v : B.Verified p L) (i) :
    LiftsOn (Function.uncurry (B.shot L i)) {z | CartInt z.1.2.2} := by
  rcases isEmpty_or_nonempty (Ray b.page) with h|h
  · exact (LiftsOn.const 0).congr fun z _ => isEmptyElim z.1.2.1
  refine LiftsOn.glue (fun r z => z.1.2.1 = r)
    (fun r => (LiftsOn.id.fst.snd.fst.eq (.const r)).detect)
    (fun _ _ => ⟨_,rfl⟩) ?_
  intro r
  by_cases hit : ∃ t e, r = (ask t e).hit i
  · obtain ⟨t,e,rfl⟩ := hit
    refine (B.lifts_lamp (i := i) (t := t) (e := e) v LiftsOn.id.fst.fst
      LiftsOn.id.fst.snd.snd LiftsOn.id.snd (fun _ a => a.1)).congr ?_
    rintro ⟨⟨c,r,x⟩,u⟩ ⟨_,hr : r = _⟩
    subst r
    exact congrFun (B.shot_hit ..).symm _
  · refine (LiftsOn.const 0).congr ?_
    rintro ⟨⟨c,r',x⟩,u⟩ ⟨_,hr : r' = _⟩
    subst r'
    exact congrFun (B.shot_off L i c r x hit).symm _

/-! ## Local tests -/

variable {p : ℝ} {L : Letter B.a}

section
variable {c : B.a.Cell} {x : Chit b.page K}

/-- Powered bulb. -/
structure On (i : Part) (c : B.a.Cell) (t : Target b.page) (e : Bool)
    (x : Chit b.page K) (L : Letter B.a) : Prop where
  int : CartInt x
  job : B.install c t
  visible : ((ask t e).hit i).Visible x
  head : x (0,.head) = 1
  knot : kn x ≠ 0
  shade : B.shade t (kn x) (ti x) (freq x) ≠ 0
  coat : (B.paint t (kn x) (ti x)).coat dims i (foils x) ≠ 0
  torch : B.torch i c t e L (kn x) (ti x) (foils x dims.stamp) (freq x) ≠ 0

lemma lamp_on (ne : B.lamp i c t e x L ≠ 0) :
    B.On i c t e x L := by
  unfold lamp at ne
  split at ne
  · next gate =>
    unfold tint at ne
    obtain ⟨a,d⟩ := smul_ne_zero_iff.mp ne
    obtain ⟨h,k⟩ := mul_ne_zero_iff.mp a
    obtain ⟨g,j,f,u,w⟩ := gate
    exact ⟨g,j,f,u,w,h,k,d⟩
  · exact (ne rfl).elim

lemma shot_on {r} (ne : B.shot L i (c,r,x) ≠ 0) :
    ∃ t e, r = (ask t e).hit i ∧ B.On i c t e x L := by
  by_cases h : ∃ t e, r = (ask t e).hit i
  · obtain ⟨t,e,rfl⟩ := h
    rw [shot_hit] at ne
    exact ⟨_,_,rfl,B.lamp_on ne⟩
  exact (ne (B.shot_off _ _ _ _ _ h)).elim

lemma delivered [BlinkLaw] (v : B.Verified p L) (job : B.install c t)
    (e) {k h y} (hk : IntK k) (hh : IntK h) (hy : IntK y) :
    Delivery B.a c (ask t e) B.day (L c t e k h y) :=
  let o := v.one c t e hk hh hy
  B.blink.deliver (B.visit _ _ job _) B.gentle o.text (fun _ _ => o.focus)

namespace On
variable {B} (a : B.On i c t e x L)
include a

lemma lamp_eq :
    B.lamp i c t e x L = B.tint i c t e L (kn x) (ti x) (freq x) (foils x) :=
  ite_eq_left ⟨a.int,a.job,a.visible,a.head,a.knot⟩

lemma fits : B.Fits t (kn x) (ti x) (freq x) := B.fits t a.shade

lemma ix (d) : IntK (x (0,d)) := a.int ⟨_,()⟩

lemma iz : CartInt (freq x) :=
  cartInt_prod.mpr ⟨cartInt_k.mpr (a.ix _),cartInt_k.mpr (a.ix _)⟩

lemma budget :
    Aurora.Budget B.a B.g B.level (.cut t) x :=
  B.budget t a.visible.dated a.int a.head a.fits
    ((B.paint t (kn x) (ti x)).coat_bound dims a.coat)

lemma one (v : B.Verified p L) :
    Letter.One B.j B.install B.s p c t (kn x) (ti x) (foils x dims.stamp)
      (L c t e (kn x) (ti x) (foils x dims.stamp)) :=
  v.one _ _ _ (a.ix _) (a.ix _) (a.ix _)

lemma msg_ne (m : i = dims.mark) :
    msg B.a c (ask t e) (L c t e (kn x) (ti x) (foils x dims.stamp)) (freq x) ≠ 0 := by
  simpa only [Bench.torch,lamps,ite_eq_left m] using a.torch

lemma letter_ne (m : i = dims.mark) :
    L c t e (kn x) (ti x) (foils x dims.stamp) ≠ 0 := by
  intro hz
  apply a.msg_ne m
  rw [hz,msg_zero]; rfl

lemma delivery [BlinkLaw] (v : B.Verified p L) :
    Delivery B.a c (ask t e) B.day (L c t e (kn x) (ti x) (foils x dims.stamp)) :=
  B.delivered v a.job _ (a.ix _) (a.ix _) (a.ix _)

lemma money [BlinkLaw] (v : B.Verified p L) (m : i = dims.mark) :
    Price (-B.day.time) ((freq x).1 * b.cashUnit) ∧ Price (-B.day.x) (freq x).2 :=
  (a.delivery v).money a.iz (a.msg_ne m)

end On
end

/-! ## Fare -/

def pick (i : Part) (x : Chit b.page K) : K :=
  ∑ γ, if i = dims.badge γ then foils x γ else 0

omit B in
lemma pick_mark (x : Chit b.page K) : pick dims.mark x = foils x dims.stamp := by
  simp [pick,Dim.mark]

def notch (t : Target b.page) (i : Part) (x : Chit b.page K) :=
  tone t (if i = dims.mark then kn x else 0)
    (if i = dims.mark then ti x else 0) (pick i x)

abbrev stem (i : Part) (c : B.a.Cell) (t : Target b.page) (e : Bool) (x : Chit b.page K) :
    Stem B.a := (c,(ask t e).hit i,x)

lemma bill [Wire] (i c t e x) :
    (B.stem i c t e x).bill = if i = dims.mark then (freq x).1 else 0 :=
  Purse.cash_put (ask t e) (.inl rfl) i x

lemma copy [Wire] (i c t e x h) :
    (B.stem i c t e x).word.2 h = if h = t.hue then notch t i x else 0 := by
  refine (Purse.copy_put t e i x h).trans ?_
  let n := Node.root (.cut t)
  have fk := Purse.takes_plain n i x (d := .knot) rfl
  have ft := Purse.takes_plain n i x (d := .tick) rfl
  have ff := Purse.takes_foil n i x
  split
  · change tone t (Purse.takes n i x (n.date,.knot)) (Purse.takes n i x (n.date,.tick))
      (∑ γ, Purse.takes n i x (n.date,.foil γ)) = _
    simp only [fk,ft,ff]
    rfl
  · rfl

omit B in
lemma notch_unmarked (x : Chit b.page K) (m : i ≠ dims.mark) :
    notch t i x = (0,pick i x) := by
  rw [notch,tone,ite_eq_right m,ite_eq_right m,map_zero]; rfl

section
variable {B} {c : B.a.Cell} {x : Chit b.page K}

lemma On.pick_int (a : B.On i c t e x L) : IntK (pick i x) := by
  refine Finset.sum_induction _ IntK (fun _ _ => IntK.add) .zero (fun _ _ => ?_)
  split
  · exact a.ix _
  · exact .zero

lemma On.pick_price [FourierTheory] [ElemTheory] (a : B.On i c t e x L)
    (m : i ≠ dims.mark) :
    Price (-weak b t) (pick i x) := by
  refine Price.sum (fun γ _ => ?_)
  split
  · next badge =>
    exact (B.paint t (kn x) (ti x)).owned_price dims (B.paint_valid t a.fits (a.ix _))
      a.coat badge (by rintro rfl; exact m badge) (a.ix _)
  · exact .zero

lemma On.notch_raw [FourierTheory] [ElemTheory] (a : B.On i c t e x L) (v : B.Verified p L) :
    Raw b.f B.g 0 t.hue (notch t i x) := by
  by_cases m : i = dims.mark
  · subst i
    rw [notch, pick_mark, ite_eq_left rfl, ite_eq_left rfl]
    exact (a.one v).raw (a.letter_ne rfl)
  rw [notch_unmarked x m]
  exact ⟨fun _ _ => .zero, fun _ _ => .zero, a.pick_int, fun _ _ _ _ => ⟨rfl,rfl⟩,
    fun _ _ => .zero, fun _ _ => .zero,
    (a.pick_price m).mono (neg_le_neg ((B.weak_lt t).trans (B.strong_lt t)).le)⟩

lemma On.hard (a : B.On i c t e x L) (v : B.Verified p L)
    (ne : (notch t i x).hard ≠ 0) :
    Lit B.a (B.j.hard .cut) c t := by
  by_cases m : i = dims.mark
  · exact (a.one v).hard (a.letter_ne m)
  rw [notch_unmarked x m] at ne
  exact (ne rfl).elim

variable {w : Widths}

lemma On.fare [Wire] [FourierTheory] [ElemTheory] [BlinkLaw]
    (a : B.On i c t e x L) (v : B.Verified p L) (wm : i = dims.mark → w = B.day) :
    B.stage.Fare w (B.stem i c t e x) where
  budget h := by
    rw [copy]
    split
    · subst h
      exact a.notch_raw v
    · exact .zero
  cellar := by rintro _ _ ⟨⟩
  light sh hw := by
    constructor
    · intro h
      rw [copy]; split
      · subst h; exact fun _ => B.supply.soft a.job _ sh hw
      · exact fun hn => (hn rfl).elim
    · intro h
      rw [copy]; split
      · subst h; exact fun hn => a.hard v hn _ sh hw
      · exact fun hn => (hn rfl).elim
  bill := by
    rw [bill]
    split
    · next m => rw [wm m]; exact (a.money v m).1
    · rw [zero_mul]; exact .zero
  axial := by
    rw [bill]
    split
    · next m => rw [wm m]; exact False.elim
    · exact fun _ => rfl

lemma On.fit [BlinkLaw] (a : B.On i c t e x L) (v : B.Verified p L)
    (wm : i = dims.mark → w = B.day) :
    Spark.Fit B.stage.program B.g w c ((ask t e).hit i) x where
  works := B.supply.works a.job
  booked := B.supply.book a.job
  allows := .inr (.inl ⟨by nofun, rfl⟩)
  ne := by rintro rfl; exact a.knot rfl
  visible := a.visible
  budget := a.budget
  timely _ m := by
    have hi : i = dims.mark := (dims.part_hit ..).symm.trans m
    rw [wm hi]; exact (a.money v hi).2
end

/-! ## Soft tests -/

lemma toll (t e i x) :
    Spark.toll B.stage.program ((ask t e).hit i) x =
      if i = dims.mate then (freq x).2 else 0 := by
  have delay : B.stage.program.delay (.cut t) := by
    dsimp only [stage,agenda,Age.program]
    exact decide_eq_true ⟨.inl rfl, le_rfl⟩
  have part : ((ask t e).hit i).part = i := dims.part_hit ..
  have job : ((ask t e).hit i).node.job = .cut t := rfl
  simp only [Spark.toll, part, job, delay, true_and]
  rfl

omit B in
lemma soft_zero (w d) : Soft b w d 0 where
  hol u := by simp only [Pi.zero_apply,mul_zero]; exact .const _
  support ne := (ne rfl).elim
  deck _ _ := rfl

omit B in
lemma soft_smul {w d f} (h : Soft b w d f) (z : KC) :
    Soft b w d (z • f) where
  hol u := by
    simp only [Pi.smul_apply, mul_smul_comm]
    exact (Hol.const _).mul (h.hol u)
  support ne := by rw [Pi.smul_apply] at ne; exact h.support (smul_ne_zero_iff.mp ne).2
  deck ha u := congrArg (z • ·) (h.deck ha u)

variable [BlinkLaw]

lemma shot_soft (v : B.Verified p L) (i) {w : Widths} (wx : b.blank ≤ w.x)
    (wm : i = dims.mark → w = B.day) (k : Stem B.a) :
    Soft b w (Spark.toll B.stage.program k.r k.x) (B.shot L i k) := by
  by_cases z : B.shot L i k = 0
  · rw [z]; exact soft_zero ..
  rcases k with ⟨c,r,x⟩
  obtain ⟨t,e,rfl,a⟩ := B.shot_on z
  dsimp only [Stem.r,Stem.x]
  rw [toll,shot_hit,a.lamp_eq,tint]
  apply soft_smul
  rw [torch,lamps]
  by_cases m : i = dims.mark
  · subst i
    rw [ite_eq_right dims.mate_ne.symm, ite_eq_left rfl, wm rfl]
    exact (a.delivery v).soft _
  rw [ite_eq_right m]
  exact B.blink.still_soft wx _

variable [FourierTheory]

abbrev markPrice (b : Book) (p : ℝ) (i : Part) :=
  if i = dims.mark then p - 4*b.pulse else 0

lemma shot_price (v : B.Verified p L) (i) (k : Stem B.a) (u) :
    Price (markPrice b p i) (B.shot L i k u) := by
  by_cases z : B.shot L i k = 0
  · rw [z]; exact .zero
  rcases k with ⟨c,r,x⟩
  obtain ⟨t,e,rfl,a⟩ := B.shot_on z
  rw [shot_hit,a.lamp_eq,tint,Pi.smul_apply,← zero_add (markPrice _ _ _)]
  apply Price.mul
  · simpa using (B.shade_price ..).mul ((B.paint t (kn x) (ti x)).coat_price dims i (foils x))
  rw [torch,lamps,markPrice]
  split
  · exact (a.delivery v).price (a.one v).price _ _
  · exact B.blink.still_price _ _

lemma shot_ready [Wire] [ElemTheory] (v : B.Verified p L) (i) {w : Widths} (wx : b.blank ≤ w.x)
    (wm : i = dims.mark → w = B.day) :
    Shot.Ready B.j B.s w (B.shot L i) where
  lift := B.lifts_shot v i
  fit := by
    rintro ⟨c,r,x⟩ ne
    obtain ⟨t,e,rfl,a⟩ := B.shot_on ne
    exact a.fit v wm
  soft := B.shot_soft v i wx wm
  fare := by
    rintro ⟨c,r,x⟩ ne
    obtain ⟨t,e,rfl,a⟩ := B.shot_on ne
    exact a.fare v wm

end Bench

lemma Bench.verified_zero (B : Bench b) (p) : B.Verified p 0 where
  lift _ _ := .const _
  one _ _ _ _ _ _ _ _ _ := {
    text := ⟨.const _, fun _ _ _ _ => rfl, fun _ _ => .const _⟩
    focus ne := (ne rfl).elim
    price _ _ := .zero
    install ne := (ne rfl).elim
    hard ne := (ne rfl).elim
    knot ne := (ne rfl).elim
    raw ne := (ne rfl).elim }
  slow _ _ _ _ _ _ _ _ _ _ _ := by
    simp only [Pi.zero_apply, mul_zero]
    exact .const _

end

section

open ZoomCalc Place G.Head Engine Engine.Aurora Engine.Microwave
open scoped FastAdd Classical

section
variable [Request] [Design] [Forecast] [Zoom] {b : Book}

namespace Bench

/-! ## Sweeping the foil -/

variable (B : Bench b)
variable {i : Part} {c : B.a.Cell} {t : Target b.page} {e : Bool}

lemma lifts_post (u : KV 4) : Lifts (post B.a c (ask t e) u) := by
  change Lifts (fun z => post B.a c (ask t e) u z)
  simp only [post, rule, div_eq_mul_inv]
  have z := LiftsOn.id (A := K × K) (U := Set.univ)
  apply LiftsOn.pi
  intro d
  fin_cases d
  · exact .const _
  · exact (LiftsOn.const _).mul z.fst
  · refine (LiftsOn.const _).mul (.sub (.mul (.const _) (.add (.const _) (.mul (.const _) ?_)))
      (.mul (.const _) (.pow ?_ 2)))
    all_goals exact ((((z.snd.sub (.const _)).add (.const _)).sub (.const _)).sub
      (.const _)).mul (.const _)
  · exact .add (.const _) (.mul (.const _) (((((z.snd.sub (.const _)).add
      (.const _)).sub (.const _)).sub (.const _)).mul (.const _)))

section
variable (L : Letter B.a) (c : B.a.Cell) (t : Target b.page) (e : Bool)

/-- Sequence across the mask frequencies on the marker. -/
def ribbon (k h : K) (z : K × K) (u : KV 4) (y : K) : KC :=
  msg B.a c (ask t e) (L c t e k h y) z u

lemma ribbon_eq (k h y z u) :
    B.ribbon L c t e k h z u y = B.torch dims.mark c t e L k h y z u := by
  rw [torch, lamps, ite_eq_left rfl]; rfl

end

variable {p : ℝ} {L : Letter B.a}

/-- Varying the mask doesn't disturb the two-intercept formula:
twisted slow dependence passes through its integration. -/
lemma ribbon_slow [IntegrationTheory] [ArcTheory] [GenericTheory] (v : B.Verified p L)
    (c : B.a.Cell) (t : Target b.page) (e : Bool)
    {k h y : K} (hk : IntK k) (hh : IntK h) (hy : IntK y)
    (z : K × K) (u : KV 4) :
    Slow (strong b t) fun n =>
      KC.wave (n * (B.paint t k h).u) * B.ribbon L c t e k h z u (y+n*k) := by
  conv =>
    arg 2; ext
    rw [ribbon,msg,mul_smul_comm,mul_left_comm (KC.wave _),fourierCoeffZ_apply,
      ← integralZ_const_mul_c]
  simp only [KC.smul_def,smul_eq_mul]
  refine (Slow.const _).mul ((Slow.const _).mul (slow_integralZ_finite ?_ ?_))
  · intro w _
    conv =>
      arg 2; ext
      rw [mul_left_comm]
    exact (Slow.const _).mul (v.slow c t e _ _ hk hh hy)
  · intro n hn
    simp only [waveZ,pairZ_prod,pairZ_k]
    exact (LiftsOn.const _).mul
      ((((LiftsOn.const _).mul LiftsOn.id.fst).add ((LiftsOn.const _).mul LiftsOn.id.snd)).wave.mul
        ((v.one c t e hk hh (hy.add (hn.1.mul hk))).text.lift.comp
          (.pair (.const _) ((B.lifts_post u).mono (Set.subset_univ _)))
          (Set.mapsTo_univ _ _)))

/-- Remaining factor, not varying with the foil digits. -/
def plain (b : Book) (z : K × K) (i : Part) (u : KV 4) : KC :=
  if i = dims.mark then 1 else still b (if i = dims.mate then z.2 else 0) u

lemma tint_eq (L : Letter B.a) (i c t e k h z y u) :
    B.tint i c t e L k h z y u =
      (B.paint t k h).colorize dims (B.ribbon L c t e k h z u) i y *
        (B.shade t k h z * plain b z i u) := by
  rw [tint, Pi.smul_apply, smul_eq_mul, torch, lamps, Paint.colorize, plain]
  split
  · rw [ribbon, mul_one, mul_assoc, mul_comm]
  · rw [mul_one, mul_comm (B.shade ..), mul_assoc]

lemma tint_slide [ArcTheory] [GenericTheory] [IntegrationTheory] [ElemTheory] [FourierTheory]
    (v : B.Verified p L) (i c) (t : Target b.page) (e) {k h} (hk : IntK k) (hh : IntK h)
    (z) (y : Tag → K) (γ) (hy : IntK (y γ)) (u) :
    Slow (B.j.toll t.hue γ) fun n =>
      KC.wave (n * (if i = dims.badge γ then (B.paint t k h).b else 0)) *
        B.tint i c t e L k h z (Function.update y γ (y γ + n*k)) u := by
  conv =>
    arg 2; ext
    rw [tint_eq]
  by_cases zero : B.shade t k h z = 0
  · simp only [zero,zero_mul,mul_zero]
    exact .const _
  have weak : γ ≠ dims.stamp → B.j.toll t.hue γ ≤ weak b t :=
    B.supply.cheap t.hue γ
  have le : B.j.toll t.hue γ ≤ strong b t :=
    if he : γ = dims.stamp then he.symm ▸ B.supply.stamp t.hue
    else (weak he).trans (B.weak_lt t).le
  conv =>
    arg 2; ext
    rw [← mul_assoc]
  exact ((B.paint t k h).slide dims (B.paint_valid t (B.fits t zero) hk) γ
    (le.trans ((B.strong_lt t).trans (B.cap_lt t)).le) weak i y hy _
    (fun _ _ => (B.ribbon_slow v c t e hk hh hy z u).mono le)).mul (.const _)

/-! ## Shearing -/

section
variable (q : Shear b.page) (i : Part) (t : Target b.page)

def run : K :=
  if dims.sees i q.tag then q.dir (.cut t) else 0

lemma run_int : IntK (run q i t) := by
  unfold run
  split
  · exact q.int_dir _
  · exact .zero

lemma run_price : Price 0 (run q i t) := by
  unfold run
  split
  · rcases q.dir_mem (.cut t) with h|h|h <;> rw [h]
    · exact .zero
    · exact .one
    · exact .neg .one
  · exact .zero

lemma run_off (ne : q.hue ≠ t.hue) : run q i t = 0 := by
  simp [run, Shear.dir, ne]

variable (e : Bool) (x : Chit b.page K)

def pass (n : K) : Chit b.page K :=
  ((ask t e).hit i).shift 0 .knot (q.bump n (.cut t)) x

lemma pass_eq (n d) :
    pass q i t e x n d =
    x d + if d = (0,.foil q.tag) then n * run q i t * kn x else 0 := by
  let r := (ask t e).hit i
  rw [show pass q i t e x n d = _ from q.ray_apply n r x d]
  have hp : r.part = i := dims.part_hit ..
  have hv : r.Sees (0,.foil q.tag) ↔ dims.sees i q.tag := (r.sees_foil _).trans (by rw [hp])
  by_cases he : d = (0,.foil q.tag)
  · subst d
    simp only [run, hv, true_and, ite_true]
    split
    · rfl
    · rw [mul_zero,zero_mul]
  · rw [ite_eq_right (fun h => he h.1), ite_eq_right he]

lemma pass_int (ix : CartInt x) {n} (hn : IntK n) :
    CartInt (pass q i t e x n) := by
  refine cartInt_pi.mpr fun d => cartInt_k.mpr ?_
  rw [pass_eq]
  apply (ix ⟨d,()⟩).add
  split
  · exact (hn.mul (run_int q i t)).mul (ix ⟨_,()⟩)
  · exact .zero

lemma pass_visible (vis : ((ask t e).hit i).Visible x) (n) :
    ((ask t e).hit i).Visible (pass q i t e x n) := by
  intro d hd
  rw [show pass q i t e x n d = _ from q.ray_apply n ((ask t e).hit i) x d,
    ite_eq_right (fun h => hd h.2), vis d hd, add_zero]

lemma pass_head (n) : pass q i t e x n (0,.head) = x (0,.head) := by
  simp [pass_eq]
lemma pass_kn (n) : kn (pass q i t e x n) = kn x := by simp [kn,pass_eq]
lemma pass_ti (n) : ti (pass q i t e x n) = ti x := by simp [ti,pass_eq]
lemma pass_freq (n) : freq (pass q i t e x n) = freq x := by simp [freq,pass_eq]
lemma pass_foils (n) : foils (pass q i t e x n) =
    Function.update (foils x) q.tag (foils x q.tag + n*run q i t*kn x) := by
  funext γ
  by_cases h : γ = q.tag <;> simp [foils,h,pass_eq]

lemma pass_gate (c) (ix : CartInt x) (vis : ((ask t e).hit i).Visible x)
    {n} (hn : IntK n) :
    B.Gate i c t e (pass q i t e x n) ↔ B.Gate i c t e x := by
  simp only [Gate, pass_kn, pass_head, pass_visible q i t e x vis n,
    pass_int q i t e x ix hn, ix, vis]

lemma shot_shift (L : Letter B.a) (c n) :
    B.shot L i ((B.stem i c t e x).shift q n) =
      B.lamp i c t e (pass q i t e x n) L :=
  B.shot_hit ..

lemma rate [Wire] (c) (yr : Shear.YoungRay ((ask t e).hit i)) :
    q.b (B.stem i c t e x).word / B.g.mesh q.hue =
      run q i t * (if i = dims.badge q.tag then (B.paint t (kn x) (ti x)).b else 0) := by
  let r := (ask t e).hit i
  have hp : r.part = i := dims.part_hit ..
  have hb : q.b (B.stem i c t e x).word = q.bond true (r.put x) := by
    have h := q.b_wire (B.a.lane c (.cut t)) (yr.put x) 0
    rw [add_zero, map_zero, zero_add] at h
    exact h
  rw [hb, q.bond_put _ yr, hp]
  split
  · next m =>
    have s : dims.sees i q.tag := by rw [m]; exact dims.sees_badge _
    rw [run,ite_eq_left s]
    change q.dir (.cut t) * ti x / _ = _ * (ti x / B.g.mesh t.hue)
    by_cases he : q.hue = t.hue
    · rw [he,mul_div_assoc]
    · rw [Shear.dir,ite_eq_right he,zero_mul,zero_mul,zero_div]
  · rw [zero_div,mul_zero]

end

section
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [ElemTheory] [FourierTheory] [Wire]

lemma slow_hit (v : B.Verified p L) {x}
    (ix : CartInt x) (vis : ((ask t e).hit i).Visible x)
    (yr : Shear.YoungRay ((ask t e).hit i))
    (u : KV 4) (q : Shear b.page) :
    let k := B.stem i c t e x
    Slow (B.j.toll q.hue q.tag) fun n =>
      KC.wave (n * (q.b k.word / B.g.mesh q.hue)) * B.shot L i (k.shift q n) u := by
  simp only [shot_shift, B.rate q i t e x c yr, ← mul_assoc]
  by_cases he : q.hue = t.hue
  · rw [he]
    by_cases gate : B.Gate i c t e x
    · refine (slow_rescale (B.tint_slide v i c t e (k := kn x) (h := ti x) (ix ⟨_,()⟩)
        (ix ⟨_,()⟩) (freq x) (foils x) q.tag (ix ⟨_,()⟩) u)
        (run_int q i t) (run_price q i t)).congr ?_
      intro n hn
      dsimp only
      rw [lamp, ite_eq_left ((B.pass_gate q i t e x c ix vis hn.1).mpr gate),
        pass_kn,pass_ti,pass_freq,pass_foils]
    · refine (Slow.const 0).congr ?_
      intro n hn
      dsimp only
      rw [lamp, ite_eq_right (mt (B.pass_gate q i t e x c ix vis hn.1).mp gate),
        Pi.zero_apply, mul_zero]
  · have hx (n) : pass q i t e x n = x := by
      funext d; simp [pass_eq, run_off q i t he]
    simp only [hx, run_off q i t he, mul_zero]
    exact .const _

lemma good [BlinkLaw] (v : B.Verified p L) (i) :
    Shot.Good B.j B.install B.s i (markPrice b p i) (B.shot L i) where
  ready := B.shot_ready v i B.gentle.1 (fun _ => rfl)
  warm ne _ wx := B.shot_ready v i wx (fun e => (ne e).elim)
  slow := by
    rintro ⟨c,r,x⟩ u q yr ix vis
    by_cases hit : ∃ t e, r = (ask t e).hit i
    · obtain ⟨t,e,rfl⟩ := hit
      exact B.slow_hit (c := c) v ix vis yr u q
    · refine (Slow.const 0).congr ?_
      intro n _
      dsimp only [Stem.shift]
      rw [shot_off _ _ _ _ _ _ hit, Pi.zero_apply, mul_zero]
  ray := by
    rintro ⟨c,r,x⟩ ne
    obtain ⟨t,e,rfl,a⟩ := B.shot_on ne
    exact ⟨_,_,rfl,a.job⟩
  head := by
    rintro ⟨c,r,x⟩ ne
    obtain ⟨t,e,rfl,a⟩ := B.shot_on ne
    exact a.head
  knot := by
    rintro ⟨c,r,x⟩ ne
    obtain ⟨t,e,rfl,a⟩ := B.shot_on ne
    exact a.knot
  price := B.shot_price v i

end

/-! ## Opening a receipt -/

abbrev Digits := (K × K) × (Tag → K)

section
variable {m : Menu} (t : Target m) (k h : K)

def fill (z : Digits) : Chit m K :=
  fun (d,a) => if d ≠ 0 then 0 else match a with
    | .head => 1
    | .cash => z.1.1
    | .knot => k
    | .tick => h
    | .echo => z.1.2
    | .foil γ => z.2 γ

lemma fill_dated (z) : (Node.root (.cut t)).Dated (fill k h z) := by
  rintro ⟨d,a⟩ ne
  exact ite_eq_left (by rintro rfl; exact ne le_rfl)

lemma fill_order (y z) :
    Order t k h y (fill k h z) ↔ ∑ γ, z.2 γ = y := by
  constructor
  · intro ho; simpa [fill] using ho.mask
  · intro he
    exact ⟨fill_dated t k h z, by simp [fill], by simp [fill], by simp [fill], by simpa [fill]⟩

lemma fill_onto {y} {x} (ho : Order t k h y x) :
    fill k h (freq x, foils x) = x := by
  funext ⟨d,a⟩
  by_cases e : d = 0
  · subst d
    cases a <;> simp [fill, foils, ho.head, ho.knot, ho.tick]
  · have ne : ¬ (Node.root (.cut t)).Live (d,a) :=
      fun h => e (le_antisymm h (Fin.zero_le _))
    exact (ite_eq_left e).trans (ho.dated _ ne).symm

lemma fill_inj : Function.Injective (fill (m := m) k h) := by
  have inv (z) : let x : Chit m K := fill k h z; (freq x, foils x) = z := by
    simp [freq, fill]
    exact Prod.ext rfl (funext fun γ => by simp [foils,fill])
  intro z z' ez
  rw [← inv z, ← inv z']
  rw [ez]

lemma fill_lifts : Lifts (fill (m := m) k h) := by
  apply LiftsOn.pi
  rintro ⟨d,a⟩
  by_cases hd : d = 0
  · simp only [fill,hd,ne_eq,not_true_eq_false,ite_false]
    cases a with
    | cash => exact LiftsOn.id.fst.fst
    | echo => exact LiftsOn.id.fst.snd
    | foil γ => exact LiftsOn.id.snd.apply γ
    | _ => exact .const _
  · simp only [fill,ite_eq_left hd]; exact .const _

lemma split_int {x : Chit m K} (ix : CartInt x) :
    CartInt (freq x, foils x) :=
  have ix' := cartInt_pi.mp ix
  cartInt_prod.mpr ⟨cartInt_prod.mpr ⟨ix' _,ix' _⟩,cartInt_pi.mpr (fun _ => ix' _)⟩

lemma fill_int (ik : IntK k) (ih : IntK h) {z} (iz : CartInt z) :
    CartInt (fill (m := m) k h z) := by
  refine cartInt_pi.mpr ?_
  obtain ⟨ip,iv⟩ := cartInt_prod.mp iz
  rintro ⟨d,a⟩
  simp only [fill]
  split
  · exact .zero
  · cases a with
    | head => exact cartInt_k.mpr .one
    | cash => exact (cartInt_prod.mp ip).1
    | knot => exact cartInt_k.mpr ik
    | tick => exact cartInt_k.mpr ih
    | echo => exact (cartInt_prod.mp ip).2
    | foil γ => exact cartInt_pi.mp iv γ

def leaf (e : Bool) (z : Digits) (i : Part) :=
  ((ask t e).hit i).cap (fill k h z)

lemma leaf_layout (e z i) :
    let x := leaf t k h e z i
    x (0,.head) = 1 ∧ kn x = k ∧ ti x = h ∧ freq x = z.1 ∧
      foils x = Paint.sees dims z.2 i := by
  let r := (ask t e).hit i
  let x := leaf t k h e z i
  have hp : r.part = i := dims.part_hit ..
  have foil (γ) : x (0,.foil γ) = Paint.sees dims z.2 i γ := by
    change r.cap _ _ = _
    have he : r.Sees (0,.foil γ) ↔ dims.sees i γ := (r.sees_foil γ).trans (by rw [hp])
    simp [Ray.cap_at, he, Paint.sees, fill]
  have cash (a) (vis : held r.part (tagAt r.node.date (0,a))) :
      x (0,a) = (fill (m := m) k h z) (0,a) :=
    ite_eq_left ⟨le_rfl,vis⟩
  refine ⟨?_,?_,?_,Prod.ext ?_ ?_,funext foil⟩
  · exact (cash .head trivial).trans (by simp [fill])
  · exact (cash .knot trivial).trans (by simp [fill])
  · exact (cash .tick trivial).trans (by simp [fill])
  · exact (cash .cash trivial).trans (by simp [fill])
  · exact (cash .echo trivial).trans (by simp [fill])

lemma leaf_lifts (e i) : Lifts (fun z => leaf t k h e z i) := by
  apply LiftsOn.pi
  intro d
  by_cases h : ((ask t e).hit i).Sees d
  · simp only [leaf,Ray.cap_at,ite_eq_left h]; exact (fill_lifts ..).apply d
  · simp only [leaf,Ray.cap_at,ite_eq_right h]; exact .const _

lemma leaf_int (ik : IntK k) (ih : IntK h) {z} (iz : CartInt z) (e i) :
    CartInt (leaf t k h e z i) := by
  refine cartInt_pi.mpr fun d => ?_
  rw [leaf,Ray.cap_at]
  split
  · exact cartInt_pi.mp (fill_int k h ik ih iz) d
  · exact .zero

end

/-- One prescribed receipt. -/
structure Scan where
  p : ℝ
  L : Letter B.a
  verified : B.Verified p L
  c : B.a.Cell
  t : Target b.page
  e : Bool
  k : K
  h : K
  y : K
  ik : IntK k
  ih : IntK h
  iy : IntK y
  ξ : K
  pt : KV 4
  v : K

namespace Scan
variable {B} (s : B.Scan)

abbrev edge := ask s.t s.e
abbrev paint := B.paint s.t s.k s.h
abbrev u (i) := mark B.a s.c (s.edge.hit i) s.ξ s.pt s.v
abbrev msgSeq (z) := B.ribbon s.L s.c s.t s.e s.k s.h z (s.u dims.mark)
abbrev leg (z i) := leaf s.t s.k s.h s.e z i
abbrev text (y) := s.L s.c s.t s.e s.k s.h y

def strip (z : Digits) (i) :=
  B.lamp i s.c s.t s.e (s.leg z i) s.L (s.u i)

def bar (z : K × K) :=
  B.a.bar s.c (.cut s.t) (z.1 * b.mz) s.ξ s.pt

def turn (z) :=
  KC.phase (s.bar z - 2*K.pi * B.g.pool s.t.pool * s.y)

def chart (z : Digits) :=
  if ∑ γ, z.2 γ = s.y then s.turn z.1 * ∏ i, s.strip z i else 0

lemma int {z} (iz : CartInt z) (i) : CartInt (s.leg z i) :=
  leaf_int _ _ _ s.ik s.ih iz _ _

omit [Forecast] in
lemma sum_int {z : Digits} (iz : CartInt z) :
    CartInt (∑ γ, z.2 γ) :=
  cartInt_k.mpr (Finset.sum_induction _ IntK (fun _ _ => IntK.add) .zero
    (fun γ _ => (cartInt_prod.mp iz).2 ⟨γ,()⟩))

lemma on {z i} (ne : s.strip z i ≠ 0) :
    B.On i s.c s.t s.e (s.leg z i) s.L :=
  B.lamp_on fun e => ne (congrFun e _)

lemma layout (z i) :
    (s.leg z i (0,.head) = 1 ∧ kn (s.leg z i) = s.k ∧ ti (s.leg z i) = s.h ∧
      freq (s.leg z i) = z.1 ∧ foils (s.leg z i) = Paint.sees dims z.2 i) :=
  leaf_layout ..

lemma bound {z} (ne : s.chart z ≠ 0) : Price (-cost b B.level) z := by
  have ns (i) : s.strip z i ≠ 0 := by
    rw [chart] at ne
    split at ne
    · exact Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ne).2 i (Finset.mem_univ i)
    · contradiction
  constructor
  · rw [← (s.layout z dims.mark).2.2.2.1]
    exact (s.on (ns _)).fits.price_z
  · intro γ
    have pl : Price (-cost b B.level) (foils (s.leg z (dims.badge γ)) γ) :=
      (s.on (ns _)).budget.price _
    rwa [(s.layout _ _).2.2.2.2,Paint.sees,ite_eq_left (dims.sees_badge _)] at pl

section
variable [BlinkLaw] [FourierTheory] [IntegrationTheory]

lemma integral : IntegrableZ s.chart gridZ := by
  refine LiftsOn.integrable_gridZ ?_ ⟨_,fun _ _ ne => s.bound ne⟩
  unfold chart
  refine ((LiftsOn.sum (fun γ _ => LiftsOn.id.snd.apply γ)).eq_cartInt (.const s.y)
      (fun _ h => sum_int h) (fun _ _ => cartInt_k.mpr s.iy)).if_then_else
    (.mul ?_ ?_) (.const _)
  · unfold turn
    refine LiftsOn.phase (LiftsOn.sub ?_ (.const _))
    exact ((LiftsOn.const _).mul (((LiftsOn.id.fst.fst.mul (.const _)).mul
      (.const _)).mul (.const _))).mul (.const _)
  · exact lifts_prod _ (fun i => B.lifts_lamp s.verified (.const _)
      ((leaf_lifts ..).mono (Set.subset_univ _)) (.const _) (fun _ h => s.int h i))

lemma open_receipt [GenericTheory] :
    receipt B.j (B.shot s.L) s.c s.t s.e s.k s.h s.y s.ξ s.pt s.v =
      ∫ᶻ z : K × K, (∫ᶻ w, s.chart (z,w) ∂gridZ) ∂gridZ := by
  rw [← gridZ_prod s.integral]
  refine grid_embed ((fill_lifts s.k s.h).mono (Set.subset_univ _))
    (fill_inj ..) (fun _ iz => fill_int _ _ s.ik s.ih iz) s.integral ?_ ?_
  · intro z _
    have cash : fill (m := b.page) s.k s.h z (0,.cash) = z.1.1 := by simp [fill]
    simp only [chart, fill_order, cash, flakes, shot_hit]
    rfl
  · intro x ix ne
    split at ne
    · exact ⟨_, split_int ix, fill_onto _ _ _ ‹_›⟩
    · contradiction
end

/-! ## Reading -/

def fee (z) := ∏ i, plain b z i (s.u i)

lemma lamps_eq (z y) :
    (∏ i, lamps B.a s.c s.edge (s.text y) z i (s.u i)) =
      s.msgSeq z y * s.fee z := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ dims.mark,
    lamps, ite_eq_left rfl, fee, Fintype.prod_eq_mul_prod_subtype_ne (fun i => plain b z i (s.u i))
      dims.mark, plain, ite_eq_left rfl, one_mul]
  refine congrArg (s.msgSeq z y * ·) ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lamps, plain, ite_eq_right i.2, ite_eq_right i.2]

lemma turn_bill (z) : s.turn z * s.paint.bill s.y = KC.phase (s.bar z) := by
  unfold turn Paint.bill KC.wave
  change _ * KC.phase (2*K.pi * (B.g.pool s.t.pool * s.y)) = _
  rw [← mul_assoc, ← KC.phase_add, sub_add_cancel]

lemma one {y} (iy : IntK y) :
    Letter.One B.j B.install B.s s.p s.c s.t s.k s.h y (s.text y) :=
  s.verified.one _ _ _ s.ik s.ih iy

lemma text_ne {z y} (ne : s.msgSeq z y ≠ 0) : s.text y ≠ 0 := by
  intro e
  apply ne
  change msg B.a s.c s.edge (s.text y) z (s.u dims.mark) = _
  rw [e,msg_zero]; rfl

lemma ceiling (z y) (iy : IntK y) (ne : s.msgSeq z y ≠ 0) :
    High (-s.paint.screen) y :=
  ((s.one iy).raw (s.text_ne ne)).mask.high (neg_lt_neg (B.cap_lt _))

lemma shade_eq [BlinkLaw] {z y} (iz : CartInt z) (iy : IntK y)
    (ne : s.msgSeq z y ≠ 0) :
    B.shade s.t s.k s.h z = 1 :=
  let on := s.one iy
  let text := s.text_ne ne
  let money := (B.delivered s.verified (on.install text) s.e s.ik s.ih iy).money iz
    (fun e => ne (congrFun e _))
  B.shade_one s.t (on.raw text) money.1 money.2

lemma strip_color (z : Digits) (i) :
    s.strip z i =
    if B.Gate i s.c s.t s.e (s.leg z i) then
      s.paint.colorize dims (s.msgSeq z.1) i (Paint.sees dims z.2 i) *
        (B.shade s.t s.k s.h z.1 * plain b z.1 i (s.u i))
    else 0 := by
  rw [strip,lamp]
  split
  · obtain ⟨_,k,h,f,v⟩ := s.layout z i
    rw [k,h,f,v,tint_eq,Paint.colorize,Paint.colorize]
    by_cases he : i = dims.mark
    · subst i; rfl
    · rw [ite_eq_right he,ite_eq_right he]
  · rfl

lemma strip_dark (z : Digits) (iz : CartInt z)
    (zero : ∀ y, IntK y → s.msgSeq z.1 y = 0) :
    s.strip z dims.mark = 0 := by
  rw [strip_color]
  split
  · rw [Paint.colorize,ite_eq_left rfl,Paint.sees, Dim.mark, ite_eq_left (dims.sees_badge _),
      zero (z.2 dims.stamp) ((cartInt_prod.mp iz).2 ⟨_,()⟩),mul_zero,zero_mul]
  · rfl

lemma strip_bright (z : Digits) (iz : CartInt z) (i)
    (job : B.install s.c s.t) (kn : s.k ≠ 0) (sh : B.shade s.t s.k s.h z.1 = 1) :
    s.strip z i =
      s.paint.colorize dims (s.msgSeq z.1) i (Paint.sees dims z.2 i) *
        plain b z.1 i (s.u i) := by
  have gate : B.Gate i s.c s.t s.e (s.leg z i) :=
    ⟨s.int iz i,job,Ray.visible _ _,(s.layout z i).1,by rw [(s.layout _ _).2.1]; exact kn⟩
  rw [strip_color, ite_eq_left gate, sh, one_mul]

variable [BlinkLaw] [IntegrationTheory]

lemma seq_integrable (z) (job : B.install s.c s.t) :
    IntegrableZ (s.msgSeq z) gridZ := by
  refine LiftsOn.integrable_gridZ ?_ ⟨_,fun y iy ne => (s.ceiling z y (cartInt_k.mp iy) ne).price⟩
  simp only [show s.msgSeq z = fun y =>
    B.torch dims.mark s.c s.t s.e s.L s.k s.h y z (s.u dims.mark)
    from funext fun _ => B.ribbon_eq ..]
  exact B.lifts_torch s.verified (.const _) (.const _) (.const _) .id (.const _) (.const _)
    (fun _ iy => cartInt_prod.mpr ⟨cartInt_k.mpr s.ik,
      cartInt_prod.mpr ⟨cartInt_k.mpr s.ih,iy⟩⟩) (fun _ _ => job)

variable [ArcTheory] [ElemTheory] [FourierTheory] [GenericTheory]

lemma sweep {z} (iz : CartInt z) :
    (∫ᶻ w, s.chart (z,w) ∂gridZ) =
      s.turn z * ((s.paint.bill s.y * s.msgSeq z s.y) * s.fee z) := by
  by_cases empty : ∀ y, IntK y → s.msgSeq z y = 0
  · rw [empty _ s.iy, mul_zero, zero_mul, mul_zero]
    refine (integralZ_congr ?_).trans (integralZ_zero _)
    intro w iw
    dsimp only
    rw [chart]
    split
    · rw [Fintype.prod_eq_mul_prod_subtype_ne _ dims.mark,
        s.strip_dark (z,w) (cartInt_prod.mpr ⟨iz,iw⟩) empty, zero_mul,mul_zero]
    · rfl
  push Not at empty
  obtain ⟨y,iy,ne⟩ := empty
  have job := (s.one iy).install (s.text_ne ne)
  have knot := (s.one iy).knot (s.text_ne ne)
  have sh := s.shade_eq iz iy ne
  have pv : s.paint.Valid := B.paint_valid s.t
    (B.fits s.t (ne_zero_of_eq_one sh)) s.ik
  rw [← s.paint.read dims pv (s.seq_integrable z job) (s.ceiling z) (B.weak_lt s.t)
        (fun _ iy => B.ribbon_slow s.verified _ _ _ s.ik s.ih iy _ _) s.iy,
      ← integralZ_mul_const_c, ← integralZ_const_mul_c]
  apply integralZ_congr
  intro w iw
  simp only [chart, s.strip_bright (z,w) (cartInt_prod.mpr ⟨iz,iw⟩) _ job knot sh,
    Finset.prod_mul_distrib, fee]
  split
  · rfl
  · rw [zero_mul,mul_zero]

abbrev result :=
  receipt B.j (B.shot s.L) s.c s.t s.e s.k s.h s.y s.ξ s.pt s.v

lemma to_readout :
    s.result = readout B.a s.c s.edge (s.text s.y) s.ξ s.v s.pt := by
  refine s.open_receipt.trans (integralZ_congr ?_)
  intro z iz
  refine (s.sweep iz).trans ?_
  rw [mul_assoc (s.paint.bill _), ← mul_assoc, s.turn_bill, ← s.lamps_eq]; rfl

lemma price (hξ : s.ξ ∈ unitZ.set) (hp : s.pt ∈ Glass.window b.d (B.a.y s.c)) :
    Price (s.p + 0.1*b.d) (s.result -
      stamp B.a s.c s.edge s.ξ s.pt • s.text s.y s.v s.pt) := by
  rw [s.to_readout]
  by_cases job : B.install s.c s.t
  · exact (B.delivered s.verified job _ s.ik s.ih s.iy).delivered
      (s.one s.iy).price hξ _ hp
  · have zero : s.text s.y = 0 := by_contra fun ne => job ((s.one s.iy).install ne)
    have zr : readout B.a s.c s.edge 0 s.ξ s.v s.pt = 0 := by
      refine (integralZ_congr ?_).trans (integralZ_zero _)
      intro z _
      dsimp only
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ dims.mark, lamps, ite_eq_left rfl, msg_zero,
        Pi.zero_apply,Pi.zero_apply,zero_mul,mul_zero]
    rw [zero,zr,Pi.zero_apply,Pi.zero_apply,smul_zero,sub_zero]
    exact .zero

end Scan

/-! ## Law -/

lemma kit_valid [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory] [GenericTheory]
    [Wire] [BlinkLaw] :
    Kit.Valid B.j B.install B.s B.kit := by
  constructor
  · intro i ne
    have h := B.good (B.verified_zero 0) i
    rw [markPrice, ite_eq_right ne] at h
    exact h
  intro p L v
  constructor
  · have h := B.good v dims.mark
    rw [markPrice, ite_eq_left rfl] at h
    exact h
  · intro c t e x ne
    change B.shot L _ _ ≠ 0 at ne
    rw [shot_hit] at ne
    exact (B.lamp_on ne).letter_ne rfl
  · intro c t e k h y ξ pt w ik ih iy hξ hp
    rw [B.load_draw]
    let s : B.Scan := ⟨p,L,v,c,t,e,k,h,y,ik,ih,iy,ξ,pt,w⟩
    exact s.price hξ hp

end Bench

end

public theorem makeLaw [Request] [Design] [Forecast] [ArcTheory] [ElemTheory]
    [IntegrationTheory] [GenericTheory] [FourierTheory] [Wire] [BlinkLaw] :
    Law := by
  constructor
  intro _ b j A h s hs
  let B : Bench b := ⟨j,A,h,s,hs⟩
  exact ⟨B.kit,B.kit_valid⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Igniter.makeLaw

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Igniter
