module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.UriTerrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Flame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ArcherFletch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Paying the optical fee: masks

ADS `dann`, F.D9. Generate the currencies for iteration on a given day.
A coupon can be split into requests for today's and tomorrow's
corrections (`prize`, `roll`). Feedback uses a mask restricted to the lot
(`propose`).

This step glues local optical readings (with halos) into global, regular
inputs acceptable to the encounter machine.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Kiln Engine.Microwave T.Glide
variable [Request] [Design] [Forecast] [Zoom]

/-! ## Masks -/

structure FilterOK (b : Book) (f : KV 4 → K) : Prop where
  price : Price 0 f
  slide (p t z) : f (T.Glide.slide t z p) = f p
  period {y} : Turn y → ∀ p, f (p + Pi.single 3 (b.ann.a * y)) = f p
  lift : Lifts f
  hol {e : Age} : e.Valid b → ∀ p, Hol f (box ((e.widths b).pocket b) p)

variable {b : Book} {a : Atlas b} {d : Date b.page} {f g : KV 4 → K}

namespace FilterOK

theorem one : FilterOK b 1 where
  price := .one
  slide _ _ _ := rfl
  period _ _ := rfl
  lift := .const 1
  hol _ _ := .const 1

theorem mul (h : FilterOK b f) (k : FilterOK b g) : FilterOK b (f * g) where
  price := (h.price.mul k.price).mono (by rw [add_zero])
  slide p t z := congrArg₂ (· * ·) (h.slide p t z) (k.slide p t z)
  period t p := congrArg₂ (· * ·) (h.period t p) (k.period t p)
  lift := h.lift.mul k.lift
  hol v p := (h.hol v p).mul (k.hol v p)

theorem sub (h : FilterOK b f) (k : FilterOK b g) : FilterOK b (f - g) where
  price := h.price.sub k.price
  slide p t z := congrArg₂ (· - ·) (h.slide p t z) (k.slide p t z)
  period t p := congrArg₂ (· - ·) (h.period t p) (k.period t p)
  lift := h.lift.sub k.lift
  hol v p := (h.hol v p).sub (k.hol v p)

end FilterOK

/-- Low-to-high switch in a depth gap. -/
structure Rise (b : Book) (f : KV 4 → K) (l u : K) : Prop where
  ok : FilterOK b f
  zero {p : KV 4} : Fuzzy (p 2) l → f p = 0
  one {p : KV 4} : Fuzzy u (p 2) → f p = 1

variable {l u : K} {p : KV 4}

theorem Rise.above (r : Rise b f l u) (ne : f p ≠ 0) : Fuzzy l (p 2) :=
  .of_le (le_of_not_ge fun h => ne (r.zero (.of_le h)))

theorem Rise.below (r : Rise b f l u) (ne : 1 - f p ≠ 0) : Fuzzy (p 2) u :=
  .of_le (le_of_not_ge fun h => sub_ne_zero.mp ne (r.one (.of_le h)).symm)

private structure Narrow (b : Book) (f : KV 4 → K) : Prop where
  ok : FilterOK b f
  ap {p : KV 4} : f p ≠ 0 → b.dial.Ap b.ann 608 (p 3)
  one {p : KV 4} : b.dial.Ap b.ann 660 (p 3) → f p = 1

private theorem width_nn {e : Age} (v : e.Valid b) : 0 ≤ (e.widths b).x :=
  (blank_pos b).le.trans (v.width_x (f_pos b)).1

def ramp (l u : K) (p : KV 4) := screen l u (p 2)

theorem rise [ElemTheory] (e : Gap b l u) : Rise b (ramp l u) l u where
  ok := {
    price _ := screen.price ..
    slide _ _ _ := congrArg (screen l u) (add_zero _)
    period _ _ := congrArg (screen l u) (add_zero _)
    lift := (screen.lifts ..).comp (LiftsOn.id.apply 2) (fun _ _ => trivial)
    hol v p := ((screen.uniform e.cost.low).hol (p 2)).comp
      (Hol.id.apply 2) (fun _ h => disc_anti
        (le_add_of_nonneg_right (width_nn v)) (h 2))
  }
  zero := screen.fuzzy_low e.separate
  one := screen.fuzzy_high e.separate

theorem brim_ok {g : K → K} (w : Angle b g) : FilterOK b (fun p => g (p 3)) where
  price _ := w.price _
  slide _ _ _ := congrArg g (add_zero _)
  period t _ := w.turn _ t
  lift := w.wide.lifts.comp (LiftsOn.id.apply 3) (fun _ _ => trivial)
  hol v p := by
    have k : apCost b ≤ b.d := by linarith only [ap_large b, large_d b, d_pos b]
    exact (w.wide.hol (p 3)).comp (Hol.id.apply 3) (fun _ h => disc_anti
      (k.trans (le_add_of_nonneg_right (width_nn v))) (h 3))

def brim (b : Book) (p : KV 4) := shades b 608 660 (p 3)

private theorem narrow [ElemTheory] [Geo.PostTheory] (h : Shelter a) :
    Narrow b (brim b) := by
  have e : (608:ℝ) < 660 := by norm_num
  refine ⟨brim_ok (h.angle e), fun ne => ?_, fun ap => h.shades_one e ?_⟩
  · simpa only [map_ofNat] using h.shades_supp e ne
  · rwa [map_ofNat]

/-- Angle and radial cover for the draw, with variable near edge. -/
def trim (a : Atlas b) (d : Date b.page) (l u : K) :=
  ramp l u * (1 - ramp (crest a d) (a.depth (-1))) * brim b

section
variable [ElemTheory] [Geo.PostTheory] (h : Shelter a) (e : Gap b l u)
include h e

theorem trim_ok (d : Date b.page) :
    FilterOK b (trim a d l u) :=
  ((rise e).ok.mul (.sub .one (rise (h.crest_fund d)).ok)).mul (narrow h).ok

theorem trim_ne (ne : trim a d l u p ≠ 0) : Scope a l p := by
  simp only [trim, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, ne_eq,
    mul_eq_zero, not_or] at ne
  exact ⟨(narrow h).ap ne.2, (rise e).above ne.1.1,
    (rise (h.crest_fund d)).below ne.1.2⟩

theorem trim_one (lo : Fuzzy u (p 2)) (s : OnLot a d p) : trim a d l u p = 1 := by
  simp only [trim, Pi.mul_apply, Pi.sub_apply, Pi.one_apply,
    (rise e).one lo, (rise (h.crest_fund d)).zero s.hi, (narrow h).one s.outer,
    sub_zero, mul_one]

end

section
variable {m : Menu} {F : AXJet m} {q : ℝ} {v : K}

def masked (f : KV 4 → K) (F : AXJet m) : AXJet m :=
  fun v p => f p • F v p

theorem masked_ne (e : masked f F v p ≠ 0) : f p ≠ 0 ∧ F v p ≠ 0 :=
  ⟨fun k => e (by rw [masked, k, zero_smul]), fun k => e (by rw [masked, k, smul_zero])⟩

theorem masked_here (k : f p = 1) : masked f F v p = F v p := by
  rw [masked, k, one_smul]

theorem FilterOK.here (h : FilterOK b f) (pay : Price q (F v p)) :
    Price q (masked f F v p) :=
  ((h.price.apply p).smul pay).mono (by rw [zero_add])

theorem FilterOK.masked_price (h : FilterOK b f) (pay : Price q F) :
    Price q (masked f F) :=
  fun v p => h.here ((pay.apply v).apply p)

theorem masked_arc {F : K → AXJet m}
    (h : ∀ v p, f p ≠ 0 → Arc (fun t => F t v p)) :
    Arc (fun t => masked f (F t)) := by
  intro v p
  by_cases e : f p = 0
  · simp only [masked, e, zero_smul]; exact .const 0
  · exact (Arc.const (f p)).smul (h v p e)

theorem masked_add (f) (F G : AXJet m) :
    masked f (F+G) = masked f F + masked f G :=
  funext fun v => funext fun p => smul_add _ (F v p) (G v p)

theorem masked_smul (f) (t : K) (F : AXJet m) :
    masked f (t • F) = t • masked f F :=
  funext fun v => funext fun p => smul_comm _ t (F v p)

end

/-- The lot fits within a detectable cover by the walk and points where
nothing is being sought. -/
private theorem lifts_of_core [ElemTheory] [Geo.PostTheory] (h : Shelter a)
    {F : AXJet b.page}
    (support : ∀ v p, F v p ≠ 0 → Core a d p)
    (lift : LiftsOn (Function.uncurry F) {z | Scope a (floor b) z.2}) :
    Lifts (Function.uncurry F) := by
  have e := h.floor_base d
  have lf : Lifts (fun z : K × KV 4 => trim a d (floor b) (base a d) z.2) :=
    (trim_ok h e d).lift.comp (.snd .id) (fun _ _ => trivial)
  refine LiftsOn.glue₂ (.ne lf (.const 0)) (.ne lf (.const 1)) ?_ ?_ ?_
  · exact fun _ _ => or_iff_not_imp_left.mpr fun n => (not_not.mp n).symm ▸ zero_ne_one
  · exact lift.mono fun _ hz => trim_ne h e hz.2
  · refine (LiftsOn.const 0).congr fun z hz => Eq.symm (not_ne_iff.mp fun n => hz.2 ?_)
    have c := support z.1 z.2 n
    exact trim_one h e c.lo c.onLot

/-! ## Splitting a payment -/

variable {F G R : AXJet b.page} {q : ℝ} {v : K}

section
variable (a d)

def takeNow : KV 4 → K :=
  if d.val = Rung.steps b.page then 1
  else ramp (stripeAt a d 0.71) (stripeAt a d 0.69)

def prize (F : AXJet b.page) := masked (takeNow a d) F

def roll (F : AXJet b.page) := masked (1 - takeNow a d) F

theorem prize_add (F G) : prize a d (F+G) = prize a d F + prize a d G := masked_add ..

theorem prize_smul (t : K) (F) : prize a d (t • F) = t • prize a d F := masked_smul ..

theorem roll_add (F G) : roll a d (F+G) = roll a d F + roll a d G := masked_add ..

theorem roll_smul (t : K) (F) : roll a d (t • F) = t • roll a d F := masked_smul ..

theorem prize_add_roll (F) : prize a d F + roll a d F = F := by
  funext v p
  rw [prize, roll, Pi.add_apply, Pi.add_apply, masked, masked,
    ← add_smul, Pi.sub_apply, add_sub_cancel, Pi.one_apply, one_smul]

end

theorem roll_last (k : d.val = Rung.steps b.page) : roll a d F = 0 := by
  funext v p
  rw [roll, masked, takeNow, ite_eq_left k, sub_self, Pi.zero_apply, zero_smul]
  rfl

section
variable [ElemTheory] (h : Shelter a)
include h

private theorem take_rise (k : d.val ≠ Rung.steps b.page) :
    Rise b (takeNow a d) (stripeAt a d 0.71) (stripeAt a d 0.69) := by
  rw [takeNow, ite_eq_right k]
  exact rise (h.line_gap d (by norm_num) (by norm_num))

theorem take_ok : FilterOK b (takeNow a d) := by
  by_cases k : d.val = Rung.steps b.page
  · rw [takeNow, ite_eq_left k]; exact .one
  · exact (take_rise h k).ok

theorem prize_stripe (ne : prize a d F v p ≠ 0) (k : d.val ≠ Rung.steps b.page) :
    Fuzzy (stripeAt a d 0.71) (p 2) :=
  (take_rise h k).above (masked_ne ne).1

theorem roll_stripe (ne : roll a d F v p ≠ 0) : Fuzzy (p 2) (stripeAt a d 0.69) := by
  by_cases k : d.val = Rung.steps b.page
  · exact (ne (by rw [roll_last k]; rfl)).elim
  · exact (take_rise h k).below (masked_ne ne).1

theorem roll_far (ne : roll a d F v p ≠ 0) : Far a d (p 2) :=
  h.split_far d (roll_stripe h ne)

theorem prize_price (pay : Price q F) : Price q (prize a d F) :=
  (take_ok h).masked_price pay

theorem roll_price (pay : Price q F) : Price q (roll a d F) :=
  (FilterOK.one.sub (take_ok h)).masked_price pay

end

/-! ## Sound optical readings -/

/-- Regular through the walk, analytically mobile in the shutter,
real and oscillatory only. -/
structure Sonorous (b : Book) (e : Age) (F : AXJet b.page) : Prop where
  flight : Flight b (e.widths b) F
  real : RealWalk b F
  paid : PaidZ b F

namespace Sonorous
variable {e : Age} (s : Sonorous b e F)

theorem zero : Sonorous b e 0 := ⟨.zero,.zero,.zero⟩

include s

theorem add (t : Sonorous b e G) : Sonorous b e (F + G) :=
  ⟨s.flight.add t.flight, s.real.add t.real, s.paid.add t.paid⟩

theorem neg : Sonorous b e (-F) :=
  ⟨s.flight.neg, s.real.neg, s.paid.neg⟩

theorem sub (t : Sonorous b e G) : Sonorous b e (F - G) :=
  sub_eq_add_neg F G ▸ s.add t.neg

theorem smul (r : K) : Sonorous b e (r • F) :=
  ⟨s.flight.smul_k r, s.real.smul r, s.paid.smul_k r⟩

theorem widen {e' : Age} (k : e.Widens e') : Sonorous b e' F :=
  { s with flight := s.flight.mono (k.widths (f_pos b)) }

theorem filter (k : e.Valid b) (hf : FilterOK b f) : Sonorous b e (masked f F) where
  flight := {
    lift := (hf.lift.comp (.snd .id) (fun _ _ => trivial)).smul s.flight.lift
    period t w v := by rw [masked, masked, hf.period t, s.flight.period t w]
    deck m n w v := by rw [masked, masked, hf.slide, s.flight.deck m n w]
    hol {p} t v :=
      ((hf.hol k p).comp (.snd .id) (fun _ h => h.2)).smul (s.flight.hol t v)
  }
  real _ w v i := by rw [masked, Pi.smul_apply, KC.smul_im, s.real w, mul_zero]
  paid _ w v := by
    funext i
    simp only [feeZ, zmean, masked, hf.slide, Pi.smul_apply, integralZ_smul, ← smul_sub]
    exact congrArg (_ • ·) (congrFun (s.paid w v) i)

end Sonorous

/-! ## Coupons

A reading supported on the lot can extend to a valid correction input,
provided its active zone is suitably assigned. -/

structure Coupon (a : Atlas b) (d : Date b.page) (F : AXJet b.page) : Prop where
  sound : Sonorous b (noon d) F
  active {p : KV 4} {v : K} : F v p ≠ 0 → Core a d p

namespace Coupon

theorem zero : Coupon a d 0 :=
  ⟨.zero, fun ne => (ne rfl).elim⟩

variable (c : Coupon a d F)
include c

theorem add (k : Coupon a d G) : Coupon a d (F+G) where
  sound := c.sound.add k.sound
  active {p v} ne := by
    by_cases e : F v p = 0
    · rw [Pi.add_apply, Pi.add_apply, e, zero_add] at ne
      exact k.active ne
    · exact c.active e

theorem neg : Coupon a d (-F) where
  sound := c.sound.neg
  active ne := c.active (neg_ne_zero.mp ne)

theorem sub (k : Coupon a d G) : Coupon a d (F-G) :=
  sub_eq_add_neg F G ▸ c.add k.neg

theorem smul (r : K) : Coupon a d (r • F) where
  sound := c.sound.smul r
  active ne := c.active fun e => ne (by rw [Pi.smul_apply, Pi.smul_apply, e, smul_zero])

theorem filter (hf : FilterOK b f) : Coupon a d (masked f F) :=
  ⟨c.sound.filter (noon_valid d) hf, fun ne => c.active (masked_ne ne).2⟩

theorem prize_coupon [ElemTheory] (h : Shelter a) : Coupon a d (prize a d F) :=
  c.filter (take_ok h)

theorem roll_coupon [ElemTheory] (h : Shelter a) : Coupon a d (roll a d F) :=
  c.filter (.sub .one (take_ok h))

theorem hol (h : Shelter a) (v p) :
    Hol (Function.uncurry F) (disc ((noon d).widths b).pass v ×ˢ
      box (((noon d).widths b).pocket b) p) := by
  by_cases e : ∃ q ∈ box (((noon d).widths b).pocket b) p, b.Shutter q
  · obtain ⟨q, hq, t⟩ := e
    rw [← box_eq hq]
    exact c.sound.flight.hol t v
  · exact (Hol.const 0).congr fun z hz =>
      (not_ne_iff.mp fun ne => e ⟨z.2, hz.2, (c.active ne).shutter h⟩).symm

end Coupon

private theorem slide_back {t z} (h : Walk b (T.Glide.slide t z p)) : Walk b p :=
  ⟨by simpa [T.Glide.slide] using h.1, by simpa [T.Glide.slide] using h.2⟩

private theorem period_back {y} (k : Turn y)
    (h : Walk b (p + Pi.single 3 (b.ann.a * y))) : Walk b p := by
  simpa only [mul_neg, Pi.single_neg, add_neg_cancel_right] using
    h.period (show Turn (-y) by rw [Turn, neg_div]; exact k.neg)

theorem Scope.walk (s : Scope a (floor b) p) (h : Shelter a) : Walk b p :=
  walk_of_shutter (s.shutter h)

namespace Coupon
variable (c : Coupon a d F) (h : Shelter a)
include c h

theorem off (w : ¬Walk b p) (v) : F v p = 0 :=
  not_ne_iff.mp fun ne => w ((c.active ne).full h |>.walk h)

theorem deck {v t z} (m : b.DeckT v t) (n : b.DeckZ z) (v' p) :
    F (v'+v) (T.Glide.slide t z p) = F v' p := by
  by_cases w : Walk b p
  · exact c.sound.flight.deck m n w v'
  · rw [c.off h (mt slide_back w), c.off h w]

theorem period {y} (k : Turn y) (v p) :
    F v (p + Pi.single 3 (b.ann.a * y)) = F v p := by
  by_cases w : Walk b p
  · exact c.sound.flight.period k w v
  · rw [c.off h (mt (period_back k) w), c.off h w]

theorem real (v p i) : (F v p i).im = 0 := by
  by_cases w : Walk b p
  · exact c.sound.real w v i
  · rw [c.off h w]
    simp

theorem mean (i v p) : zmean b (fun v p => F v p i) v p = 0 := by
  by_cases w : Walk b p
  · exact sub_eq_self.mp (congrFun (c.sound.paid w v) i)
  · simp only [zmean, c.off h (mt slide_back w), Pi.zero_apply, integralZ_zero]

variable [ElemTheory] [Geo.PostTheory]

theorem lifts : Lifts (Function.uncurry F) :=
  lifts_of_core h (fun _ _ => c.active)
    (c.sound.flight.lift.mono (fun _ s => s.walk h))

theorem valid {D : Date b.page}
    (zone : ∀ v p, F v p ≠ 0 → a.Zone (.star D) (a.day p)) :
    AXJet.Valid a F D ((noon d).widths b) where
  page i := {
    lift := (c.lifts h).apply i
    deck m n v p := congrFun (c.deck h m n v p) i
    hol v p := (c.hol h v p).apply i
  }
  real := c.real h
  period := c.period h
  mean := c.mean h
  band ne := ⟨zone _ _ ne,
    (c.active ne).onLot.outer.mono (mon_pos _).le (by norm_num)⟩

end Coupon

namespace Coupon
variable [ElemTheory] [Geo.PostTheory] (c : Coupon a d F) (h : Shelter a)
include c h

theorem ready {D : Date b.page} (le : d.val ≤ D.val)
    (zone : ∀ v p, F v p ≠ 0 → a.Zone (.star D) (a.day p)) :
    F.Ready a D (noon d).t :=
  ⟨c.valid h zone, fun ne => (c.active ne).ap.mono ((gate_cohort d).trans
    (add_le_add (Nat.cast_le.mpr le) le_rfl))⟩

theorem prize_ready : (prize a d F).Ready a d (noon d).t :=
  (c.prize_coupon h).ready h le_rfl fun _ _ ne =>
    h.prize_zone d (c.active (masked_ne ne).2) (prize_stripe h ne)

theorem roll_ready {D : Date b.page} (k : D.val = d.val + 1) :
    (roll a d F).Ready a D (noon d).t :=
  (c.roll_coupon h).ready h (by rw [k]; exact Nat.le_add_right _ 1) fun _ _ ne =>
    h.roll_zone d (c.active (masked_ne ne).2) (roll_stripe h ne) k

end Coupon

theorem Coupon.roll_short (c : Coupon a d F) (h : Shelter a)
    (ne : roll a d F v p ≠ 0) :
    Fuzzy (short a (d.val+1)) (p 2) :=
  (c.active (masked_ne ne).2).lo.trans_left
    (h.short_next d (fun k => ne (by rw [roll_last k]; rfl))).lt.le

/-! ## The proposal -/

structure Due (a : Atlas b) (d : Date b.page) (R : AXJet b.page) : Prop where
  sound : Sonorous b (noon d) R
  active {p : KV 4} {v : K} : Scope a (floor b) p → R v p ≠ 0 → OnLot a d p

theorem Coupon.due (c : Coupon a d F) : Due a d F :=
  ⟨c.sound, fun _ ne => (c.active ne).onLot⟩

theorem Due.add (r : Due a d R) (s : Due a d G) : Due a d (R+G) where
  sound := r.sound.add s.sound
  active {p v} k ne := by
    by_cases e : R v p = 0
    · rw [Pi.add_apply, Pi.add_apply, e, zero_add] at ne
      exact s.active k ne
    · exact r.active k e

theorem Due.neg (r : Due a d R) : Due a d (-R) :=
  ⟨r.sound.neg, fun k ne => r.active k (neg_ne_zero.mp ne)⟩

theorem Due.sub (r : Due a d R) (s : Due a d G) : Due a d (R-G) :=
  sub_eq_add_neg R G ▸ r.add s.neg

def propose (a : Atlas b) (d : Date b.page) (F R : AXJet b.page) :=
  masked (trim a d (base a d) (endline a d)) (F-R)

variable [ElemTheory] [Geo.PostTheory]

theorem Coupon.propose_coupon (c : Coupon a d F) (h : Shelter a) (r : Due a d R) :
    Coupon a d (propose a d F R) where
  sound := (c.sound.sub r.sound).filter (noon_valid d) (trim_ok h (h.base_endline d) d)
  active ne := by
    have s := trim_ne h (h.base_endline d) (masked_ne ne).1
    have k := (c.due.sub r).active (s.down (h.floor_base d).lt.le) (masked_ne ne).2
    exact ⟨k.ap, s.lo, k.hi⟩

theorem propose_here (h : Shelter a) (pay : Price q (F v p - R v p)) :
    Price q (propose a d F R v p) :=
  (trim_ok h (h.base_endline d) d).here pay

theorem Coupon.propose_price (c : Coupon a d F) (h : Shelter a) (r : Due a d R)
    (pay : ∀ v p, Core a d p → Price q (F v p - R v p)) :
    Price q (propose a d F R) := by
  intro v p
  by_cases ne : propose a d F R v p = 0
  · rw [ne]; exact .zero
  · exact propose_here h (pay _ _ ((c.propose_coupon h r).active ne))

theorem propose_arc (h : Shelter a) {F R : K → AXJet b.page} (x : Arc F)
    (z : ∀ v p, Scope a (base a d) p → Arc (fun t => R t v p)) :
    Arc (fun t => propose a d (F t) (R t)) :=
  masked_arc fun v p ne =>
    ((x.apply v).apply p).sub (z _ _ (trim_ne h (h.base_endline d) ne))

/-- If almost stationary, we almost cleared the fee right through
the desired endline. -/
theorem Due.award (r : Due a d R) (h : Shelter a)
    (pay : Price q (F - propose a d F R)) (v p) (k : Scope a (endline a d) p) :
    Price q (R v p) := by
  by_cases e : R v p = 0
  · rw [e]; exact .zero
  have t := r.active (k.down (h.floor_endline d).lt.le) e
  have paid := (pay.apply v).apply p
  rw [Pi.sub_apply, Pi.sub_apply, propose,
      masked_here (trim_one h (h.base_endline d) k.lo t),
      Pi.sub_apply, Pi.sub_apply, sub_sub_cancel] at paid
  exact paid

/-! ## Extra payment in the far part

The request has to cost more in the far part, allowing tomorrow's step.
While the rolled-over piece is automatically uniformly expensive, the
prize is **not**. To estimate its local effect we will replace it (and
the earlier carry-in) by a uniformly expensive request there. -/

def Rich (a : Atlas b) (d : Date b.page) (q : ℝ) (F : AXJet b.page) : Prop :=
  ∀ v p, Far a d (p 2) → Price q (F v p)

omit [Geo.PostTheory] in
theorem Rich.roll_price (r : Rich a d q F) (h : Shelter a) : Price q (roll a d F) := by
  intro v p
  by_cases e : roll a d F v p = 0
  · rw [e]; exact .zero
  · exact (FilterOK.one.sub (take_ok h)).here (r v p (roll_far h e))

theorem Rich.localize (r : Rich a d q F) (h : Shelter a)
    (c : Coupon a d F) {A : AXJet b.page}
    (past : ∀ v y, A v y ≠ 0 → Fuzzy (short a d.val) (y 2))
    (fx : Far a d (p 2)) :
    ∃ G : AXJet b.page, G.Ready a d (noon d).t ∧ Price q G ∧
      ∀ v y, High (2*b.d) (p 2 - y 2) → (A + prize a d F) v y = G v y := by
  obtain ⟨l, u, e, low, near⟩ := h.far_room d fx
  let T := 1 - ramp l u
  have k : FilterOK b T := .sub .one (rise e).ok
  refine ⟨_, (c.filter k).prize_ready h, prize_price h ?_, ?_⟩
  · intro v y
    by_cases n : masked T F v y = 0
    · rw [n]; exact .zero
    · exact k.here (r v y (near _ ((rise e).below (masked_ne n).1)))
  · intro v y high
    have yl : Fuzzy (y 2) l :=
      .of_le (low _ (by rw [← neg_sub]; exact high.neg)).le
    have ty : T y = 1 := by
      rw [show T y = 1 - ramp l u y from rfl, (rise e).zero yl, sub_zero]
    have z : A v y = 0 := not_ne_iff.mp fun ne =>
      h.far_short d (near _ (yl.trans_right e.lt.le)) (past v y ne)
    rw [Pi.add_apply, Pi.add_apply, z, zero_add, prize, prize, masked, masked,
      masked_here ty]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
