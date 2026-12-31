module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Reset.Step
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Handbook
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Fabric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stamp

/-!
# Vacuum reset theorem

See `J.Reset` for context.

* The **setup** uses two price widths, `w` tangential and
  `z` normal.
* Use the quiet pilot metric as the global background for density
  errors. Solve with fixed linearization, then use Bianchi in density
  form on the sleeve.
* Stability on the sleeve, also used to polish approximate vacuum.
  And a cheaper belt estimate in Penrose variables.
* Transport stability from the density difference estimates.
* Assemble full and clipped versions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Reset

set_option autoImplicit false

noncomputable section

section
open scoped Stamp

open ZoomCalc
open Soft (Awake AwakeData Ribbon badge core)
open scoped Matrix

variable [Zoom]

variable {w z p : ℝ} {h k : MF} {X : K4} {f g : Metric}

/-! ## Real tensors as fields -/

def liftF (f : Metric) : MF :=
  fun X => (f X).map KC.ofK

theorem real_zero : real 0 = 0 :=
  funext fun _ => Matrix.ext fun _ _ => KC.zero_re

theorem real_lift (f : Metric) : real (liftF f) = f :=
  funext fun _ => Matrix.ext fun _ _ => KC.ofK_re _

theorem lift_real (h₁ : Awake w z h) : liftF (real h) = h := by
  funext X
  refine Matrix.ext fun i j => ?_
  have b := congrArg (fun u : MF => (u X i j).im) h₁.reality
  rw [bar_apply, KC.conj_im] at b
  exact KC.ext (KC.ofK_re _) ((KC.ofK_im _).trans (neg_eq_self.mp b).symm)

theorem lift_sub (f g : Metric) : liftF (f - g) = liftF f - liftF g :=
  funext fun _ => Matrix.ext fun _ _ => KC.ofK_sub _ _

theorem price_real (hp : Price p (h X)) : Price p (real h X) :=
  fun i j => (hp.entry i j).re

theorem price_lift (hp : Price p (f X)) : Price p (liftF f X) :=
  fun i j => (hp.entry i j).ofK

theorem real_reversible (hr : revF h = h) : revF (real h) = real h := by
  refine Eq.trans ?_ (congrArg real hr)
  exact funext fun _ => Matrix.ext fun _ _ => (KC.smul_re ..).symm

theorem lift_revF (f : Metric) : liftF (revF f) = revF (liftF f) := by
  funext Y
  refine Matrix.ext fun i j => ?_
  rw [revF_apply, KC.smul_def]
  exact KC.ofK_mul _ _

theorem real_add (h k : MF) : real (h + k) = real h + real k :=
  funext fun _ => Matrix.ext fun _ _ => KC.add_re _ _

theorem real_sub (h k : MF) : real (h - k) = real h - real k :=
  funext fun _ => Matrix.ext fun _ _ => KC.sub_re _ _

theorem real_sleeve (h₁ : Awake w z h) : Sleeve z w (real h) := by
  let u : Sleeve z w h := ⟨h₁.still, h₁.reg.lifts, h₁.shell⟩
  exact .matrix fun i j => (u.entry i j).linear ⟨⟨KC.re, KC.add_re⟩, fun _ _ => KC.smul_re ..⟩

theorem awake_lift (u : Sleeve z w f) (sym : SymF f) (hr : revF f = f) :
    Awake w z (liftF f) := by
  have v : Sleeve z w (liftF f) := .matrix fun i j => (u.entry i j).ofK
  exact ⟨v.reg, sym.map _, v.still, funext fun _ => Matrix.ext fun _ _ => KC.conj_ofK _,
    by rw [← lift_revF, hr], v.hol⟩

theorem uniform_real (hw : w ≤ z) (h₁ : Awake w z h) : UniformZ z (real h) :=
  (real_sleeve h₁).uniform.mono' (max_le le_rfl hw)

theorem awake_direction (hw : w ≤ z) (h₁ : Awake w z h) (hp : Price p h) :
    Direction z p (real h) :=
  ⟨(uniform_real hw h₁).hol, h₁.sym.map _, fun Y => price_real (hp Y)⟩

/-! ## The metrics and their densities -/

def plus (A : Rest) (h : MF) : Rest := push A (real h)

theorem plus_zero (A : Rest) : plus A 0 = A := by rw [plus, real_zero, push_zero]

theorem plus_add (A : Rest) (h k : MF) : plus A (h+k) = plus (plus A h) k := by
  unfold plus
  rw [real_add, push_add]

structure Patch (w z : ℝ) (A : Rest) : Prop where
  clear : Clear z A
  sleeve : Sleeve z w A.g
  rev : A.Reversible

variable {A B : Rest}

namespace Patch

variable (a : Patch w z A)
include a

theorem valid : A.Valid :=
  ⟨a.sleeve.reg, a.sleeve.still, a.clear.sym, a.clear.neg, a.clear.det⟩

theorem after (hw : w ≤ z) (h₁ : Awake w z h) (hp : Price p h) (pos : 0 < p) :
    Patch w z (plus A h) :=
  ⟨a.clear.after (awake_direction hw h₁ hp) pos, a.sleeve.add (real_sleeve h₁), by
    change revF (A.g + real h) = A.g + real h
    rw [revF_add, a.rev, real_reversible h₁.reversible]⟩

variable [ProfileTheory]

theorem L_eq (h₁ : Awake w z h) :
    A.L h = liftF (linear A (real h)) := by
  calc
    A.L h = A.L (liftF (real h)) := by rw [lift_real h₁]
    _ = _ := funext fun _ => (a.valid.fieldLive.L_cast (real_sleeve h₁).reg _).symm

variable [ArcTheory] [ElemTheory]

theorem awake_source : Awake w z (liftF (source A)) := by
  let l := a.valid.fieldLive
  refine awake_lift ⟨l.still_realDen a.sleeve.still, l.reg_realDen.lifts, ?_⟩
    l.sym_realDen (l.rev_realDen a.rev)
  exact fun x t => hol_slice_of_box <|
    EE.Spot.hol_density (a.sleeve.hol_box _ 0 0) (.box ..) (fun Y _ => a.clear.det Y) _

theorem awake_L (h₁ : Awake w z h) : Awake w z (A.L h) := by
  let l := a.valid.fieldLive
  refine ⟨l.reg_L h₁.reg, l.sym_L h₁.reg h₁.sym, (a.valid.field.flo_L h₁.reg h₁.still.flo).still,
    by rw [← l.L_bar h₁.reg, h₁.reality], by rw [← l.L_rev a.rev h₁.reg h₁.sym, h₁.reversible], ?_⟩
  rw [a.L_eq h₁]
  intro x t
  have shell : Hol (onSlice (linear A (real h))) (disc z x ×ˢ disc w t) :=
    hol_slice_of_box <| EE.Spot.hol_linDensity (a.sleeve.hol_box _ 0 0) (.box ..)
      (fun Y _ => a.clear.det Y) _ ((real_sleeve h₁).hol_box _ 0 0)
  exact fun _ u v i j => (shell u v i j).ofK

end Patch

/-- Density increment, in MF form. -/
def incr (A : Rest) (h : MF) : MF :=
  liftF (step A (real h))

theorem incr_eq (A : Rest) (h : MF) :
    incr A h = liftF (source (plus A h)) - liftF (source A) :=
  lift_sub ..

def Dry (z : ℝ) (A : Rest) : Prop := ∀ Y ∈ sleeve z, source A Y = 0

theorem sleeve_mid (hx : X 2 = 0) : X ∈ sleeve z :=
  show High z (X 2) from hx.symm ▸ .zero

abbrev Local (z p : ℝ) (h : MF) : Prop :=
  ∀ Y ∈ sleeve z, Price p (h Y)

theorem Local.mono {q : ℝ} (hp : Local z p h) (hq : q ≤ p) : Local z q h :=
  fun Y hy => (hp Y hy).mono hq

theorem keep_price (hp : Price p (h X)) : Price p (keepOff 2 h X) := by
  intro i j
  rw [keepOff_apply]
  split
  · exact .zero
  · exact hp i j

theorem penDen_price {d : K} {r : ℝ} (hr : 0 ≤ r) (hd : ExactPrice r d)
    (hp : Price p (h (dil d X))) : Price p (penDen d h X) := by
  have l (i : Fin 4) : Low (2*r) (dilWeight d i) := by
    have u : Low (2*r) d := hd.low.mono (le_mul_of_one_le_left hr one_le_two)
    fin_cases i
    · exact u
    · exact (hd.pow 2).low.mono (by norm_num)
    · exact u
    · exact ExactPrice.one.low.mono (by positivity)
  intro i j
  rw [penDen_apply]
  exact (((hd.pow 4).price.div ((l i).mul (l j))).smul (hp.entry i j)).mono
    (by push_cast; exact le_of_eq (by ring))

/-! ## Setup -/

variable [Request] [Design] [Forecast]

/-- Common hypothesis on the pilot with tangential and normal widths. -/
structure Setup (s : Stage) (G : Rest) (w z : ℝ) : Prop where
  stage : s.Valid
  calm : Soft.Calm s G
  thin : Soft.Thin s G w
  vacuum : ∀ Y ∈ sleeve z, G.Vacuum Y
  pos : 0 < w
  wz : w < z
  band : z ≤ s.bandN

variable {s : Stage} {G : Rest}

theorem Setup.of_trains (hg : s.Trains G w)
    (pos : 0 < w) (cost : w ≤ s.fy s.geom) (wz : w < z) (band : z ≤ s.bandN) :
    Setup s G w z :=
  ⟨hg.valid,
    ⟨hg.timber, hg.reversible, hg.transverse, fun Y hy =>
      hg.vacuum Y (hy.mono (cost.trans (by stamp_price s.weight_pos)))⟩,
    ⟨hg.uniform, hg.frame.plane⟩,
    fun Y hy => hg.vacuum Y (sleeve_anti wz.le hy), pos, wz, band⟩

theorem Legal.setup {v : Ribbon} (l : Legal s G w v) : Setup s G w (2*w) :=
  .of_trains l.trains l.pos (l.width.trans (by stamp_price s.weight_pos))
    (by rw [two_mul]; exact lt_add_of_pos_right _ l.pos)
    ((mul_le_mul_of_nonneg_left l.width zero_le_two).trans (by stamp_price s.weight_pos))

theorem half_pos (s : Stage) : 0 < tiny s/2 := by stamp_price s.weight_pos

theorem response_price (s : Stage) : tiny s/2 ≤ tiny s - toll s := by stamp_price s.weight_pos

/-- Space of small perturbations used both for comparison and
as the contraction basin. -/
structure Swatch (s : Stage) (w z : ℝ) (h : MF) : Prop where
  awake : Awake w z h
  price : Price (tiny s/2) h

theorem Swatch.zero : Swatch s w z 0 := ⟨.zero, .zero⟩

theorem Swatch.add (h₁ : Swatch s w z h) (h₂ : Swatch s w z k) :
    Swatch s w z (h+k) :=
  ⟨h₁.awake.add h₂.awake, h₁.price.add h₂.price⟩

theorem Swatch.sub (h₁ : Swatch s w z h) (h₂ : Swatch s w z k) :
    Swatch s w z (h-k) :=
  ⟨h₁.awake.sub h₂.awake, h₁.price.sub h₂.price⟩

namespace Setup

variable (e : Setup s G w z)
include e

theorem patch : Patch w z G :=
  let t := e.calm.timber
  ⟨⟨(e.pos.trans e.wz).le, t.g_price, t.lam_price, t.valid.sym, t.valid.neg,
      t.valid.det, (e.thin.1.mono' e.wz.le).hol⟩,
    (Sleeve.of_uniform t.valid.still e.thin.1).mono e.wz.le le_rfl, e.calm.reversible⟩

theorem after (h₁ : Swatch s w z h) : Patch w z (plus G h) :=
  e.patch.after e.wz.le h₁.awake h₁.price (half_pos _)

theorem dry [Cal.ZoomTheory] : Dry z G :=
  fun Y hy => e.patch.clear.vacuum_iff.mpr (e.vacuum Y hy)

theorem reset [Soft.Test] : Soft.ResetFacts s G w z :=
  Soft.Test.reset e.stage e.calm e.thin e.wz e.band

theorem rules [Soft.Test] : Soft.BadgeRules s G :=
  Soft.Test.badge e.stage e.calm

theorem direction (h₁ : Swatch s w z h) : Direction z (tiny s/2) (real h) :=
  awake_direction e.wz.le h₁.awake h₁.price

variable [ArcTheory]

theorem price_incr (h₁ : Swatch s w z h) (hp : Price p h) :
    Price (p - 2*s.bandN) (incr G h) :=
  (show Price (p - 2*z) (incr G h) from fun _ =>
    price_lift (e.patch.clear.priceStep (e.direction h₁) (half_pos _)
      (fun Y _ => price_real (hp Y))))
    |>.mono (sub_le_sub_left (mul_le_mul_of_nonneg_left e.band zero_le_two) _)

variable [ElemTheory] [ProfileTheory]

theorem awake_incr (h₁ : Swatch s w z h) : Awake w z (incr G h) := by
  rw [incr_eq]
  exact (e.after h₁).awake_source.sub e.patch.awake_source

variable [Cal.ZoomTheory]

theorem error (base : Swatch s w z k) (h₁ : Swatch s w z h)
    (hp : ∀ Y ∈ disc z X, Price p (h Y)) :
    Price (p + tiny s/4) ((incr (plus G k) h - G.L h) X) := by
  rw [e.patch.L_eq h₁.awake, incr, ← lift_sub]
  have m : MatchAt z X (3 * (tiny s/2) / 4) (plus G k) G :=
    .push_left .refl (fun Y _ => (e.direction base).price.mono (by stamp_price s.weight_pos) Y)
  have cmp := (e.after base).clear.error (e.direction h₁) (half_pos _) e.patch.clear m
    (fun Y hy => price_real (hp Y hy))
  refine price_lift (cmp.mono ?_)
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left e.band zero_le_two) _)
  stamp_price s.weight_pos

end Setup

/-! ## Existence with prescribed badge -/

namespace Setup

def rhs (G : Rest) (k h : MF) : MF :=
  G.L h - incr G (k + h)

theorem swatch_complete :
    CompleteZ {h | Swatch s w z h} := by
  apply CompleteZ.of_closed
  intro u x ok cv
  have hu (n) : Swatch s w z (u n) := ok n
  refine ⟨.limit (fun p => ?_), cv.price (.of_forall fun n => (hu n).price)⟩
  obtain ⟨n, hn⟩ := (cv.limZ.high p).exists
  exact ⟨_, (hu n).awake, hn.price⟩

variable [ArcTheory] [ElemTheory] [ProfileTheory] (e : Setup s G w z)
include e

theorem awake_rhs (base : Swatch s w z k) (h₁ : Swatch s w z h) :
    Awake w z (rhs G k h) :=
  (e.patch.awake_L h₁.awake).sub (e.awake_incr (base.add h₁))

variable [Cal.ZoomTheory] (base : Swatch s w z k)
include base

theorem price_rhs (h₁ : Swatch s w z h) {h' : MF} (h₂ : Swatch s w z h')
    (hp : Price p (h-h')) :
    Price (p + tiny s/4) (rhs G k h - rhs G k h') := by
  rw [rhs, rhs, sub_sub_sub_comm, ← e.patch.valid.fieldLive.L_sub h₁.awake.reg h₂.awake.reg,
    incr_eq, incr_eq, sub_sub_sub_cancel_right]
  apply Price.sub_symm
  rw [show k+h = k+h' + (h-h') by abel, plus_add, ← incr_eq]
  exact fun _ => e.error (base.add h₂) (h₁.sub h₂) (fun Y _ => hp Y)

/-- Use `k` as a given base displacement (`0` in the full reset;
otherwise for polishing), `h` as the reset unknown. The source for
the linear solver is `rhs G k h`, **globally** subtracting the
pilot's density in the equation for the perturbed metric. -/
theorem newton
    (bill : Price (tiny s) k)
    {fit} (spec : Soft.Fits s G w z fit)
    {v : Ribbon} (d : AwakeData s w v) (pv : Price (tiny s) v) :
    ∃ h, Swatch s w z h ∧ fit (rhs G k h) v = h ∧ Price (tiny s - toll s) h := by
  let T (h : MF) := fit (rhs G k h) v
  let S := {h | Swatch s w z h}
  have start : Price (tiny s - toll s) (T 0) := by
    have pf : Price (tiny s - 2*s.bandN) (rhs G k 0) := by
      rw [rhs, add_zero, e.patch.valid.fieldLive.L_zero, zero_sub]
      exact (e.price_incr base bill).neg
    exact (spec.price (e.awake_rhs base .zero) d pf
      (pv.mono (by stamp_price s.weight_pos))).mono (by stamp_price s.weight_pos)
  have lip : PriceLip (tiny s/5) T S := by
    intro h h₁ h' h₂ p hp
    have a := e.awake_rhs base h₁
    have b := e.awake_rhs base h₂
    have eq := spec.map_add (a.sub b) b .zero d
    rw [sub_add_cancel, zero_add, ← sub_eq_iff_eq_add] at eq
    unfold T
    rw [eq]
    exact (spec.price (a.sub b) .zero (e.price_rhs base h₁ h₂ hp) .zero).mono
      (by stamp_price s.weight_pos)
  have zero : 0 ∈ S := Swatch.zero
  have basin : BasinZ T S := by
    refine ⟨⟨0, zero⟩, swatch_complete, ?_, ?_, _, by stamp_price s.weight_pos, lip⟩
    · exact fun _ a _ b => ⟨_, (Swatch.sub a b).price⟩
    · intro h h₁
      refine ⟨(spec.solves (e.awake_rhs base h₁) d).1, ?_⟩
      have p := (lip h h₁ 0 zero _ (Swatch.sub h₁ zero).price).mono
        (show tiny s/2 ≤ _ by stamp_price s.weight_pos)
      simpa only [sub_add_cancel] using p.add (start.mono (response_price s))
  refine ⟨_, basin.mem, basin.fixed, ?_⟩
  have iff := basin.price_fixed_iff (p := tiny s - toll s) zero
  rw [sub_zero, sub_zero] at iff
  exact iff.mpr start

theorem solve [Soft.Test] [EE.Theory]
    (bill : Price (tiny s) k)
    {v : Ribbon} (d : AwakeData s w v) (pv : Price (tiny s) v) :
    ∃ h, Swatch s w z h ∧ NormalF h ∧ Price (tiny s - toll s) h ∧
      badge s G h = v ∧ Dry z (plus G (k + h)) := by
  obtain ⟨fit, spec⟩ := e.reset.solve
  obtain ⟨h, h₁, eq, hp⟩ := e.newton base bill spec d pv
  have u := spec.solves (e.awake_rhs base h₁) d
  rw [eq] at u
  obtain ⟨-, normal, tan, mid, trace⟩ := u
  have zero (Y) (hy : Y ∈ sleeve z) (i j : Fin 4)
      (m : G.L h Y i j = rhs G k h Y i j) :
      source (plus G (k+h)) Y i j = 0 := by
    change _ = _ - liftF (step G (real (k+h))) Y i j at m
    have e0 : step G (real (k+h)) Y i j = 0 :=
      KC.ofK_injective ((sub_eq_self.mp m.symm).trans KC.ofK_zero.symm)
    change source (plus G (k+h)) Y i j - source G Y i j = 0 at e0
    rw [sub_eq_zero, e.dry Y hy] at e0
    exact e0
  refine ⟨h, h₁, normal, hp, trace, fun X hx => (e.after (base.add h₁)).clear.propagation ?_ ?_ hx⟩
  · intro Y hy i j hi hj
    apply zero Y hy i j
    have m := Matrix.ext_iff.mpr (tan Y hy) i j
    simpa only [keepOff_apply, ite_eq_right (not_or.mpr ⟨hi,hj⟩)] using m
  · intro Y hy
    exact Matrix.ext fun i j => zero Y (sleeve_mid hy) i j (Matrix.ext_iff.mpr (mid Y hy) i j)

end Setup

/-! ## Stability and polishing -/

theorem exact_alpha (s : Stage) : ExactPrice (s.fy ((1-s.β)/2)) s.α := .mon _

theorem dil_core (hz : z ≤ s.bandN) (hx : X ∈ core s) : dil s.α X ∈ sleeve z := by
  change Price (-s.bandR) (X 2) at hx
  exact ((exact_alpha s).price.mul hx).high (hz.trans_lt (by stamp_price s.weight_pos))

abbrev BeltPrice (s : Stage) (p : ℝ) (h : MF) : Prop :=
  ∀ Y ∈ core s, Price p (penF s.α h Y)

namespace Setup

variable [Soft.Test] (e : Setup s G w z)
    (h₁ : Swatch s w z h) (normal : NormalF h)
    (pb : Price p (badge s G h))
include e h₁ normal pb

theorem linear_stability (hp : Local z p (G.L h)) :
    Local z (p - Soft.toll s) h :=
  e.reset.estimate h₁.awake normal (fun Y hy => keep_price (hp Y hy))
    (fun Y hy => hp Y (sleeve_mid hy)) pb

variable [ProfileTheory]

theorem linear_belt (hp : Local z p (G.L h)) :
    BeltPrice s (p - Soft.fee s) h := by
  have f (Y) (hy : Y ∈ core s) : Price p ((G.pen s.α).L (penF s.α h) Y) := by
    rw [e.patch.valid.fieldLive.L_pen (exact_alpha s).low.ne_zero h₁.awake.reg normal.sym]
    exact penDen_price (by stamp_price s.weight_pos) (exact_alpha s) (hp _ (dil_core e.band hy))
  exact e.reset.belt h₁.awake normal (fun Y hy => keep_price (f Y hy))
    (fun Y hy => f Y (show Price _ (Y 2) by rw [hy]; exact .zero)) pb

variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory]

/-- A posteriori stability. For a displacement `h` at the given
base displacement `k`, we only need the price-`p` increment hypothesis
on the sleeve. This is essential e.g. for compatibility: two full
answers might both be good only on a common sleeve. Bootstrap linear
stability to the desired accuracy; the better belt estimate is used
just once. -/
theorem stability (base : Swatch s w z k) (hp : Local z p (incr (plus G k) h)) :
    Local z (p - Soft.toll s) h ∧ BeltPrice s (p - Soft.fee s) h := by
  suffices Local z p (G.L h) from
    ⟨e.linear_stability h₁ normal pb this, e.linear_belt h₁ normal pb this⟩
  let c := tiny s/5
  have pos : 0 < c := by unfold c; stamp_price s.weight_pos
  have gain (q : ℝ) (hq : q ≤ p) (loc : Local z (q-tiny s/4) h) : Local z q (G.L h) := by
    intro Y hy
    have d := e.error base h₁ (fun Y' hy' => loc Y' (sleeve_disc hy hy'))
    rw [sub_add_cancel, Pi.sub_apply] at d
    simpa only [sub_sub_cancel] using ((hp Y hy).mono hq).sub d
  have boot (n : ℕ) (q : ℝ) (hq : q ≤ p) (qn : q ≤ n*c) :
      Local z q (G.L h) := by
    induction n generalizing q <;> apply gain q hq
    · rw [Nat.cast_zero, zero_mul] at qn
      exact fun Y _ => h₁.price.mono
        ((sub_le_sub_right qn _).trans (by stamp_price s.weight_pos)) Y
    · rename_i n ih
      rw [Nat.cast_succ, add_mul, one_mul] at qn
      have qq : q-c ≤ p := (sub_le_self _ pos.le).trans hq
      exact (e.linear_stability h₁ normal (pb.mono qq)
        (ih _ qq (sub_le_iff_le_add.mpr qn))).mono (by unfold c; stamp_price s.weight_pos)
  obtain ⟨n, hn⟩ := exists_nat_gt (p/c)
  exact boot n p le_rfl ((div_lt_iff₀ pos).mp hn).le

end Setup

theorem Setup.polish [ArcTheory] [ElemTheory] [ProfileTheory] [Cal.ZoomTheory]
    [Soft.Test] [EE.Theory]
    (e : Setup s G w z)
    (sym : SymF f) (still : Still f) (hr : revF f = f) (hu : UniformZ w f)
    (close : Price (tiny s) (f - G.g))
    (hp : ∀ y ∈ sleeve z, Price p (EE.Spot.ricci f y - G.lam • f y)) :
    ∃ g : Metric, SymF g ∧ Still g ∧ revF g = g ∧ UniformZ z g ∧
      ∀ y ∈ sleeve z, EE.Spot.ricci g y = G.lam • g y ∧ Price (p - toll s) (g y - f y) := by
  let k := liftF (f - G.g)
  have bill : Price (tiny s) k := fun y => price_lift (close y)
  have base : Swatch s w z k :=
    ⟨awake_lift (((Sleeve.of_uniform still hu).mono e.wz.le le_rfl).sub e.patch.sleeve)
      (sym.sub e.patch.clear.sym)
      (by rw [revF_sub, hr, e.patch.rev]),
      bill.mono (by stamp_price s.weight_pos)⟩
  have fg : (plus G k).g = f := by
    change G.g + real (liftF (f - G.g)) = f
    rw [real_lift, add_sub_cancel]
  obtain ⟨h, h₁, normal, -, trace, dry⟩ := e.solve base bill .zero .zero
  rw [plus_add] at dry
  let a := e.after base
  have a' := a.after e.wz.le h₁.awake h₁.price (half_pos _)
  refine ⟨_, a'.clear.sym, a'.valid.still, a'.rev, ⟨a'.valid.reg.lifts, a'.clear.hol⟩, fun y hy =>
    ⟨a'.clear.vacuum_iff_ricci.mp (dry y hy), ?_⟩⟩
  have m : Local z p (incr (plus G k) h) := by
    intro X hx
    apply price_lift
    change Price p (source (plus (plus G k) h) X - _)
    rw [dry X hx, zero_sub]
    exact (a.clear.of_residual (by rw [fg]; exact hp X hx)).neg
  have l := (e.stability h₁ normal (by rw [trace]; exact .zero) base m).1
  change Price _ ((plus G k).g y + real h y - f y)
  rw [fg, add_sub_cancel_left]
  exact (price_real (l y hy)).mono (by stamp_price s.weight_pos)

/-! ## Comparing resets -/

variable {u v : Ribbon} {δ q : ℝ}

theorem Response.swatch (r : Response s G w z v h) : Swatch s w z h :=
  ⟨r.awake, r.price.mono (response_price _)⟩

/-- Increment between two resets, with base displacement `k`,
metric increment `h` and data increment `v`. -/
structure Change (s : Stage) (G : Rest) (w z : ℝ) (k h : MF) (v : Ribbon) : Prop where
  setup : Setup s G w z
  base : Swatch s w z k
  jump : Swatch s w z h
  normal : NormalF h
  start : Dry z (plus G k)
  finish : Dry z (plus (plus G k) h)
  trace : badge s G h = v

namespace Setup

variable (e : Setup s G w z)
include e

theorem badge_sub [Soft.Test] (a : Awake w z h) (b : Awake w z k) :
    badge s G (h-k) = badge s G h - badge s G k := by
  rw [eq_sub_iff_add_eq, ← e.rules.add (a.sub b).reg b.reg, sub_add_cancel]

variable [Cal.ZoomTheory]

theorem dry_response (r : Response s G w z v h) : Dry z (plus G h) :=
  fun Y hy => (e.after r.swatch).clear.vacuum_iff_ricci.mpr (r.vacuum Y hy)

theorem one (r : Response s G w z v h) : Change s G w z 0 h v :=
  ⟨e, .zero, r.swatch, r.normal, by rw [plus_zero]; exact e.dry,
    by rw [plus_zero]; exact e.dry_response r, r.badge⟩

theorem two [Soft.Test] (r : Response s G w z v h) (r' : Response s G w z u k) :
    Change s G w z k (h - k) (v - u) :=
  ⟨e, r'.swatch, r.swatch.sub r'.swatch, r.normal.sub r'.normal, e.dry_response r',
    by rw [← plus_add, add_sub_cancel]; exact e.dry_response r,
    by rw [e.badge_sub r.awake r'.awake, r.badge, r'.badge]⟩

end Setup

namespace Change

variable (c : Change s G w z k h v)
include c

theorem step_zero (Y : K4) (hy : Y ∈ sleeve z) : step (plus G k) (real h) Y = 0 := by
  change source (plus (plus G k) h) Y - source (plus G k) Y = 0
  rw [c.start Y hy, c.finish Y hy, sub_zero]

variable [Soft.Test] [ArcTheory] [ElemTheory] [ProfileTheory] [Cal.ZoomTheory]

theorem comparison (pv : Price p v) :
    Local z (p - Soft.toll s) h ∧ BeltPrice s (p - Soft.fee s) h :=
  c.setup.stability c.jump c.normal (by rw [c.trace]; exact pv) c.base
    (fun Y hy => price_lift (by rw [c.step_zero Y hy]; exact .zero))

theorem crude (pv : Price p v) : Local z (p - toll s) h :=
  (c.comparison pv).1.mono (by stamp_price s.weight_pos)

theorem unique (hv : v = 0) (Y : K4) (hy : Y ∈ sleeve z) : h Y = 0 := by
  apply zero_of_price
  intro r
  rw [← add_sub_cancel_right r (toll s)]
  exact c.crude (by rw [hv]; exact .zero) Y hy

variable {G' : Rest} {k' h' : MF} {v' : Ribbon}

/-- Compare increments even across pilots. Stability at the *left*
pilot, applied from `k+h'` to `k+h`. -/
theorem transport (c' : Change s G' w z k' h' v')
    (close : G.Close G' δ) (base_diff : Local z δ (k-k'))
    (pv : Price p v') (diff : Price q (v-v')) (hq : q ≤ p+δ) :
    Local z (q - 3*Soft.toll s) (h-h') := by
  obtain ⟨ph, belt⟩ := c'.comparison pv
  have pb : Price (q - 2*Soft.toll s) (badge s G (h-h')) := by
    have lip := c.setup.rules.lip c'.jump.awake c.setup.wz.le c.setup.band belt
      c'.setup.calm ⟨close.g, close.lam⟩
    rw [c'.trace] at lip
    rw [c.setup.badge_sub c.jump.awake c'.jump.awake, c.trace]
    exact (diff.mono (by stamp_price s.weight_pos)).sub_trans
      (lip.sub_symm.mono ((sub_le_sub_right hq _).trans (by stamp_price s.weight_pos)))

  let A := plus G k
  let B := plus G' k'
  have hp : Local z (q - 2*Soft.toll s) (incr (plus G (k+h')) (h-h')) := by
    intro X hx
    have m : MatchAt z X δ A B := by
      refine ⟨close.lam, fun Y hy => ?_⟩
      change Price δ ((G.g Y + real k Y) - (G'.g Y + real k' Y))
      rw [add_sub_add_comm]
      refine (close.g Y).add ?_
      rw [← Pi.sub_apply, ← real_sub]
      exact price_real (base_diff Y (sleeve_disc hx hy))
    have cmp := (c.setup.after c.base).clear.compare_steps
      (c'.setup.direction c'.jump) (half_pos _) (c'.setup.after c'.base).clear m
      (fun Y hy => price_real (ph Y (sleeve_disc hx hy)))
    rw [c'.step_zero X hx, sub_zero] at cmp
    rw [plus_add]
    apply price_lift
    change Price _ (source (plus (plus A h') (h-h')) X - source (plus A h') X)
    rw [← plus_add, add_sub_cancel, c.finish X hx, ← c.start X hx]
    apply Price.sub_symm
    refine cmp.mono ((sub_le_sub_right hq _).trans ?_)
    exact le_trans (by stamp_price s.weight_pos)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left c.setup.band zero_le_two) _)

  rw [show q - 3*Soft.toll s = q - 2*Soft.toll s - Soft.toll s by ring]
  exact (c.setup.stability (c.jump.sub c'.jump) (c.normal.sub c'.normal) pb
    (c.base.add c'.jump) hp).1

end Change

/-- By transport of one response, then transport of the change. -/
theorem Setup.mixed [Soft.Test] [ArcTheory] [ElemTheory] [ProfileTheory] [Cal.ZoomTheory]
    {G' : Rest} {k' h' : MF} {v' u' : Ribbon}
    (e : Setup s G w z) (e' : Setup s G' w z)
    (r : Response s G w z v h) (t : Response s G w z u k)
    (r' : Response s G' w z v' h') (t' : Response s G' w z u' k')
    (pu : Price 0 u') (close : G.Close G' δ) (data : Price δ (u-u'))
    (pv : Price p (v'-u')) (diff : Price q (v-u-(v'-u'))) (hq : q ≤ p+δ) :
    Local z (q - toll s) (h-k-(h'-k')) := by
  have base := (e.one t).transport (e'.one t') close
    (by rw [sub_self]; exact fun _ _ => .zero) pu data (by rw [zero_add])
  have m : δ - 3*Soft.toll s ≤ δ := by stamp_price s.weight_pos
  have close' : G.Close G' (δ - 3*Soft.toll s) := ⟨close.g.mono m, close.lam.mono m⟩
  exact ((e.two r t).transport (q := q - 3*Soft.toll s) (e'.two r' t') close' base pv
    (diff.mono (by stamp_price s.weight_pos))
    (by rw [← add_sub_assoc]; exact sub_le_sub_right hq _)).mono (by stamp_price s.weight_pos)

/-! ## Increasing widths and clipping -/

variable {w' z' : ℝ}

theorem Setup.mono (e : Setup s G w z) (ww : w ≤ w') (zz : z ≤ z')
    (wz : w' < z') (band : z' ≤ s.bandN) : Setup s G w' z' :=
  ⟨e.stage, e.calm, ⟨e.thin.1.mono' ww, e.thin.2.weakenField ww⟩,
    fun Y hy => e.vacuum Y (sleeve_anti zz hy), e.pos.trans_le ww, wz, band⟩

theorem Response.mono (r : Response s G w z v h) (ww : w ≤ w') (zz : z ≤ z') :
    Response s G w' z' v h :=
  { r with
    awake := r.awake.mono ww zz
    uniform := r.uniform.mono' zz
    vacuum := fun Y hy => r.vacuum Y (sleeve_anti zz hy) }

theorem span_band (s : Stage) : span s ≤ s.bandN := by stamp_price s.weight_pos

def clip (s : Stage) (h : MF) : MF :=
  fun Y => radialCutZ (span s) (Y 2) • h Y

theorem clip_eq : Set.EqOn (clip s h) h (sleeve (span s)) :=
  fun _ hx => by rw [clip, radialCutZ_one hx, one_smul]

theorem clip_sub (s : Stage) (h k : MF) : clip s (h-k) = clip s h - clip s k :=
  funext fun _ => smul_sub ..

theorem clip_zero (s : Stage) : clip s 0 = 0 := funext fun _ => smul_zero _

theorem clip_short : Short (clip s h) :=
  ⟨span s, fun Y hy => radialCutZ_support (fun e => hy (by rw [clip, e, zero_smul]))⟩

theorem clip_point (hp : Price p (h X)) : Price p (clip s h X) := by
  rw [← zero_add p]
  exact (price_radialCutZ _ _).smul hp

theorem clip_price (hp : Local z p h) (hz : z < span s) :
    Price p (clip s h) := by
  intro Y
  by_cases e : radialCutZ (span s) (Y 2) = 0
  · rw [clip, e, zero_smul]
    exact .zero
  · exact clip_point (hp Y ((radialCutZ_support e).high hz))

theorem clip_congr (he : Set.EqOn h k (sleeve z)) (hz : z < span s) :
    clip s h = clip s k := by
  funext Y
  rw [clip, clip]
  by_cases e : radialCutZ (span s) (Y 2) = 0
  · rw [e, zero_smul, zero_smul]
  · rw [he ((radialCutZ_support e).high hz)]

theorem clip_pen (hx : X ∈ core s) :
    penF s.α (clip s h) X = penF s.α h X := by
  refine Matrix.ext fun i j => ?_
  rw [penF_apply, penF_apply, clip_eq (dil_core (span_band s) hx)]

theorem awake_clip [ArcTheory] [ElemTheory] (a : Awake w (span s) h) :
    Awake w (span s) (clip s h) := by
  have cut : Sleeve (span s) w (fun Y => radialCutZ (span s) (Y 2)) := by
    refine ⟨?_, (LiftsOn.id.apply 2).post (lifts_radialCutZ _), ?_⟩
    · intro Y y u i hi
      change radialCutZ _ (Y 2 + 0) = _
      rw [add_zero]
    · exact fun x _ => (hol_radialCutZ _ x).comp (.fst .id) (fun _ hy => hy.1)
  have f : Sleeve (span s) w (clip s h) := cut.smul ⟨a.still, a.reg.lifts, a.shell⟩
  refine ⟨f.reg, fun Y => (a.sym Y).smul _, f.still, ?_, ?_, f.hol⟩
  · funext Y
    refine Matrix.ext fun i j => ?_
    calc
      _ = radialCutZ (span s) (Y 2) • bar h Y i j := by
        rw [bar_apply, clip, Matrix.smul_apply, KC.smul_def, map_mul, KC.conj_ofK]
        rw [KC.smul_def, bar_apply]
      _ = _ := by rw [a.reality]; rfl
  · funext Y
    refine Matrix.ext fun i j => ?_
    rw [revF_apply, clip, Matrix.smul_apply, smul_comm, ← revF_apply, a.reversible]
    rfl

open Filter in
/-- Clipping preserves correctness on the narrow sleeve. Badge
locality here follows from the price estimates. -/
theorem Setup.clipped [Soft.Test] [Cal.ZoomTheory] [ArcTheory] [ElemTheory]
    (e : Setup s G w (span s)) (r : Response s G w (span s) v h) :
    Response s G w (span s) v (clip s h) := by
  have a := awake_clip r.awake
  refine ⟨a, ⟨a.sym, ?_⟩, ?_, fun Y => clip_point (r.price Y), uniform_real e.wz.le a, ?_⟩
  · intro Y j
    rw [clip, Matrix.smul_apply, r.normal.row, smul_zero]
  · rw [← r.badge, ← sub_eq_zero, ← e.badge_sub a r.awake]
    apply zero_of_price
    intro c
    rw [← add_sub_cancel_right c (Soft.fee s)]
    refine e.rules.price (a.sub r.awake) e.wz.le e.band (fun Y hy => ?_)
    rw [penF_sub, Pi.sub_apply, clip_pen hy, sub_self]
    exact .zero
  · intro Y hy
    have eq : G.g + real h =ᶠ[Cal.hood Y] G.g + real (clip s h) := by
      filter_upwards [disc_mem_nhdsZ (x := Y) (span s)] with X hx
      simp only [Pi.add_apply, real, clip_eq (sleeve_disc hy hx)]
    have nc : Cal.niceM (G.g + real h) Y := ((e.after r.swatch).clear.metric Y).nice
    change _ = G.lam • (G.g + real (clip s h)) Y
    rw [EE.Spot.ricci, ← Cal.hood_self eq, ← EE.Spot.dm_congr nc eq,
      ← EE.Spot.ddm_congr nc eq]
    exact r.vacuum Y hy

/-! ## Full and brief -/

public def wideReset (s : Stage) (G : Rest) (w : ℝ) (v : Ribbon) : MF :=
  Classical.epsilon (Response s G w (2*w) v)

public def narrowReset (s : Stage) (G : Rest) (v : Ribbon) : MF :=
  clip s (wideReset s G (Classical.epsilon fun w => Legal s G w v) v)

@[instance_reducible, expose] public def makeResetKit : ResetKit :=
  ⟨wideReset, narrowReset⟩

attribute [local instance] makeResetKit

open ResetKit

/-- Shared-width helpers for full resets. -/
theorem legal_max_gap {G' : Rest} (l : Legal s G w v) (l' : Legal s G' w' u) :
    2 * max w w' < span s :=
  (mul_le_mul_of_nonneg_left (max_le l.width l'.width) zero_le_two).trans_lt
    (by stamp_price s.weight_pos)

theorem Legal.gap (l : Legal s G w v) : 2*w < span s := by
  simpa only [max_self] using legal_max_gap l l

omit [Zoom] [Request] [Design] [Forecast] in
theorem double {i j : ℝ} (hij : i ≤ j) : 2*i ≤ 2*j :=
  mul_le_mul_of_nonneg_left hij zero_le_two

theorem Legal.raised (l : Legal s G w v) (ww : w ≤ w') (ws : 2*w' < span s) :
    Setup s G w' (2*w') :=
  l.setup.mono ww (double ww)
    (by rw [two_mul]; exact lt_add_of_pos_right _ (l.pos.trans_le ww))
    (ws.le.trans (span_band _))

variable [Soft.Test] [ArcTheory] [ElemTheory] [ProfileTheory]
    [Cal.ZoomTheory] [EE.Theory]

theorem Legal.answer (l : Legal s G w v) : Response s G w (2*w) v (full s G w v) := by
  obtain ⟨h, h₁, normal, price, trace, dry⟩ := l.setup.solve .zero .zero l.data l.price
  rw [zero_add] at dry
  exact Classical.epsilon_spec
    (show ∃ k, Response s G w (2*w) v k from ⟨h, h₁.awake, normal, trace, price,
      uniform_real l.setup.wz.le h₁.awake,
      fun Y hy => (l.setup.after h₁).clear.vacuum_iff_ricci.mp (dry Y hy)⟩)

theorem Legal.out (l : Legal s G w v) (ww : w ≤ w') :
    Response s G w' (2*w') v (full s G w v) :=
  l.answer.mono ww (double ww)

theorem pair_change (l : Legal s G w v) (l' : Legal s G w' u) :
    Change s G (max w w') (2 * max w w') (full s G w' u)
      (full s G w v - full s G w' u) (v-u) :=
  (l.raised (le_max_left ..) (legal_max_gap l l')).two
    (l.out (le_max_left ..)) (l'.out (le_max_right ..))

/-- Independence of the width after clipping. -/
theorem Legal.narrow (l : Legal s G w v) :
    brief s G v = clip s (full s G w v) := by
  let w' := Classical.epsilon fun w => Legal s G w v
  have l' : Legal s G w' v := Classical.epsilon_spec (show ∃ a, Legal s G a v from ⟨_, l⟩)
  exact clip_congr
    (fun Y hy => sub_eq_zero.mp ((pair_change l' l).unique (sub_self _) Y hy))
    (legal_max_gap l' l)

omit [Zoom] in
public theorem makeResetTheory : ResetTheory where
  full_spec := Legal.answer

  brief_spec l := by
    rw [l.narrow]
    exact (l.setup.mono le_rfl l.gap.le (l.setup.wz.trans l.gap) (span_band _)).clipped
      (l.answer.mono le_rfl l.gap.le)
  brief_eq l := by rw [l.narrow]; exact clip_eq
  short l := by rw [l.narrow]; exact clip_short

  zero l := by
    have eq := (l.setup.one l.answer).unique rfl
    exact ⟨eq, l.narrow.trans ((clip_congr eq l.gap).trans (clip_zero _))⟩

  diff l l' pv := by
    rw [l.narrow, l'.narrow, ← clip_sub]
    have p := (pair_change l l').crude pv
    exact ⟨p, clip_price p (legal_max_gap l l')⟩

  cheap := by
    intro _ s _ _ _ _ _ _ l l' p Y hy
    rw [l.narrow, l'.narrow, ← clip_sub, clip_pen hy]
    exact (((pair_change l l').comparison p).2 Y hy).mono
      (by stamp_price s.weight_pos)

  mixed := by
    intro _ s _ _ _ _ _ _ _ _ _ _ _ l t l' t' _ close data _ pv diff hq
    rw [l.narrow, t.narrow, l'.narrow, t'.narrow, ← clip_sub, ← clip_sub, ← clip_sub]
    have gap := legal_max_gap l l'
    have cmp := (l.raised (le_max_left ..) gap).mixed
      (l'.raised (le_max_right ..) gap)
      (l.out (le_max_left ..)) (t.out (le_max_left ..))
      (l'.out (le_max_right ..)) (t'.out (le_max_right ..))
      (t'.price.mono (by stamp_price s.weight_pos)) close data pv diff hq
    exact ⟨cmp, clip_price cmp gap⟩

  polish t pos cost wz band := (Setup.of_trains t pos cost wz band).polish

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Reset.makeResetKit
  SmoothBranching.ADS.Ext.J.Reset.makeResetTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Reset
