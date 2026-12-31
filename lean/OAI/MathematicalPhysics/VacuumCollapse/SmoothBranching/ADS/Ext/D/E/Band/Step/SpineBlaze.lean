module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Taut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Pivot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Column
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Boost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Window
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Reading the response on a single window

For F D9 comparison: with the calibrated dock, translate a feedback
relation into TT/complement identities at retained modes. The pointwise `Gloss` lemmas
allow us to pass between the chamber ledger's `tt`/`pay` encoding by metric
packets and window readings. We use these with chamber geometry
to derive launch comparison and linear inversion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

/-! ## Pixel conversion -/

section

open ZoomCalc Raw Axis Engine Engine.Kiln

variable [Zoom]

namespace Gloss

open scoped Matrix

variable {w : Window} {z : K4} {c p : ℝ} {f h : MF}

structure Spot (w : Window) (c : ℝ) (z : K4) : Prop where
  good : w.Good
  bounds : w.Bounds c
  mem : z ∈ w.S

/-- This point is secular. -/
structure Shine (w : Window) (c : ℝ) (z : K4) : Prop extends Spot w c z where
  sec : w.secular = true

/-- Packet value encodes the retained metric. -/
def Meter (w : Window) (z : K4) (f h : MF) : Prop :=
  h (w.chart z) = (w.pixel z).emit ((w.pixel z).label (f (w.chart z)))

/-- Packet value encodes the retained stress. -/
def Due (w : Window) (z : K4) (f h : MF) : Prop :=
  h (w.chart z) = (w.pixel z).emit (assess (w.pixel z) (f (w.chart z)))

namespace Spot

variable (d : Spot w c z)
include d

lemma emit {t} (he : h (w.chart z) = (w.pixel z).emit t) :
    w.Y h z = w.render z ((w.e z)⁻¹ • t) := by
  rw [w.Y_enter, he, d.good.enter_emit d.mem, (w.lin_render z).map_smul]

lemma meter (h' : Meter w z f h) :
    w.Y h z = w.render z (w.label f z) := by
  rw [d.emit h', w.label_pixel]

private lemma site : w.Site z := ⟨d.good,d.mem⟩

lemma inward (ph : Price p (h (w.chart z))) : Price (p - 4*c) (w.Y h z) :=
  d.site.Y_in d.bounds ph

lemma outward (ph : Price p (w.Y h z)) : Price (p - 4*c) (h (w.chart z)) :=
  d.site.Y_out d.bounds ph

end Spot

namespace Shine

variable (d : Shine w c z)
include d

lemma label_meter (h' : Meter w z f h) :
    w.label h z = w.label f z := by
  rw [w.label_eq, d.meter h', d.good.mark_render d.mem d.sec]

lemma label_emitted {t} (he : h (w.chart z) = (w.pixel z).emit t) :
    w.label h z = (w.e z)⁻¹ • t := by
  rw [w.label_eq, d.emit he, d.good.mark_render d.mem d.sec]

lemma price_meter (h' : Meter w z f h) (pf : Price p (f (w.chart z))) :
    Price (p - 14*c) (h (w.chart z)) := by
  have hb := d.site.price_render d.sec (d.site.price_label d.sec (d.inward pf))
  rw [← d.meter h'] at hb
  exact (d.outward hb).mono (by linarith only [d.site.fee_le d.bounds])

/-! A nonzero proportionality, accounting for unsigned Jacobian in the assessment. -/

omit d in
private lemma sign (w : Window) (z : K4) :
    ∃ s : KC, s ≠ 0 ∧ Price 0 s ∧
    (w.jac z).det = s * (|((w.jac z).det).re| : K) := by
  have real : ∃ a : K, (w.jac z).det = a :=
    let m := Matrix.of fun i j => EE.Spot.dv w.chart z j i
    ⟨_, ((algebraMap K KC).map_det m).symm⟩
  obtain ⟨a, ha⟩ := real
  rw [ha, KC.ofK_re]
  rcases le_total 0 a with h | h
  · exact ⟨1, one_ne_zero, .one, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, Price.one.neg,
      by rw [abs_of_nonpos h, KC.ofK_neg, neg_mul_neg, one_mul]⟩

lemma ratio (h' : Due w z f h) :
    ∃ a : KC, a ≠ 0 ∧ Price (-3*c) a ∧ w.make f z = a • w.label h z := by
  obtain ⟨s, hs, ps, es⟩ := sign w z
  have fine := d.good.fineTT_exact d.mem d.sec
  refine ⟨(w.fineTT z * (KC.I / 4) * (w.amp z)⁻¹ * w.b z *
    (w.n * w.vol z)⁻¹) * s, ?_, ?_, ?_⟩
  · exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero fine.ne_zero (div_ne_zero KC.I_ne_zero (by norm_num)))
            (inv_ne_zero (d.good.amp_ne d.sec z d.mem)))
          (d.good.b_ne d.sec z d.mem))
        (inv_ne_zero (mul_ne_zero d.good.n (d.good.vol z d.mem))))
      hs
  · have k : Price 0 (KC.I / 4) := by
      have p4 : Price 0 (4 : KC)⁻¹ := by
        simpa only [map_inv₀, map_ofNat] using Price.complex 4⁻¹
      simpa only [div_eq_mul_inv, zero_add] using Price.I.mul p4
    have a := ((fine.price.mul k).mul (d.good.light_inv_amp d.sec z d.mem)).mul
      (d.good.light_b d.sec z d.mem)
    rw [mul_inv]
    exact ((a.mul (d.good.price_inv_n.mul (d.good.light_inv_vol z d.mem))).mul ps).mono
      (by linarith only [d.site.fee_le d.bounds, d.good.speed_pos])
  · rw [d.label_emitted h']
    funext j
    simp only [Window.make, Window.F, (SW.lin_pair _).map_smul, Pi.smul_apply, assess,
      Window.pixel, smul_eq_mul]
    rw [mul_assoc _ s, mul_left_comm s, ← mul_assoc s, ← es, mul_assoc (w.e z)⁻¹]

lemma price_make (h' : Due w z f h) (ph : Price p (h (w.chart z))) :
    Price (p - 11*c) (w.make f z) := by
  obtain ⟨a, -, pa, e⟩ := d.ratio h'
  rw [e]
  exact (pa.smul (d.site.price_label d.sec (d.inward ph))).mono (by linarith only [d.site.fee_le d.bounds])

lemma zero_due (h' : Due w z f h) (hm : w.make f z = 0) :
    h (w.chart z) = 0 := by
  obtain ⟨a, ha, -, e⟩ := d.ratio h'
  have hl := (smul_eq_zero.mp (e.symm.trans hm)).resolve_left ha
  apply d.good.enter_injective d.mem
  rw [(w.lin_enter z).map_zero, ← w.Y_enter, d.emit h', ← d.label_emitted h', hl,
    (w.lin_render z).map_zero]

end Shine
end Gloss
end

/-! ## Feedback -/

namespace Corset
open ZoomCalc Place Engine Engine.Kiln Raw Axis
open scoped Engine.ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]
variable {b : Book} {o : Office b} {j : ℕ}

/-- A qualified wage grammar, with its seat codec. -/
structure Blaze (o : Office b) (j : ℕ) : Prop extends Forge o (late j) .wall where
  latch : Latch o (late j)

abbrev cost (o : Office b) := o.rig.cost

abbrev note {m : Menu} (y : Packet m) (a : Air) (k : Spool m) : MF :=
  Clock.mode (y a) k

abbrev FP (o : Office b) (j : ℕ) (t : Ret) (s y f : Packet b.page) :=
  (Room o j).Feedback (o.rig.furnace t) s y f

/-- One viewing window. -/
structure Peek (o : Office b) (k : Spool b.page) (w : Window) : Prop where
  has : o.plan.Has k
  window : w ∈ o.plan.windows k

section
omit [Socket]

variable {m : Menu} (u v : Packet m) (a : Air) (k : Spool m)

lemma note_sub : note (u - v) a k = note u a k - note v a k :=
  congrFun (Clock.mode_sub _ _) _

lemma note_add : note (u + v) a k = note u a k + note v a k :=
  congrFun (Clock.mode_add _ _) _

lemma note_zero : note 0 a k = 0 := congrFun Clock.mode_zero _

variable {u v a} {X : K4}

lemma note_congr (h : ∀ θ, u a (θ,X) = v a (θ,X)) :
    note u a k X = note v a k X :=
  congrArg (fun f => fourierCoeffZ f k) (funext h)

lemma note_empty (h : ∀ θ, u a (θ,X) = 0) :
    note u a k X = 0 := by
  rw [note_congr (v := 0) k h, note_zero]
  rfl

end

variable {k : Spool b.page} {y f s : Packet b.page}
  {w : Window} {z X : K4} {p : ℝ}

namespace Blaze
variable (B : Blaze o j)
include B

lemma backdrop (a) : o.plan.Background (o.oracle.venue a) :=
  B.sound.background (B.venue a)

lemma safe : o.rig.dock.Safe := B.sound.safe

lemma cal : o.plan.Calibrated o.rig.dock.horn := B.safe.calibrated

lemma nn : 0 ≤ cost o := B.sound.solid.cost

lemma ne (hk : o.plan.Has k) : k ≠ 0 := fun h => B.safe.dc (h ▸ hk.mem)

lemma good (hw : Peek o k w) : w.Good := B.cal.good k hw.has w hw.window

lemma bounds (hw : Peek o k w) : w.Bounds (cost o) :=
  (B.sound.solid.checks k hw.has w hw.window).1

lemma spot (hw : Peek o k w) (hz : z ∈ w.S) : Gloss.Spot w (cost o) z :=
  ⟨B.good hw, B.bounds hw, hz⟩

lemma cover (hk : k ∈ o.plan.here X) : ∃ w, Peek o k w ∧ ∃ z ∈ w.S, w.chart z = X :=
  let ⟨w, hw, h⟩ := B.cal.cover k hk.1 X hk.2
  ⟨w, ⟨hk.1,hw⟩, h⟩

lemma fine (hy : (Room o j).Wave y) (a : Air) : o.plan.FineM (y a) :=
  (B.lit .bare).wave_fine hy a

lemma off_center [FourierTheory] (hk : o.plan.Has k) (a : Air) (y : Packet b.page) :
    note (center y) a k = 0 := by
  funext X
  change fourierCoeffZ (fun _ => Clock.mean (y a) X) k = 0
  rw [fourierCoeffZ_const _ hk.int, ite_eq_right (B.ne hk)]

lemma off_dc [FourierTheory] (hk : o.plan.Has k) (a : Air) (y : Packet b.page) :
    Clock.mode (Clock.osc (y a)) k = note y a k := by
  change note (y - center y) a k = _
  rw [note_sub, B.off_center hk, sub_zero]

variable [Axis.Theory]

lemma basic (hy : (Room o j).Wave y) (a : Air) : o.plan.Basic (y a) :=
  (B.fine hy a).fineM_basic

lemma ac (hf : (Room o j).Has f) (a : Air) : o.plan.Basic (Clock.osc (f a)) :=
  ((B.lit .bare).fine hf a).fineM_basic

variable [ClockTheory]

omit [Axis.Theory] [ClockTheory] in
lemma lifts (hf : (Room o j).Has f) : Lifts (Function.uncurry f) :=
  .matrix fun i j => ((B.lit .bare).full.width (hf i j)).lifts

omit [Axis.Theory] in
lemma price_note (hf : (Room o j).Has f) (hp : Here X p f) (a k) :
    Price p (note f a k X) :=
  Clock.price_mode
    ((B.lifts hf).comp ((LiftsOn.const a).pair .id) (fun _ _ => trivial))
    (hp a) k

variable [FourierTheory]

/-- Recover on the three readings: DC, complement and TT. Used after
recovering note values in single windows. -/
lemma collect (hf : (Room o j).Has f) (dc : Here X p (center f))
    (test : ∀ a, ∀ k ∈ o.plan.here X, Price p (note f a k X)) :
    Here X (p - cost o) f := by
  intro a θ
  have ha := B.ac hf a
  have hp := ClockTheory.price_of_mode ha.lifts ha.periodic
    (B.sound.solid.entropy X trivial) (fun _ => ha.away)
    (fun k hk _ => B.off_dc hk.1 a f ▸ test a k hk) θ
  have hb := (dc a θ).mono (sub_le_self p B.nn)
  simpa only [Clock.osc, center, Pi.sub_apply, sub_add_cancel] using hp.add hb

end Blaze

/-- Complement response on retained modes (TT trimmed, virtual unchanged). -/
def Hatch (o : Office b) (k : Spool b.page) (w : Window) : Prop :=
  ∀ z ∈ w.S, ∀ y, w.Y (y - o.rig.dock.buzz (.mac none) k y) z = w.rest y z

def Sealed (o : Office b) (k : Spool b.page) (w : Window) : Prop :=
  ∀ z ∈ w.S, ∀ y, w.Y (o.rig.dock.buzz (.mac none) k y) z = w.Y y z

def OpenWall (o : Office b) (k : Spool b.page) : Prop :=
  ∀ y, o.rig.dock.buzz .wall k y = 0

abbrev answer (o : Office b) (k : Spool b.page) (y f : MF) : MF :=
  o.rig.dock.horn.C k y - o.rig.dock.horn.T k f

namespace Blaze

variable [Axis.Theory] [FourierTheory]
variable (B : Blaze o j) {t : Ret}
include B

lemma answers [ClockTheory] (fb : FP o j t s y f) (hw : Peek o k w) (a) :
    w.Answers (note y a k) (note f a k)
      (answer o k (note y a k) (note f a k)) := by
  have hy := B.basic fb.wave a
  have hf := B.ac fb.has a
  rw [← B.off_dc hw.has a f]
  exact B.cal.answers k hw.has (hy.face k hw.has) (ClockTheory.lifts_mode hy.lifts k)
    (hf.face k hw.has) (ClockTheory.lifts_mode hf.lifts k) w hw.window

variable [GraftTheory]

lemma peel (fb : FP o j t s y f) (hk : o.plan.Has k) (a) :
    note y a k = note s a k +
      (answer o k (note y a k) (note f a k) -
        o.rig.dock.buzz t k (answer o k (note y a k) (note f a k))) := by
  have hy := B.basic fb.wave a
  have hf := B.ac fb.has a
  let cy := o.rig.dock.horn.ops.C (y a)
  let tf := o.rig.dock.horn.ops.T (Clock.osc (f a))
  have hb : o.plan.Basic (cy - tf) :=
    (B.cal.C_response hy).1.sub (B.cal.T_response hf).1
  have ht : y a = s a + o.rig.dock.trim t (cy - tf) := by
    rw [(B.safe.linear_trim t).map_sub, ← add_sub_assoc]
    exact fb.fixed a
  have e : Clock.mode (cy - tf) k = answer o k (note y a k) (note f a k) := by
    rw [Clock.mode_sub, Pi.sub_apply, B.cal.mode_C hy hk.int, B.cal.mode_T hf hk.int,
      B.off_dc hk]
  rw [← e]
  unfold note
  rw [ht, Clock.mode_add, Dock.trim, Clock.mode_sub, Pi.add_apply, Pi.sub_apply,
    B.safe.mode_buzz t hb hk.int]

lemma peeled (fb : FP o j t s y f) (hk : o.plan.Has k)
    (unbuzzed : ∀ y, o.rig.dock.buzz t k y = 0) (a) :
    note y a k = note s a k +
      answer o k (note y a k) (Clock.mode (Clock.osc (f a)) k) := by
  rw [B.off_dc hk]
  simpa only [unbuzzed, sub_zero] using B.peel fb hk a

lemma peel_zero (fb : FP o j t s y 0) (hk : o.plan.Has k)
    {a} (h : note y a k = 0) : note s a k = 0 := by
  have e := B.peel fb hk a
  rw [h, note_zero, answer,
    (B.cal.C_safe.linear k hk.int).map_zero, (B.cal.T_safe.linear k hk.int).map_zero,
    sub_self, ((B.safe.buzz t).linear k hk.int).map_zero, sub_self, add_zero] at e
  exact e.symm

variable (fb : FP o j (.mac none) s y f)
  (hw : Peek o k w) (hz : z ∈ w.S)
include fb hw hz

lemma sealed (hs : Sealed o k w) (a) :
    w.Y (note s a k) z = w.Y (note y a k) z := by
  rw [B.peel fb hw.has a, w.lin_Y.map_add, w.lin_Y.map_sub,
    Pi.add_apply, Pi.sub_apply, hs z hz, sub_self, add_zero]

variable [ClockTheory] [SW.Theory]

/-- Exact complementary response: seed differs from TT field
by the (small if the stress is small) principal reading. -/
lemma hatch (ha : Hatch o k w) (clean : w.taper z = 1) (a) :
    w.Y (note s a k) z =
      (if w.secular then w.render z (w.label (note y a k) z) else 0) +
      w.principal (note f a k) z := by
  rw [eq_sub_of_add_eq (B.peel fb hw.has a).symm,
    w.lin_Y.map_sub, Pi.sub_apply, ha z hz,
    (B.good hw).answers_rest_of_slice (B.answers fb hw a) hz
      (fb.wave.sliced a k hw.has w hw.window z hz),
    clean, one_smul, sub_sub_eq_add_sub, Window.rest]
  split <;> abel

end Blaze
end Corset
end

/-!
# Reading the chamber

For F D9 comparison. Working at a positive calendar step in halls.
The ray windows for live cabin notes (throughout this file,
"note" means a full oscillator Fourier coefficient at a given sky)
have the geometry needed for the TT estimate of `Pivot`.
This file phrases the geometric facts we need (`Mint`, `Gallery`).

It also gives consequences for launch comparison and linear inversion.

-/

namespace Corset
open ZoomCalc Place Engine Engine.Kiln Raw Axis
open scoped Engine.ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]
variable {b : Book} {o : Office b} {j : ℕ}

open scoped Classical

variable {m : Menu}

/-- There's spectrum here within reach of the comparison. -/
def Live (o : Office b) (j : ℕ) (k : Spool b.page) : Prop :=
  ∃ u, (Room o j).Has u ∧ ∃ X, Vault o X ∧ ∃ a, note u a k X ≠ 0

abbrev kind (k : Spool m) := channel (eh k)

structure Look (o : Office b) (j : ℕ) (k : Spool b.page) (w : Window) : Prop
    extends Peek o k w where
  live : Live o j k

structure RayLook (o : Office b) (j : ℕ) (k : Spool b.page) (w : Window) : Prop
    extends Look o j k w where
  ray : kind k ∈ Kin.rays

/-- On the hinge sampled by the average. -/
def Hinge (w : Window) (z z' : K4) : Prop :=
  ∃ r, w.rail z = some r ∧ ∃ t ∈ Set.uIcc r.left r.right, r.curve t = z'

/-- Global checks through the wage office. -/
structure Mint (o : Office b) (j : ℕ) : Prop extends Blaze o j where
  pure {k w} : Look o j k w → kind k = .base →
    pureMode k ∧ w.secular = false ∧ Sealed o k w
  other {k w} : Look o j k w → kind k = .other →
    w.secular = false ∧ Hatch o k w
  sec {k w} : RayLook o j k w → w.secular = true
  ray_hatch {k w} : RayLook o j k w → Hatch o k w
  open_wall {k w} : RayLook o j k w → OpenWall o k
  pixel {k w} : RayLook o j k w →
    ∀ z ∈ w.S, w.pixel z = o.vignette.view (w.chart z) (eh k)
  aligned {k w} : RayLook o j k w → ∃ η, ∀ z ∈ w.S,
    ∀ {u}, (Room o j).Has u → ∀ a, note u a k (w.chart z) ≠ 0 →
      coin o (w.chart z) (eh k) = η

abbrev frame (w : Window) (D : Set K4) := w.S ∩ w.chart ⁻¹' D

/-- Additional geometry through a hall. -/
structure Gallery (o : Office b) (j : ℕ) (D : Set K4) : Prop where
  view {k w} : Look o j k w → Pivot.View w (frame w D) (cost o)
  tracks {k w} : Look o j k w → kind k ∈ Kin.ret →
    ∀ {y}, (Room o j).Wave y → ∀ a p,
      w.Weight (frame w D) p (note y a k) → w.Tracks (frame w D) p (note y a k)
  hinge {k w} : RayLook o j k w → ∀ z ∈ frame w D, ∀ z', Hinge w z z' →
    w.chart z' ∈ D

variable {k : Spool b.page} {w : Window}

abbrev sway (u : Packet m) := u - center u
abbrev Hold (o : Office b) (j : ℕ) := Cabin o (late j)

variable {u y f : Packet b.page} {D : Set K4} {z z' X : K4} {p : ℝ} {a : Air}

lemma live_of (hu : Hold o j u) (hne : note u a k X ≠ 0) : Live o j k := by
  refine ⟨u, hu.has, X, ?_, a, hne⟩
  by_contra hx
  exact hne (note_empty k fun _ => not_ne_iff.mp fun h => hx (hu.vault h))

lemma ray_ret (hw : RayLook o j k w) : kind k ∈ Kin.ret := Or.inr hw.ray

namespace Mint
variable (M : Mint o j)
include M

lemma shine (hw : RayLook o j k w) (hz : z ∈ w.S) : Gloss.Shine w (cost o) z :=
  ⟨M.spot hw.toPeek hz, M.sec hw⟩

lemma hinge_mem (hw : RayLook o j k w) (hz : z ∈ w.S) (hh : Hinge w z z') :
    z' ∈ w.S := by
  obtain ⟨r, hr, t, ht, rfl⟩ := hh
  have g := (M.good hw.toPeek).rail (M.sec hw) z hz r hr
  exact g.maps (Pivot.hinge_domain g ht)

lemma ray_congr (hw : RayLook o j k w) (hz : z ∈ w.S) {x y : MF}
    (h : ∀ z' ∈ w.S, Hinge w z z' → w.label x z' = w.label y z') :
    Pivot.tie w x z = Pivot.tie w y z :=
  Pivot.tie_congr fun r hr t ht =>
    let hh := show Hinge w z (r.curve t) from ⟨r, hr, t, ht, rfl⟩
    h _ (M.hinge_mem hw hz hh) hh

lemma kept_in (hu : Hold o j u) (hk : o.plan.Has k) {s : Kin b.page}
    (h : kind k ∈ s) (a : Air) : note (keep s u) a k = note u a k :=
  funext fun X => (M.latch.clock_keep hu s a hk.int X).trans (ite_eq_left h)

lemma kept_out (hu : Hold o j u) (hk : o.plan.Has k) {s : Kin b.page}
    (e : keep s u = u) (h : kind k ∉ s) (a : Air) : note u a k = 0 := by
  rw [← e]
  exact funext fun X => (M.latch.clock_keep hu s a hk.int X).trans (ite_eq_right h)

lemma meter (hw : RayLook o j k w) (hz : z ∈ w.S)
    (hy : Hold o j y) (a) :
    Gloss.Meter w z (note y a k) (note (tt o y) a k) := by
  obtain ⟨r, hr⟩ := hw.ray
  unfold kind at hr
  rw [Gloss.Meter, M.pixel hw z hz]
  exact (M.latch.clock_tt hy a hw.has.int (w.chart z)).trans
    (by rw [fig, ← hr]; rfl)

lemma due (hw : RayLook o j k w) (hz : z ∈ w.S)
    (hf : Hold o j f) (a) :
    Gloss.Due w z (note f a k) (note (pay o f) a k) := by
  obtain ⟨r, hr⟩ := hw.ray
  unfold kind at hr
  rw [Gloss.Due, M.pixel hw z hz]
  exact (M.latch.clock_pay hf a hw.has.int (w.chart z)).trans
    (by rw [fig, ← hr]; rfl)

lemma tt_base (hy : Hold o j y) (hk : o.plan.Has k) (h : kind k = .base) (a) :
    note (tt o y) a k = note y a k := by
  unfold kind at h
  exact funext fun X => (M.latch.clock_tt hy a hk.int X).trans (by rw [fig, h])

lemma tt_other (hy : Hold o j y) (hk : o.plan.Has k) (h : kind k = .other) (a) :
    note (tt o y) a k = 0 := by
  unfold kind at h
  exact funext fun X => (M.latch.clock_tt hy a hk.int X).trans (by rw [fig, h]; rfl)

lemma pay_base (hf : Hold o j f) (hk : CartInt k) (h : kind k = .base) (a) :
    note (pay o f) a k = note f a k := by
  unfold kind at h
  exact funext fun X => (M.latch.clock_pay hf a hk X).trans (by rw [fig, h])

lemma tie_tt (hw : RayLook o j k w) (hz : z ∈ w.S) (hy : Hold o j y) (a) :
    Pivot.tie w (note (tt o y) a k) z = Pivot.tie w (note y a k) z :=
  M.ray_congr hw hz fun _ h _ => (M.shine hw h).label_meter (M.meter hw h hy _)

lemma note_sway [FourierTheory] (hk : o.plan.Has k) (u : Packet b.page) (a) :
    note (sway u) a k = note u a k := M.off_dc hk a u

end Mint

lemma film (hf : (Room o j).Has f) :
    ∃ w, Film.Regular w (Function.uncurry f) :=
  let c := ((late j).showing o.toJar).canvas
  let h : c.HasMatrix (Function.uncurry f) := fun i l => (hf i l).1
  ⟨_, h.regular⟩

omit [Socket] in
lemma dc (u : Packet m) (a) :
    center u a = inert (note u a 0) := by rw [center, note, Clock.mode_DC]

lemma wave_dc (hy : (Room o j).Wave y) (a) : note y a 0 = 0 :=
  (Clock.mode_DC _).trans (hy.mean a)

namespace Mint
variable (M : Mint o j)
include M

lemma sway_hold (hu : Hold o j u) : Hold o j (sway u) :=
  M.latch.sub hu (M.latch.center_law.closed hu)

lemma sway_dc (hu : Hold o j u) : center (sway u) = 0 := by
  rw [sway, linear_center.map_sub, M.latch.center_center hu, sub_self]

variable [Booster] [Axis.Theory] [ClockTheory] [FourierTheory] [GraftTheory] [SW.Theory]

/-- Macroscopic launch comparison at a vault point. The measured force
is very small here, so the seed agrees with TT projection. -/
lemma visible (G : Gallery o j D) (hx : X ∈ D) (hv : Vault o X) {s}
    (fb : FP o j (.mac none) s y f) (pf : Here X p f)
    (hu : Hold o j u) (e : ∀ a k, o.plan.Has k → note u a k X = note y a k X) :
    Here X (p - 104 * cost o - cost o) (s - sway (tt o u)) := by
  have ht := M.latch.tt_law.closed hu
  have hf := M.has_sub fb.seed.has (M.sway_hold ht).has
  apply M.collect hf
  · rw [linear_center.map_sub, M.sway_dc ht, sub_zero]
    intro a θ
    rw [dc, wave_dc fb.seed]
    exact .zero
  intro a k hk
  by_cases hz : note (s - sway (tt o u)) a k X = 0
  · rw [hz]; exact .zero
  obtain ⟨w, hw, z, hz', rfl⟩ := M.cover hk
  let hw' : Look o j k w := ⟨hw, _, hf, _, hv, a, hz⟩
  let hx' : z ∈ frame w D := ⟨hz',hx⟩
  have pf' := ((G.view hw').readings (f := note f a k) hx' (M.price_note fb.has pf a k)).1
  have tc := (G.view hw').taper hx'
  rw [note_sub, M.note_sway hw.has, show p - 104 * cost o = (p - 100 * cost o) - 4 * cost o by ring]
  apply (M.spot hw hz').outward
  rw [w.lin_Y.map_sub, Pi.sub_apply]
  have ey : w.Y (note u a k) z = w.Y (note y a k) z := by
    simp only [Window.Y, Window.metric, e a k hw.has]
  cases hk' : kind k with
  | base =>
    rw [M.tt_base hu hw.has hk', M.sealed fb hw hz' (M.pure hw' hk').2.2, ey, sub_self]
    exact .zero
  | ray r =>
    let r' : RayLook o j k w := ⟨hw', r, hk'.symm⟩
    have el : w.label (note u a k) z = w.label (note y a k) z := by
      simp only [w.label_eq, ey]
    rw [M.hatch fb hw hz' (M.ray_hatch r') tc, ite_eq_left (M.sec r'),
      (M.spot hw hz').meter (M.meter r' hz' hu _), el, add_sub_cancel_left]
    exact pf'
  | other =>
    obtain ⟨hn, hh⟩ := M.other hw' hk'
    rw [M.hatch fb hw hz' hh tc, ite_eq_right (by simp only [hn, Bool.false_eq_true, not_false_eq_true]),
      M.tt_other hu hw.has hk', w.lin_Y.map_zero, Pi.zero_apply, zero_add, sub_zero]
    exact pf'

end Mint

/-! ## Recovery -/

/-- Common setup for recovering estimates on a retained perturbation `u`.
Here `y` is the linearized oscillation in the macro solve, and
`f` the full density variation. -/
structure Variation (o : Office b) (j : ℕ) (u y f : Packet b.page) : Prop where
  stock : Hold o j u
  osc : Hold o j y
  force : Hold o j f
  retained : tt o y = sway u
  fb : FP o j (.mac none) (sway u) y f
  calm : f = libra o.rig (center u + y)
  base : ∃ q, Price q y

/-- Slack on the base channels which is invisible in virtual tests. -/
structure Blind (o : Office b) (j : ℕ) (s : Packet b.page) : Prop where
  hold : Hold o j s
  kept : keep .core s = s
  free : o.Free s

/-- The required hinge tie in TT windows. -/
def Laced (o : Office b) (j : ℕ) (D : Set K4) (p : ℝ) (u : Packet b.page) : Prop :=
  ∀ {k : Spool b.page} {w : Window}, RayLook o j k w →
    ∀ z ∈ frame w D, ∀ a, Price p (Pivot.tie w (note u a k) z)

namespace Variation
variable (L : Variation o j u y f) (M : Mint o j)
include L M

variable [ClockTheory]

lemma vibration (a k) :
    note f a k = Raw.L o.oracle.Λ (o.oracle.venue a) (note (center u) a k + note y a k) := by
  have w := M.width (M.latch.add (M.latch.center_law.closed L.stock) L.osc).has a
  rw [L.calm, ← note_add]
  exact Clock.mode_lin w _ _ _

variable [FourierTheory]

lemma balance (hk : o.plan.Has k) (a) :
    note f a k = Clock.mode (lin o.oracle.Λ (o.oracle.venue a) (y a)) k := by
  have w := M.width L.osc.has a
  rw [L.vibration M, Clock.mode_lin w, M.off_center hk, zero_add]

lemma center_force (a) :
    Clock.mean (pay o f a) = Raw.L o.oracle.Λ (o.oracle.venue a) (Clock.mean (u a)) := by
  have ec : note (center u) a 0 = Clock.mean (u a) :=
    funext fun x => (fourierCoeffZ_const (A := Spool b.page) (Clock.mean (u a) x) .zero).trans (ite_eq_left rfl)
  rw [← Clock.mode_DC]
  change note (pay o f) a 0 = _
  rw [M.pay_base L.force .zero, L.vibration M, wave_dc L.fb.wave, add_zero, ec]
  rw [kind, channel, ite_eq_left (show eh 0 = (0 : Code b.page K) from rfl)]

omit [ClockTheory] in
lemma projected (hk : o.plan.Has k) (a) :
    note (tt o y) a k = note u a k :=
  L.retained.symm ▸ M.note_sway hk u a

end Variation

variable {s : Packet b.page}

namespace Mint
variable (M : Mint o j)
include M

lemma blind_zero : Blind o j 0 := by
  refine ⟨M.latch.zero, (linear_keep _).map_zero, ?_⟩
  intro a k _ _ w _ z _
  change w.tested (note 0 a k) z = _
  rw [note_zero, w.lin_tested.map_zero]; rfl

lemma blind_pure (bld : Blind o j s) (hw : Look o j k w)
    (h : kind k = .base) (hz : z ∈ w.S) (a) :
    w.principal (note s a k) z = 0 := by
  obtain ⟨pk, virt, -⟩ := M.pure hw h
  have et : w.tested (note s a k) z = 0 := bld.free _ hw.has pk hw.window hz
  unfold Window.tested at et
  simp only [Window.principal, virt, Bool.false_eq_true, ↓reduceIte, SW.virtual,
    SW.virtualTop, et, (SW.lin_pair _).map_zero, mul_zero, zero_smul, (SW.lin_raise _).map_zero,
    sub_zero, (SW.lin_cut _ _).map_zero, smul_zero]

variable [Booster] [ClockTheory]

lemma measured (G : Gallery o j D) (bld : Blind o j s) (hf : Hold o j f)
    (hw : Look o j k w) (h : kind k ∈ Kin.ret)
    (hz : z ∈ frame w D) (hp : Here (w.chart z) p (pay o f + s)) (a) :
    (kind k = .base → Price (p - 100*cost o) (w.principal (note f a k) z)) ∧
    (w.secular = true → Price (p - 100*cost o) (w.make (note f a k) z)) := by
  have hp' := M.price_note (M.latch.add (M.latch.pay_law.closed hf) bld.hold).has hp a k
  rw [note_add] at hp'
  constructor
  · intro hk
    rw [M.pay_base hf hw.has.int hk] at hp'
    have r := ((G.view hw).readings hz hp').1
    rwa [w.lin_principal.map_add, Pi.add_apply, M.blind_pure bld hw hk hz.1, add_zero] at r
  · intro hs
    have n : kind k ∉ Kin.core :=
      fun e => Bool.false_ne_true ((M.pure hw e).2.1.symm.trans hs)
    let r : RayLook o j k w := ⟨hw,h.resolve_left n⟩
    rw [M.kept_out bld.hold hw.has bld.kept n, add_zero] at hp'
    exact ((M.shine r hz.1).price_make (M.due r hz.1 hf a) hp').mono
      (by linarith only [M.nn])

variable [Axis.Theory] [FourierTheory] [SW.Theory] [GraftTheory]

omit [Booster] in
/-- In the ray channels the complement incurs **no** error. -/
lemma zero_complement (G : Gallery o j D) (L : Variation o j u y f)
    (hw : RayLook o j k w) (hz : z ∈ frame w D) (a) :
    w.principal (note f a k) z = 0 := by
  have r := M.hatch L.fb hw.toPeek hz.1 (M.ray_hatch hw)
    ((G.view hw.toLook).taper hz) a
  rw [ite_eq_left (M.sec hw), ← L.retained,
    (M.spot hw.toPeek hz.1).meter (M.meter hw hz.1 L.osc a)] at r
  exact add_eq_left.mp r.symm

variable [GenericTheory] [IntegrationTheory]
variable (G : Gallery o j D) (L : Variation o j u y f) (bld : Blind o j s)
  (hp : ∀ X ∈ D, Here X p (pay o f + s)) (lace : Laced o j D p u)
include G L bld hp lace

/-- Pay for one actual linearized mode, using its balance equation and tie. -/
lemma bill (hw : Look o j k w) (h : kind k ∈ Kin.ret) (a) :
    PriceOn (frame w D) (p - 100*cost o - 200*cost o)
      (fun z => note y a k (w.chart z)) := by
  have m {z} (hz : z ∈ frame w D) := M.measured G bld L.force hw h hz (hp _ hz.2) a
  obtain ⟨q,hq⟩ := L.base
  apply (G.view hw).bill M.cal hw.has hw.window (M.backdrop a) M.sound.lambda
    (M.fine L.fb.wave a) (L.fb.wave.sliced a) ⟨q,hq a⟩ (G.tracks hw h L.fb.wave a)
  · rw [← L.balance M hw.has]
    intro z hz
    rcases h with base|ray
    · exact (m hz).1 base
    · rw [M.zero_complement G L ⟨hw,ray⟩ hz]
      exact .zero
  · rw [← L.balance M hw.has]
    exact fun sec _ hz => (m hz).2 sec
  · intro sec z hz
    have n : kind k ∉ Kin.core :=
      fun e => Bool.false_ne_true ((M.pure hw e).2.1.symm.trans sec)
    let r : RayLook o j k w := ⟨hw,h.resolve_left n⟩
    change Price _ (Pivot.tie w (note y a k) z)
    rw [← M.tie_tt r hz.1 L.osc, L.projected M hw.has]
    exact (lace r z hz a).mono (by linarith only [M.nn])

/-- Hall linear estimate for the retained metric. -/
lemma recovery (hx : X ∈ D) {q : ℝ} (qp : q ≤ p - 314 * cost o)
    (dc' : Here X q (center u)) : Here X (q - cost o) u := by
  apply M.collect L.stock.has dc'
  intro a k hk
  by_cases h : note u a k X = 0
  · rw [h]; exact .zero
  obtain ⟨w, hw, z, hz, rfl⟩ := M.cover hk
  let look : Look o j k w := ⟨hw,live_of L.stock h⟩
  rw [← L.projected M hw.has]
  cases e : kind k with
  | base =>
    have paid := M.bill G L bld hp lace look (Or.inl e) a z ⟨hz,hx⟩
    rw [M.tt_base L.osc hw.has e]
    exact paid.mono (by linarith only [qp,M.nn])
  | ray r =>
    let ray : RayLook o j k w := ⟨look,r,e.symm⟩
    have paid := M.bill G L bld hp lace look (ray_ret ray) a z ⟨hz,hx⟩
    exact ((M.shine ray hz).price_meter (M.meter ray hz L.osc a) paid).mono
      (by linarith only [qp])
  | other =>
    rw [M.tt_other L.osc hw.has e]
    exact .zero

end Mint

lemma Laced.weaken {q} {E : Set K4} (h : Laced o j D p u) (qp : q ≤ p) (sub : E ⊆ D) :
    Laced o j E q u :=
  fun hw z hz a => (h hw z ⟨hz.1,sub hz.2⟩ a).mono qp

namespace Mint
variable (M : Mint o j)
include M

lemma fresh_center (hu : Hold o j u)
    (e : keep (.fresh j) u = u) : center u = 0 := by
  funext a
  have h : kind (0 : Spool b.page) = .base := by rw [kind, channel, ite_eq_left (by rfl)]
  have n : kind (0 : Spool b.page) ∉ Kin.fresh j := by
    rintro ⟨r, hr, -⟩
    cases h.symm.trans hr
  have e' : note u a 0 = 0 := by
    rw [← e]
    exact funext fun X => (M.latch.clock_keep hu (.fresh j) a .zero X).trans (ite_eq_right n)
  rw [dc, e']
  rfl

/-- Checking only relevant ties suffices. -/
lemma lace (hu : Hold o j u) {T : Kin b.page} (e : keep T u = u)
    (h : ∀ {k w}, RayLook o j k w → kind k ∈ T →
      ∀ z ∈ frame w D, ∀ a, Price p (Pivot.tie w (note u a k) z)) :
    Laced o j D p u := by
  intro k w hw z hz a
  by_cases t : kind k ∈ T
  · exact h hw t z hz a
  rw [M.kept_out hu hw.has e t, Pivot.tie_zero]
  exact .zero

end Mint

section
omit [Request] [Design] [Forecast] [E.Size] [Socket]

lemma label_congr {x y : MF} (h : x (w.chart z) = y (w.chart z)) :
    w.label x z = w.label y z := by
  simp only [w.label_eq, Window.Y, Window.metric, h]

end

namespace Mint
variable (M : Mint o j)
include M

lemma lace_absent (hu : Hold o j u) {T : Kin b.page} (e : keep T u = u)
    (h : ∀ {k w}, RayLook o j k w → kind k ∈ T →
      ∀ z ∈ frame w D, ∀ z', Hinge w z z' → ∀ a θ, u a (θ, w.chart z') = 0) :
    Laced o j D p u := by
  apply M.lace hu e
  intro k w hw t z hz a
  rw [M.ray_congr hw hz.1 (y := 0)
    (fun z' _ hh => label_congr (note_empty k (h hw t z hz z' hh a))), Pivot.tie_zero]
  exact .zero

end Mint

/-! ## Debt

The debt is deposited as the-wall-launch that would explain the
desired metric addition (if the density's variation were zero).
It only uses the rays of that addition, and itself behaves as a
clean launch (taper one, complementary projection and TT derivative
zero). -/

namespace Mint

variable [Axis.Theory] [FourierTheory] [GraftTheory]
variable (M : Mint o j) (fb : FP o j .wall s u 0)
include M fb

lemma seats [IntegrationTheory] (hu : Hold o j u) {T : Kin b.page}
    (e : keep T u = u) {d l} (hl : CartInt l)
    (n : Packet.seats s d l ≠ 0) : channel l.1 ∈ T := by
  obtain ⟨a,θ,X⟩ := d
  obtain ⟨_, r⟩ := film fb.seed.has
  obtain ⟨h₁,h₂⟩ := cartInt_prod.mp hl
  by_contra out
  apply n
  refine (seat_zero_iff (a := a) (x := X) r.width.lifts r.loop l).mpr ?_ θ
  intro η hη
  let k := enc l.1 l.2 η
  change note s a k X = 0
  by_cases h : k ∈ o.plan.here X
  · have hout : kind k ∉ T := by simpa only [kind,k,eh_enc] using out
    rw [M.peel_zero fb h.1 (M.kept_out hu h.1 e hout a)]
    rfl
  exact (M.basic fb.seed a).away (cartInt_enc.mpr ⟨h₁,h₂,hη⟩) h

lemma wall_diff (hw : RayLook o j k w) (a) :
    note s a k = note u a k - answer o k (note u a k) 0 := by
  have e := M.peel fb hw.has a
  rw [M.open_wall hw, note_zero, sub_zero] at e
  exact eq_sub_of_add_eq e.symm

variable [SW.Theory] [ClockTheory]

lemma clear [Booster] (hu : Hold o j u) (e : keep .rays u = u)
    (hw : Peek o k w) (hz : z ∈ w.S) (c : w.Clear z 0) (a) :
    w.Clear z (note s a k) := by
  by_cases h : note u a k = 0
  · rw [M.peel_zero fb hw.has h]; exact c
  have live : Live o j k := by
    by_contra n
    exact h (funext fun _ => not_ne_iff.mp fun ne => n (live_of hu ne))
  let r : RayLook o j k w :=
    ⟨⟨hw, live⟩, not_not.mp (fun out => h (M.kept_out hu hw.has e out a))⟩
  have ans := M.answers fb hw a
  rw [note_zero] at ans
  rw [M.wall_diff fb r]
  exact Pivot.trace_clear (M.good hw) hz c.taper (fun sec r hr => (c.along sec r hr).1)
    (fb.wave.sliced a k hw.has w hw.window) ans

lemma debt_tie (G : Gallery o j D) (hw : RayLook o j k w)
    (hz : z ∈ frame w D) (a) :
    Pivot.tie w (note u a k) z = w.Y (note s a k) z := by
  have ans := M.answers fb hw.toPeek a
  rw [note_zero] at ans
  rw [M.wall_diff fb hw]
  exact (Pivot.trace_eq (M.good hw.toPeek) hz.1 ans (M.sec hw)
    ((G.view hw.toLook).taper hz) (fb.wave.sliced a k hw.has w hw.window z hz.1)).symm

end Mint

/-! ## Fresh ties -/

lemma Laced.add (h : Laced o j D p u) (g : Laced o j D p f) :
    Laced o j D p (u+f) := by
  intro k w hw z hz a
  rw [show u + f = u - (0-f) by rw [zero_sub, sub_neg_eq_add], note_sub, note_sub, note_zero,
    Pivot.tie_sub, Pivot.tie_sub, Pivot.tie_zero]
  exact (h hw z hz a).sub (Price.zero.sub (g hw z hz a))

namespace Mint
variable (M : Mint o j)
include M

/-- Removing the correct axial frequency preserves the estimate on ties. -/
lemma lace_off [ClockTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]
    (hu : Hold o j u) (lace : Laced o j D p u) :
    Laced o j D p (off o u) := by
  intro k w hw z hz a
  rw [off, note_sub, M.kept_in hu hw.has (ray_ret hw), Pivot.tie_sub]
  refine Price.sub (lace hw z hz a) ?_
  let sky (t : K) : Air := a + Pi.single 1 (2*K.pi/b.mz*t)
  let y (t : K) := note u (sky t) k
  obtain ⟨η, hη⟩ := M.aligned hw
  let ξ := η / b.mz + 0
  have ls : Lifts sky := by
    refine (LiftsOn.const a).add (.pi fun i => ?_)
    simp only [Pi.single_apply]
    split
    · exact (LiftsOn.const _).mul .id
    · exact .const _
  have lift : Lifts (Function.uncurry y) :=
    Clock.lifts_mode (f := fun p : Spool b.page × K × K4 => u (sky p.2.1) (p.1,p.2.2))
      (((LiftsOn.id.snd.fst.post ls).pair
        (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)).post (M.lifts hu.has)) k
  have e : Pivot.tie w (note (tone o 0 u) a k) z =
      Pivot.tie w (fun x => fourierCoeffZ (fun t => y t x) ξ) z := by
    apply M.ray_congr hw hz.1
    intro z' hz' _
    apply label_congr
    have c := M.latch.clock_tone hu .zero a hw.has.int (w.chart z')
    rw [ite_eq_left (ray_ret hw)] at c
    refine c.trans ?_
    change fourierCoeffZ (fun t => y t (w.chart z')) _ = _
    by_cases h : coin o (w.chart z') (eh k) = η
    · rw [h]
    · have mute : (fun t => y t (w.chart z')) = (fun _ => 0) :=
        funext fun _ => not_ne_iff.mp (fun ne => h (hη z' hz' hu.has _ ne))
      rw [mute, fourierCoeffZ_zero, fourierCoeffZ_zero]
  have g := M.good hw.toPeek
  rw [e, Pivot.tie_coeff g (M.sec hw) hz.1 lift]
  exact price_fourierCoeffZ ((Pivot.tie_lifts g (M.sec hw) hz.1 lift).restrict _)
    (fun _ _ => lace hw z hz _) ξ

end Mint

/-- Tie agrees with the launch, for all live rays. -/
def Knotted (o : Office b) (j : ℕ) (D : Set K4) (u s : Packet b.page) : Prop :=
  ∀ {k : Spool b.page} {w : Window}, RayLook o j k w →
    ∀ {z}, z ∈ frame w D → ∀ a, Pivot.tie w (note u a k) z = w.Y (note s a k) z

namespace Mint
variable (M : Mint o j) (G : Gallery o j D)
include M G

section
variable [Axis.Theory] [FourierTheory] [GraftTheory] [SW.Theory] [ClockTheory]

lemma debt_knot (fb : FP o j .wall s u 0) : Knotted o j D u s :=
  fun h _ hz => M.debt_tie fb G h hz

lemma debt_lace (fb : FP o j .wall s u 0) (ps : Price p s) :
    Laced o j D (p - 4 * cost o) u := by
  intro k w hw z hz a
  rw [M.debt_knot G fb hw hz]
  exact (M.spot hw.toPeek hz.1).inward
    (M.price_note fb.seed.has (fun b θ => ps b (θ, w.chart z)) a k)

end

variable [Axis.Theory] [FourierTheory] [SW.Theory] [ClockTheory]
  [GenericTheory] [IntegrationTheory]

section

variable (fb : FP o j .full s y f)
    (osc : Hold o j y) (hf : Hold o j f) (tty : tt o y = sway u)
    (clean : ∀ {k' w'}, Peek o k' w' →
      ∀ z ∈ frame w' D, ∀ a, w'.Clear z (note s a k'))
include fb osc hf tty clean

variable [GraftTheory]

lemma released (hw : RayLook o j k w) (hz : z ∈ frame w D) (a) :
    Pivot.tie w (note u a k) z = w.Y (note s a k) z ∧
    note (pay o f) a k (w.chart z) = 0 := by
  obtain ⟨ht, hm⟩ := (G.view hw.toLook).release M.cal hw.has hw.window
    (M.basic fb.wave a) (fb.wave.sliced a) (M.sec hw)
    (M.ac fb.has a)
    (M.peeled fb hw.has (by rw [M.safe.full]; intro; rfl) a)
    (fun z hz => clean hw.toPeek z hz a) z hz
  rw [M.off_dc hw.has] at hm
  refine ⟨?_, (M.shine hw hz.1).zero_due (M.due hw hz.1 hf a) hm⟩
  rw [← M.note_sway hw.has u, ← tty, M.tie_tt hw hz.1 osc]
  exact ht

lemma premiere_knot
    (held : keep (.fresh j) (pay o f) = pay o f) :
    Knotted o j D u s ∧ ∀ X ∈ D, ∀ a θ, pay o f a (θ,X) = 0 := by
  refine ⟨fun hw _ hz a => (M.released G fb osc hf tty clean hw hz a).1, ?_⟩
  intro X hx a θ
  have hp := M.latch.pay_law.closed hf
  refine zero_of_price fun p => ?_
  rw [← add_sub_cancel_right p (cost o)]
  apply M.collect hp.has _ _ a θ
  · rw [M.fresh_center hp held]
    exact fun _ _ => .zero
  intro a k hk
  suffices hn : note (pay o f) a k X = 0 by rw [hn]; exact .zero
  by_cases t : kind k ∈ Kin.fresh j
  · obtain ⟨r, hr, -⟩ := t
    obtain ⟨w, hw, z, hz, rfl⟩ := M.cover hk
    by_contra ne
    exact ne (M.released G fb osc hf tty clean
      ⟨⟨hw, live_of hp ne⟩, r, hr.symm⟩ ⟨hz,hx⟩ a).2
  rw [M.kept_out hp hk.1 held t]
  rfl

end

end Mint

/-- Only some of the seats paid. -/
def Margin (j : ℕ) (p : ℝ) (u : Packet m) : Prop :=
  ∀ a, ∀ k : Spool m, CartInt k → kind k ∈ Kin.fresh j → Price p (note u a k)

lemma margin [ClockTheory] [FourierTheory] [IntegrationTheory] {q e : Packet m}
    (lq : Lifts (Function.uncurry q)) (pe : Price p e) (le : Lifts (Function.uncurry e))
    (eq : ∀ d l, CartInt l → channel l.1 ∈ Kin.fresh j →
      Packet.seats (q-e) d l = 0) :
    Margin j p q := by
  intro a k hk h X
  have h₀ : note (q-e) a k X = 0 := by
    obtain ⟨i,r,-⟩ := cartInt_decode.mp hk
    exact (mode_seat (lq.sub le) a k X).trans
      ((congrArg (fun g => fourierCoeffZ g (chi k))
        (funext fun θ => eq (a,θ,X) (eh k, gh k) (cartInt_prod.mpr ⟨i,r⟩) h)).trans
          (fourierCoeffZ_zero _))
  rw [note_sub, Pi.sub_apply] at h₀
  rw [sub_eq_zero.mp h₀]
  exact Clock.price_mode (((LiftsOn.const a).pair .id).post le) (fun _ => pe a (_,X)) k

namespace Mint

variable [Booster] [Axis.Theory] [ClockTheory] [FourierTheory] [GraftTheory] [SW.Theory]
  [GenericTheory] [IntegrationTheory]

variable (M : Mint o j) (G : Gallery o j D)
include M G

lemma awake (fb : FP o j .wall s y f) (pf : ∀ X ∈ D, Here X p f)
    (hw : RayLook o j k w) (hz : z ∈ frame w D) (a) :
    Price (p - 100*cost o - cost o)
      (Pivot.tie w (note y a k) z - w.Y (note s a k) z) := by
  have r {z} (hz : z ∈ frame w D) :=
    (G.view hw.toLook).readings (f := note f a k) hz (M.price_note fb.has (pf _ hz.2) a k)
  apply (G.view hw.toLook).tie_price M.cal hw.has hw.window
      (M.basic fb.wave a) (fb.wave.sliced a) (M.sec hw)
      (M.ac fb.has a) (M.peeled fb hw.has (M.open_wall hw) a) _ _ z hz
  · rw [M.off_dc hw.has]
    exact fun _ hz => (r hz).1
  · rw [M.off_dc hw.has]
    exact fun _ hz => (r hz).2 (M.sec hw)

/-- Splicing fresh launches.

* `y` is the actual wall oscillation. `x` is a chamber
  representative: we only need agreement in the fresh windows.
* `h₀` (launching reserves) and `h₁` (the debt addition) respect knot
  identities on ray windows.
* Their **launches**, not just their ties, add up in the fresh
  channels, within some error (`Margin`). The actual wall solve
  still has vanishingly small residual on the hall.

Then we get the small tie needed for recovery of a difference.
-/
lemma splice {x h₀ h₁ s₀ s₁ : Packet b.page}
    (fb : FP o j .wall s y f) (pf : ∀ X ∈ D, Here X p f)
    (k₀ : Knotted o j D h₀ s₀) (k₁ : Knotted o j D h₁ s₁)
    (due : Margin j p (s - (s₀+s₁)))
    (hx : Hold o j x)
    (agrees : ∀ {k' w'}, RayLook o j k' w' → kind k' ∈ Kin.fresh j →
      ∀ z ∈ frame w' D, ∀ a, note x a k' (w'.chart z) = note y a k' (w'.chart z)) :
    let r := keep (.fresh j) (tt o x) - h₀ - h₁
    Hold o j r → keep (.fresh j) r = r → Laced o j D (p - 100*cost o - cost o) r := by
  dsimp only
  intro hold kept
  refine M.lace hold kept ?_
  intro k w hw fresh z hz a
  have tie : Pivot.tie w (note x a k) z = Pivot.tie w (note y a k) z :=
    M.ray_congr hw hz.1 fun z' hz' hh =>
      label_congr (agrees hw fresh z' ⟨hz',G.hinge hw z hz z' hh⟩ a)
  rw [note_sub, note_sub, M.kept_in (M.latch.tt_law.closed hx) hw.has fresh,
    Pivot.tie_sub, Pivot.tie_sub, M.tie_tt hw hz.1 hx, tie, k₀ hw hz, k₁ hw hz, sub_sub (Pivot.tie _ _ _)]
  have c := ((M.spot hw.toPeek hz.1).inward (due a k hw.has.int fresh (w.chart z))).mono
    (show p - 100*cost o - cost o ≤ _ by linarith only [M.nn])
  rw [note_sub, note_add, w.lin_Y.map_sub, w.lin_Y.map_add, Pi.sub_apply, Pi.add_apply] at c
  simpa only [sub_add_sub_cancel] using (M.awake G fb pf hw hz a).add c

end Mint
end Corset

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
