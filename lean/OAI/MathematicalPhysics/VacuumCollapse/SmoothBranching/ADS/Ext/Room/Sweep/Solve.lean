module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Facts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Running the sweeps

We first treat a single arm abstractly. There may be three load
calculations in view:

* the previous load on the seed (possibly zero),
* the sharper loading in the radial sweep,
* the loading for the operator in the conclusion (the two must
  agree through a sufficiently high price in the pocket).

The cold law lets us change loads while keeping a high-price
inlet. This works also in checking the sweep itself,
so that although we are only assuming accuracy of the seed for
the *previous* load, we get accuracy of the new problem at the
inlet as long as we have kept the same field in the cold zone.

We supply the regularity, probe and recovery properties and the
diffuse geometry for each radial solve. Then we conclude success
of each solve and combine.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped KArith

open Ultra ZoomCalc EE.Spot Radial Crew
open Raw (PriceOn)
open Zones hiding Loc radius ray

section
variable [Zoom] [Request] [Design] [Forecast] [Block]

/-- One of the three solves. -/
structure Chapter (w : Schedule) where
  part : Part
  group : Set Turn
  level : ℝ
  goal : ℝ
  seed : Sheet
  o : Agency
  sharp : Agency

namespace Chapter
variable {w : Schedule} (c : Chapter w)

abbrev face := c.part.face
abbrev top : ℝ := c.level + 0.1
abbrev reserve : ℝ := c.goal + 100000 * w.y.sweepFee

def scheme : Scheme := w.scheme c.level c.part c.sharp c.seed

def step := tick c.level w.y.menu.sweepTurns

def agenda : Agenda where
  scale := ⟨w.y.sweepWidth, w.y.sweepFee, w.y.sweepStart, c.goal, w.lam⟩
  group := c.group
  stage i := c.face.stage (c.step i) c.face.pouch
  sleeves i := c.face.sleeve (c.step i) (c.step (i + 1)) w.y.sweepFee

/-- How a solve can start: the old load is small;
moreover, for it, the seed is already highly accurate.
This second property is essential in the cold part. -/
structure Inherited (old : Sheet) : Prop where
  bound : Price w.y.crewFund old
  residual : PriceOn (c.face.zone c.top ∩ w.target) c.reserve (old + vacuum w.lam c.seed)
  cold : ∀ a ∈ levels, ∀ t ∈ thresholds, ∀ ⦃g⦄, c.o.Standing g →
    Set.EqOn g c.seed (c.face.cold a t) →
    PriceOn (c.face.cold a t) w.y.crewCut (c.o.load g - old)

structure Legal : Prop where
  good : w.Good
  range : spans c.level
  lo : 20 * w.credit ≤ c.goal
  hi : c.goal ≤ 40 * w.credit
  shifts : shifts c.group
  geo : Qualified c.face w.y w.target c.group
  mask : c.part.Masked c.group
  seed : Style w.y c.group c.face c.top c.seed
  o : w.Based c.o c.seed
  sharp : w.Sharp c.face c.group c.sharp c.seed
  sharpens : c.o = c.sharp ∨ c.o.Match c.sharp (c.face.pocket 10) w.y.crewCut 0
  old : ∃ old, c.Inherited old

namespace Legal
variable {c} (h : c.Legal) {i : ℕ} {g : Sheet}
include h

/-! ## Costs and levels -/
theorem start : w.y.sweepStart ≤ c.goal := by
  have b := h.good.budget
  karith [b.pay, b.pay_pos, b.solo, h.lo]

theorem reserve : c.goal ≤ c.reserve := by
  unfold Chapter.reserve
  karith [h.good.budget.pos]

theorem cut : c.reserve ≤ w.y.crewCut := by
  have b := h.good.budget
  unfold Chapter.reserve
  karith [b.width, b.start, b.pay, b.pay_pos, b.solo, b.covers, h.hi]

theorem scale : c.agenda.scale.Good c.scheme.turns := by
  have b := h.good.budget
  refine ⟨b.width_pos.le, b.pos, ?_, h.start, ?_, ?_⟩
  · change 4 * w.y.sweepWidth + 100000 * w.y.sweepFee ≤ w.y.sweepStart
    karith [b.width, b.pos, b.start]
  · exact (h.reserve.trans h.cut).trans (le_add_of_nonneg_of_le b.start_pos.le b.cut)
  · change Price 0 w.lam
    exact h.o.lam ▸ h.o.ok.lam

theorem price (i : ℕ) : c.agenda.scale.price i ≤ w.y.crewCut :=
  (min_le_left _ _).trans (h.reserve.trans h.cut)

theorem next (i : ℕ) :
    c.agenda.scale.price (i + 1) ≤ c.agenda.scale.price i + w.y.crewWin := by
  have b := h.good.budget
  have : c.agenda.scale.fee ≤ w.y.crewWin := b.win
  rw [Scale.price, Scale.price, ← min_add_add_right, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact min_le_min (le_add_of_nonneg_right (b.pos.le.trans b.win)) (by karith [this])

theorem valid (hi : i ≤ c.scheme.turns) : spans.Valid c.level (c.step i) :=
  h.range.valid hi

theorem step (hi : i < c.scheme.turns) : Step (c.step i) (c.step (i + 1)) :=
  h.range.step hi

theorem zone (hi : i ≤ c.scheme.turns) :
    c.face.zone (c.step i).a ⊆ c.face.zone c.top :=
  h.geo.mono (h.valid hi).level h.range.level_add (h.valid hi).bound

theorem pocket (hi : i ≤ c.scheme.turns) :
    (c.agenda.stage i).zone ⊆ c.face.pocket 10 :=
  pocket_top h.geo.toOK (h.valid hi).level

theorem target (hi : i ≤ c.scheme.turns) :
    (c.agenda.stage i).zone ⊆ w.target :=
  (h.pocket hi).trans h.geo.pocket

theorem hot (hi : i ≤ c.scheme.turns) :
    (c.agenda.sleeves i).hot ⊆ c.face.hot 10 :=
  hot_top h.geo.toOK (h.valid hi).level

/-! ## Inputs at any stage -/

theorem T : 0 ≤ c.face.frame.T := h.geo.sp.trans h.geo.pace

theorem initial (hi : i ≤ c.scheme.turns) :
    Style w.y c.group c.face (c.step i).a c.seed :=
  h.seed.mono h.geo.toOK (h.valid hi).level h.range.level_add (h.valid hi).bound

theorem ready : Ready c.scheme c.agenda 0 c.seed where
  symm := h.seed.symm
  invariant := h.seed.invariant
  broad := h.seed.width
  probe := (h.initial (Nat.zero_le _)).probe
  close x := by rw [Pi.sub_apply, show c.scheme.seed = c.seed from rfl, sub_self]; exact Price.zero
  cold _ x _ := ⟨0, fun _ _ => rfl⟩

theorem starts (x) (hx : x ∈ (c.agenda.stage 0).zone) :
    Price c.agenda.scale.start (c.scheme.error c.seed x) := by
  obtain ⟨old, ho⟩ := h.old
  have hd := h.sharp.ok.bound (h.sharp.toBased.stands_base h.seed)
  rw [h.sharp.year] at hd
  have hδ := (hd x).sub (ho.bound x)
  have hi := Nat.zero_le c.scheme.turns
  have hr := ho.residual x ⟨h.zone hi hx.1, h.target hi hx⟩
  rw [Agency.load, Pi.sub_apply, h.sharp.lam, sub_sub, add_comm] at hδ
  exact by_gap (hr.mono (h.start.trans h.reserve)) (hδ.mono h.good.budget.fund)

section
variable [Cal.ZoomTheory] [Pavilion]

theorem style (hi : i ≤ c.scheme.turns) (hg : Ready c.scheme c.agenda i g) :
    Style w.y c.group c.face (c.step i).a g :=
  (h.initial hi).near h.good.budget.toFees h.T hg.close hg.broad hg.symm hg.invariant hg.probe

theorem stands (hi : i ≤ c.scheme.turns) (hg : Ready c.scheme c.agenda i g) :
    c.o.Standing g :=
  h.o.stands (h.style hi hg) hg.close

theorem stands' (hi : i ≤ c.scheme.turns) (hg : Ready c.scheme c.agenda i g) :
    c.sharp.Standing g :=
  h.sharp.toBased.stands (h.style hi hg) hg.close

theorem difference (hi : i ≤ c.scheme.turns) (hg : Ready c.scheme c.agenda i g)
    (x) (hx : x ∈ (c.agenda.stage i).zone) :
    Price c.reserve (c.o.eff g x - c.scheme.error g x) := by
  change Price _ (_ - c.sharp.eff g x)
  rcases h.sharpens with he | hm
  · rw [he, sub_self]
    exact Price.zero
  have hd := hm.congr (h.stands hi hg) (h.stands' hi hg) (fun _ _ => rfl) x (h.pocket hi hx)
  rw [Agency.load, Agency.load, h.o.lam, h.sharp.lam, sub_sub_sub_cancel_right] at hd
  exact hd.mono h.cut

omit h [Cal.ZoomTheory] [Pavilion] in
theorem stays (hg : Ready c.scheme c.agenda i g) :
    Set.EqOn g c.seed (c.agenda.stage i).cold := by
  rintro ⟨v, x⟩ hx
  obtain ⟨_, hc⟩ := hg.cold v x hx
  exact hc (by simp)

theorem winter [Crew.Theory] (hi : i ≤ c.scheme.turns) (hg : Ready c.scheme c.agenda i g)
    (x) (hx : x ∈ (c.agenda.stage i).cold) (ht : x ∈ w.target) :
    Price c.reserve (c.o.eff g x) := by
  obtain ⟨old, ho⟩ := h.old
  have hr := ho.residual x ⟨h.zone hi hx.1, ht⟩
  have he : vacuum w.lam g x = vacuum w.lam c.seed x :=
    ein_congr _ (hg.cold _ _ hx)
  have hd := ho.cold _ (h.valid hi).level _ (h.valid hi).threshold
    (h.stands hi hg) (stays hg) x hx
  rw [Pi.sub_apply, Agency.load, Pi.sub_apply, h.o.lam, he, sub_sub, add_comm] at hd
  exact by_gap hr (hd.mono h.cut)

end

/-! ## Geometry at a correction -/

variable [FaceTheory]

theorem layout (hi : i < c.scheme.turns) :
    Layout c.agenda.scale (c.agenda.stage i) (c.agenda.stage (i + 1)) (c.agenda.sleeves i)
      c.scheme.upper (c.scheme.pattern i) :=
  let hs := h.step hi
  FaceTheory.layout h.geo.toOK hs (h.mask _ hs.old _ hs.new hs.level).1
    h.geo.width_eq.symm h.geo.pays (fun _ hx => hx.2)

theorem belt (hi : i < c.scheme.turns) (x) (hx : x ∈ (c.agenda.sleeves i).hot) :
    x.2 ∈ Sweep.belt :=
  (h.layout hi).belt x hx

/-- Use estimates through the hot zone in checking the strips. -/
theorem tame (hi : i < c.scheme.turns)
    (pay : ∀ x ∈ (c.agenda.sleeves i).hot, Price 0 (g x))
    (det : ∀ x ∈ (c.agenda.sleeves i).hot, Low 0 (g x).det)
    (gentle : ∀ v, Gentle c.face (c.step i).a v (slice g v)) :
    TameHot (c.agenda.sleeves i) g := by
  refine ⟨pay, det, ?_, ?_⟩
  all_goals
    intro v s hs x hx
    have hl := h.layout hi
    have hp := hl.hotZone ((hl.fits v s hs).hot x hx)
    change s = _ at hs
    subst s
  · exact (gentle v).pay_d x hp
  · exact (gentle v).pay_dd x hp

theorem tame_seed (hi : i < c.scheme.turns) :
    TameHot (c.agenda.sleeves i) c.seed :=
  h.tame hi (fun x _ => whole_pay (h.seed.whole x)) (fun x _ => whole_det (h.seed.whole x))
    (h.initial hi.le).gentle
section
variable [AxK.Theory] [KerrK.Theory]

theorem turns (hi : i < c.scheme.turns) (k : Turn) (hk : k ∈ c.group) :
    TurnLaw k (c.agenda.sleeves i) (c.scheme.pattern i) w.bg where
  take x := by
    have hs := h.step hi
    have hm := (h.mask _ hs.old _ hs.new hs.level).2 k hk x
    exact congrArg₂ (· * ·) hm (congrArg (ramp _ _) (h.geo.score k hk x))
  put x := FaceTheory.put_time _ _ _ _ x k (h.shifts k hk)
  conormal x hx hy := by
    rw [h.shifts k hk, Matrix.one_mulVec]
    exact h.geo.normal k hk x (h.hot hi.le hx) (h.hot hi.le hy)
  background x hx _ := by
    rw [h.shifts k hk, Matrix.transpose_one, one_mul, mul_one]
    exact h.good.bg_turn k (h.shifts k hk) x (h.belt hi x hx)

variable [Cal.ZoomTheory] [Pavilion]
omit h [FaceTheory] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Schedule.Good.gentle_bg (hw : w.Good)
    {F : Face} (hF : F.OK) {a : ℝ} (ha : a ∈ levels) (v : K) :
    Gentle F a v (slice w.bg v) := by
  have hT := hF.sp.trans hF.pace
  have hg (x) (hx : (v, x) ∈ F.pocket a) :=
    (hw.bg_tidy (pocket_belt hF ha hx) v).self_derivatives le_rfl
  exact ⟨fun x hx => (hg x hx).1.mono (by gcongr), fun x hx => (hg x hx).2.mono (by gcongr)⟩

theorem tame_bg (hi : i < c.scheme.turns) :
    TameHot (c.agenda.sleeves i) w.bg :=
  h.tame hi (fun x hx => (h.good.bg_tidy (h.belt hi x hx) x.1).pay)
    (fun x hx => (h.good.bg_tidy (h.belt hi x hx) x.1).det)
    (h.good.gentle_bg h.geo.toOK (h.step hi).old)

end

/-! ## Sweeping -/

variable [Cal.ZoomTheory] [Pavilion]

/-- Recovery is available since the whole test disc is in the current pocket. -/
theorem recovery (hi : i < c.scheme.turns) (hg : Ready c.scheme c.agenda i g)
    (ha : Accurate c.scheme (c.agenda.stage i).zone (c.agenda.scale.price i) g)
    (v x) (hx : (v, x) ∈ (c.agenda.sleeves i).hot) :
    Price (c.agenda.scale.price i) (divDen (slice g v) (slice (c.scheme.error g) v) x) := by
  have l := h.layout hi
  have hd (y) (hy : y ∈ disc c.sharp.y.B0 x) :
      Price (c.agenda.scale.price i) (c.sharp.eff g (v, y)) := by
    rw [h.sharp.year] at hy
    have hy' := slice_disc (disc_anti h.good.budget.B0 hy) v
    exact ha.residual _ (l.hotZone (l.stable _ hx hy'))
  have hp := h.sharp.free v x (h.pocket hi.le (l.hotZone hx)) (h.stands' hi.le hg) hd
  rw [h.sharp.year] at hp
  exact hp.mono (le_min (h.price i) (le_add_of_nonneg_right
    (h.good.budget.pos.le.trans h.good.budget.win)))

variable [AxK.Theory] [KerrK.Theory]

theorem correction (hi : i < c.scheme.turns) : CorrectionLaw c.scheme c.agenda i where
  layout := h.layout hi
  seedTame := h.tame_seed hi
  normal x hx := normal_low (h.belt hi x hx) (h.seed.whole x)
    (h.geo.horizontal x (h.hot hi.le hx))
  bgLift := h.good.bg_lifts.mono (fun _ hx => h.belt hi _ hx)
  bgArc p hp := kerr_probe h.geo.toOK (h.step hi).old h.good.spin p hp.1
  bgTame := h.tame_bg hi
  turns := h.turns hi
  lift g hg := (h.sharp.ok.width (h.stands' hi.le hg)).lifts.mono (Set.subset_univ _)
  probe g hg p hp := h.sharp.tracks _ (h.step hi).old g (h.stands' hi.le hg)
    hg.broad hg.probe p hp.1
  symm g hg x _ := h.sharp.ok.symm (h.stands' hi.le hg) x
  equivariance g hg k hk x _ _ := h.sharp.spin (h.stands' hi.le hg) hg.invariant k hk x
  divergence _ hg := h.recovery hi hg
  gain g g' hg hg' hd x _ _ := by
    have hp := h.sharp.strong.compare (h.stands' hi hg') (h.stands' hi.le hg) hd x
    rw [Pi.sub_apply, Agency.load, Agency.load, h.sharp.year, h.sharp.lam] at hp
    exact hp.mono (le_min (h.price _) (h.next i))

variable [Crew.Theory]

theorem law : SweepLaw c.scheme c.agenda where
  scale := h.scale
  ready := h.ready
  starts := h.starts
  correction _ := h.correction
  cold _ hi _ hg x hx hz :=
    by_gap (h.winter hi hg x hx (h.target hi hz)) (h.difference hi hg x hz).sub_symm

/-! ## Output -/

omit h [AxK.Theory] [KerrK.Theory] [Cal.ZoomTheory] [Pavilion] [Crew.Theory] in
theorem remote_eq (c : Chapter w) : Set.EqOn c.scheme.output c.seed remote := by
  intro x hx
  let d := c.scheme.data x.1
  have hp (i) : (d.pattern i).put x.2 = 0 :=
    FaceTheory.put c.face (c.step i) (c.step (i + 1)) (c.part.muffle 0 0) x hx
  suffices ∀ n, d.run n x.2 = c.seed x from this c.scheme.turns
  intro n
  induction n with
  | zero => rw [SceneData.run]; rfl
  | succ n ih =>
    rw [SceneData.run, Pi.add_apply, SceneData.correction, hp, zero_smul, add_zero]
    exact ih

omit [AxK.Theory] [KerrK.Theory] in
theorem discharge (hi : i ≤ c.scheme.turns) (hg : Ready c.scheme c.agenda i g)
    (ha : Accurate c.scheme (c.agenda.stage i).zone c.goal g) :
    PriceOn (c.face.zone (c.step i).a ∩ w.target) c.goal (c.o.eff g) := by
  intro x hx
  have v := h.valid hi
  have f := FaceTheory.valid h.geo.toOK _ v.level
  rcases f.split _ v.threshold hx.1 with hc | hs
  · exact (h.winter hi hg x hc hx.2).mono h.reserve
  · have hp := (f.pocket hs).1
    exact by_gap (ha.residual x hp) ((h.difference hi hg x hp).mono h.reserve)

theorem output :
    w.Output c.face c.group c.o c.level c.goal c.seed c.scheme.output ∧
    Set.EqOn c.scheme.output c.seed (c.face.cold c.level 0.5) := by
  obtain ⟨hg, ha⟩ := sweep _ _ h.law
  let t := c.step c.scheme.turns
  have ho : w.Output c.face c.group c.o t.a c.goal c.seed c.scheme.output :=
    ⟨h.style le_rfl hg, hg.close, h.stands le_rfl hg, remote_eq c, h.discharge le_rfl hg ha,
      ha.gauge_d⟩
  have hc : Set.EqOn c.scheme.output c.seed (c.face.cold t.a t.t) := stays hg
  have ht : t = ⟨c.level, 0.5⟩ := tick_end _ c.scheme.turns
  rw [ht] at ho hc
  exact ⟨ho, hc⟩

/-- Rendering one solve, given the seed and sharp seat for the real scene. -/
theorem render {v : K} {d : Hy Act} (hd : w.Prints v d)
    {hi : Bool} (hhi : c.face.upper = hi)
    {a : ℝ} (ha : c.level = a)
    {p : Hy Preset} (hp : c.part.Link v p)
    {seat : Hy (Seat ℝ)} (hs : c.sharp.Seal v seat (atSlice (c.face.hot 10) v))
    {base : Hy (MetricSlice ℝ)} (hb : ModelsOn (slice c.seed v) base Set.univ) :
    ModelsOn (slice c.scheme.output v) (printer d.small (d.scene hi a p seat base)) Set.univ := by
  subst hi a
  obtain ⟨κ, hr, hpos, hk⟩ := hd.small
  let D : Hy (SceneData ℝ) :=
    Act.scene {(d : Act) with menu := w.y.menu} c.face.upper c.level p seat base
  suffices hD : ModelsData c.scheme c.agenda v D by
    have small := hk.mono h.good.budget.width_pos.le
    refine (prints _ _ h.law v D hD d.small κ hr hpos (by assumption)).congr_raw ?_
    refine hd.menu.mono fun he => ?_
    unfold D
    rw [← he]
  have patterns (i : ℕ) (hi : i < c.scheme.turns) :=
    let step := h.step hi
    FaceTheory.prints h.geo.toOK hp.toLink step
      (hp.muffle _ step.old _ step.new step.level)
  refine ⟨?_, ?_, hb, fun i hi => (patterns i hi).1, fun i hi => (patterns i hi).2.1, ?_,
    fun i hi => (patterns i hi).2.2, ?_⟩
  · exact hd.menu.mono fun _ => rfl
  · exact hd.menu.mono fun _ => rfl
  · exact fun i hi => (h.good.bg_print hd.spin v).mono (fun _ hx => h.belt hi _ hx)
  · exact fun i hi _ hg _ hm => (hs (h.stands' hi.le hg) hm).mono (fun _ hx => h.hot hi.le hx)

end Legal

/-! ## Input from previous operator -/

variable {c}

theorem inherit_old {old : Agency} (ho : old.OK) (hy : old.y = w.y) (hl : old.lam = w.lam)
    (hg : old.Standing c.seed)
    (hp : PriceOn (c.face.zone c.top ∩ w.target) c.reserve (old.eff c.seed))
    (hm : w.Sleeps c.o old c.face) :
    ∃ old, c.Inherited old := by
  refine ⟨old.load c.seed, ?_, ?_, ?_⟩
  · exact hy ▸ ho.bound hg
  · rw [Agency.load, hl, sub_add_cancel]
    exact hp
  · exact fun a ha t ht _ hf => (hm a ha t ht).congr hf hg

theorem inherit_vacuum (h : c.face.OK)
    (hp : PriceOn (c.face.zone c.top ∩ w.target) c.reserve (vacuum w.lam c.seed))
    (hm : c.o.Cheap (c.face.cold 10 0.8) w.y.crewCut) :
    ∃ old, c.Inherited old := by
  refine ⟨0, Price.zero, by rw [zero_add]; exact hp, ?_⟩
  intro a ha t ht g hg _
  rw [sub_zero]
  exact fun x hx => hm hg x ⟨h.mono ha level_top ha.2 hx.1, capped.mono hx.2 ht.2⟩

end Chapter

/-! ## Running the schedule -/

namespace Schedule
variable (w : Schedule)

def chapterA : Chapter w :=
  ⟨w.a, w.hi, w.endA, 40 * w.credit, w.sun, w.A, w.A⟩

def chapterB : Chapter w :=
  ⟨w.b, w.hi, 8.5, 20 * w.credit, w.wide, w.B, w.B⟩

def chapterC : Chapter w :=
  ⟨w.c, w.lo, 8.5, 20 * w.credit, w.tank, w.C, w.C'⟩

namespace Good
variable {w} (h : w.Good)
include h

theorem credit_pos : 0 < w.credit :=
  h.budget.pay_pos.trans_le h.budget.solo

theorem credit_fee : 100000 * w.y.sweepFee ≤ w.credit := by
  have b := h.budget
  karith [b.width, b.start, b.pay, b.solo, b.pos]

theorem low_high : 20 * w.credit ≤ 40 * w.credit := by karith [h.credit_pos]

theorem legalA : w.chapterA.Legal := by
  have hs := spans_wide w.pair
  refine ⟨h, hs, h.low_high, le_rfl, h.hi, h.geoA, h.maskA,
    h.sun.mono h.geoA.toOK hs.level_add level_top hs.level_add.2,
    h.A.toBased, h.A, .inl rfl, Chapter.inherit_vacuum h.geoA.toOK ?_ h.coldA⟩
  have hz := h.geoA.mono hs.level_add level_top hs.level_add.2
  intro x hx
  refine (h.inA x ⟨hz hx.1, hx.2⟩).mono ?_
  change 40 * w.credit + 100000 * w.y.sweepFee ≤ _
  karith [h.credit_pos, h.credit_fee]

theorem legalC : w.chapterC.Legal := by
  have hs := spans_narrow
  refine ⟨h, hs, le_rfl, h.low_high, h.lo, h.geoC, h.maskC,
    h.tank.mono h.geoC.toOK hs.level_add level_top hs.level_add.2,
    h.C, h.C', .inr h.sharpC, Chapter.inherit_old h.L.ok h.L.year h.L.lam
      (h.L.stands_base h.tank) ?_ h.coldC⟩
  have hz := h.geoC.mono hs.level_add level_top hs.level_add.2
  intro x hx
  refine (h.inC x ⟨hz hx.1, hx.2⟩).mono ?_
  change 20 * w.credit + 100000 * w.y.sweepFee ≤ _
  karith [h.credit_pos, h.credit_fee]

theorem zone_ba {x y : ℝ} (hx : x ∈ levels) (hx' : x ≤ 8.6)
    (hy : y ∈ levels) (hy' : 8.8 ≤ y) :
    w.b.face.zone x ⊆ w.a.face.zone y :=
  (h.geoB.mono hx level_narrow' hx').trans (h.nest.zone.trans
    (h.geoA.mono level_wide hy hy'))

theorem pocket_ba : w.b.face.pocket 8.5 ⊆ w.a.face.pocket w.endA :=
  (pocket_mono h.geoB.toOK level_narrow level_narrow' (by karith)).trans
    (h.nest.pocket.trans (pocket_mono h.geoA.toOK level_wide (spans_wide _).level (span_lo _)))

variable [Crew.Theory] [FaceTheory] [Cal.ZoomTheory] [Pavilion] [AxK.Theory] [KerrK.Theory]

theorem outWide : w.Output w.a.face w.hi w.A w.endA (40 * w.credit) w.sun w.wide :=
  h.legalA.output.1

theorem legalB : w.chapterB.Legal := by
  have b : w.Sharp w.b.face w.hi w.B w.wide := { h.B with
    ward := (h.outWide.close.mono h.budget.radius).sub_trans h.B.ward }
  have hle : (8.5 : ℝ) + 0.1 ≤ 8.6 := by karith
  refine ⟨h, spans_narrow, le_rfl, h.low_high, h.hi, h.geoB, h.maskB,
    ?_, b.toBased, b, .inl rfl, Chapter.inherit_old h.A.ok h.A.year h.A.lam
      h.outWide.stands ?_ h.coldB⟩
  · have ha := h.outWide.toStyle.mono h.geoA.toOK level_wide (spans_wide _).level (span_lo _)
    exact (ha.restrict h.nest.pocket h.nest.probes h.nest.T).mono h.geoB.toOK
      spans_narrow.level_add level_narrow' hle
  · have hz := h.zone_ba spans_narrow.level_add hle (spans_wide w.pair).level (span_lo _)
    intro x hx
    refine (h.outWide.residual x ⟨hz hx.1, hx.2⟩).mono ?_
    change 20 * w.credit + 100000 * w.y.sweepFee ≤ _
    karith [h.credit_pos, h.credit_fee]

theorem outUpper : w.Output w.b.face w.hi w.B 8.5 (20 * w.credit) w.sun w.upper := by
  have hu : w.Output w.b.face w.hi w.B 8.5 (20 * w.credit) w.wide w.upper := h.legalB.output.1
  have hw := h.outWide
  refine { hu with
    close := hu.close.sub_trans hw.close
    fake := hu.fake.trans hw.fake
    gauge := fun v x hx => ?_ }
  have hb := (h.bg_tidy (pocket_belt h.geoB.toOK level_narrow hx) v).mono h.budget.width_pos.le
  have pu := hu.gauge v x hx
  have pw := (hw.gauge v x (h.pocket_ba hx)).mono h.low_high
  rw [gaugeGap, (hu.tidy v x).gauge (hw.tidy v x) hb] at pu
  rw [gaugeGap, (hw.tidy v x).gauge (h.sun.tidy v x) hb] at pw
  rw [gaugeGap, (hu.tidy v x).gauge (h.sun.tidy v x) hb]
  exact pu.sub_trans pw

theorem success : w.Results where
  wide := h.outWide
  upper := h.outUpper
  lower := h.legalC.output.1
  staysA := h.legalA.output.2
  staysB := h.legalB.output.2
  staysC := h.legalC.output.2

theorem renderer {v : K} {d : Hy Act} (hp : w.Prints v d) : w.Render v d := by
  have hw : ModelsOn (slice w.wide v) d.wide Set.univ :=
    h.legalA.render hp h.dirA (congrArg span hp.single) hp.a hp.A hp.sun
  exact ⟨hw, h.legalB.render hp h.dirB rfl hp.b hp.B hw,
    h.legalC.render hp h.dirC rfl hp.c hp.C' hp.tank⟩

end Good
end Schedule

/-!
# Comparing renewals

We compare metric slices using strips through which we have the
short-chamber regularity. For an overlap comparison, it matters
that these strips can be taken common. They can be built on a
receiving face. In particular:

* the zones, pockets, cold inlets must nest;
* for the probes, we only require transferring the base probes on
  the receiving side.

Once both solves have this regularity, uniqueness to a price
follows by bootstrapping the bare density price (using a load
comparison), maintaining a price through the whole zone. We
prove first a uniqueness lemma for two contenders, then apply it
both to two schedules and to the case of an initial solution in
place of a sending schedule.

In an initial comparison on the upper side, we may not be given
agreement even at the cold inlet for the narrow sweep (only
where it is also cold for the wide sweep). Thus we allow a
separate choice of strip with a suitable inlet.
-/

/-! ## Uniqueness -/

/-- Regularity of a contender in a comparison. -/
structure Contender (y : Year) (F : Face) (a : ℝ) (v : K) (g : MetricSlice K) : Prop where
  width : UniformZ y.sweepWidth g
  whole : ∀ x, Wholesome 1e-7 (g x)
  gentle : Gentle F a v g
  probe : ∀ b ∈ fixed (F.baseProbes a) v, Arc (g ∘ b)

omit [Block] in
theorem Contender.tidy {y : Year} {F : Face} {a : ℝ} {v : K} {g : MetricSlice K}
    (h : Contender y F a v g) (x : Point) : Tidy y.sweepWidth x g :=
  tidy_of_whole h.width h.whole x

/-- Strip to use, with inlet in a stable cold set. -/
structure Arena (y : Year) (F : Face) (a : ℝ) (v : K) (cold : Set Point) (s : Strip) : Prop
    extends ForStrip (F.baseProbes a) v s where
  ok : F.OK
  level : a ∈ levels
  base : s.base = F.frame.T
  length : s.len ≤ y.sweepWidth
  cover : atSlice (F.zone a) v ⊆ cold ∪ s.zone
  pocket : s.zone ⊆ atSlice (F.pocket a) v
  horizontal : ∀ x ∈ s.zone, ∀ i, |s.c x i - ray x i| ≤ 1e-18
  inlet : s.inlet ⊆ cold
  stable : ∀ x ∈ cold, disc y.sweepWidth x ⊆ cold

namespace Arena

section
omit [Block]
variable {y : Year} {F : Face} {a : ℝ} {v : K} {cold : Set Point} {s : Strip}
    {f g : MetricSlice K} (h : Arena y F a v cold s)
include h

theorem reg (hf : Contender y F a v f) (hg : Contender y F a v g) :
    s.Reg (g - f) where
  hol U hU b hb hm :=
    let hp := h.paths U hU b hb hm
    (hg.probe b hp).sub (hf.probe b hp)
  lifts := (hg.width.lifts.sub hf.width.lifts).mono (Set.subset_univ _)
  pays := ⟨0, fun x _ => (hg.tidy x).pay.sub (hf.tidy x).pay⟩

theorem belt (x) (hx : x ∈ s.zone) : x ∈ Sweep.belt :=
  pocket_belt h.ok h.level (h.pocket hx)

theorem mild {w : ℝ} (ht : ∀ x ∈ s.zone, Tidy w x g) (hg : Gentle F a v g) :
    MildOn s.fee s.base s.zone g where
  nice x hx := (ht x hx).nice
  pay x hx := (ht x hx).pay.mono (neg_nonpos.mpr h.short.fee.le)
  det x hx := (ht x hx).det.mono h.short.fee.le
  pay_d x hx := by rw [h.base]; exact hg.pay_d x (h.pocket hx)
  pay_dd x hx := by rw [h.base]; exact hg.pay_dd x (h.pocket hx)

theorem sound [AxK.Theory] (hg : Contender y F a v g) : s.Sound g :=
  let m := h.mild (fun x _ => hg.tidy x) hg.gentle
  ⟨m.nice, fun x _ => (hg.whole x).symm, m.det, fun x hx =>
    (normal_low (h.belt x hx) (hg.whole x) (h.horizontal x hx)).mono h.short.fee.le,
    m.pay, m.pay_d, m.pay_dd⟩

end

omit [Zoom] [Request] [Design] [Forecast] [Block] in
private theorem bootstrap {P : ℝ → Prop} {p win : ℝ} (hw : 0 < win)
    (h0 : P (min p 0)) (h : ∀ q, P q → P (min p (q + win))) : P p := by
  have hk (k : ℕ) : P (min p (k * win)) := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hi := h _ ih
      rw [← min_add_add_right, ← min_assoc,
          min_eq_left (le_add_of_nonneg_right hw.le)] at hi
      rwa [Nat.cast_succ, add_mul, one_mul]
  obtain ⟨k, hk'⟩ := exists_nat_gt (p / win)
  simpa only [min_eq_left ((div_lt_iff₀ hw).mp hk').le] using hk k

variable [Cal.ZoomTheory] [AxK.Theory] [KerrK.Theory] [Pavilion]

/-- Uniqueness through the zone, given cold agreement, gauge price,
and improvement for the density. -/
theorem compare {w : Schedule} (hw : w.Good) {F : Face} {a : ℝ} {v : K}
    {cold : Set Point} {s : Strip} (h : Arena w.y F a v cold s)
    {f g : MetricSlice K} (hf : Contender w.y F a v f) (hg : Contender w.y F a v g)
    {p : ℝ}
    (hc : PriceOn cold (p + w.y.farPay) (g - f))
    (hgauge : PriceOn (atSlice (F.pocket a) v) p
      (dv (DeT.w g (slice w.bg v) - DeT.w f (slice w.bg v))))
    (hearn : ∃ win > 0, ∀ q, PriceOn (atSlice (F.zone a) v) q (g - f) →
      PriceOn (atSlice (F.pocket a) v) (min p (q + win)) (ein w.lam g - ein w.lam f)) :
    PriceOn (atSlice (F.zone a) v) p (g - f) := by
  have hb := h.mild (fun x hx => hw.bg_tidy (h.belt x hx) v)
    (hw.gentle_bg h.ok h.level v)
  have hl : Price 0 w.lam := hw.A.lam ▸ hw.A.ok.lam
  have b := hw.budget
  have hi (x) (hx : x ∈ s.inlet) :=
    disc_compare (x := x) b.width_pos.le ((hg.tidy x).cost (hf.tidy x) (hg.tidy x))
      (hc.subset (h.stable x (h.inlet hx)))
  obtain ⟨win, hw', he⟩ := hearn
  refine bootstrap (P := fun q => PriceOn _ q (g - f)) hw' ?_ ?_
  · exact fun x _ => ((hg.tidy x).pay.sub (hf.tidy x).pay).mono (min_le_right _ _)
  intro q hq x hx
  have hle := min_le_left p (q + win)
  rcases h.cover hx with hx | hx
  · exact (hc x hx).mono (hle.trans (le_add_of_nonneg_right b.pay_pos.le))
  refine strip_compare h.short hb (h.sound hf) (h.sound hg) (h.reg hf hg)
    (hl.mono (neg_nonpos.mpr h.short.fee.le)) ((he q hq).subset h.pocket)
    ((hgauge.subset h.pocket).mono hle)
    (fun y hy => (hc y (h.inlet hy)).mono ?_) (fun y hy => (hi y hy).1.mono ?_)
    (fun y hy => (hi y hy).2.1.mono ?_) x hx
  all_goals karith [hle, h.length, b.pay, b.width_pos, b.start]

end Arena

/-! ## Getting the arena -/

section
variable [FaceTheory]

namespace Qualified
variable {y : Year} {F : Face} {G : Set Turn} {target : Set Pin}
  (h : Qualified F y target G)
include h

theorem stableSlice {a : ℝ} (ha : a ∈ levels) (v : K)
    (x) (hx : x ∈ atSlice (F.cold a 0.2) v) :
    disc y.sweepWidth x ⊆ atSlice (F.cold a 0.2) v := by
  rw [← h.width_eq]
  exact fun _ hy => (FaceTheory.valid h.toOK _ ha).coldDisc _ threshold_cmp _ hx
    (slice_disc hy v)

theorem arena {a : ℝ} (ha : a ∈ levels) (v : K) :
    Arena y F a v (atSlice (F.cold a 0.2) v) (F.strip a y.sweepFee v) where
  toForStrip := FaceTheory.strip h.toOK _ ha h.pays v
  ok := h.toOK
  level := ha
  base := rfl
  length := h.length_le
  cover _ hx := (FaceTheory.valid h.toOK _ ha).split _ threshold_cmp hx
  pocket _ hx := ((FaceTheory.valid h.toOK _ ha).pocket hx).1
  horizontal _ hx := h.horizontal _ (hot_top h.toOK ha hx)
  inlet _ hx := F.cold_mono a threshold_cmp.1 hx.2
  stable := h.stableSlice ha v

end Qualified

theorem Schedule.Good.arena_duo {w : Schedule} (hw : w.Good)
    (hd : Duel w.a.face w.b.face w.y) (v : K) :
    ∃ s, Arena w.y w.b.face 8.5 v (atSlice (duo w.a.face w.b.face) v) s := by
  obtain ⟨s, hs, hl, hc, hi⟩ := hd
  have h := hw.geoB.toOK
  refine ⟨_, FaceTheory.skein h _ level_narrow hs v, h, level_narrow, rfl, hl,
    fun _ hx => hc hx, fun _ hx => hs.pocket hx, ?_, fun _ hx => hi hx, ?_⟩
  · intro x _ i
    change |ray x i - ray x i| ≤ _
    rw [sub_self, abs_zero]
    positivity
  · exact fun x hx _ hy => ⟨hw.geoB.stableSlice level_narrow v x hx.1 hy,
      hw.geoA.stableSlice level_wide v x hx.2 hy⟩

end

/-! ## Sides of a comparison -/

namespace Schedule

/-- The field from one solve, viewed at a comparison level. -/
structure Corner (w : Schedule) where
  F : Face
  a : ℝ
  G : Set Turn
  o : Agency
  g : Sheet
  seed : Sheet
  base : Sheet

variable (w : Schedule)

def cornerA (a : ℝ) : Corner w :=
  ⟨w.a.face, a, w.hi, w.A, w.wide, w.sun, w.sun⟩

def cornerB : Corner w :=
  ⟨w.b.face, 8.5, w.hi, w.B, w.upper, w.wide, w.sun⟩

def cornerC : Corner w :=
  ⟨w.c.face, 8.5, w.lo, w.C, w.lower, w.tank, w.tank⟩

variable {w}

namespace Corner

def bill (bg g : MetricSlice K) := dv (DeT.w g bg)

structure Fair (c : Corner w) : Prop where
  good : w.Good
  geo : Qualified c.F w.y w.target c.G
  level : c.a ∈ levels
  lam : c.o.lam = w.lam
  stands : c.o.Standing c.g
  style : Style w.y c.G c.F c.a c.g
  stays : Set.EqOn c.g c.seed (c.F.cold c.a 0.5)
  residual : PriceOn (c.F.pocket c.a) (20 * w.credit) (c.o.eff c.g)
  base : ∀ v x, Tidy w.y.sweepWidth x (slice c.base v)
  gauge : ∀ v, PriceOn (atSlice (c.F.pocket c.a) v) (20 * w.credit)
    (bill (slice w.bg v) (slice c.g v) - bill (slice w.bg v) (slice c.base v))

theorem fair_of [Cal.ZoomTheory] [AxK.Theory] [KerrK.Theory]
    (c : Corner w) (hw : w.Good) (geo : Qualified c.F w.y w.target c.G)
    (ha : c.a ∈ levels) {d p : ℝ} (hd : d ∈ levels) (hle : c.a ≤ d)
    (hl : c.o.lam = w.lam)
    (hb : ∀ v x, Tidy w.y.sweepWidth x (slice c.base v))
    (ho : w.Output c.F c.G c.o d p c.base c.g) (hp : 20 * w.credit ≤ p)
    (hs : Set.EqOn c.g c.seed (c.F.cold d 0.5)) :
    c.Fair := by
  have h := geo.toOK
  refine ⟨hw, geo, ha, hl, ho.stands, ho.toStyle.mono h ha hd hle,
    fun _ hx => hs ⟨h.mono ha hd hle hx.1, hx.2⟩, ?_, hb, ?_⟩
  · exact fun x hx =>
      (ho.residual x ⟨h.mono ha hd hle hx.1, geo.pocket (pocket_top h ha hx)⟩).mono hp
  · intro v x hx
    have bg := (hw.bg_tidy (pocket_belt h ha hx) v).mono hw.budget.width_pos.le
    have e := ho.gauge v x (pocket_mono h ha hd hle hx)
    rw [gaugeGap, (ho.tidy v x).gauge (hb v x) bg] at e
    exact e.mono hp

end Corner

variable [Cal.ZoomTheory] [AxK.Theory] [KerrK.Theory] [Pavilion] [FaceTheory] [Crew.Theory]

namespace Good
variable (hw : w.Good)
include hw

theorem cornerA {a : ℝ} (ha : a ∈ levels) (hle : a ≤ w.endA) : (w.cornerA a).Fair :=
  Corner.fair_of _ hw hw.geoA ha (spans_wide _).level hle hw.A.lam hw.sun.tidy
    hw.success.wide hw.low_high hw.success.staysA

theorem cornerB : w.cornerB.Fair :=
  Corner.fair_of _ hw hw.geoB level_narrow level_narrow le_rfl hw.B.lam hw.sun.tidy
    hw.success.upper le_rfl hw.success.staysB

theorem cornerC : w.cornerC.Fair :=
  Corner.fair_of _ hw hw.geoC level_narrow level_narrow le_rfl hw.C.lam hw.tank.tidy
    hw.success.lower le_rfl hw.success.staysC

end Good
end Schedule

namespace Schedule.Corner.Fair
variable {w : Schedule} {c : Corner w} (h : c.Fair)
include h

theorem same (v : K) (x) (hx : x ∈ atSlice (c.F.cold c.a 0.2) v) :
    slice c.g v x = slice c.seed v x :=
  h.stays (c.F.cold_mono c.a (by karith : (0.2 : ℝ) ≤ 0.5) hx)

theorem contender (v : K) : Contender w.y c.F c.a v (slice c.g v) where
  width := slice_uniform h.style.width v
  whole _ := h.style.whole _
  gentle := h.style.gentle v
  probe _ hb := h.style.probe _ (c.F.base_subset c.a hb)

variable [Cal.ZoomTheory] [AxK.Theory] [KerrK.Theory] [Pavilion]

/-- Comparison against a renewal. The gauge hypothesis matches
the gauge against the base (rather than directly to the solve). -/
theorem unique {v : K} {cold : Set Point} {s : Strip} {g : MetricSlice K} {p : ℝ}
    (ha : Arena w.y c.F c.a v cold s)
    (hg : Contender w.y c.F c.a v g)
    (hp : p ≤ 16 * w.y.farPay)
    (hc : PriceOn cold (p + w.y.farPay) (g - slice c.g v))
    (hgauge : PriceOn (atSlice (c.F.pocket c.a) v) p
      (bill (slice w.bg v) g - bill (slice w.bg v) (slice c.base v)))
    (hearn : ∃ win > 0, ∀ q, PriceOn (atSlice (c.F.zone c.a) v) q (g - slice c.g v) →
      PriceOn (atSlice (c.F.pocket c.a) v) (min p (q + win))
        (ein w.lam g - ein w.lam (slice c.g v))) :
    PriceOn (atSlice (c.F.zone c.a) v) p (g - slice c.g v) := by
  have b := h.good.budget
  refine ha.compare h.good (h.contender v) hg hc ?_ hearn
  intro x hx
  have bg := (h.good.bg_tidy (pocket_belt h.geo.toOK h.level hx) v).mono b.width_pos.le
  rw [(hg.tidy x).gauge (h.style.tidy v x) bg]
  exact (hgauge x hx).sub_trans ((h.gauge v x hx).sub_symm.mono (by karith [hp, b.solo, b.pay_pos]))

theorem lead {v : K} {cold : Set Pin} {s : Strip} {g : MetricSlice K}
    (hlevel : c.a = 8.5)
    (ha : Arena w.y c.F c.a v (atSlice cold v) s)
    (hc : ∀ x ∈ atSlice cold v, slice c.g v x = slice c.base v x)
    (hl : Lead w.y c.F c.base c.g w.bg w.lam cold v g) :
    PriceOn (atSlice (c.F.zone c.a) v) (12 * w.y.farPay) (g - slice c.g v) := by
  have hg : Contender w.y c.F c.a v g := by
    rw [hlevel]
    exact ⟨hl.width, hl.wholesome, hl.gentle, hl.probe⟩
  have b := h.good.budget
  refine h.unique ha hg (by karith [b.pay_pos]) ?_ ?_ ?_
  · intro x hx
    rw [Pi.sub_apply, hc x hx]
    exact (hl.close x hx).mono (by karith [b.pay_pos])
  · intro x hx
    have bg := (h.good.bg_tidy (pocket_belt h.geo.toOK h.level hx) v).mono b.width_pos.le
    rw [hlevel] at hx
    have e := hl.gauge x hx
    rw [(hg.tidy x).gauge (h.base v x) bg] at e
    exact e.mono (by karith [b.pay_pos])
  · rw [hlevel]
    exact hl.earn

end Schedule.Corner.Fair

namespace Schedule.Good
variable [Cal.ZoomTheory] [AxK.Theory] [KerrK.Theory] [Pavilion] [FaceTheory] [Crew.Theory]
  {w : Schedule} (hw : w.Good) {v : K} {g : MetricSlice K}
include hw

theorem lead_upper
    (hd : Duel w.a.face w.b.face w.y)
    (hp : Lead w.y w.b.face w.sun w.upper w.bg w.lam (duo w.a.face w.b.face) v g) :
    PriceOn (atSlice (w.b.face.zone 8.5) v) (12 * w.y.farPay) (g - slice w.upper v) := by
  obtain ⟨s, ha⟩ := hw.arena_duo hd v
  exact hw.cornerB.lead rfl ha (fun x hx => (hw.cornerB.same v x hx.1).trans
    ((hw.cornerA level_wide (span_lo _)).same v x hx.2)) hp

theorem lead_lower
    (hp : Lead w.y w.c.face w.tank w.lower w.bg w.lam (w.c.face.cold 8.5 0.2) v g) :
    PriceOn (atSlice (w.c.face.zone 8.5) v) (12 * w.y.farPay) (g - slice w.lower v) :=
  hw.cornerC.lead rfl (hw.geoC.arena level_narrow v) (hw.cornerC.same v) hp

end Schedule.Good

/-! ## Overlap comparison -/

namespace Schedule.Corner

/-- Overlap setup. Here the year and prices on the receiving side matter. -/
structure Pairing {s r : Schedule} (c : Corner s) (d : Corner r) (v : K) (p : ℝ) : Prop where
  sender : c.Fair
  receiver : d.Fair
  meets : s.Meets r v
  goal : p ≤ 16 * r.y.farPay
  overlap : Overlap c.F d.F c.a d.a v
  seeds : PriceOn (atSlice (d.F.zone d.a) v) (p + r.y.farPay) (slice c.seed v - slice d.seed v)
  bases : Price (20 * r.y.farPay) (slice c.base v - slice d.base v)
  cross : ∃ win > 0, c.o.Cross d.o v v (atSlice (d.F.zone d.a) v) (20 * r.y.farPay) win

namespace Pairing
variable {s r : Schedule} {c : Corner s} {d : Corner r} {v : K} {p : ℝ}
  (h : Pairing c d v p)
include h

theorem budget : Budget r := h.receiver.good.budget

theorem width : s.y.sweepWidth ≤ r.y.sweepWidth :=
  (h.meets.width_pay h.sender.good).1

theorem pay : p ≤ 20 * r.y.farPay := by karith [h.goal, h.budget.pay_pos]

theorem pay_sender : p ≤ 20 * s.credit := by
  karith [h.pay, (h.meets.width_pay h.sender.good).2]

theorem pay_receiver : p ≤ 20 * r.credit := by
  karith [h.pay, h.budget.solo]

theorem contender : Contender r.y d.F d.a v (slice c.g v) :=
  let a := h.sender.contender v
  ⟨a.width.mono' h.width, a.whole, a.gentle.restrict h.overlap.pocket h.overlap.T,
    fun _ hb => h.sender.style.probe _ (h.overlap.probes hb)⟩

theorem close :
    PriceOn (atSlice (d.F.cold d.a 0.2) v) (p + r.y.farPay) (slice c.g v - slice d.g v) := by
  intro x hx
  have he : slice c.g v x = slice c.seed v x := h.sender.stays (h.overlap.cold hx)
  rw [Pi.sub_apply, he, h.receiver.same v x hx]
  exact h.seeds x hx.1

theorem earn :
    ∃ win > 0, ∀ q,
      PriceOn (atSlice (d.F.zone d.a) v) q (slice c.g v - slice d.g v) →
      PriceOn (atSlice (d.F.pocket d.a) v) (min p (q + win))
        (ein r.lam (slice c.g v) - ein r.lam (slice d.g v)) := by
  obtain ⟨win, hw, hx⟩ := h.cross
  refine ⟨win, hw, fun q hq x hp => ?_⟩
  have e := (hx.weaken h.pay le_rfl) h.sender.stands h.receiver.stands hq x hp.1
  rw [Agency.load, Agency.load, h.sender.lam, h.meets.lam, h.receiver.lam,
    Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm] at e
  have f := ((h.sender.residual _ (h.overlap.pocket hp)).mono h.pay_sender).sub
    ((h.receiver.residual _ hp).mono h.pay_receiver)
  exact by_gap (f.mono (min_le_left _ _)) e.sub_symm

variable [Cal.ZoomTheory] [AxK.Theory] [KerrK.Theory] [Pavilion]

theorem gauge :
    PriceOn (atSlice (d.F.pocket d.a) v) p
      (bill (slice r.bg v) (slice c.g v) - bill (slice r.bg v) (slice d.base v)) := by
  intro x hx
  have he : s.bg = r.bg := by unfold bg; rw [h.meets.spin]
  have e := h.sender.gauge v x (h.overlap.pocket hx)
  rw [he] at e
  refine (e.mono h.pay_sender).sub_trans ?_
  have b := h.budget
  have bg := (h.receiver.good.bg_tidy (pocket_belt h.receiver.geo.toOK h.receiver.level hx) v).mono
    b.width_pos.le
  have f := h.receiver.base v x
  have g := (h.sender.base v x).mono h.width
  obtain ⟨_, _, _, hgap, _⟩ := disc_compare b.width_pos.le (bg.cost f g) (fun y _ => h.bases y)
  rw [g.gauge f bg] at hgap
  exact hgap.mono (by karith [h.goal, b.width_pos, b.start, b.pay])

theorem agree [FaceTheory] :
    PriceOn (atSlice (d.F.zone d.a) v) p (slice c.g v - slice d.g v) :=
  h.receiver.unique (h.receiver.geo.arena h.receiver.level v)
    h.contender h.goal h.close h.gauge h.earn

end Pairing
end Schedule.Corner

namespace Schedule.Meets

variable [Cal.ZoomTheory] [AxK.Theory] [KerrK.Theory] [Pavilion] [FaceTheory] [Crew.Theory]
  {s r : Schedule} {v : K} (hs : s.Good) (hr : r.Good) (hm : s.Meets r v)
include hs hr hm

omit [Block] [Cal.ZoomTheory] [AxK.Theory] [KerrK.Theory] [Pavilion]
  [FaceTheory] [Crew.Theory] hs hr in
theorem matches_high :
    Price (20 * r.y.farPay) (slice s.sun v - slice r.sun v) := by
  rw [hm.sun, sub_self]; exact Price.zero

theorem wide_pair :
    Corner.Pairing (s.cornerA s.endA) (r.cornerA 8.8) v (16 * r.y.farPay) := by
  refine ⟨hs.cornerA (spans_wide _).level le_rfl, hr.cornerA level_wide (span_lo _),
    hm, le_rfl, hm.a, ?_, hm.matches_high, hm.A⟩
  exact fun x _ => (hm.matches_high x).mono (by karith [hr.budget.pay_pos])

theorem upper_pair :
    Corner.Pairing s.cornerB r.cornerB v (12 * r.y.farPay) := by
  have hp := hr.budget.pay_pos
  refine ⟨hs.cornerB, hr.cornerB, hm, by karith [hp], hm.b, ?_, hm.matches_high, hm.B⟩
  have hz := hr.zone_ba level_narrow (by karith) level_wide le_rfl
  exact fun x hx => ((hm.wide_pair hs hr).agree x (hz hx)).mono (by karith [hp])

theorem lower_pair :
    Corner.Pairing s.cornerC r.cornerC v (12 * r.y.farPay) := by
  have hp := hr.budget.pay_pos
  refine ⟨hs.cornerC, hr.cornerC, hm, by karith [hp], hm.c, ?_, hm.tank, hm.C⟩
  exact fun x _ => (hm.tank x).mono (by karith [hp])

theorem agree : s.Agrees r v where
  wide := (hm.wide_pair hs hr).agree
  upper := (hm.upper_pair hs hr).agree
  lower := (hm.lower_pair hs hr).agree

end Schedule.Meets

end

/-! ## Interface -/

public theorem theory [Cal.ZoomTheory] [AxK.Theory] [KerrK.Theory]
    [Pavilion] [FaceTheory] [Crew.Theory] [Silo.Warden.LowTheory] :
    Sweep.Theory where
  balanced_of_close := by
    intro _ g g₀ h hd n hs hn
    refine h.stable hs (fun i j => ?_)
    have e : High 0 (n i j - g i j) := by
      obtain ⟨_, hp, hx⟩ := hn
      exact ⟨_, hp, hx i j⟩
    have a := e.abs_lt (b := 1e-101) (by zprice [])
    refine (abs_sub_le (n i j) (g i j) (g₀ i j)).trans ?_
    rw [abs_of_pos (by positivity : (0 : K) < 1e-101)] at a
    karith [a, hd i j]
  results hw := hw.success
  render hw _ _ hp := hw.renderer hp
  agrees hs hr _ hm := hm.agree hs hr
  lead_upper hw := hw.lead_upper
  lead_lower hw := hw.lead_lower

end
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Sweep.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep
