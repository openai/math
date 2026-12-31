module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.SpineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.LabTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnAppraiserLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide.AuroraDioramaBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.SpineBlaze
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Cash

/-!
# Hall linearization for the comparison

ADS dann F.D9. Here we do the main Spine calculation. Abstract hypotheses
are collected as `Works`: window calibration for the wage office
(`Corridor`), together with its high-level engine and kiln properties.

* Linear recovery for a retained variable needs (i) hinge estimates
  on the relevant rays and (ii) DC recovery. For host variation
  we have empty hinge, and DC via `Stiff`.
* The bare record contributes measured launches; `smoke` says that in
  macro policy they are (almost exactly) the retained variation,
  oscillatory part.
* For fresh rays we need more care with the ties. We compare the actual
  fresh modes with the homogeneous primary (`premiere`). The launches match,
  except for a debt, corresponding to the predicted response `invest`.
  Pivot estimates let us apply linear recovery to the differences. This is
  done both at coarse price (can ignore debt) and at finer price (only for
  the axial mismatch).
* Debt launch properties: cleanliness, admissibility, movement and
  aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-!
## Display: Positive-step window geometry

For F D9 comparison. This file establishes the geometry and spectral
properties needed to apply the local recovery estimates in our chamber.

* On live ray windows, the copy rule of the admission grammar forces
  the window to be "on rail" (rather than plugged). Thus the macro kernel
  trims TT, and ties use the EH hinge.
* These hinges stay inside our hall when starting in it. To get window
  contraction on this region we use the EH calibration through an
  enlarged, step-stable region; fortunately it cuts out exactly the
  same part of the ray window.
* Through each such window only one coin can matter.
* Old hinges precede our comparison zone. Fresh rays are all in this
  zone when they are in the hall.

The parameters (`Display`) below spell out only the calibration/coherence
data we need here.
-/

section

namespace Corset
open ZoomCalc Place Engine Engine.Kiln Raw Axis
open scoped Engine.ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]
variable {b : Book} {o : Office b} {j : ℕ}

open Engine.Aurora
open scoped Classical

abbrev stage (o : Office b) (j : ℕ) := (late j).showing o.toJar

/-- The checks we'll need across halls. -/
structure Corridor (o : Office b) (j : ℕ) : Prop extends Mint o j where
  gallery {t} : 0 ≤ t → Gallery o j (hall o.a t)
  old {k w} : RayLook o j k w → kind k ∈ Kin.host j →
    ∀ z ∈ w.S, ∀ z', Hinge w z z' → w.chart z' ∉ rail o.a (j-0.18)
  fresh {k w} : RayLook o j k w → kind k ∈ Kin.fresh j →
    ∀ z ∈ w.S, w.chart z ∈ rail o.a (j-0.39)

structure Display (o : Office b) (j : ℕ) : Prop extends Blaze o j where
  calendar : (stage o j).Sound
  sleet : o.Sleet
  auth : Authentic o.toJar o.vignette o.seed o.ehDock
  eh_seam {k w} : Peek o k w → eh k ≠ 0 →
    o.ehDock.plan.Has k ∧ w ∈ o.ehDock.plan.windows k ∧
      ∀ r, o.rig.dock.buzz r k = o.ehDock.buzz r k
  extra {f} : o.plan.extra f → o.ehDock.plan.extra f
  wide {k w t} : Peek o k w → 0 ≤ t → b.PocketWide (hall o.a t) →
    w.Wide (frame w (hall o.a t))
  taper {k w} : Peek o k w → ∀ z ∈ w.S, w.chart z ∈ fund o.a → w.taper z = 1
  locate {c job e d c' job' y z} : Anchor o.toJar c job e →
    (Corset.stage o j).Entry d c' job' e y → o.Point c d z → c = c'

variable {m : Menu} {k : Spool b.page} {w : Window}

/-! ## Retention through live labels -/

lemma RayLook.single_ray (hw : RayLook o j k w) :
    eh k ≠ 0 ∧ (eh k).Single ∧ channel (eh k) = .ray (eh k).point := by
  obtain ⟨r, hr⟩ := hw.ray
  rw [kind, channel] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i he hs
    exact ⟨he, hs, by rw [channel, ite_eq_right he, ite_eq_left hs]⟩
  · cases hr

lemma ray_seats (i : ReelBox o.toJar) (c : o.a.Cell) (k : Spool b.page) (h : (eh k).Single) :
    (i.window c (stub k)).S = o.a.rowSeats c (eh k).point := by
  change Anchor.seats _ _ (eh k) = _
  rw [Anchor.seats, ite_eq_left h]

section
variable [FourierTheory] [IntegrationTheory]

lemma admits {u a X} (hu : (Room o j).Has u) (hk : CartInt k)
    (hne : note u a k X ≠ 0) : ∃ θ, (stage o j).Admits (a, θ, X) (stub k) := by
  have h : (stage o j).canvas.HasMatrix (Function.uncurry u) :=
    fun i l => (hu i l).1
  obtain ⟨θ, ne⟩ := exists_seat_of_mode h.regular.width.lifts hne
  obtain ⟨e,g,-⟩ := cartInt_decode.mp hk
  exact ⟨θ,h.carries (cartInt_prod.mpr ⟨e,g⟩) ne⟩

lemma Look.entry (hw : Look o j k w) :
    ∃ d, (stage o j).Admits d (stub k) ∧ ¬ (stage o j).Open d.2.2 := by
  obtain ⟨_, hu, X, v, a, ne⟩ := hw.live
  obtain ⟨θ,h⟩ := admits hu hw.has.int ne
  exact ⟨_,h,fun u => u.elim (fun n => n rfl) v.2⟩

end

namespace Display
variable (D : Display o j)
include D

lemma reads {c d job y} (h : (stage o j).Entry d c job (eh k) y)
    (hs : (eh k).Single) :
    let r := ticketStem o.toJar c (eh k)
    r.code = eh k ∧ (stage o j).Speaks d r := by
  obtain ⟨e,w,t⟩ := (D.auth.admission D.calendar).grammar.single h hs
  subst job
  exact ⟨w,t⟩

lemma anchored (hw : Peek o k w) (he : eh k ≠ 0) :
    ∃ c job, Anchor o.toJar c job (eh k) ∧ w = D.auth.camera.window c (stub k) :=
  (D.auth.calibrated.windows _ _).mp (D.eh_seam hw he).2.1

variable [FourierTheory] [IntegrationTheory]

lemma onRail (hw : RayLook o j k w) : OnRail (stub k) := by
  obtain ⟨d,a,v⟩ := hw.entry
  obtain ⟨he,hs,-⟩ := hw.single_ray
  obtain ⟨c,_,_,h⟩ := a.entry he
  obtain ⟨ec,sp⟩ := D.reads (k := k) h hs
  have en := sp.entry
  rw [ec] at en
  refine ⟨hs,?_⟩
  rw [receipt, ite_eq_left (show (stub k).1.Single from hs)]
  exact a.copy v en

omit [FourierTheory] [IntegrationTheory] in
lemma secular (hw : Peek o k w) (he : eh k ≠ 0) :
    w.secular = decide (eh k).Single := by
  obtain ⟨_,_,_,rfl⟩ := D.anchored hw he
  rfl

omit [FourierTheory] [IntegrationTheory] in
lemma hatch (hw : Peek o k w) (he : eh k ≠ 0)
    (r : (eh k).Single → OnRail (stub k)) : Hatch o k w := by
  obtain ⟨_,hm,hb⟩ := D.eh_seam hw he
  intro z hz y
  rw [hb, w.lin_Y.map_sub, Pi.sub_apply, Window.rest,
    D.auth.calibrated.buzz hw.has.int hm _ y z hz, D.secular hw he]
  by_cases hs : (eh k).Single
  · have held : Aurora.keep (.mac none) (stub k) :=
      ⟨r hs, none, rfl, fun _ h => by cases h⟩
    rw [ite_eq_left held, ite_eq_left (decide_eq_true hs)]
  · have n : ¬ Aurora.keep (.mac none) (stub k) := fun h => hs h.1.1
    rw [ite_eq_right n, sub_zero, ite_eq_right (mt of_decide_eq_true hs)]

lemma mint : Mint o j where
  toBlaze := D.toBlaze
  pure hw e := by
    obtain ⟨d,a,v⟩ := hw.entry
    rw [kind, channel] at e
    split at e
    · rename_i he
      have hp : pureMode _ := ⟨he, a.zero v he, D.ne hw.has⟩
      refine ⟨hp, (D.sleet.virtual hw.has hp _ hw.window).1, fun z _ y => ?_⟩
      rw [D.sleet.mac hw.has hp]
      rfl
    · split at e <;> cases e
  other hw e := by
    rw [kind, channel] at e
    split at e
    · cases e
    split at e
    · cases e
    rename_i he hs
    rw [D.secular hw.toPeek he]
    exact ⟨decide_eq_false hs,D.hatch hw.toPeek he (fun h => (hs h).elim)⟩
  sec hw :=
    (D.secular hw.toPeek hw.single_ray.1).trans (decide_eq_true hw.single_ray.2.1)
  ray_hatch hw := D.hatch hw.toPeek hw.single_ray.1 fun _ => D.onRail hw
  open_wall hw y := by
    rw [(D.eh_seam hw.toPeek hw.single_ray.1).2.2, D.auth.proscenium.wall]
    rfl
  pixel hw z hz := by
    obtain ⟨_,_,ha,rfl⟩ := D.anchored hw.toPeek hw.single_ray.1
    exact ((D.auth.valid.proper ha).view hw.single_ray.2.1 hz).symm
  aligned {k} _ hw := by
    obtain ⟨he,hs,kd⟩ := hw.single_ray
    obtain ⟨c,_,ha,rfl⟩ := D.anchored hw.toPeek he
    refine ⟨o.a.coin c (eh k).point (eh k).phrase, fun z hz _ hu a ne => ?_⟩
    obtain ⟨_,adm⟩ := admits hu hw.has.int ne
    obtain ⟨c',_,_,en⟩ := adm.entry he
    rw [ray_seats _ _ _ hs] at hz
    have eq := D.locate (z := z) ha en ⟨hz.1.1,rfl⟩
    subst c'
    obtain ⟨ec,sp⟩ := D.reads (k := k) en hs
    have coin' := (D.auth.valid.visible.speaks D.calendar sp).1
    rw [ec] at coin'
    rw [coin,kd]
    exact coin'

end Display

/-! ## Wider halls for step closure -/

section
omit [E.Size] [Socket]

/-- Forget the early outer limit. -/
def annex (b : Book) (t : ℝ) : Set K4 :=
  {X | Fuzzy (curb b t) (b.ann.level X) ∧ b.dial.Admit b.ann (K.real (lintel b t)) X}

variable {a : Atlas b} {t : ℝ}

lemma step {p q : K4} (hp : b.Shutter p) (hq : b.Shutter q)
    (d : Price (0.8*b.d) (q-p)) (e : High (2*b.d) (q 2 - p 2)) :
    b.Step (b.ann.pocketChart p) (b.ann.pocketChart q) :=
  ⟨p,q,hp,hq,rfl,rfl,d,(Fuzzy.refl _).perturb_right (shutter_mark hp).cost.low e⟩

variable (S : Shift a j)
include S

lemma annex_step {X Y} (s : b.Step X Y) (h : X ∈ annex b t) :
    Y ∈ annex b t :=
  let g := S.shutter_set s
  ⟨h.1.trans g.1,(g.2.1 _).mp h.2⟩

lemma annex_wide : b.PocketWide (annex b t) :=
  fun _ _ hp hq h d e => annex_step S (step hp hq d e) h

lemma hall_pocket : b.PocketWide (hall a t) := by
  intro p q hp hq h d e
  obtain ⟨l,u,i⟩ := h
  obtain ⟨l',i'⟩ := annex_step (t := t) S (step hp hq d e) ⟨l,i⟩
  exact ⟨l', (S.shutter_set (step hq hp d.sub_symm e.sub_symm)).1.trans u,i'⟩

end

namespace Display

variable [FourierTheory] [IntegrationTheory]
variable (D : Display o j) (S : Shift o.a j)
include D S

abbrev when (k : Spool m) := (eh k).point.node.date.val

variable {z z' : K4} {t : ℝ}

/-- Location of a window and its hinge. -/
lemma timing (hw : RayLook o j k w) (hz : z ∈ w.S) :
    w.chart z ∈ rail o.a (when k - 0.33) ∧
    ∀ z', Hinge w z z' →
      b.Step (w.chart z) (w.chart z') ∧
        (when k ≠ Rung.steps b.page →
          Fuzzy (o.a.depth (K.real (when k + 0.73))) (b.ann.level (w.chart z'))) := by
  let i := D.auth.camera
  have vi := D.auth.valid.schedule
  have lay := D.auth.lens.geometry.layout
  obtain ⟨he,hs,-⟩ := hw.single_ray
  obtain ⟨c, _, ha, rfl⟩ := D.anchored hw.toPeek he
  let r := (eh k).point
  let p := (o.a.lensAt c).port
  have works : o.a.works c r.node.job := by
    obtain ⟨-,_,ss,_,_,en⟩ := ha
    exact ((D.auth.admission ss).grammar.single en hs).2.2.active.slot.works
  rw [ray_seats _ _ _ hs] at hz
  have sh : b.Shutter (p z) := hz.1.1.2
  constructor
  · change Fuzzy (b.ann.level (b.ann.pocketChart (p z))) _
    rw [S.shutter_level sh, map_sub, map_natCast, real_scientific]
    exact (lay.born r works hz.1.1 hz.2).2.trans_right <|
      S.depth_anti.antitone (lay.later _ works)
  rintro z' ⟨l,hl,t,ht,ez⟩
  change (if OnRail (stub k) then some (i.schedule.rail c r z) else none) = _ at hl
  rw [ite_eq_left (D.onRail hw), Option.some.injEq] at hl
  subst l
  have rd := vi.ready r works hz
  have span : t ∈ i.schedule.span c r.node (z 3) := by
    rw [Schedule.span, Set.uIcc_comm (z 3) _]
    exact Set.uIcc_subset_uIcc_union_uIcc ht
  have sh' : b.Shutter (p z') := by rw [← ez]; exact (rd.spans span).1.1.2
  refine ⟨⟨_,_,sh,sh',rfl,rfl,?_⟩, fun h => ?_⟩
  · rw [← ez]
    exact rd.extent span
  · change Fuzzy _ (b.ann.level (b.ann.pocketChart (p z')))
    rw [S.shutter_level sh', ← ez, map_add, map_natCast, real_scientific]
    have int : t ∈ i.schedule.interval c r.node :=
      (Set.uIcc_of_le (vi.licensed r.node works).ends).subset ht
    exact (rd.birth int).2.trans_left <|
      S.depth_anti.antitone (lay.earlier r.node works h)

lemma restore (hw : RayLook o j k w) :
    frame w (hall o.a t) = frame w (annex b t) := by
  ext z
  constructor
  · exact fun ⟨h,l,_,a⟩ => ⟨h,l,a⟩
  · rintro ⟨h,l,a⟩
    refine ⟨h,l,?_,a⟩
    have le : (-1 : ℝ) ≤ when k - 0.33 := by
      linarith only [Nat.cast_nonneg (α := ℝ) (when k)]
    simpa only [rail, Set.mem_ofPred_eq, map_neg, map_one] using
      S.rail_anti le (D.timing S hw h).1

lemma hinge (hw : RayLook o j k w) (hz : z ∈ frame w (hall o.a t)) (hh : Hinge w z z') :
    w.chart z' ∈ hall o.a t := by
  rw [D.restore S hw] at hz
  suffices h : z' ∈ frame w (hall o.a t) by exact h.2
  rw [D.restore S hw]
  exact ⟨D.mint.hinge_mem hw hz.1 hh,
    annex_step S ((D.timing S hw hz.1).2 z' hh).1 hz.2⟩

lemma fresh (hw : RayLook o j k w) (h : kind k ∈ Kin.fresh j) (hz : z ∈ w.S) :
    w.chart z ∈ rail o.a (j - 0.39) := by
  obtain ⟨r,e,le⟩ := h
  rw [kind,hw.single_ray.2.2] at e
  cases e
  have l : (j : ℝ) ≤ when k := Nat.cast_le.mpr le
  exact S.rail_anti (by linarith only [l]) (D.timing S hw hz).1

lemma old (hw : RayLook o j k w) (h : kind k ∈ Kin.host j)
    (hz : z ∈ w.S) (hh : Hinge w z z') :
    w.chart z' ∉ rail o.a (j - 0.18) := by
  have l : when k < j := by
    rw [kind,hw.single_ray.2.2] at h
    rcases h with e|⟨r,e,lt⟩
    · cases e
    · cases e
      exact lt
  have l₁ : (when k : ℝ) + 1 ≤ j := by exact_mod_cast l
  have d := ((D.timing S hw hz).2 z' hh).2 (l.trans_le S.bound).ne
  have lt : (when k : ℝ) + 0.73 < j - 0.18 := by linarith only [l₁]
  have p : (j : ℝ) - 0.18 < dayMax b := by linarith only [S.plenty]
  exact (S.day_gap p lt).disjoint d

lemma stable (hw : Look o j k w) :
    w.Closed (frame w (hall o.a t)) ∧
    ∀ {y}, (Room o j).Wave y → ∀ a p,
      w.Weight (frame w (hall o.a t)) p (note y a k) →
      w.Tracks (frame w (hall o.a t)) p (note y a k) := by
  by_cases hs : w.secular
  · have r : RayLook o j k w := by
      refine ⟨hw,?_⟩
      cases h : kind k with
      | base => rw [(D.mint.pure hw h).2.1] at hs; cases hs
      | other => rw [(D.mint.other hw h).1] at hs; cases hs
      | ray => exact ⟨_,rfl⟩
    obtain ⟨_,_,send⟩ := D.auth.proscenium.solid
    have g := send (annex b t) (annex_wide S) (fun _ _ => annex_step S)
    obtain ⟨k',w',-⟩ := D.eh_seam hw.toPeek r.single_ray.1
    rw [D.restore S r]
    refine ⟨(g.checks k k' w w').2.2.2, fun hy a p => ?_⟩
    have u := D.width hy.has a
    exact g.tracks u.lifts (fun _ _ => D.extra (D.fine hy a _ _).extra) k k' w w' p
  · exact ⟨fun h => (hs h).elim,
      fun _ _ _ _ => ⟨fun h => (hs h).elim, fun h => (hs h).elim⟩⟩

lemma corridor : Corridor o j where
  toMint := D.mint
  old hw h _ hz _ := D.old S hw h hz
  fresh hw h _ := D.fresh S hw h
  gallery ht :=
    { view := fun hw =>
        { good := D.good hw.toPeek
          bounds := D.bounds hw.toPeek
          subset := fun _ h => h.1
          wide := D.wide hw.toPeek ht (hall_pocket S)
          closed := (D.stable S hw).1
          taper := fun h => D.taper hw.toPeek _ h.1 (Shift.hall_fund ht h.2) }
      tracks := fun hw _ => (D.stable S hw).2
      hinge := fun hw _ hz _ => D.hinge S hw hz }

end Display
end Corset
end

section

namespace Corset
open ZoomCalc Place Engine Engine.Kiln Raw Axis
open scoped Engine.ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]
variable {b : Book} {o : Office b} {j : ℕ}

open scoped Classical
open Elastic

structure Works (o : Office b) (j : ℕ) : Prop extends Corridor o j where
  shift : Shift o.a j
  stiff : Stiff o (late j)
  tour : o.Tour
  bridge : Bridge o j
  appraisal : Appraisal o
  macroForge : Forge o (late j) (.mac none)
  zero : Command o (late j) 0
  pure_zero : Clean o 0
  base {u} : Hold o j u → ∃ p, Price p u
  low : o.oracle.w ≤ b.f * b.page.v 222

/-! ## Prices -/

namespace Works
open scoped Cash
variable (R : Works o j)
include R

lemma coin : cost o ≤ b.f * b.page.v 222 :=
  (show cost o ≤ 300 * cost o by linarith only [R.nn]).trans (R.sound.cost.trans R.low)

lemma smoke_price : dry b 7 ≤ dry b 8 - 104 * cost o - cost o := by
  step_cash b [R.coin, Rung.seed_le b.page (dusk b)]

lemma interest_price :
    deposit b ≤ rent b j (-0.65) - 10^5 * o.oracle.w := by
  step_cash b [R.low, Rung.seed_le b.page j]

lemma dc_loss : b.f * b.page.v 222.5 + cost o ≤ dot b := by
  step_cash b [R.coin]

lemma note_loss : 315 * cost o ≤ dot b := by
  step_cash b [R.coin]

omit R [E.Size] [Socket] in
lemma dry_step : dry b 7 ≤ dry b 8 := by
  step_cash b [Rung.seed_le b.page (dusk b)]

lemma fine_price : rent b j 0.25 ≤ dry b 7 - 100 * cost o - cost o := by
  have h : Rung.fee b.page j ≤ Rung.fee b.page (dusk b) :=
    (Rung.fee_strictMono b.page).monotone R.shift.bound
  step_cash b [R.coin, h, Rung.seed_le b.page (dusk b)]

omit R [E.Size] [Socket] in
lemma coarse_fine : b.pay j 3 ≤ rent b j 0.25 := by
  step_cash b [Rung.seed_le b.page j]

lemma coarse_price :
    b.pay j 3 ≤ b.pay j (Rung.order - 1 + 0.37) - 10^5 * o.oracle.w - 4 * cost o := by
  step_cash b [R.coin, R.low, Rung.seed_le b.page j]

end Works

/-! ## Host recovery -/

variable {u f : Packet b.page} {t p ceiling : ℝ} {g : Bass}

omit [E.Size] [Socket] in
lemma curb_range (ht : t ∈ hours b) :
    curb b t ∈ Set.Icc (floor b) (2 * floor b) ∧ 550 ≤ K.real (lintel b t) := by
  refine ⟨⟨curb_min b ht.1,?_⟩,?_⟩
  · rw [floor_near, ← mul_assoc, ← map_ofNat K.real 2, ← map_mul]
    exact mul_le_mul_of_nonneg_right (K.real_strictMono.monotone
      ((usher_max b ht.2).trans (by norm_num))) (sq_nonneg _)
  · rw [← map_ofNat K.real 550]
    apply K.real_strictMono.monotone
    exact le_trans (by norm_num) (lintel_min b ht.1)

omit [Socket] in
lemma mean_empty {a : Air} {x : K4}
    (h : ∀ θ, u a (θ,x) = 0) :
    u.split.1 a x = 0 := by
  change Clock.mean (u a) x = _
  rw [← Clock.mode_DC]
  exact note_empty _ h

lemma slack_price (s : Zeal.Slack o j f)
    (p : ℝ) (h : Price p (fun a => Raw.div (o.oracle.venue a) (f.split.1 a))) :
    Price (p - b.f * b.page.v 222.25) f.split.1 :=
  fun a x => s.mean p (fun a z => h a z.2) a (0,x)

namespace Works
variable (R : Works o j)
include R

lemma tagged (h : Hold o j u) : Tagged o (late j) u.split.1 :=
  let c := R.latch.center_law.closed h
  ⟨c.has, fun a x => c.symm a (0,x)⟩

lemma variation (h : Yarn o j u) :
    Variation o j u (tremor o 0 u) (force o.rig 0 u) :=
  let z := R.bridge.floor R.bridge.zero
  let x : Plank o j u := ⟨h.cabin,h.met⟩
  let l := R.bridge.still z x h.tt
  { stock := h.cabin
    osc := l.plank.cabin
    force := R.bridge.raw.cabinL z x
    retained := l.tt
    fb := l.feedback
    calm := (R.bridge.calm x).force
    base := R.base l.plank.cabin }

abbrev dcBid (b : Book) (p : ℝ) := p - b.f * b.page.v 222.5

variable [ClockTheory]

lemma soft_price (h : Hold o j u) {x} (hp : Here x p u) (a) :
    Price p (u.split.1 a x) := by
  change Price p (Clock.mean (u a) x)
  rw [← Clock.mode_DC]
  exact R.price_note h.has hp a 0

variable [FourierTheory]

lemma gauge (l : Variation o j u (tremor o 0 u) (force o.rig 0 u))
    (supp : Only (rail o.a (j-0.18)) u)
    (s : Zeal.Slack o j f) (pl : Plumb o j ceiling u g)
    (ht : t ∈ hours b) (core : coreTime j ≤ t) (pc : p ≤ ceiling)
    (hp : Through (hall o.a t) p (forceP o 0 u + f)) :
    Through (hall o.a t) (dcBid b p) (center u) := by
  obtain ⟨hl, hα⟩ := curb_range ht
  have ftag := R.tagged s.bill.cabin
  intro x hx a _
  refine (R.stiff.slack hl hα (R.tagged l.stock) ⟨pl.met,pl.symm⟩ ftag.1
    ?_ (pl.price.mono pc) ?_ ?_ ?_ (slack_price s) ?_).2 a x hx
  · obtain ⟨_,hu⟩ := R.base (R.latch.center_law.closed l.stock)
    exact ⟨_, fun a x => hu a (0,x)⟩
  · exact fun a _ hx => pl.pin a _ (Shift.hall_anti core hx)
  · have le : (-0.4 : ℝ) ≤ j - 0.18 := by linarith only [R.shift.dawn]
    exact fun a x _ n => mean_empty fun _ => supp _ _ (mt (R.shift.rail_edge le) n)
  · exact fun a x n => mean_empty fun _ => not_ne_iff.mp fun ne =>
      n (R.shift.choke ht (s.bill.supp ne)).1
  · intro a x hx
    have ps := R.soft_price (R.latch.add (R.latch.pay_law.closed l.force) s.bill.cabin)
      (hp x hx) a
    change Price _ (Clock.mean (Kiln.pay o (force o.rig 0 u) a + f a) x) at ps
    rw [Clock.mean_add,l.center_force R.toMint] at ps
    exact ps

variable [Booster] [Axis.Theory] [GraftTheory] [SW.Theory]
    [GenericTheory] [IntegrationTheory]

lemma recover (l : Variation o j u (tremor o 0 u) (force o.rig 0 u))
    (blind : Blind o j f)
    (ht : t ∈ hours b)
    (hp : Through (hall o.a t) p (forceP o 0 u + f))
    (lace : Laced o j (hall o.a t) p u)
    (dc' : Through (hall o.a t) (dcBid b p) (center u)) :
    Through (hall o.a t) (p - dot b) u := by
  have dq : p - dot b + cost o ≤ dcBid b p := by
    unfold dcBid; linarith only [R.dc_loss]
  rw [← add_sub_cancel_right (p - dot b) (cost o)]
  exact fun _ hx => R.recovery (R.gallery ht.1) l blind hp lace hx
    (by linarith only [R.note_loss]) (dc'.weaken dq _ hx)

lemma host (h : Yarn o j u) (held : keep (.host j) u = u)
    (supp : Only (rail o.a (j-0.18)) u)
    (s : Zeal.Slack o j f) (pl : Plumb o j ceiling u g) :
    Profitable o j ceiling f u := by
  intro t ht core p pc hp
  have l := R.variation h
  refine R.recover l ⟨s.bill.cabin,s.core,s.pure⟩ ht hp ?_ (R.gauge l supp s pl ht core pc hp)
  exact R.lace_absent h.cabin held fun hw hr _ hz _ hh _ _ =>
    supp _ _ (R.old hw hr _ hz.1 _ hh)

end Works

/-! ## Smoke and warp -/

variable {Y : Page b} {x : Packet b.page}

namespace Works
variable (R : Works o j)
include R

variable [FourierTheory]

lemma agrees (h : Warp o j Y x) {X} (hx : X ∈ awning o.a j) (a k)
    (hk : o.plan.Has k) : note x a k X = note Y.2 a k X := by
  let g : Packet b.page := fun a => inert (Y.1 a - o.oracle.venue a)
  rw [note_congr (v := g + Y.2) k, note_add, Pi.add_apply]
  · have e : note g a k X = 0 := by
      change fourierCoeffZ (fun _ => (Y.1 a - o.oracle.venue a) X) k = _
      rw [fourierCoeffZ_const _ hk.int, ite_eq_right (R.ne hk)]
    rw [e,zero_add]
  · intro θ
    rw [h.agrees _ _ hx]
    exact add_sub_right_comm _ _ _

variable [ClockTheory] [Booster] [Axis.Theory] [GraftTheory] [SW.Theory]
    [AfterTheory]

lemma smoke (h : Warp o j Y x) : ClearAir o j Y x := by
  intro X hx a θ
  have w := R.shift.awning_wrap hx
  exact (R.visible (R.gallery R.shift.time_left) w.1 (R.shift.wrap_vault w)
    (R.macroForge.clasp h.legal .bare)
    (h.bare _ (R.shift.wrap_fund w)) h.weft.cabin (R.agrees h hx) a θ).mono R.smoke_price

end Works

/-! ## Debt as launch -/

abbrev Recent (o : Office b) (j : ℕ) := Chalet o (late j) (.fresh j)

lemma recent_yarn (hu : Recent o j u) : Yarn o j u :=
  ⟨⟨hu.cabin,hu.met⟩, hu.tt⟩

lemma recent_plank (hu : Recent o j u) : Plank o j u :=
  ⟨hu.cabin,hu.met⟩

namespace Works
variable (R : Works o j)
include R

lemma wave (hu : Recent o j u) : (Room o j).Wave u := by
  have e := (R.bridge.still (R.bridge.floor R.bridge.zero) (recent_plank hu) hu.tt).feedback.seed
  change (Room o j).Wave (u - center u) at e
  rwa [R.fresh_center hu.cabin hu.kin, sub_zero] at e

lemma recent (hu : Yarn o j u) (held : keep (.weak (j+1)) u = u) : Recent o j u := by
  refine ⟨hu.cabin,hu.met,hu.tt,R.latch.keep_of hu.cabin held ?_⟩
  exact fun _ ⟨r,e,h⟩ => ⟨r,e,(Nat.succ.inj h).ge⟩

lemma debt_zero : debt o 0 = 0 := by
  funext a
  unfold debt
  rw [Pi.zero_apply, (R.safe.linearC .wall).map_zero, sub_self]

lemma border : Border b (j-0.13) (Age.α b (j+0.25)) :=
  let h := Age.α_range (R.shift.time (t := j+0.25) (by linarith only) (by linarith only))
  ⟨by linarith only [R.shift.plenty], le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩

lemma choke : {X | Age.Choke o.a j X} ⊆ aperture o.a (j-0.13) (Age.α b (j+0.25)) := by
  intro X hx
  have n := R.shift.choke R.shift.core_hours hx
  have l := (R.shift.hall_mark R.shift.core_hours.1 n.1).pos
  exact ⟨.of_le (by linarith only [l,b.yr.nextScale.Hdiam_pos]),
    R.shift.rail_anti (by linarith only) n.2, Age.Admit.mono hx.2 (by linarith only)⟩

variable [Axis.Theory]

lemma debt_fp (hu : Recent o j u) : FP o j .wall (debt o u) u 0 := by
  have w := R.wave hu
  refine ⟨R.wave_sub w (R.wave_C w), w, R.zero.wave.has, fun a => ?_⟩
  rw [Pi.zero_apply, Clock.osc_zero]
  change _ = debt o u a + (o.rig.dock.ops .wall).C _ - (o.rig.dock.ops .wall).T _
  rw [(R.safe.linearT .wall).map_zero, sub_zero, debt, sub_add_cancel]

open Rotate

lemma match_debt (hu : (Room o j).Wave u) (hf : (Room o j).Wave f)
    {φ U} (turns : o.rig.dock.Turns φ U) {a a'}
    (h : ProfileMatch φ U Eq (u a) (f a')) :
    ProfileMatch φ U Eq (debt o u a) (debt o f a') := by
  have e : (Engine.Shift 0 : Spool b.page → _ → Prop) = Eq :=
    funext fun _ => funext fun _ => by simp [Engine.Shift, eq_comm]
  rw [← e] at h ⊢
  exact AdditiveMatch.sub h (turns.C .wall (R.basic hu _) (R.basic hf _) h)

lemma support_debt (hu : Recent o j u) (supp : Only {X | Age.Choke o.a j X} u) :
    Only (aperture o.a (j-0.13) (Age.α b (j+0.25))) (debt o u) := by
  intro a z hz
  have turns := R.tour.local_turns (R.shift.beyond_closed R.border)
    (R.shift.beyond_upper R.border).wide
  have h := R.match_debt (a := a) (a' := a) (u := 0) R.zero.wave (R.wave hu) turns (by
    rintro θ _ rfl x hx
    rw [Pi.zero_apply, Pi.zero_apply, map_zero, Map.iso_ident, Iso.pos_ident]
    exact supp.mono R.choke _ _ hx)
  rw [R.debt_zero] at h
  simpa only [Map.iso_ident, Iso.pos_ident, Pi.zero_apply, map_zero] using
    h (Eq.refl z.1) (x := z.2) hz

lemma move_debt (hu : Recent o j u) :
    OnBeat b (0,debt o u) :=
  ⟨by intro _ _ _ _; exact show FieldMatch _ _ 0 0 from AdditiveMatch.zero,
    fun _ _ _ h => R.match_debt (R.wave hu) (R.wave hu) (R.tour.turns h.axial) (hu.cabin.move h)⟩

lemma whole_debt (hu : Recent o j u) (r : companion u = u) :
    Whole b (0,debt o u) := by
  refine ⟨fun _ _ _ _ => star_zero _, fun a z m n => ?_⟩
  have h := R.match_debt (a := a) (a' := a) (φ := .real) (R.wave hu) (R.wave hu)
    (R.tour.turns (Dance.refl (b := b) (a := a)).axial) (by
      rintro θ _ rfl x _
      rw [Map.iso_real, Iso.pos_ident, Map.mat_real]
      exact (congrFun (congrFun r a) _).symm)
  have e := h (Eq.refl z.1) (x := z.2) trivial
  rw [Map.iso_real, Iso.pos_ident, Map.mat_real] at e
  exact congrArg (fun x => x m n) e.symm

variable [GraftTheory]

lemma price_debt [RawTheory] (hu : Recent o j u) (hp : Price p u) :
    Price (p - 10^5 * o.oracle.w) (debt o u) := by
  intro a
  have w := R.wave hu
  have c := Assay.price_C R.safe R.sound.solid R.sound.cost R.sound.lambda
    R.sound.valid.lambda (R.backdrop a) (R.sound.valid.patch a)
    ⟨R.fine w a, w.sliced a⟩ (R.width w.has a) (hp a) .wall
  have h := R.sound.valid.pos
  exact ((hp a).mono (by linarith only [h])).sub (c.mono (by linarith only [h]))

variable [Booster] [ClockTheory] [FourierTheory] [SW.Theory]

lemma clean_debt (hu : Recent o j u) : Clean o (debt o u) := by
  intro a k hk w hw z hz x
  have c : w.Clear z (note 0 a k) := R.pure_zero a hk hw hz x
  rw [note_zero] at c
  refine R.clear (R.debt_fp hu) hu.cabin (R.latch.keep_of hu.cabin hu.kin ?_)
    ⟨hk,hw⟩ hz c a
  exact fun _ ⟨r,e,_⟩ => ⟨r,e.symm⟩

lemma interest [RawTheory] [IntegrationTheory] {d : Date b.page}
    (hj : d.val = j) (hu : Yarn o j u) (held : keep (.weak (j+1)) u = u)
    (r : companion u = u) (hp : Price (rent b j (-0.65)) u)
    (supp : Only {X | Age.Choke o.a j X} u) :
    Token o d (0, debt o u) ∧
    (u = 0 → debt o u = 0) ∧
    ∀ p l, CartInt l → Packet.seats (debt o u) p l ≠ 0 →
      channel l.1 ∈ Kin.weak (j+1) := by
  have v := R.recent hu held
  have fb := R.debt_fp v
  refine ⟨?_, fun e => e.symm ▸ R.debt_zero,
    fun _ _ => R.seats fb hu.cabin held⟩
  subst j
  exact
    { cmd :=
        { met := R.zero.met
          symm := R.zero.symm
          wave := fb.seed
          price := ⟨show Price _ (0 : Bass) from .zero,
            (R.price_debt v hp).mono R.interest_price⟩ }
      moving := R.move_debt v
      real := R.whole_debt v r
      clean := R.clean_debt v
      within := ⟨fun _ _ _ => rfl,R.support_debt v supp⟩ }

end Works

/-! ## Fresh purchases -/

abbrev bud (o : Office b) (j : ℕ) (x : Packet b.page) :=
  keep (.fresh j) (tt o x)

abbrev lot (o : Office b) (j : ℕ) := hall o.a (coreTime j)

namespace Works

variable (R : Works o j)
include R

lemma bud_recent (hx : Weft o j x) : Recent o j (bud o j x) :=
  let t := R.latch.tt_law
  let k := R.latch.keep_law (.fresh j)
  let c := t.closed hx.cabin
  { cabin := k.closed c
    met := k.met c (t.met hx.cabin hx.met)
    tt := by rw [bud, R.latch.tt_keep c, R.latch.tt_tt hx.cabin]
    kin := R.latch.keep_keep c _ }

lemma recent_off (h : Recent o j u) : Recent o j (off o u) where
  cabin := R.latch.off_law.closed h.cabin
  met := R.latch.off_law.met h.cabin h.met
  tt := by rw [R.latch.tt_off h.cabin,h.tt]
  kin := by rw [← R.latch.off_keep h.cabin,h.kin]

lemma recent_sub (h : Recent o j u) (g : Recent o j x) : Recent o j (u - x) := by
  have c := R.latch.sub h.cabin g.cabin
  have held : keep (.fresh j) (u-x) = u-x := by
    rw [(linear_keep _).map_sub, h.kin, g.kin]
  have t : tt o (u-x) = u-x := by rw [(linear_tt o).map_sub,h.tt,g.tt]
  refine ⟨c,R.latch.met_tt c t (R.latch.keep_out c held ?_),t,held⟩
  rw [Set.disjoint_left]
  rintro _ ⟨r,rfl,-⟩ t
  cases t

lemma booth : Gallery o j (lot o j) := R.gallery R.shift.core_hours.1

section

variable [ClockTheory] [FourierTheory] [Booster] [Axis.Theory]
    [GraftTheory] [SW.Theory] [GenericTheory] [IntegrationTheory]

lemma profit (h : Recent o j u) (lace : Laced o j (lot o j) p u) :
    Profitable o j p 0 u := by
  intro t ht core q qp hp
  refine R.recover (R.variation (recent_yarn h)) R.blind_zero ht hp
    (lace.weaken qp (Shift.hall_anti core)) ?_
  rw [R.fresh_center h.cabin h.kin]
  exact .zero

end

variable [ClockTheory] [FourierTheory] [Axis.Theory]
    [GraftTheory] [SW.Theory] [GenericTheory] [IntegrationTheory]

lemma release (g : Floorboard o j u) (held : keep (.host j) u = u)
    (s : Recent o j f) (clean : Clean o f) {v}
    (h : Ripcord o j u f v) :
    Knotted o j (lot o j) v f ∧
    Agrees (span o.a j (coreTime j)) (forceP o u v) 0 := by
  have p := recent_plank h.fresh
  have still := R.bridge.still g p h.fresh.tt
  have hp := R.bridge.raw.cabinL g p
  have fb : FP o j .full f (tremor o u v) (force o.rig u v) := by
    refine ⟨R.wave s,still.feedback.wave,hp.has,fun a => ?_⟩
    change _ = _ + o.rig.dock.trim .full _ - o.rig.dock.trim .full _
    rw [R.safe.trim_full,R.safe.trim_full]
    exact h.free a
  obtain ⟨k,z⟩ := R.premiere_knot R.booth fb still.plank.cabin hp still.tt
    (fun hw _ hz a => clean a hw.has hw.window hz.1 (Shift.hall_fund R.shift.core_hours.1 hz.2))
    ((R.bridge.parity g held).newL p h.fresh.kin)
  exact ⟨k, fun _ _ hz => z _ hz.1 _ _⟩

variable [AfterTheory] [Booster]

/-- Through fresh ray windows in the lot, compare the launches in the
warp with the reserve and debt. -/
lemma tie_diff (h : Warp o j Y x) (s : Recent o j f) {v d}
    (k : Knotted o j (lot o j) v f)
    (r : Recent o j d)
    (diff : Recent o j (bud o j x - v - d))
    (pt : Prints o j Y (f + debt o d)) :
    Laced o j (lot o j) (rent b j 0.25) (bud o j x - v - d) := by
  have fb := R.clasp h.legal .bare
  have fd := R.debt_fp r
  refine fun {_ _} w => Laced.weaken (R.splice R.booth fb ?_ k (R.debt_knot R.booth fd)
    ?_ h.weft.cabin ?_ diff.cabin diff.kin) R.fine_price (fun _ => id) w
  · exact (h.bare.restrict (Shift.hall_fund R.shift.core_hours.1)).weaken dry_step
  · obtain ⟨_,hp,l,e⟩ := pt
    exact margin ((R.lifts fb.seed.has).sub
      ((R.lifts s.cabin.has).add (R.lifts fd.seed.has))) hp l e
  · intro _ _ hw hr z hz a
    exact R.agrees h (R.shift.core_awning ⟨hz.2,R.fresh hw hr _ hz.1⟩) a _ hw.has

variable [RawTheory]

omit [AfterTheory] in
lemma split {v d z} (q : Recent o j (z - v)) (s : Recent o j d)
    (v0 : off o v = 0) (ed : off o d = d)
    (pd : Price (b.pay j (Rung.order - 1 + 0.37)) d)
    (lace : Laced o j (lot o j) (rent b j 0.25) (z - v - d)) :
    Profitable o j (b.pay j 3) 0 (z - v) ∧
    Profitable o j (rent b j 0.25) 0 (off o z - d) := by
  constructor
  · apply R.profit q
    rw [← sub_add_cancel (z-v) d]
    apply Laced.add
    · exact lace.weaken coarse_fine (fun _ => id)
    · exact Laced.weaken (R.debt_lace R.booth (R.debt_fp s) (R.price_debt s pd))
        R.coarse_price (fun _ => id)
  · rw [show off o z - d = off o (z - v - d) by
      rw [(linear_off o).map_sub,(linear_off o).map_sub,v0,ed,sub_zero]]
    have r := R.recent_sub q s
    exact R.profit (R.recent_off r) (R.lace_off r.cabin lace)

lemma spine : Spine o j where
  interest hj := R.interest hj
  smoke := R.smoke
  host := R.host
  fresh {u s esc Y x} g h := by
    intro hp d f z clean pt
    have launch := R.appraisal.launch g
    have base := R.bridge.floor g.inc
    have held : keep (.host j) u = u := (R.bridge.cap g.inc).kin
    have spark : Recent o j f := R.bridge.seed launch.spark_contract fun _ => launch.spark_fresh
    have rip : Ripcord o j u f hp := R.bridge.release base held spark
    obtain ⟨k,r⟩ := R.release base held spark clean rip
    have q := R.recent_sub (R.bud_recent h.weft) rip.fresh
    refine ⟨r, R.split q launch.debt launch.hp_off launch.debt_off launch.debt_price ?_⟩
    exact R.tie_diff h spark k launch.debt (R.recent_sub q launch.debt) pt

end Works
end Corset
end

/-!
## Assembly of Spine for a certified office
-/

section

open Corset ZoomCalc Place Engine Engine.Kiln Elastic Elastic.Symbol G.Head Raw Axis
open scoped Engine.ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Charter]
variable [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
variable [Geo.Camera] [G.Bank] [Calder] [World] [Archery]
variable [Wire] [LabTheory] [ClaspTheory] [KilnLaw] [Arcadia]
variable [FourierTheory] [IntegrationTheory]

private lemma works [Zoom] {i : G.Issue} {z : Slip} {o : Office (volume i)} {j : ℕ}
    (h : Badge i z o) (S : Shift o.a j) : Works o j := by
  let b := volume i
  have pkg := h.honest.package
  have ve : (late j).Valid b := Age.wage_valid S.pos S.bound _
  have r : Running b (late j) := ⟨ve, fun h => by cases h⟩
  have st := h.station r
  have cal := (ve.showing (f_pos b) o.toJar).sound
  have f := st.wall.forge
  have d : Display o j := {
    toForge := f
    latch := h.honest.clasp.latch ve rfl
    calendar := cal
    sleet := h.honest.sleet
    auth := pkg.authentic
    eh_seam := by
      intro k w hw he
      have r := pkg.coupled.runsE he
      exact ⟨r.has.mp hw.has, r.windows ▸ hw.window, r.buzz⟩
    extra := fun hy => (pkg.coupled.extra.mp hy).2.1
    wide := by
      intro k w t hw ht wide
      refine pkg.equipped.wide (fun x hx _ hy =>
        S.hall_wide ht x hx (disc_anti ?_ hy)) wide k hw.has w hw.window
      exact S.radius_bound.trans (mul_le_mul_of_nonneg_right (by norm_num) (d_pos b).le)
    taper := fun hw _ hz hx => (st.clean_zero 0 hw.has hw.window hz hx).taper
    locate := fun ha en p => by
      have geo := pkg.authentic.lens.geometry
      obtain ⟨_, p', -⟩ := geo.seating.center en.lit en.slot.window
      have l := pkg.guide.locator geo
      exact l.single (l.anchor ha).1 (l.anchor ⟨ha.1, _, cal, _, _, en⟩).1
        p.stalls.1 p'.stalls.1 (p.screen.trans p'.screen.symm) }
  exact
    { toCorridor := d.corridor S
      shift := S
      stiff := h.stiff r
      tour := (h.yard.wall r).tour
      bridge := h.honest.span.bridge S.pos S.bound
      appraisal := h.honest.appraisal
      macroForge := st.mac
      zero := st.zero
      pure_zero := st.clean_zero
      base := h.honest.bd ve
      low := by
        rw [pkg.guide.legacy.width]
        change Campaign.width i.y ≤ i.y.f * i.y.page.v 222
        eprice [i.y.pos] }

public theorem makeSpineTheory
    [ClockTheory] [Axis.Theory] [GraftTheory] [SW.Theory]
    [GenericTheory] [AfterTheory] [Booster] [RawTheory] :
    SpineTheory where
  spine h S := (works h S).spine

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Band.Step.makeSpineTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
