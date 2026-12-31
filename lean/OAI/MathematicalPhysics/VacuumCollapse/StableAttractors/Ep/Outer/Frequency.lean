module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineBandTaylor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineLawAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorRough
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Model
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthOuterInput
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cushion

/-!
# Frequency-level considerations

For metrics on the working cylinder close in powers to nominal.
Use EInvert in cost-paying form: a band input to the reduced or C
equation improves if its residual does. A first consequence is that
if a metric solves to some precision, its gauge constraint does too.
This is used already in EEngine. For Outer we will need a second,
qualitative consequence (prefix kernel exclusion).

* `Near`, `Change`: costs of the metric, its jet and both
  linear operators, also under change of metric.
* `Near.absorb`, `Near.constraint`: absorption and the early
  constraint estimate.
* `Base`, `exists_base`: smoothing the approximate metric.
* `past_kernel`: macro-past criterion of Part V implies kernel
  exclusion on whole prefixes. The key final-batch step
  (`through_batch`) uses cutoffs for both trial and exponential
  weight handling; the reading memory is helpful here.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

noncomputable section
open scoped Price
set_option autoImplicit false
open scoped Accelerate FastAdditive SpaceMemo SpaceCache

section
open scoped Epoch
open ER ER.Inp Set Filter Topology JetEst

/-! ## Setup and full jets -/

private theorem forall_job {P : [Epoch] → Job → Prop}
    (h : ∀ e, Usually (P e)) : Usually (∀ e, P e) :=
  ((h .red).and (h .c)).mono fun a => by
    rintro (_|_)
    · exact a.1
    · exact a.2

theorem coef_rate : Usually (∀ e, Rate (coef e)) :=
  forall_job fun e => rate (coef_vreg e)

theorem link_rate : Usually (∀ e, Rate (link e)) :=
  forall_job fun e => rate (link_vreg e)

theorem receive_rate : Usually (∀ e, Rate (receive e)) :=
  forall_job fun e => rate (receive_vreg e)

-- Usual work geometry, law and rough estimates;
-- costed regular expressions for both jobs.

epoch_bundle Desk where
  rims := Ep.rims
  patch := station_safePatch
  nom := Fill.nominal
  tuned := tunedFIR
  kit := lawKit
  roughRed := Ep.roughRed
  roughC := Ep.roughC
  F := rate vreg_localF
  C := rate vreg_localC
  coef := coef_rate
  link := link_rate
  receive := receive_rate
  undo := rate vreg_unaccelForm
  corrL := rate vreg_bForm
  divL := rate vreg_divForm

/-- Width in use. -/
def Width (s : ℋ ℝ) : Prop := Ev (s ∈ Icc 20 25)

theorem width20 : Width 20 := Ev.all ⟨le_rfl, by norm_num⟩
theorem width25 : Width 25 := Ev.all ⟨by norm_num, le_rfl⟩

variable {s : ℋ ℝ}

theorem Width.level (hs : Width s) : Ev (s ∈ levels) :=
  Ev.mono hs fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩

variable [Epoch]

/-- A full metric near nominal. -/
structure Near (s : ℋ ℝ) (g : ℋ TenF) : Prop where
  width : Width s
  band : (workV s).Band 0 1 (-0.1*b) (g - gStar)

variable [Desk]

theorem laws : Ev Laws := by
  evt [Desk.tuned.now, Desk.tuned.ia.exact, Desk.tuned.ic.exact] with h hia hic
  refine ⟨h, hia, hic, ?_⟩
  rintro _ ⟨m, x, hx, rfl⟩
  have he := Desk.tuned.station.patch_periodic
  rw [tick_z]
  exact (Function.Periodic.zsmul he m x).mpr (interior_subset hx.1)

theorem Width.props (hs : Width s) : ∃ C : ℝ, 1 ≤ C ∧ Ev (WorkProps C s) := by
  obtain ⟨C, h⟩ := Desk.rims.point
  exact ⟨C, Ev.const_iff.mp (h.mono fun h => h.one_le),
    (h.and hs.level).mono fun h => h.1.work _ h.2⟩

theorem Width.tube (hs : Width s) : Ev (work s ⊆ Cyl.tube 1) := by
  obtain ⟨_, _, h⟩ := hs.props
  exact h.mono fun h _ hx => le_trans (h.small hx) (by norm_num : (0.3 : ℝ) ≤ 1)

theorem Width.read_in (hs : Width s) : Ev (readPatch ⊆ interior (work s)) := by
  obtain ⟨_, h1, h⟩ := hs.props
  evt [h, Desk.patch, Desk.rims.deltaPos] with h hp hd
  exact fun x hx => h.inside x (hp.inside x hx).2.1.le
    (Metric.mem_closedBall_self (div_nonneg hd.le (zero_le_one.trans h1)))

theorem Width.read (hs : Width s) : Ev (readPatch ⊆ work s) :=
  hs.read_in.mono fun h => h.trans interior_subset

theorem Width.big (hs : Width s) : (workV 20).Sub (workV s) :=
  Desk.rims.work_sub_ev (Ev.mono hs fun h => h.1)

theorem Width.small (hs : Width s) : (workV s).Sub (workV 25) :=
  Desk.rims.work_sub_ev (Ev.mono hs fun h => h.2)

theorem Width.reg (hs : Width s) {x} : (workV s).Reg x :=
  Desk.rims.work_reg hs.level

omit [Desk] in
theorem Near.restrict {s' : ℋ ℝ} {g} (h : Near s g)
    (hw : Width s') (hs : (workV s').Sub (workV s)) : Near s' g :=
  ⟨hw, h.band.restrict hs⟩

theorem Near.inner {g} (h : Near s g) : Near 20 g :=
  h.restrict width20 h.width.big

/-! ### The full jet on these metrics -/

theorem star_cv (x : ℋ (X 4)) : ∃ a, Cv (gStar x) a ∧ Temporal (unpack a) :=
  Fill.shelf_cv Desk.nom.actual.temporal Desk.nom.actual.size x

variable [Ladder]

theorem star_band : (workV s).Band 2 1 inLoss gStar := by
  apply (Desk.nom.band.restrict View.of_sub_all).mono <;> price only

theorem star_ready (hs : Width s) : Ready (work s) 0 1 (inn gStar) :=
  ⟨hs.reg, star_band.input
    (((Desk.tuned.data.restrict (View.of_sub hs.tube)).widen zero_le_one).grow inLoss_pos.le),
    fun x _ => star_cv x⟩

namespace Near

variable {g g' : ℋ TenF}

omit [Ladder] [Desk] in
theorem star (hs : Width s) : Near s gStar :=
  ⟨hs, View.Band.zero.congr (Ev.all (sub_self _).symm)⟩

omit [Ladder] [Desk] in
theorem change (h : Near s g) (hd : (workV s).Null (g' - g)) : Near s g' :=
  ⟨h.width, (hd.band.add h.band).congr (Ev.all (funext fun _ => sub_add_sub_cancel ..))⟩

theorem of_close (hs : Width s) (hc : (workV s).Cap 1 g)
    (hd : (workV s).Bd (-0.1*b) (g - gStar)) : Near s g :=
  ⟨hs, hs.reg.renew_bd (hc.sub star_band.cap) hd⟩

theorem cap (h : Near s g) : (workV s).Cap 1 g :=
  (h.band.cap.add star_band.cap).congr (Ev.all (funext fun _ => sub_add_cancel ..))

theorem reg (h : Near s g) (n : ℕ) : Ev (COn n g (work s)) :=
  Ev.forall_imp.mpr fun x hx => h.cap.uc x hx n le_top

theorem kit_pre (h : Near s g) : (workV 20).Band 0 1.01 (-10) (g - gStar) :=
  h.inner.band.mono le_rfl (by norm_num) (by price only)

theorem data (h : Near s g) :
    (workV s).Band 0 0 (-0.1*b + 3) ((law.freeze g).data - frozenStar.data) :=
  (Desk.kit.arc.data (h.inner.band.widen (by norm_num)) (by price only)).restrict
    (h.width.small.trans (Desk.rims.work_sub (by norm_num)))

theorem data_null (h : Near s g) (h' : Near s g') (hd : (workV s).Null (g - g')) :
    (workV s).Null ((law.freeze g).data - (law.freeze g').data) := by
  obtain ⟨ha, hf⟩ := Desk.kit.arc.freeze h.kit_pre h'.kit_pre
    (hd.restrict (View.of_sub h.width.read))
  let q : ℋ (TenF → Frozen) := law.freeze
  have hl : (View.all K (X 4)).Null ((q g).lam - (q g').lam) := by
    refine View.Null.zero.congr ?_
    evt [Desk.tuned.now] with ht
    dsimp only [q]
    rw [ht.freeze_lam, ht.freeze_lam, sub_self]
    rfl
  let p : ℋ Frozen := ⟨(q g).a - (q g').a, (q g).lam - (q g').lam, (q g).f - (q g').f⟩
  refine ((View.Null.data (s := p) ha hl hf).restrict View.of_sub_all).germ fun x hx => ?_
  evt [Desk.tuned.now, h.width.tube, hx] with ht htube hx
  exact Frozen.data_sub ((ht.a_reg g _ (htube hx)).lower le_top)
    ((ht.a_reg g' _ (htube hx)).lower le_top)

theorem jet_germ (h : Near s g) (h' : Near s g') (x : ℋ (X 4)) (hx : (workV s).has x) :
    Ev (withData (g - g') ((law.freeze g).data - (law.freeze g').data)
      =ᶠ[𝓝 x] inn g - inn g') := by
  evt [h.cap.uc x hx 2 le_top, h'.cap.uc x hx 2 le_top] with hg hg'
  exact withData_sub hg hg' _ _

theorem jet (h : Near s g) :
    (workV s).Band 0 1 (-0.1*b + 3) (inn g - inn gStar) :=
  (((h.band.trade 2).grow (by price only)).withData (h.data.widen zero_le_one)).germ
    (h.jet_germ (star h.width))

theorem jet_null (h : Near s g) (h' : Near s g') (hd : (workV s).Null (g - g')) :
    (workV s).Null (inn g - inn g') :=
  (hd.withData (h.data_null h' hd)).germ (h.jet_germ h')

theorem ready (h : Near s g) : Ready (work s) 0 1 (inn g) :=
  (star_ready h.width).step h.jet (by price only)

theorem cv (h : Near s g) (x : ℋ (X 4)) (hx : Ev (x ∈ work s)) :
    ∃ a, Cv (g x) a ∧ Temporal (unpack a) :=
  h.ready.cv x hx

theorem temp (h : Near s g) : Ev (∀ x ∈ work s, Temp g x) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨_, hc, ht⟩ := h.cv x hx
  exact hc.ev (temporal_eventually ht)

theorem spot (h : Near s g) (n : ℕ) : Ev (∀ x ∈ work s, Spot n g x) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  evt [h.temp, hx, h.ready.band.uc x hx n le_top] with ht hx hr
  exact ⟨ht _ hx, hr⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Inp ℝ → E}

theorem cost (h : Near s g) (hf : Rate f) :
    (workV s).Band 0 1 1 (f ∘ inn g) :=
  (hf.band h.ready).grow (by price only)

theorem cost_null (h : Near s g) (h' : Near s g') (hd : (workV s).Null (g - g')) (hf : Rate f) :
    (workV s).Null (f ∘ inn g - f ∘ inn g') :=
  (View.null_iff_band 0 1).mpr fun c =>
    (hf.diff (b := min 0 c - 1) h'.ready (h.jet_null h' hd).band (by price only)).grow (by price only)

theorem cost_F (h : Near s g) :
    (workV s).Band 0 1 1 (law.F g) := h.cost Desk.F

theorem cost_C (h : Near s g) :
    (workV s).Band 0 1 1 (law.C g) := h.cost Desk.C

end Near

/-- A pair with small change in coefficients. -/
structure Change (s : ℋ ℝ) (y : ℝ) (g g' : ℋ TenF) : Prop where
  fst : Near s g
  snd : Near s g'
  diff : (workV s).Band 0 1 y (inn g - inn g')
  small : y < 0

variable {g g' : ℋ TenF} {y : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Near.change_star (h : Near s g) : Change s (-0.1*b + 3) g gStar :=
  ⟨h, .star h.width, h.jet, by price only⟩

theorem Near.change_null (h : Near s g) (h' : Near s g')
    (hd : (workV s).Null (g - g')) (hy : y < 0) : Change s y g g' :=
  ⟨h, h', (h.jet_null h' hd).band, hy⟩

theorem Change.cost (h : Change s y g g') {f : Inp ℝ → E} (hf : Rate f) :
    (workV s).Band 0 1 (y + 1) (f ∘ inn g - f ∘ inn g') :=
  (hf.diff h.snd.ready h.diff h.small).grow (by price only)

/-! ## Estimates on views -/

abbrev Test := View K (X 4)

/-- Domain and sampling conditions; can include a weight. -/
structure Area (s : ℋ ℝ) (d : Test) : Prop where
  sub : d.bare.Sub (workV s)
  samples : d.Access d (stencil Δ readPatch) -- defeq `Samples Δ readPatch d d`

variable {d D : Test}

section
omit [Ladder]

omit [Desk] in
private theorem stencil_time : Ev (∀ x, ∀ y ∈ stencil Δ readPatch x, y 0 ≤ x 0) :=
  Ev.all fun _ _ h => h.2.2

theorem Width.access (hs : Width s) (s' : ℋ ℝ) :
    (workV s').Access (workV s) (stencil Δ readPatch) :=
  View.of_access (hs.read.mono fun h _ _ _ hy => h hy.1)

theorem Width.area (hs : Width s) : Area s (workV s) :=
  ⟨.refl, hs.access s⟩

theorem samples20 (s : ℋ ℝ) (t : ℋ ℝ) :
    Samples Δ readPatch ((workV s).through t) ((workV 20).through t) :=
  (width20.access s).through stencil_time t

omit [Desk]

theorem Area.through (h : Area s d) (t : ℋ ℝ) : Area s (d.through t) :=
  ⟨View.restrict_sub.bare.trans h.sub, h.samples.through stencil_time t⟩

theorem Area.past (h : Area s d) : Area s d.past :=
  ⟨View.restrict_sub.bare.trans h.sub, h.samples.past stencil_time⟩

theorem Area.growth (h : Area s d) {γ : ℋ ℝ} (hγ : Ev (0 ≤ γ)) :
    Area s (d.growth γ) :=
  ⟨h.sub, h.samples.growth stencil_time hγ⟩

theorem Area.enlarge (h : Area s d) {s'} (hs : (workV s).Sub (workV s')) : Area s' d :=
  ⟨h.sub.trans hs, h.samples⟩

end

variable {e : Job} {u : ℋ e.Field} {x c : ℝ}

/-! ### FIR tail -/

section
omit [Epoch] [Desk] [Ladder]
variable {f : ℋ (Field E)}

theorem band_low (hx : 0 ≤ x) (hf : d.Band 0 x c f) :
    d.Band 0 x (c+x) (low f) :=
  (hf.grow (by price only [hx])).prod (View.Band.pi fun i => (hf.pd i).grow (by price only [hx]))

theorem slow_low (hf : d.Band 0 0 c f) : d.Band 0 0 c (low f) := by
  simpa only [add_zero] using band_low le_rfl hf

theorem band_high (hx : 0 ≤ x) (hf : d.Band 0 x c f) :
    d.Band 0 x (c+2*x) (high f) :=
  View.Band.pi fun i => View.Band.pi fun j =>
    ((hf.pd j).pd i.succ).grow (by price only [hx])

end

omit [Ladder] in
theorem cost_aux (hs : Samples Δ readPatch d D) (hu : D.Low 0 c (low u)) :
    d.Band 0 0 c (auxRead e u) :=
  slow_low (Desk.tuned.ia.band hs (hu.fst.map (send e)).bd)

namespace Near
variable (h : Near s g)
include h

theorem cost_linked (hd : Area s d) (hu : d.Low 0 c (low u)) :
    d.Low 0 (1+c) (linked e g u) :=
  (hu.prod (cost_aux hd.samples hu).low).apply
    ((h.cost (Desk.link e)).low.restrict hd.sub)

theorem cost_signal (hd : Area s D) (hs : Samples Δ readPatch d D)
    (hu : D.Low 0 c (low u)) :
    d.Band 0 0 (1+c) (signal e g u) :=
  ((cost_aux hs hu).grow (by price only)).prod
    (slow_low (Desk.tuned.ic.band hs (h.cost_linked hd hu).bd))

/-- Smoothing by the readings: tail has cap-1 band estimate
even on low-regularity trials. d is the output test; D suffices to
pay for the trial (through first derivatives, with their regularity).
Useful with D supported in W (work 20) but d through collar. -/
theorem cost_tail (hs : d.bare.Sub (workV s)) (hd : Area s D)
    (hsamp : Samples Δ readPatch d D) (hu : D.Low 0 c (low u)) :
    d.Band 0 1 (c+2) (tail e g u) :=
  (((h.cost_signal hd hsamp hu).widen zero_le_one).apply
    ((h.cost (Desk.receive e)).restrict hs)).grow (by price only)

theorem tail_null (hs : d.bare.Sub (workV s)) (hd : Area s D)
    (hsamp : Samples Δ readPatch d D) (hu : ∀ c, D.Low 0 c (low u)) :
    d.Null (tail e g u) :=
  (View.null_iff_band 0 1).mpr fun c => (h.cost_tail hs hd hsamp (hu (c-2))).grow (by price only)

end Near

namespace Change
variable (h : Change s y g g') (hd : Area s d) (hu : d.Low 0 c (low u))
include h hd hu

theorem cost_linked :
    d.Low 0 (y+1+c) (linked e g u - linked e g' u) :=
  (hu.prod (cost_aux hd.samples hu).low).apply
    ((h.cost (Desk.link e)).low.restrict hd.sub)

theorem cost_signal :
    d.Band 0 0 (y+1+c) (signal e g u - signal e g' u) := by
  have hic := Desk.tuned.ic.band_sub hd.samples
    (fun x hx => ((h.fst.cost_linked hd hu).uc x hx 0 le_rfl).mono fun a => a.continuousAt)
    (fun x hx => ((h.snd.cost_linked hd hu).uc x hx 0 le_rfl).mono fun a => a.continuousAt)
    (h.cost_linked hd hu).bd
  refine (View.Band.zero.prod (slow_low hic)).congr ?_
  evt [laws] with hs
  funext x
  simp only [Pi.sub_apply, signal, Prod.mk_sub_mk, sub_self, low_cd_sub
    (hs.ic_fir.cd _) (hs.ic_fir.cd _)]

theorem cost_tail : d.Band 0 1 (y+c+2) (tail e g u - tail e g' u) := by
  have a := ((h.fst.cost_signal hd hd.samples hu).widen zero_le_one).apply
    ((h.cost (Desk.receive e)).restrict hd.sub)
  have b := ((h.cost_signal hd hu).widen zero_le_one).apply
    ((h.snd.cost (Desk.receive e)).restrict hd.sub)
  refine ((a.add_max b).grow (by price only)).congr ?_
  evt []
  funext x
  simp only [Pi.sub_apply, Function.comp_apply, sub_apply, map_sub,
    sub_add_sub_cancel]
  rfl

end Change

theorem Near.change_tail_null (h : Near s g) (h' : Near s g')
    (hn : (workV s).Null (g - g')) (hd : Area s d) (hu : d.Low 0 c (low u)) :
    d.Null (tail e g u - tail e g' u) :=
  (View.null_iff_band 0 1).mpr fun q =>
    ((h.change_null (y := min (-1) (q-c-2)) h' hn (by price only)).cost_tail hd hu).grow (by price only)

/-! ### Full operator -/

omit [Epoch] [Desk] [Ladder] in
private theorem cost_acc {A : ℋ (Wave.LinearEq e.I)} (hx : 0 ≤ x)
    (hA : d.bare.Band 0 x y A) (hu : d.Band 0 x c u) :
    d.Band 0 x (y+(c+2*x)) (accelField A u) := by
  have hi := (band_high hx hu).apply (hA.fst.map (topL _))
  have lo := (band_low hx hu).apply (hA.map (lowerL _))
  exact (hi.add (lo.grow (by price only [hx]))).congr (Ev.all (accel_eq ..).symm)

theorem Near.cost_op (h : Near s g) (hd : Area s d) (hx : 1 ≤ x) (hu : d.Band 0 x c u) :
    d.Band 0 x (c+3*x) (op e g u) := by
  have hx' := zero_le_one.trans hx
  have ac := cost_acc hx' (((h.cost (Desk.coef e)).widen hx).restrict hd.sub) hu
  have tl := (h.cost_tail hd.sub hd hd.samples (band_low hx' hu).low).widen hx
  exact ((((hu.pd 0).pd 0).sub_max ac).add_max tl).grow (by price only [hx])

theorem Near.op_cap (h : Near s g) (hd : Area s d) (hx : 1 ≤ x) (hu : d.Cap x u) :
    d.Cap x (op e g u) :=
  hu.elim fun _ a => (h.cost_op hd hx a).cap

theorem Near.op_null (h : Near s g) (hd : Area s d) (hu : d.Null u) :
    d.Null (op e g u) :=
  (View.null_iff_band 0 1).mpr fun q =>
    (h.cost_op hd le_rfl (hu.band (b := q-3))).grow (by price only)

/-- Cost of changing the operator on a band input. -/
theorem Change.cost_op (h : Change s y g g') (hd : Area s d) (hx : 1 ≤ x)
    (hu : d.Band 0 x c u) :
    d.Band 0 x (c+y+3*x) (op e g u - op e g' u) := by
  have hx' := zero_le_one.trans hx
  have ac : d.Band 0 x _ (accelField (coefAt e g - coefAt e g') u) :=
    cost_acc hx' (((h.cost (Desk.coef e)).widen hx).restrict hd.sub) hu
  have tl := (h.cost_tail hd (band_low hx' hu).low).widen hx
  exact ((ac.neg.add_max tl).grow (by price only [hx])).congr (Ev.all (op_change ..).symm)

theorem Near.change_op_null (h : Near s g) (h' : Near s g')
    (hn : (workV s).Null (g - g')) (hd : Area s d) (hx : 1 ≤ x) (hu : d.Cap x u) :
    d.Null (op e g u - op e g' u) := by
  obtain ⟨c, hu⟩ := hu
  refine (View.null_iff_band 0 x).mpr fun q => ?_
  exact ((h.change_null (y := min (-1) (q-c-3*x)) h' hn (by price only)).cost_op hd hx hu).grow
    (by price only)

theorem Near.target (h : Near s g) (hd : Area s d) (hu : d.Cap x u)
    (p : ℋ (X 4)) (hp : d.has p) :
    Ev (Outer.target e g u =ᶠ[𝓝 p] op e g u) := by
  have hm : Ev (p ∈ work s) := (hd.sub p hp).1
  evt [laws, hm, h.temp, h.width.read, h.reg 1, hu.uc p hp 2 le_top] with hs hm ht hr hg hu
  exact target_germ (ht _ hm) (fun x hx => ht _ (hr hx)) (hg _ hm).continuousAt hu

/-! ### Absorb the small change by the rough estimate -/

omit [Epoch] [Desk] [Ladder] in
private theorem improve {P : ℝ → Prop} (hm : Monotone P) (h : ∃ c, P c)
    (step : ∀ q ≥ y, P (q+1) → P q) : P y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (c-y)
  have hstart : P (y+n) := hm (by linarith : c ≤ y+n) hc
  clear hn
  induction n with
  | zero => simpa using hstart
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc] at hstart
    exact ih (step (y+n) (by simp) hstart)

/-- Past prefix with exponential allowance. -/
def early (γ : ℝ) (t : ℋ ℝ) : Test :=
  ((workV 20).growth γ).through t

def rangeCap (x : ℝ) : Prop :=
  1 ≤ x ∧ x ≤ Epoch.big 600000

def Usable (e : Job) (γ : ℝ) :=
  0 ≤ γ ∧ RoughEstimate γ (target e gStar)

omit [Ladder] in
theorem usable_c : Usable .c 0 :=
  ⟨le_rfl, Desk.roughC _ ⟨Ev.all le_rfl, 0, Ev.all le_rfl⟩⟩

omit [Ladder] in
theorem usable_red : ∃ γ, Usable .red γ := by
  obtain ⟨A, h⟩ := Desk.roughRed
  exact ⟨max 0 A, le_max_left .., h _ ⟨Ev.all (le_max_left ..), _, Ev.all le_rfl⟩
    (Ev.all (le_max_right ..))⟩

variable {γ : ℝ} {t : ℋ ℝ}

omit [Ladder] in
theorem early_reg : (early γ t).Reg x :=
  (Desk.rims.work_through_reg width20.level t).growth_const γ

/-- Rough estimate with a value-only residual and the changed metric. -/
theorem Near.absorb (h : Near 20 g) (hγ : Usable e γ) (hx : rangeCap x)
    (hu : (early γ t).Cap x u) (hf : (early γ t).Bd c (op e g u)) :
    (early γ t).Band 0 x (c+0.002*b) u := by
  obtain ⟨hx, hx'⟩ := hx
  have hd : Area 20 (early γ t) := (width20.area.growth (Ev.all hγ.1)).through t
  have hf := early_reg.renew_bd (h.op_cap hd hx hu) hf
  refine improve (P := fun q => (early γ t).Band 0 x q u) (fun _ _ h a => a.grow h) hu ?_
  intro q hy hq
  have hsub := h.change_star.cost_op hd hx hq
  have hs := Near.star width20
  have ht : (early γ t).Band 0 x (q-0.002*b) (op e gStar u) :=
    ((hf.sub_max hsub).grow (by price only [hy, hx'])).congr
      (Ev.all (funext fun _ => sub_sub_cancel ..))
  have ht' := ht.germ (g := Outer.target e gStar u)
    (fun p hp => (hs.target hd hu p hp).mono fun h => h.symm)
  have hu' := hγ.2 t ⟨by price only [hx], hx'⟩ hu (ht'.trade 100)
  refine hu'.mono (by decide) le_rfl ?_
  rw [Nat.sub_zero, Nat.cast_ofNat]
  price only [hx, hx']

theorem Near.absorb_null (h : Near 20 g) (hγ : Usable e γ) (hx : rangeCap x)
    (hu : (early γ t).Cap x u) (hf : (early γ t).Null (op e g u)) :
    (early γ t).Null u :=
  (View.null_iff_band 0 x).mpr fun q =>
    (h.absorb hγ hx hu (hf.bd (q-0.002*b))).grow (by price only)

omit [Desk] [Ladder] in
theorem early_zero : early 0 t = (workV 20).through t := by
  simp only [early, View.growth, View.weigh, zero_mul, Real.exp_zero]
  rfl

theorem Near.absorb_c (h : Near 20 g) {u : ℋ Job.c.Field} (hu : (workV 20).Cap 1 u)
    (hf : (workV 20).Bd c (op .c g u)) :
    (workV 20).Band 0 1 (c+0.002*b) u := by
  have a (t : ℋ ℝ) : ((workV 20).through t).Band 0 1 (c+0.002*b) u := by
    have A := h.absorb (u := u) (c := c) (t := t) usable_c ⟨le_rfl, by price only⟩
    rw [early_zero] at A
    exact A (hu.restrict View.restrict_sub) (hf.restrict View.restrict_sub)
  exact fun n p hp => a (p 0) n p ⟨hp, Ev.all le_rfl⟩

/-! ### The constraint estimate -/

theorem Near.stress_band (h : Near s g) (hf : (workV s).Bd c (law.F g)) :
    (workV s).Band 0 1 (1+c) (law.stress g) := by
  have hf := h.width.reg.renew_bd h.cost_F.cap hf
  refine (hf.apply (h.cost Desk.undo)).germ fun p hp => ?_
  change Ev (p ∈ work s) at hp
  evt [hp, h.temp, h.reg 0] with hp ht hg
  exact ((hg _ hp).continuousAt.eventually (temporal_eventually (ht _ hp))).mono
    fun _ hy => (substance hy).symm

theorem Near.propagation (h : Near s g) :
    Ev (∀ x ∈ work s, op .c g (law.C g) x = -(inn g x).divForm (low (law.stress g) x)) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  have ht := h.target (e := .c) h.width.area h.cost_C.cap x hx
  evt [laws, hx, h.temp, h.reg 3, h.width.tube, ht] with hs hx ht hg htube he
  exact he.self_of_nhds.symm.trans (propagate (htube hx) (ht _ hx) (hg _ hx))

theorem Near.gauge_band (h : Near 20 g) (hf : (workV 20).Bd c (law.F g)) :
    (workV 20).Band 0 1 (c+0.003*b) (law.C g) := by
  refine (h.absorb_c h.cost_C.cap (c := c+3) ?_).grow (by price only)
  have hs := band_low zero_le_one (h.stress_band hf)
  have hb := (hs.apply (h.cost Desk.divL)).neg.bd
  intro p hp
  refine ((hb.mono (by price only)) p hp).congr ?_
  exact (h.propagation.and hp).mono fun h => (h.1 _ h.2).symm

/-- Transfer precision of the reduced solution to the gauge
and vacuum residuals. -/
theorem Near.constraint (h : Near 20 g) (hf : (workV 20).Bd c (law.F g)) :
    (workV 20).Bd (c + 0.01 * b) (law.C g) ∧
    (workV 20).Bd (c + 0.01 * b) ((law.freeze g).ein g) := by
  have hc := h.gauge_band hf
  refine ⟨hc.bd.mono (by price only), fun p hp => ?_⟩
  have hi := (Desk.tuned.ic.band width20.area.samples hc.bd).widen zero_le_one
  have hl := (band_low zero_le_one hc).apply (h.cost Desk.corrL)
  have hb := ((h.stress_band hf).sub_max (hl.add_max hi)).bd
  refine ((hb.mono (by price only)) p hp).congr ?_
  change Ev (p ∈ work 20) at hp
  evt [laws, hp, h.temp, h.reg 2, width20.tube] with hs hp ht hg htube
  exact (ein_eq (htube hp) (ht _ hp) (hg _ hp)).symm

end

/-! ## Prefix kernel exclusion

Cap class at the outer-analysis cap. We assume the macro-past kernel
exclusion from Part V and extend it forward on any final batch using
the rough estimate at a high growth rate.
-/

open ER Set Filter Topology

/-! ### Time cutoff -/

def fade (t : ℝ) (x : X 4) : ℝ :=
  Real.smoothTransition (x 0 - t)

theorem fade_cd (t) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fade t) :=
  Real.smoothTransition.contDiff.comp ((contDiff_apply ℝ ℝ 0).sub contDiff_const)

theorem fade_zero {t : ℝ} {x : X 4} (hx : x 0 ≤ t) : fade t x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)

theorem fade_one {t : ℝ} {x : X 4} (hx : t + 1 ≤ x 0) : fade t x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Keep the right side. -/
def keep (t : ℝ) (f : Field E) (x : X 4) := fade t x • f x

/-- Keep the left side. -/
def left (t : ℝ) (f : Field E) := f - keep t f

section
variable {t : ℝ} {x : X 4} (f : Field E)

theorem keep_zero (hx : x 0 < t) : keep t f =ᶠ[𝓝 x] 0 := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds hx)] with y hy
  rw [keep, fade_zero hy.le, zero_smul]
  rfl

theorem keep_eq (hx : t+1 < x 0) : keep t f =ᶠ[𝓝 x] f := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds hx)] with y hy
  rw [keep, fade_one hy.le, one_smul]

theorem left_zero (hx : t+1 < x 0) : left t f =ᶠ[𝓝 x] 0 := by
  filter_upwards [keep_eq f hx] with y hy
  rw [left, Pi.sub_apply, hy, sub_self]
  rfl

theorem left_eq (hx : x 0 < t) : left t f =ᶠ[𝓝 x] f := by
  filter_upwards [keep_zero f hx] with y hy
  rw [left, Pi.sub_apply, hy, Pi.zero_apply, sub_zero]

end

theorem fade_band (t : ℋ ℝ) : (View.all K _).Band 0 0 0 (fade t) := by
  refine (View.band_zero_all le_rfl).mpr fun x => ?_
  simp only [Real.rpow_zero]
  apply Gauge.Drift.smoothTransition
  refine Gauge.Drift.sub ?_ (.const t)
  let L : X 4 →L[ℝ] ℝ := .proj 0
  change K.g.Drift _ (fun y => L y) _ _ _
  refine Gauge.Drift.of_linear L ?_
  intro i
  simp only [mul_one]
  exact .const _

section
variable {d : Test} {x c : ℝ} {f : ℋ (Field E)}

theorem keep_band (t : ℋ ℝ) (hx : 0 ≤ x) (hf : d.Band 0 x c f) :
    d.Band 0 x c (keep t f) :=
  (hf.smul_left (((fade_band t).restrict View.bare_sub_all).widen hx)).grow (by simp)

theorem keep_null (t : ℋ ℝ) (hf : d.Null f) : d.Null (keep t f) :=
  (View.null_iff_band 0 0).mpr fun _ => keep_band t le_rfl hf.band

theorem left_band {t r : ℋ ℝ} (hr : Ev (t+1 ≤ r)) (hx : 0 ≤ x)
    (hf : (d.through r).Band 0 x c f) : d.Band 0 x c (left t f) := by
  intro n y hy
  by_cases hz : Ev (y 0 ≤ r)
  · exact hf.sub (keep_band t hx hf) n y ⟨hy, hz⟩
  refine Gauge.Sym.zero.congr ?_
  evt [hr, Ev.not_iff.mpr hz] with hr hz
  exact left_zero _ (hr.trans_lt (not_le.mp hz))

end

section
variable [Epoch] [Cur] [Laws] {e : Job} {x : X 4}

theorem op_keep_zero (g : TenF) (u : e.Field) {t : ℝ} (hx : x 0 < t) :
    op e g (keep t u) x = 0 :=
  (op_congr g (keep_zero u hx) (fun _ _ h => low_congr
    (keep_zero u (h.2.trans_lt hx)))).trans (congrFun (op_zero e g) _)

theorem op_keep_eq (g : TenF) (u : e.Field) {t : ℝ} (hx : t+1 < x 0 - 2*Δ) :
    op e g (keep t u) x = op e g u x :=
  op_congr g (keep_eq u (by linarith [Δ_pos])) (fun _ _ h => low_congr
    (keep_eq u (hx.trans_le h.1)))

theorem op_left_eq (g : TenF) (u : e.Field) {t : ℝ} (hx : x 0 < t) :
    op e g (left t u) x = op e g u x :=
  op_congr g (left_eq u hx) (fun _ _ h => low_congr (left_eq u (h.2.trans_lt hx)))

end

/-! ### Batch translations -/

section
variable {d D : Test} {z : ℋ ℝ}

/-- Translation compatible with tests on two views. -/
def Moves (d D : Test) (z : ℋ ℝ) :=
  ∀ x : ℋ (X 4), d.has x →
    D.has (x + X.cons z 0) ∧ K.g.Dom (D.w (x + X.cons z 0)) (d.w x)

theorem Moves.through (h : Moves d D z) {t r : ℋ ℝ} (he : Ev (t+z ≤ r)) :
    Moves (d.through t) (D.through r) z := by
  intro x hx
  obtain ⟨h1, h2⟩ := h x hx.1
  refine ⟨⟨h1, ?_⟩, h2⟩
  evt [he, hx.2] with he hx
  rw [tick_time]
  exact (add_le_add hx le_rfl).trans he

variable {f : ℋ (Field E)} {x : ℝ}

theorem Moves.cap (h : Moves d D z) (hf : D.Cap x f) : d.Cap x (shift z f) :=
  hf.translate h

theorem Moves.null (h : Moves d D z) (hf : D.Null f) : d.Null (shift z f) :=
  hf.translate h

end

variable [Epoch]

theorem batch_per {F : Type*} [Cur] {f : X 4 → F} (h : Cyl.Periodic f Δ) (j : ℤ) :
    Cyl.Periodic f (j*T) := by
  rw [← mark_batch, mark]
  unfold Cyl.Periodic
  rw [tick_z]
  exact Function.Periodic.zsmul h _

theorem batch_link [Cur] [hs : Laws] (j : ℤ) :
    LawLink univ (j*T) law law := by
  rw [← mark_batch]
  exact hs.periodic.move 0 Δ_pos _

theorem batch_lin [Cur] [Laws] (j : ℤ) (g u : TenF) :
    shift (j*T) (law.linF g u) = law.linF (shift (j*T) g) (shift (j*T) u) :=
  ((batch_link j).linF (.shifted g) (.shifted u)).shift_eq

theorem batch_F [Cur] [Laws] (j : ℤ) (g : TenF) :
    shift (j*T) (law.F g) = law.F (shift (j*T) g) :=
  ((batch_link j).F (.shifted g)).shift_eq

variable [Desk] {s : ℋ ℝ}

theorem Width.echo (hs : Width s) :
    Ev (∀ (j : ℤ) (x : X 4), x + X.cons (j*T) 0 ∈ work s ↔ x ∈ work s) := by
  obtain ⟨_, _, h⟩ := hs.props
  exact h.mono fun h j x => Iff.of_eq (batch_per h.echo j x)

theorem Width.batch (hs : Width s) (j : ℋ ℤ) :
    Moves (workV s) (workV s) (j*T) :=
  fun x hx => ⟨(hs.echo.and hx).mono fun h => (h.1 j x).mpr h.2, .refl⟩

theorem Width.back (hs : Width s) (j : ℋ ℤ) :
    Moves (workV s) (workV s) (-(j*T)) := by
  simpa only [Int.cast_neg, neg_mul] using hs.batch (-j)

theorem Width.repeats (hs : Width s) {g g' : ℋ (Field E)}
    (hr : (workV s).Repeats T g) (hd : (workV s).Null (g' - g)) :
    (workV s).Repeats T g' := by
  intro j
  have a : (workV s).Null (shift (j*T) g' - shift (j*T) g) :=
    (hs.batch j).null hd
  exact (a.trans (hr j)).trans hd.symm

/-! ### Collar for the cap representative -/

/-- Width with collar. Matches the one used for the kernel
test in `OuterInput` and for ultra reconstruction
(`Fourth.Ultra.onCollar`). -/
def hem : ℋ ℝ := 20 + K.val ^ (-0.0005 : ℝ)

/-- The large cap for the kernel test. -/
def cap := Epoch.big 500000

omit [Epoch] [Desk] in
theorem hem_width : Width hem :=
  Ev.all ⟨le_add_of_nonneg_right (Real.rpow_nonneg K.pos.le _), by
    have := Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le
      (by norm_num : (-0.0005 : ℝ) ≤ 0)
    unfold hem; linarith⟩

/-- Prefix of work s through time t. -/
def span (s t : ℋ ℝ) := (workV s).through t

variable {t : ℋ ℝ}

theorem Width.area_span (hs : Width s) : Area s (span s t) :=
  hs.area.through t

theorem Width.reg_span (hs : Width s) {x} : (span s t).Reg x :=
  Desk.rims.work_through_reg hs.level _

theorem Width.span_big (hs : Width s) : (span 20 t).Sub (span s t) :=
  fun x hx => ⟨⟨(hs.big x hx.1).1, hx.2⟩, .refl⟩

variable [Ladder] {g g' : ℋ TenF}

omit [Desk] in
theorem cap_ok : rangeCap cap := ⟨by price only, by price only⟩

theorem Near.lin_null_iff (h : Near s g) {d : Test} (hd : Area s d)
    {u : ℋ TenF} (hu : d.Cap Outer.cap u) :
    d.Null (law.linF g u) ↔ d.Null (op .red g u) :=
  let he := h.target (e := .red) hd hu
  ⟨fun h => h.germ he, fun h => h.germ fun p hp => (he p hp).mono fun h => h.symm⟩

omit [Desk] in
theorem entry (h : OuterInput g) : Near 25 g :=
  ⟨width25, h.band.grow (by price only)⟩

theorem entry_hem (h : OuterInput g) : Near hem g :=
  (entry h).restrict hem_width hem_width.small

omit [Epoch] [Desk] [Ladder] in
theorem null_add {d : Test} {f f' : ℋ (Field E)}
    (hd : d.Null (f - f')) (h : d.Null f') : d.Null f :=
  (hd.add h).congr (Ev.all (funext fun _ => sub_add_cancel ..))

theorem macro_past (h : OuterInput g) {u : ℋ TenF} (hu : (workV hem).Cap cap u)
    (hf : (workV hem).past.Null (op .red g u)) :
    (workV 20).past.Null u :=
  h.kernel u hu (((entry_hem h).lin_null_iff hem_width.area.past
    (hu.restrict View.restrict_sub)).mpr hf)

/-- The Outer input, including the kernel hypothesis,
is stable under null changes. -/
theorem entry_change (h : OuterInput g) (hd : (workV 25).Null (g' - g)) :
    OuterInput g' := by
  refine ⟨(hd.band.add h.band).congr (Ev.all (funext fun _ => sub_add_sub_cancel ..)),
    width25.repeats h.repeats hd, ?_, ?_⟩
  · have a := ((entry h).change hd).cost_null (entry h) hd Desk.F
    exact null_add (a.restrict width25.big) h.solved
  intro u hu hf
  apply macro_past h hu
  have hg := entry_hem h
  have hn := hd.restrict hem_width.small
  have hg' := hg.change hn
  have hac := hem_width.area.past
  have hc : (workV hem).past.Cap cap u := hu.restrict View.restrict_sub
  exact null_add (hg.change_op_null hg' hn.symm hac cap_ok.1 hc)
    ((hg'.lin_null_iff hac hc).mp hf)

/-- Smooth the approximate orbit before making any correction. -/
structure Base (g : ℋ TenF) : Prop extends OuterInput g where
  smooth : Ev (ContDiff ℝ (↑(⊤ : ℕ∞)) g)

theorem exists_base (h : OuterInput g) : ∃ g', Base g' := by
  let r : ℋ ℝ := K.val ^ (-(2 : ℝ))
  let v : ℋ TenF := (workH 25).extend g
  let g' : ℋ TenF := K.blur .omni r v
  have hr : Ev (0 < r) := Ev.all (Real.rpow_pos_of_pos K.pos _)
  have hc := (entry h).cap
  have hs := Desk.rims.work_safe width25.level
  have hv := hc.ck_extend hs work_access
  have a : (View.all K _).Null (g' - v) :=
    hv.blur_error K.blurry_omni hr (a := 2) (by norm_num) (K.pow_mag _).bd View.all_access
  have b := hc.ck_extend_error hs work_self_access (fun _ h => h)
  refine ⟨g', entry_change h ((a.restrict View.of_sub_all).trans b), ?_⟩
  obtain ⟨_, hv⟩ := hv
  exact hv.low.blur_smooth K.blurry_omni hr View.all_access

/-! ### Prefix test with terminal in the first batch -/

section
omit [Epoch] [Desk] [Ladder]

theorem log_ge (a : ℝ) : Ev (a ≤ Real.log K.val) :=
  K.log_tendsto.eventually (eventually_ge_atTop a)

theorem past_lt (ht : K.Past t) (a : ℝ) : Ev (t < a) := by
  obtain ⟨c, hc, ht⟩ := ht
  evt [ht, log_ge ((a-1)/c)] with ht hl
  exact (ht.trans ((div_le_iff_of_neg' hc).mp hl)).trans_lt (by linarith)

end

omit [Desk] [Ladder] in
theorem past_span (ht : Ev (0 ≤ t)) : (workV s).past.Sub (span s t) :=
  fun _ hx => ⟨⟨hx.1, ((past_lt hx.2 0).and ht).mono fun h => h.1.le.trans h.2⟩, .refl⟩

/-- Use the macro-past criterion on a capped kernel over a prefix
ending in nonnegative times. Cut off after macro-past to meet the cap
condition on the whole cylinder. -/
theorem macro_span (h : OuterInput g) {u : ℋ TenF}
    (ht : Ev (0 ≤ t)) (hu : (span hem t).Cap cap u)
    (hf : (span hem t).Null (op .red g u)) :
    (workV 20).past.Null u := by
  let v : ℋ TenF := left (-2) u
  have hv : (workV hem).Cap cap v := by
    obtain ⟨_, hu⟩ := hu
    exact (left_band (ht.mono fun h => by linarith only [h]) (zero_le_one.trans cap_ok.1) hu).cap
  have hv' : (workV hem).past.Null (op .red g v) := by
    refine (hf.restrict (past_span ht)).germ fun x hx => ?_
    evt [laws, past_lt hx.2 (-2)] with hs hl
    filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds hl)] with y hy
    exact (op_left_eq _ _ hy).symm
  refine (macro_past h hv hv').germ fun x hx => ?_
  exact (past_lt hx.2 (-2)).mono fun a => left_eq _ a

section
omit [Desk] [Ladder]

variable {γ : ℝ} {f : ℋ (Field E)}

/-- Add the exponential weight to a test vanishing before time -log K. -/
theorem add_weight {n : ℕ} {x c : ℝ} (hγ : 0 ≤ γ)
    (hf : (span 20 t).Band n x c f)
    (hz : Ev (∀ p, p 0 < - Real.log K.val → f p = 0)) :
    (early γ t).Band n x (c+γ) f := by
  intro m p hp
  by_cases ha : Ev (p 0 < -Real.log K.val)
  · refine Gauge.Sym.zero.congr ?_
    evt [hz, ha]
    exact ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds ha)).mono hz
  refine (hf m p hp).mono (.of_le ?_)
  evt [Ev.not_iff.mpr ha] with ha
  change ‖1 * K.val ^ (_ : ℝ)‖ ≤ ‖Real.exp (γ * p 0) * K.val ^ (_ : ℝ)‖
  simp only [one_mul, Real.rpow_def_of_pos K.pos, ← Real.exp_add, Real.norm_eq_abs, Real.abs_exp,
    Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (not_lt.mp ha) hγ]

theorem drop_weight (hγ : 0 ≤ γ) (ht : Ev (t ≤ T)) (hf : (early γ t).Null f) :
    (span 20 t).Null f := by
  intro n c p hp
  refine (hf n (c - γ*(DB+1)) p hp).mono (.of_le ?_)
  evt [ht, hp.2, log_ge Δ] with ht hp hΔ
  have ha : p 0 ≤ Real.log K.val * (DB+1) := by
    linarith only [ht, hp, T_bounds.2, hΔ]
  change ‖Real.exp (γ * p 0) * K.val ^ (_ : ℝ)‖ ≤ ‖1 * K.val ^ c‖
  simp only [one_mul, Real.rpow_def_of_pos K.pos, ← Real.exp_add, Real.norm_eq_abs, Real.abs_exp,
    Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ha hγ]

omit [Epoch] in
theorem not_past (hp : ¬ K.Past t) (a : ℝ) :
    Ev (-Real.log K.val + a < t) := by
  have h : K.Past (-Real.log K.val) :=
    ⟨-1, by norm_num, Ev.all (neg_one_mul _).ge⟩
  simpa only [not_le] using Ev.not_iff.mpr fun e => hp (h.of_le_add (b := a) e)

end

/-- Bring a vanishing result on the macro-past through the terminal
batch. Use the rough estimate on a second cutoff which vanishes far
enough back that the weight is harmless. -/
theorem through_batch (h : Near 20 g) (ht : Ev (t ≤ T)) {u : ℋ TenF}
    (hu : (span 20 t).Cap cap u) (hf : (span 20 t).Null (op .red g u))
    (hn : (workV 20).past.Null u) :
    (span 20 t).Null u := by
  let v : ℋ TenF := keep (-Real.log K.val) u
  have hv : (span 20 t).Cap cap v :=
    hu.elim fun _ a => (keep_band _ (zero_le_one.trans cap_ok.1) a).cap
  have hpast := h.op_null (e := .red) width20.area.past (keep_null (-Real.log K.val) hn)
  have fv : (span 20 t).Null (op .red g v) := by
    intro n c p hp
    by_cases ha : K.Past (p 0)
    · exact hpast n c p ⟨hp.1, ha⟩
    refine (hf n c p hp).congr ?_
    evt [laws, not_past ha (1 + 2*Δ)] with hs hl
    filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds hl)] with x hx
    exact op_keep_eq _ _ (by linarith only [hx])
  obtain ⟨γ, hγ⟩ := usable_red
  have wv : (early γ t).Cap cap v := hv.elim fun _ a =>
    (add_weight hγ.1 a (Ev.all (fun _ hx => (keep_zero _ hx).self_of_nhds))).cap
  have wf : (early γ t).Null (op .red g v) := by
    refine (View.null_iff_band 0 cap).mpr fun c =>
      (add_weight hγ.1 (fv.band (b := c-γ)) ?_).grow (by price only)
    evt [laws] with hs
    exact fun _ hx => op_keep_zero _ _ hx
  have wz : (span 20 t).Null v :=
    drop_weight hγ.1 ht (h.absorb_null hγ cap_ok wv wf)
  intro n c p hp
  by_cases ha : K.Past (p 0)
  · exact hn n c p ⟨hp.1, ha⟩
  exact (wz n c p hp).congr ((not_past ha 1).mono fun h => (keep_eq _ h).symm)

theorem prefix_batch (h : OuterInput g) (ht : Ev (t ∈ Icc 0 T)) {u : ℋ TenF}
    (hu : (span hem t).Cap cap u) (hf : (span hem t).Null (op .red g u)) :
    (span 20 t).Null u :=
  through_batch (entry h).inner (ht.mono fun a => a.2)
    (hu.restrict hem_width.span_big) (hf.restrict hem_width.span_big)
    (macro_span h (ht.mono fun a => a.1) hu hf)

/-! ### Arbitrary terminal time -/

/-- By translation by whole batches we only need the test with
terminal time in the first batch. The equation translates in
`law.linF` form, with the metric changing negligibly. -/
theorem red_prefix (h : OuterInput g) {u : ℋ TenF}
    (hu : (span hem t).Cap cap u) (hf : (span hem t).Null (op .red g u)) :
    (span 20 t).Null u := by
  let j : ℋ ℤ := toIcoDiv T_pos 0 t
  let z : ℋ ℝ := j*T
  let r : ℋ ℝ := t-z
  have hr : Ev (r ∈ Icc 0 T) := by
    evt []
    apply Ico_subset_Icc_self
    simpa only [zero_add, zsmul_eq_mul] using sub_toIcoDiv_zsmul_mem_Ico T_pos 0 t
  have hg' : OuterInput (shift z g) := entry_change h (h.repeats j)
  have hm : Moves (span hem r) (span hem t) z :=
    (hem_width.batch j).through (Ev.all (sub_add_cancel ..).le)
  have hf' : (span hem r).Null (law.linF (shift z g) (shift z u)) := by
    refine (hm.null (((entry_hem h).lin_null_iff hem_width.area_span hu).mpr hf)).congr ?_
    evt [laws] with hs
    exact batch_lin j _ _
  have hb := prefix_batch hg' hr (hm.cap hu)
    (((entry_hem hg').lin_null_iff hem_width.area_span (hm.cap hu)).mp hf')
  have hm' : Moves (span 20 t) (span 20 r) (-z) :=
    (width20.back j).through (Ev.all le_rfl)
  exact (hm'.null hb).congr (Ev.all (shift_neg_cancel ..))

/-- Prefix kernel exclusion in both jobs. -/
theorem past_kernel (h : OuterInput g) {e : Job} {u : ℋ e.Field}
    (hu : (span hem t).Cap cap u) (hf : (span hem t).Null (op e g u)) :
    (span 20 t).Null u := by
  cases e with
  | red => exact red_prefix h hu hf
  | c =>
    have A := (entry h).inner.absorb_null (u := u) (t := t) usable_c cap_ok
    rw [early_zero] at A
    exact A (hu.restrict hem_width.span_big) (hf.restrict hem_width.span_big)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer
