module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Leaf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pedal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.After
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Making the edits for axial acquisition

ADS `dann`, F.D9–10. Here we establish the basic engine properties
of the edit. These are not local or geometric results: they concern
solvability, regularity, reversibility and simple stability. We also
give tools for recovering the seed from a record.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Engine Place

-- Use retention-independence explicitly to avoid expensive defeq.

private theorem noOps [Zoom] {i : Type} [Finite i] (q f g d n) :
    (Furnace.finish (i := i) ⟨q,f,d,n⟩) = Furnace.finish ⟨q,g,d,n⟩ :=
  rfl

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]

/-- Basic assumptions for a fixed program and choice of wave operator. -/
structure Forge {b : Book} (o : Office b) (e : Age) (t : Ret) : Prop where
  sound : o.rig.Sound
  place (l) : o.rig.Place l o.ether (o.hearth e).space t
  lit (l) : (o.hearth e).Lit (o.rig.furnace t) l
  venue (a) : o.oracle.Ready .bare a (o.oracle.venue a)
  budget_ge : o.oracle.base ≤ budget b
  opening_ge : budget b + 10^6 * o.oracle.w ≤ opening b
  deposit_ge : opening b + 10^6 * o.oracle.w ≤ deposit b
  cost_ge (l) : deposit b ≤ o.oracle.cost l

variable {b : Book} {o : Office b} {e : Age} {t : Ret} {l : Load} {p : ℝ}

omit [Socket] in
theorem as_finish (t : Ret) (Y) :
    out o l Y = (o.rig.furnace t).finish l Y.1 Y.2 :=
  let h : (o.rig.furnace .full).finish = (o.rig.furnace t).finish :=
    noOps _ _ _ _ _
  congrFun (congrFun (congrFun h _) _) _

omit [Socket] in
theorem out_hot [AfterTheory] {Y : Page b} {h : Hearth (Knobs b)}
    (w : h.Warm (o.rig.furnace t) l) (dy : h.Done (o.rig.furnace t) l Y.1 Y.2) :
    h.Hot (o.rig.furnace t) l Y.1 (out o l Y) := by
  rw [as_finish t]
  exact w.hot dy

/-! ## Wave membership and estimates -/

/-! Width and stability wrappers for the wave space. -/

namespace Forge

local notation "hh" => o.hearth e
local notation "ff" => o.rig.furnace t
local notation "Wave" => (Air → MP (Knobs b))

variable (g : Forge o e t)
include g

private theorem has_width {y : Wave} (hy : (hh).Has y) (a) :
    UniformZ o.oracle.w (y a) := by
  refine UniformZ.matrix fun m n => ?_
  refine ((g.lit .bare).full.width (hy m n)).comp
    ((UniformZ.const a).pair .id) (fun _ _ hΔ => ?_)
  exact High.pair (a := a-a) (by rw [sub_self]; exact .zero) hΔ

private def wire (x : Wave) (m n : Fin 4) : Unit → Site (Knobs b) → KC :=
  fun _ z => x z.1 z.2 m n

theorem has_sub {x y : Wave} (hx : (hh).Has x) (hy : (hh).Has y) :
    (hh).Has (x - y) :=
  fun m n => (g.lit .bare).full.stable.sub (f := wire x m n) (g := wire y m n) (hx m n) (hy m n)

theorem wave_sub {x y : Wave} (hx : (hh).Wave x) (hy : (hh).Wave y) : (hh).Wave (x - y) where
  has := g.has_sub hx.has hy.has
  mean a := by rw [Pi.sub_apply, Clock.mean_sub, hx.mean, hy.mean, sub_self]
  sliced a := (hx.sliced a).sub (hy.sliced a)

theorem wave_add {x y : Wave} (hx : (hh).Wave x) (hy : (hh).Wave y) : (hh).Wave (x + y) := by
  have hm := g.wave_sub hx (g.wave_sub (g.wave_sub hx hx) hy)
  simpa only [sub_self, zero_sub, sub_neg_eq_add] using hm

theorem met_add {x y} (hx : (hh).Met x) (hy : (hh).Met y) : (hh).Met (x+y) :=
  fun m n => (g.lit .bare).full.stable.add (f := wire (fun a => inert (x a)) m n)
    (g := wire (fun a => inert (y a)) m n) (hx m n) (hy m n)

private theorem mean_zero (a : Air) {x} (hx : ((hh).plan a).Basic x) : Clock.mean x = 0 := by
  rw [← Clock.mode_DC]
  exact hx.spectrum _ .zero ((g.lit .bare).dc _)

variable [Axis.Theory]

theorem wave_C {x : Wave} (hx : (hh).Wave x) :
    (hh).Wave (fun a => ((ff).ops a).C (x a)) where
  has := by
    have hy : (hh).Has (fun a => ((ff).ops a).C (Clock.osc (x a))) :=
      (g.place .bare).C (f := fun z => x z.1 z.2) hx.has
    simpa only [hx.osc] using hy
  mean a := g.mean_zero a ((g.lit .bare).C a ((g.lit .bare).wave_fine hx a).fineM_basic).1
  sliced a := ((g.lit .bare).C a ((g.lit .bare).wave_fine hx a).fineM_basic).2

theorem wave_T {x : Wave} (hx : (hh).Has x) :
    (hh).Wave (fun a => ((ff).ops a).T (Clock.osc (x a))) where
  has := (g.place .bare).T (f := fun z => x z.1 z.2) hx
  mean a := g.mean_zero a ((g.lit .bare).T a ((g.lit .bare).fine hx a).fineM_basic).1
  sliced a := ((g.lit .bare).T a ((g.lit .bare).fine hx a).fineM_basic).2

theorem wave_coat {Y} (hy : (hh).Wave Y.2) (hF : (hh).Has (out o l Y).F) :
    (hh).Wave (coat o t l Y) :=
  g.wave_add (g.wave_sub hy (g.wave_C hy)) (g.wave_T hF)

variable [RawTheory] [GraftTheory]

private theorem feedback_price {s y F} (hfix : (hh).Feedback ff s y F)
    (hy : Price p y) (hF : ∀ a, Price p (Clock.osc (F a))) :
    Price (p - 10^5 * o.oracle.w) s := by
  intro a
  have hw := g.sound.cost
  have hc := Assay.price_C g.sound.safe g.sound.solid hw g.sound.lambda
    g.sound.valid.lambda (g.sound.background (g.venue a)) (g.sound.valid.patch a)
    ⟨(g.lit .bare).wave_fine hfix.wave a, hfix.wave.sliced a⟩
    (g.has_width hfix.wave.has _) (hy a) t
  have ht := Assay.price_T g.sound.safe g.sound.solid
    ((g.lit .bare).fine hfix.has a).fineM_basic (hF _) t
  rw [← (Assay.seed_eq_iff (d := o.rig.dock) (t := t)).mpr (hfix.fixed a)]
  have v := g.sound.valid.pos
  exact (((hy a).mono (by linarith only [v])).sub (hc.mono (by linarith only [v]))).add
    (ht.mono (by linarith only [v, hw]))

private theorem feedback_price' {s y F} (hfix : (hh).Feedback ff s y F)
    (hy : Price p y) (hF : Price p F) :
    Price (p - 10^5 * o.oracle.w) s :=
  g.feedback_price hfix hy fun a =>
    Assay.price_osc (g.has_width hfix.has a).lifts (hF a)

variable [BoilerTheory]

omit [Axis.Theory] [RawTheory] [GraftTheory] in
private theorem feedback_sub {s y F s' y' F'}
    (h : (hh).Feedback ff s y F) (h' : (hh).Feedback ff s' y' F') :
    (hh).Feedback ff (s-s') (y-y') (F-F') := by
  have e := (g.lit .bare).add_feedback h ((g.lit .bare).smul_feedback h' (-1))
  simpa only [neg_one_smul, sub_eq_add_neg] using e

omit [Axis.Theory] [RawTheory] [GraftTheory] in
private theorem feedback_approx {s y F : K → Wave}
    (h : ∀ t ∈ delta, (hh).Feedback ff (s t) (y t) (F t))
    {n} (t : K) (u c : Fin n → K) (ht : t ∈ delta) (hu : ∀ j, u j ∈ delta) :
    let err (f : K → Wave) := f t - ∑ j, c j • f (u j)
    (hh).Feedback ff (err s) (err y) (err F) := by
  apply g.feedback_sub (h t ht)
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (g.lit .bare).zero_feedback
  | @insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    apply (g.lit .bare).add_feedback _ ih
    simpa only [algebraMap_smul] using
      (g.lit .bare).smul_feedback (h _ (hu j)) (algebraMap K KC (c j))

private theorem arc_feedback [ArcTheory] {s y F : K → Wave}
    (h : ∀ t ∈ delta, (hh).Feedback ff (s t) (y t) (F t))
    (ay : Arc y) (aF : Arc F)
    (bnd : ∀ t ∈ delta, ∃ p, Price p (y t) ∧ Price p (F t)) :
    Arc s := by
  intro a z
  refine arc_of_linear (f := fun (d : Site (Knobs b)) t => (y t d.1 d.2, F t d.1 d.2))
    (fun d => (ay _ _).pair (aF _ _)) (fun t ht => ?_) (fun p => ?_)
  · obtain ⟨p,h₁,h₂⟩ := bnd t ht
    exact ⟨p, fun d => ⟨h₁ _ _, h₂ _ _⟩⟩
  · refine ⟨p + 10^5 * o.oracle.w, ?_⟩
    intro n t u c ht hu _ hb
    have hey : Price (p + 10^5 * o.oracle.w) (y t - ∑ j, c j • y (u j)) :=
      fun a z => by
        simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Prod.fst_sub,
          Prod.fst_sum, Prod.smul_fst] using! (hb (a,z)).1
    have heF : Price (p + 10^5 * o.oracle.w) (F t - ∑ j, c j • F (u j)) :=
      fun a z => by
        simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Prod.snd_sub,
          Prod.snd_sum, Prod.smul_snd] using! (hb (a,z)).2
    have h := g.feedback_price' (g.feedback_approx h t u c ht hu) hey heF a z
    simpa using h

/-! ## From bare records to fuel and back -/

section Records
variable {Y Z : Page b}

omit [Axis.Theory] [RawTheory] [GraftTheory] [BoilerTheory] in
theorem base_le : o.oracle.base ≤ opening b := by
  linarith only [g.budget_ge, g.opening_ge, g.sound.valid.pos]

omit [RawTheory] [GraftTheory] [BoilerTheory] in
theorem done (hy : Legal o e Y) (l : Load) : (hh).Done ff l Y.1 Y.2 := by
  refine (g.lit l).done ⟨hy.met, fun a => ⟨hy.symm a, ?_, ?_⟩⟩ hy.wave
    (hy.cash.mono (((g.lit l).valid.floor_le _).trans g.base_le))
  · have hw := g.has_width (y := fun a => inert (Y.1 a)) hy.met a
    refine hw.comp ((UniformZ.const 0).pair .id) (fun _ _ h => ?_)
    exact High.pair (a := (0 : Clock (Knobs b)) - 0) (by simp) h
  · exact (hy.price a).mono (((g.lit l).valid.floor_le _).trans g.budget_ge)

variable [AfterTheory]

omit [RawTheory] [GraftTheory] [BoilerTheory] in
theorem hot (hy : Legal o e Y) (l : Load) : (hh).Hot ff l Y.1 (out o l Y) :=
  out_hot (g.lit l).warm (g.done hy l)

omit [RawTheory] [GraftTheory] [BoilerTheory] in
theorem clasp (hy : Legal o e Y) (l : Load) :
    (hh).Feedback ff (coat o t l Y) Y.2 (out o l Y).F :=
  let hF := (g.hot hy l).F
  ⟨g.wave_coat hy.wave hF, hy.wave, hF, fun _ => Assay.seed_eq_iff.mp rfl⟩

omit [RawTheory] [GraftTheory] [BoilerTheory] in
theorem close (hy : Legal o e Y) (hz : Legal o e Z) (hp : Price p (Y-Z)) (l : Load) :
    (out o l Y).Close o.oracle.Ω (p - 10^5 * o.oracle.w) (out o l Z) := by
  rw [as_finish t, as_finish t]
  exact (g.lit l).warm.stability_finish (g.done hy l) (g.done hz l) hp.1 hp.2

theorem coat_stability (hy : Legal o e Y) (hz : Legal o e Z) (hp : Price p (Y-Z)) (l : Load) :
    Price (p - 2*10^5 * o.oracle.w) (coat o t l Y - coat o t l Z) :=
  (g.feedback_price' (g.feedback_sub (g.clasp hy l) (g.clasp hz l))
    (hp.2.mono (by linarith only [g.sound.valid.pos])) (g.close hy hz hp l).F).mono
    (by linarith only)

theorem coat_price (hy : Legal o e Y) (l : Load) :
    Price (opening b - 2*10^5 * o.oracle.w) (coat o t l Y) := by
  let Z : Page b := (Y.1,0)
  have hz : Legal o e Z :=
    ⟨hy.met, hy.symm, hy.price, (g.lit l).zero_feedback.wave, .zero⟩
  have hp : Price (opening b) (Y-Z) :=
    ⟨show Price _ (Y.1-Y.1) by simp, show Price _ (Y.2-0) by simpa only [sub_zero] using hy.cash⟩
  have hu : coat o t l Z = 0 := by
    funext a
    rw [coat, Pi.zero_apply, Assay.seed_eq_iff]
    rw [show Z.2 a = 0 by rfl, (g.sound.safe.linearC t).map_zero,
      show Clock.osc ((out o l Z).F a) = 0 from
        Clock.osc_inert (o.oracle.serve l a (Y.1 a + 0)), (g.sound.safe.linearT t).map_zero]
    simp
  simpa only [hu, sub_zero] using g.coat_stability hy hz hp l

theorem paid (hy : Legal o e Y) (l : Load) (r : Load) :
    (hh).Paid ff r (clad o t l Y) where
  metric := (g.done hy r).metric
  wave := (g.clasp hy l).seed
  price :=
    (g.coat_price hy l).mono (by
      change o.oracle.floor _ + o.oracle.w ≤ _
      linarith only [g.sound.valid.floor_le r, g.budget_ge, g.opening_ge, g.sound.valid.pos])

omit [RawTheory] [GraftTheory] [BoilerTheory] [AfterTheory] [Axis.Theory] in
theorem price (hy : Legal o e Y) (hz : Legal o e Z) : Price (budget b) (Y-Z) :=
  ⟨hy.price.sub_trans hz.price.sub_symm,
    (hy.cash.sub hz.cash).mono (by linarith only [g.opening_ge, g.sound.valid.pos])⟩

omit [RawTheory] [GraftTheory] [BoilerTheory] in
theorem arc_out {Y : K → Page b} (hy : ∀ u ∈ delta, Legal o e (Y u)) (ay : Arc Y)
    (l : Load) : Output.OneArc (fun u => out o l (Y u)) o.oracle.Ω := by
  simp only [as_finish t]
  exact (g.lit l).warm.arc_finish ay.1 ay.2 (fun u hu => g.done (hy u hu) l)

theorem arc_coat [ArcTheory] {Y : K → Page b}
    (hy : ∀ u ∈ delta, Legal o e (Y u)) (ay : Arc Y) (l : Load) :
    Arc (fun u => coat o t l (Y u)) := by
  let y := fun u => (Y u).2
  let F := fun u => (out o l (Y u)).F
  have h : Arc (fun u => coat o t l (Y u) - coat o t l (Y 0)) := by
    apply g.arc_feedback (y := fun u => y u - y 0) (F := fun u => F u - F 0)
      (fun u hu => g.feedback_sub (g.clasp (hy u hu) l) (g.clasp (hy _ zero_mem_delta) l))
      (fun a z => (ay.2 a z).sub (.const _)) (fun a z => ((g.arc_out hy ay l).F a z).sub (.const _))
    intro u hu
    have p := g.price (hy u hu) (hy _ zero_mem_delta)
    exact ⟨_, p.2.mono (by linarith only [g.sound.valid.pos]), (g.close (hy u hu) (hy _ zero_mem_delta) p l).F⟩
  intro a z
  simpa only [Pi.sub_apply, sub_add_cancel] using (h a z).add (.const (coat o t l (Y 0) a z))

theorem start_clad (hy : Legal o e Y) (l : Load) :
    start o t l (clad o t l Y) = Y := by
  refine Prod.ext rfl ?_
  symm
  refine (g.lit l).unique (g.paid hy l l) hy.wave (g.done hy l).price ?_
  have h := g.clasp hy l
  rw [as_finish t] at h
  exact funext h.fixed |>.symm

omit g [Socket] [Axis.Theory] [RawTheory] [GraftTheory] [AfterTheory] [BoilerTheory] in
theorem out_start (k) :
    out o l (start o t l k) = o.rig.solve t l k :=
  (as_finish t _).trans (Furnace.solve_finish _ _ _).symm

theorem fuel_out (hy : Legal o e Y) (l : Load) :
    (ff).solve l (clad o t l Y) = out o l Y :=
  (out_start (clad o t l Y)).symm.trans (congrArg _ (g.start_clad hy l))

omit [RawTheory] [GraftTheory] [AfterTheory] [Axis.Theory] in
theorem clad_start {k} (hp : (hh).Paid ff l k) :
    clad o t l (start o t l k) = k := by
  have law := ((g.lit l).ticket hp).feedback
  refine Prod.ext rfl (funext fun a => ?_)
  change coat o t l (start o t l k) a = _
  rw [coat, out_start]
  exact Assay.seed_eq_iff.mpr (law.fixed a)

end Records

/-! ## Toggle versus no toggle -/

omit [RawTheory] [GraftTheory] [BoilerTheory] [Axis.Theory] g in
def Quote (o : Office b) (l r : Load) (p : ℝ) : Prop :=
  l = r ∨ ∀ q, p ≤ o.oracle.cost q

variable {r : Load}

omit [RawTheory] [GraftTheory] [BoilerTheory] [Axis.Theory] in
theorem quote (l r : Load) : Quote o l r (deposit b) :=
  Or.inr g.cost_ge

variable [AfterTheory]

omit [RawTheory] [GraftTheory] [BoilerTheory] [Axis.Theory] in
private theorem quote_solve (qp : Quote o l r p) {k}
    (hk : ∀ l, (hh).Paid ff l k) :
    ((ff).solve r k).Close o.oracle.Ω (p - 10^5 * o.oracle.w) ((ff).solve l k) := by
  obtain rfl|h := qp
  · exact Output.Close.refl ..
  have step (l : Load) :
      ((ff).solve l k).Close o.oracle.Ω (p - 10^5 * o.oracle.w) ((ff).solve l.prev k) :=
    ((g.lit l).toggle_solve (g.lit l.prev) (hk l)).mono
      (sub_le_sub (h l) le_rfl)
  have three (l : Load) :
      ((ff).solve l k).Close o.oracle.Ω (p - 10^5 * o.oracle.w) ((ff).solve .bare k) := by
    rw [← show l.prev.prev.prev = .bare by cases l <;> rfl]
    exact ((step l).trans (step _)).trans (step _)
  exact (three r).trans (three l).symm

/-! ## The edit -/

variable {Y X : Page b}

/-- The new page from the soft response. -/
def turn (o : Office b) (A : Pedal) (t : Ret) (l r : Load) (Y X : Page b) : Page b :=
  start o t r (Pedal.drive (o.rig.furnace t) A l r (clad o t l Y) X)

private theorem sent (l r : Load) (hy : Legal o e Y) (hx : Command o e X) :
    (hh).Paid ff r (clad o t l Y + X) := by
  have hb : o.oracle.floor r + o.oracle.w ≤ deposit b := by
    linarith only [g.base_le, g.deposit_ge, g.sound.valid.pos, g.sound.valid.floor_le r]
  have hk := g.paid hy l r
  refine ⟨⟨g.met_add hk.metric.1 hx.met, fun a => ?_⟩, g.wave_add hk.wave hx.wave,
    hk.price.add (hx.price.2.mono hb)⟩
  have hd : Pedal.Ripe hh X.1 := ⟨hx.met, hx.symm, _, hx.price.1⟩
  have ha := hk.metric.2 a
  refine ⟨fun z => (ha.symm z).add (hx.symm a z), ha.width.add' (hd.width (g.lit l) a), ?_⟩
  rw [Prod.fst_add, Pi.add_apply, add_sub_right_comm]
  exact ha.price.add ((hx.price.1 a).mono ((le_add_of_nonneg_right g.sound.valid.pos.le).trans hb))

private theorem initial (qp : Quote o l r p) (hy : Legal o e Y) (hx : Command o e X)
    (hp : Price p X) :
    Price (p - 10^5 * o.oracle.w) (Pedal.changeEff ff l r (clad o t l Y) X 0) := by
  have h := (g.lit r).stability (g.sent l r hy hx) (g.paid hy l r)
    (p := p) (by simpa only [add_sub_cancel_left] using hp)
  unfold Pedal.changeEff Pedal.trial
  rw [show ((0,0) : Page b) = 0 from rfl, add_zero]
  exact (h.trans (g.quote_solve qp (g.paid hy l))).eff

variable {A : Pedal} {gain : ℝ} (ha : Pedal.Springs (o.hearth e) (o.rig.furnace t) A gain)
include ha

theorem primed (l r : Load) (hy : Legal o e Y) (hx : Command o e X) :
    Pedal.Primed hh ff A gain l r (clad o t l Y) X :=
  ⟨ha, g.lit l, g.lit r, g.paid hy l l, g.sent l r hy hx,
    (g.initial (g.quote l r) hy hx hx.price).mono (by
      change o.oracle.base + 10^5 * o.oracle.w ≤ _
      linarith only [g.base_le, g.deposit_ge, g.sound.valid.pos])⟩

theorem coat_turn (l r : Load) (hy : Legal o e Y) (hx : Command o e X) :
    coat o t r (turn o A t l r Y X) = coat o t l Y + X.2 :=
  (congrArg Prod.snd (g.clad_start (g.primed ha l r hy hx).drive_paid)).trans (add_zero _)

theorem pedal_turn (l r : Load) (hy : Legal o e Y) (hx : Command o e X) :
    let Z := turn o A t l r Y X
    let v := Z.1 - (Y.1 + X.1)
    A v ((out o r Z).eff - (out o l Y).eff) = v := by
  let k := clad o t l Y
  let w := Pedal.drift ff A l r k X
  have h := (g.primed ha l r hy hx).step_drift
  dsimp only [turn]
  rw [out_start, ← g.fuel_out hy l,
    show (start o t r (Pedal.drive ff A l r k X)).1 = Y.1 + X.1 + w from rfl,
    add_sub_cancel_left]
  exact h

private theorem price_drive (qp : Quote o l r p) (hy : Legal o e Y) (hx : Command o e X)
    (hp : Price p X) :
    Price (p - 2*10^5 * o.oracle.w)
      (Pedal.drive ff A l r (clad o t l Y) X - clad o t l Y) := by
  rw [Pedal.drive, Pedal.trial, add_assoc, add_sub_cancel_left]
  refine (hp.mono (by linarith only [g.sound.valid.pos])).add ⟨?_, .zero⟩
  exact ((g.primed ha l r hy hx).price_drift (g.initial qp hy hx hp)).mono
    (by change _ ≤ _ - 10^5 * o.oracle.w; linarith only)

theorem turn_close (qp : Quote o l r p) (hy : Legal o e Y) (hx : Command o e X)
    (hp : Price p X) :
    (out o r (turn o A t l r Y X)).Close o.oracle.Ω (p - 3*10^5 * o.oracle.w) (out o l Y) := by
  rw [turn, out_start, ← g.fuel_out hy l]
  have h := (g.lit r).stability (g.primed ha l r hy hx).drive_paid (g.paid hy l r)
    (g.price_drive ha qp hy hx hp)
  exact (h.mono (by change _ ≤ _ - 10^5 * o.oracle.w; linarith only)).trans
    ((g.quote_solve qp (g.paid hy l)).mono (by linarith only [g.sound.valid.pos]))

theorem turn_price (qp : Quote o l r p) (hy : Legal o e Y) (hx : Command o e X)
    (hp : Price p X) :
    Price (p - 3*10^5 * o.oracle.w) (turn o A t l r Y X - Y) :=
  ⟨(g.price_drive ha qp hy hx hp).1.mono (by linarith only [g.sound.valid.pos]),
    (g.turn_close ha qp hy hx hp).y⟩

theorem turn_opening (l r : Load) (hy : Legal o e Y) (hx : Command o e X) :
    Price (opening b) (turn o A t l r Y X - Y) :=
  (g.turn_price ha (g.quote l r) hy hx hx.price).mono
    (by linarith only [g.sound.valid.pos, g.deposit_ge])

theorem legal (l r : Load) (hy : Legal o e Y) (hx : Command o e X) :
    Legal o e (turn o A t l r Y X) := by
  have h := (g.primed ha l r hy hx).drive_paid
  have hp := g.turn_opening ha l r hy hx
  refine ⟨h.metric.1, fun a => (h.metric.2 a).symm,
    (hp.1.mono (by linarith only [g.opening_ge, g.sound.valid.pos])).sub_trans hy.price,
    ((g.lit r).ticket h).graded.y, ?_⟩
  rw [← sub_add_cancel (turn ..).2 Y.2]
  exact hp.2.add hy.cash

theorem reverse (l r : Load) (hy : Legal o e Y) (hx : Command o e X)
    (hm : Command o e (-X)) :
    turn o A t r l (turn o A t l r Y X) (-X) = Y := by
  have h := g.primed ha l r hy hx
  have eq : clad o t r (turn o A t l r Y X) = _ := g.clad_start h.drive_paid
  have h' := g.primed ha r l (g.legal ha l r hy hx) hm
  rw [eq] at h'
  rw [turn, eq, h.reverse h', g.start_clad hy]

theorem stability (l r : Load) (hy : Legal o e Y) (hx : Command o e X)
    {Y' X'} (hy' : Legal o e Y') (hx' : Command o e X')
    (hpy : Price p (Y-Y')) (hpx : Price p (X-X')) :
    Price (p - 5*10^5 * o.oracle.w) (turn o A t l r Y X - turn o A t l r Y' X') := by
  have h := g.primed ha l r hy hx
  have h' := g.primed ha l r hy' hx'
  have hr : p - 2*10^5 * o.oracle.w ≤ p := by linarith only [g.sound.valid.pos]
  have hc := h.stability h' ⟨hpy.1.mono hr, g.coat_stability hy hy' hpy l⟩ (hpx.mono hr)
  change Price (_ - 10^5 * o.oracle.w - 10^5 * o.oracle.w) _ at hc
  have he := ((g.lit r).stability h.drive_paid h'.drive_paid hc).y
  change Price (_ - 10^5 * o.oracle.w) _ at he
  exact ⟨hc.1.mono (by linarith only [g.sound.valid.pos]), he.mono (by linarith only)⟩

omit g ha [Socket] [GraftTheory] [Axis.Theory] [AfterTheory] [RawTheory] [BoilerTheory] in
private theorem arc_trial {k x : K → Page b} {v : K → Bass} (ak : Arc k) (ax : Arc x)
    (av : Arc v) : Arc (fun u => Pedal.trial (k u) (x u) (v u)) :=
  ⟨fun a z => ((ak.1 a z).add (ax.1 a z)).add (av a z),
    fun a z => ((ak.2 a z).add (ax.2 a z)).add (.const 0)⟩

theorem arc_turn [ArcTheory] (l r : Load) {Y X : K → Page b}
    (hy : ∀ u ∈ delta, Legal o e (Y u))
    (hx : ∀ u ∈ delta, Command o e (X u))
    (ay : Arc Y) (ax : Arc X) :
    Arc (fun u => turn o A t l r (Y u) (X u)) := by
  have hr (u) (hu : u ∈ delta) := g.primed ha l r (hy u hu) (hx u hu)
  have ak : Arc (fun u => clad o t l (Y u)) := ⟨ay.1, g.arc_coat hy ay l⟩
  have ad : Arc (fun u => Pedal.drive ff A l r (clad o t l (Y u)) (X u)) := by
    refine arc_trial ak ax (Pedal.Primed.arc_drift hr (fun v av hv => ?_))
    have e := (g.lit l).arc_solve ak (fun u hu => (hr u hu).fromFuel)
    have e' := (g.lit r).arc_solve (arc_trial ak ax av) (fun u hu => (hr u hu).paid (hv u hu))
    exact fun _ _ => (e'.eff _ _).sub (e.eff _ _)
  exact ⟨ad.1, ((g.lit r).arc_solve ad (fun u hu => (hr u hu).drive_paid)).y⟩

end Forge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
