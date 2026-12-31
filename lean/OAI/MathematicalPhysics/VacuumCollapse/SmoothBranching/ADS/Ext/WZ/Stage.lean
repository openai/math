module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Gig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Sale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BWZProxy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chain

/-!
# Four-note calculation

## Mean and flux at the last two axes

We return to the four-note play. Here we interface with the single
and twin calculations. At this point we assume the static setup,
including isolation for a single and settlement for a twin.

This gives the leading formulas including

* linearity on singles;
* actual singles and crossing after tile and tone, with no errors;
* generators in the crossed formula from actual time coefficient zero;
* boost estimate using price and coverage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Gig

open ZoomCalc Pen Credit Set
open Tone (Tick)
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

variable {e : Venue} (g : Gig e)

abbrev Session := VM.Session g.tune (Stamp e.toParcel) ℕ Unit

abbrev pair : VM.Pair (Print.size e.y.menu) (Stamp e.toParcel) where
  stamp := Stamp.now g.cell
  book := g.a.batch

theorem pair_ok (h : g.hot) : g.pair.OK where
  inj := Stamp.now_inj _
  txn := show g.a.task.solo = _ from h ▸ rfl

theorem singleHead_eq (neg) :
    singleHead g.pair.stamp g.a.batch neg = g.d neg := by
  change _ = billHead _ g.a.batch neg
  have h := g.a.not_muted
  revert h
  rcases g.a.batch with ⟨_|_, b⟩
  · exact fun _ => rfl
  intro h
  simp only [singleHead, h, Bool.false_eq_true, ↓reduceIte]
  rfl

abbrev offer (f : Item e.y) (v : K) (s : g.Session) :
    VM.Offer g.tune (Stamp e.toParcel) ℕ Unit where
  toSession := s
  fluid θ := g.ink f v (θ g.tone)

variable [Press]

/-- Single with the slip of this gig, ink and tile left blank. -/
abbrev starlet (v : K) (neg : Bool) :
    VM.Single (Print.staff e.y.menu) g.tune (Stamp e.toParcel) where
  seat := g.leaf.seat
  stamp := g.pair.stamp
  l := { g.slip 0 neg v 0 0 with ink := 0 }

theorem starlet_bill (v neg) :
    (g.starlet v neg).bill = g.d neg :=
  (g.starlet v neg).purse.bill_eq.trans (g.singleHead_eq _)

theorem starlet_slip (v neg f s θ t) :
    (g.starlet v neg).slip (g.offer f v s) (g.atClocks θ t) = g.slip f neg v θ t := by
  change g.slip f neg v (g.atClocks θ t g.tone) (g.atClocks θ t g.tile) = _
  rw [g.at_tone, g.at_tile]

variable [Chief]

/-- Core setup at a snapshot. -/
structure Shows (f : Item e.y) (v : K) (s : g.Session) : Prop where
  score : s.score = g.score v
  ink : s.ink = g.request f v
  port : s.Ω = zone
  single (neg) : (g.starlet v neg).First (g.offer f v s)
  twin : g.hot → g.pair.Holds s g.cut
  noTile (c) : (s.pilot g.tile c).device.M = 0
  noTone (c) : (s.pilot g.tone c).device.M = 0
  hardM (c) : (s.pilot g.hard c).device.M = fun i j z => (e.nom v z.1 i j : KC)

omit [Press] [Chief] in
theorem Q_nom (e : Venue) (v : K) : Score.Q (e.nom.cx v) = Q e v := by
  funext z
  let f := algebraMap K KC
  let m := e.nom v z.1
  change Score.form (f.mapMatrix m)⁻¹ z.2 = f (z.2 ⬝ᵥ (m⁻¹ *ᵥ z.2))
  have eq : (f.mapMatrix m)⁻¹ = f.mapMatrix m⁻¹ := by
    rw [Matrix.inv_def, Matrix.inv_def m, ← f.map_adjugate,
      Ring.inverse_eq_inv, Ring.inverse_eq_inv, ← f.map_det, ← map_inv₀]
    exact Matrix.ext fun _ _ => (map_mul f _ _).symm
  rw [eq]
  simp only [Score.form, Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_comm _ (f (m⁻¹ i j))]
  rfl

namespace Shows

variable {g} {f : Item e.y} {v : K} {s : g.Session}
variable (h : g.Shows f v s)
include h

theorem plays : s.Plays := (h.single false).plays

theorem lead : s.ink.lead = e.nom.cx v := (h.single false).venue

theorem Q : Score.Q s.ink.lead = Gig.Q e v := by
  rw [h.lead, Q_nom]

theorem vac (neg θ t) :
    g.Vac f neg v θ t = freeze (s.react g.cut (g.d neg)) (g.atClocks θ t) := by
  rw [VM.Session.react, h.score, h.ink]; rfl

theorem w (neg θ t) :
    g.W f neg v θ t = freeze (s.trail g.cut (g.d neg)) (g.atClocks θ t) := by
  rw [VM.Session.trail, h.score, h.ink]; rfl

theorem z (θ t) :
    g.Z f v θ t = freeze (s.trail g.cut g.twin) (g.atClocks θ t) := by
  rw [VM.Session.trail, h.score, h.ink]; rfl

theorem bare (neg θ t) :
    g.Bare f neg v θ t =
      freeze ((g.starlet v neg).bare (g.offer f v s)) (g.atClocks θ t) := by
  change _ = freeze (Clocks.before (Iio g.tile) (s.trail ∅ (g.starlet v neg).bill)) _
  rw [VM.Session.trail, h.score, h.ink, g.starlet_bill, g.tile_third]; rfl

theorem bright (neg θ t) :
    g.V f neg v θ t =
      freeze ((g.starlet v neg).bright (g.offer f v s)) (g.atClocks θ t) := by
  change _ = freeze (Clocks.before (Iio g.tile) (s.gain g.hard (g.starlet v neg).bill)) _
  rw [VM.Session.gain, h.score, h.ink, g.starlet_bill, g.tile_third]; rfl

theorem member (neg) : g.d neg ∈ s.D :=
  g.starlet_bill v neg ▸ (show _ ∈ s.D from (h.single neg).member)

variable [Score.Theory] [ArcTheory] [RawTheory] [SpotTheory]
  [Stave.ShadeTheory] [FourierTheory] [Avg.SolverTheory]

theorem trace [IntegrationTheory] (neg θ t z) (hz : z ∈ zone) :
    g.W f neg v θ t z = g.Bare f neg v θ t z + g.V f neg v θ t z -
      Gig.Q e v z * Gig.trace e v (g.V f neg v θ t) z := by
  rw [h.w, h.bare, h.bright, ← h.Q, ← g.tile_third, ← g.starlet_bill v neg]
  exact (h.single neg).trace_eq h.hardM
    (show (g.atClocks θ t, z) ∈ Avg.over s.Ω from h.port.symm ▸ hz)

theorem covered (neg θ t z) (hz : z ∈ zone) (hne : g.W f neg v θ t z ≠ 0) :
    (g.slip f neg v θ t).covered z.1 := by
  rw [← g.starlet_slip v neg f s θ t]
  rw [h.w, ← g.tile_third, ← g.starlet_bill v neg] at hne
  exact (h.single neg).covered (show z ∈ s.Ω from h.port.symm ▸ hz) hne

end Shows

/-! ## Linear relations -/

theorem shows_linear
    [Score.Theory] [ArcTheory] [RawTheory] [SpotTheory]
    [Stave.ShadeTheory] [FourierTheory] [Avg.SolverTheory]
    (neg : Bool) {I : Type} [Fintype I]
    {c : I → KC} {f : I → Item e.y} {v : K} {θ : I → Dials}
    (hs : ∀ i, ∃ s, g.Shows (f i) v s)
    (he : ∀ j b, ∑ i, c i • g.ink (f i) v (θ i) j b neg = 0)
    (t : Clock Tick) : g.Linear neg c f v θ t := by
  cases isEmpty_or_nonempty I
  · constructor <;> simp
  choose s h using hs
  let F : VM.Single.Family g.tune (Stamp e.toParcel) ℕ Unit I :=
    ⟨fun i => g.offer (f i) v (s i), fun i => g.atClocks (θ i) t, t 0, c⟩
  have k : (g.starlet v neg).Opening F zone := {
    showFirst := fun i => (h i).single neg
    holds := fun i => ((h i).single neg).toHolds
    zone := fun i => (h i).port
    ct := fun i => congrFun (g.at_tile ..) 0
    tuned := {
      chord := by
        intro j _ b z
        change ∑ i, c i * (g.ink (f i) v (g.atClocks (θ i) t g.tone) j b neg z) = 0
        simp_rw [g.at_tone]
        have ez := congrFun (he j b) z
        rw [Finset.sum_apply] at ez; exact ez
      same := fun ht => False.elim (Bool.noConfusion (g.a.not_muted.symm.trans ht))
    }
  }
  constructor
  · intro x
    simp_rw [(h _).vac, ← g.tile_third, ← g.starlet_bill v neg]
    have ex := congrFun k.toAligned.linear x
    rw [Finset.sum_apply] at ex; exact ex
  · intro z hz
    simp_rw [(h _).w, ← g.tile_third, ← g.starlet_bill v neg]
    exact k.trail hz
  · intro z hz
    simp_rw [(h _).bright]
    exact k.bright hz
  · intro z _
    simp_rw [(h _).bare]
    exact k.bare z

/-! ## Clocks and slow means -/

section
omit [Press] [Chief]

theorem zero_tile (θ) :
    g.atClocks θ 0 = Function.update (0 : Clocks g.tune.key) g.tone θ := by
  have e : Function.update (0 : Clocks g.tune.key) g.tone θ g.tile = 0 :=
    Function.update_of_ne g.tile_tone.ne ..
  exact (congrArg _ e.symm).trans (Function.update_eq_self ..)

theorem free_atClocks {X Y : Type} {F : Clocks g.tune.key × X → Y}
    (h : Clocks.Free g.cut F) (c : Clocks g.tune.key) :
    freeze F c = freeze F (g.atClocks (c g.tone) (c g.tile)) := by
  apply h.eq
  rintro a ha
  rcases g.notes a with rfl|rfl|rfl|rfl
  · exact (ha g.hard_mask.le).elim
  · exact (ha (le_refl g.mask)).elim
  · exact (g.at_tile ..).symm
  · exact (g.at_tone ..).symm

theorem report_mean {X Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    {R : Report (X → Y)} {F : Clocks g.tune.key × X → Y} {v}
    (he : ∀ θ t, R v θ t = freeze F (g.atClocks θ t)) (x) :
    R.mean v x = Clocks.mean g.tone (Clocks.mean g.tile F) (0, x) :=
  Clock.mean_congr fun _ => Clock.mean_congr fun _ => congrFun (he ..) _

end

namespace Shows

variable {g} {f : Item e.y} {v : K} {s : g.Session}
variable (h : g.Shows f v s)
include h

theorem bed {m} (hm : m ≠ 0) : s.ink.bed m = 0 := by
  rw [h.ink]
  change e.series (e.test ..) v m = _
  rw [Parcel.series_test, Series.single_apply, ite_eq_right hm]

variable [Score.Theory] [RawTheory]

theorem finalE (neg x) :
    ((e.trialCast g.cell).coeff (e.sample g.a f) (g.d neg)).1 v x =
      (g.Vac f neg).mean v x := by
  rw [g.report_mean (h.vac neg)]
  change (g.score v).e (g.request f v) _ _ _ = _
  have hn : g.d neg ≠ 0 := by rw [← g.starlet_bill v]; exact (h.single neg).toHolds.ne
  rw [← h.ink, ← h.score, h.plays.final (h.member neg) hn
      (u := g.cut) (isLowerSet_Iic _) (h.bed hn),
    ← g.tone_last, Clocks.before_Iic, g.tone_fourth, Clocks.before_Iic, g.tile_third,
    (h.plays.reaction_free (h.member neg) hn _).before_eq]

omit [RawTheory] in
theorem finalHam {m} (hm : m ∈ s.D) (hne : m ≠ 0) (z) :
    ((e.trialCast g.cell).coeff (e.sample g.a f) m).2 v z =
      s.trail univ m (0, z) := by
  change (g.score v).ham (g.request f v) _ _ _ = _
  rw [← h.ink, ← h.score, ← h.plays.ham_final hm (h.bed hne)]

variable [ArcTheory] [SpotTheory] [Stave.ShadeTheory] [FourierTheory] [Avg.SolverTheory]

theorem later {a} (ha : g.hard < a) (neg) (c : Clocks g.tune.key) (z) (hz : z ∈ zone) :
    s.trail (Iic a) (g.d neg) (c, z) =
      Clocks.mean a (s.trail (Iio a) (g.d neg)) (c, z) := by
  rw [← g.starlet_bill v neg]
  exact (h.single neg).later ha (show (c, z) ∈ Avg.over s.Ω by rw [h.port]; exact hz)

theorem finalH (neg z) (hz : z ∈ zone) :
    ((e.trialCast g.cell).coeff (e.sample g.a f) (g.d neg)).2 v z =
      (g.W f neg).mean v z := by
  have hn : g.d neg ≠ 0 := by rw [← g.starlet_bill v]; exact (h.single neg).toHolds.ne
  rw [h.finalHam (h.member neg) hn, g.report_mean (h.w neg),
    ← g.tone_last, h.later (g.hard_tile.trans g.tile_tone) _ _ _ hz,
    g.tone_fourth, ← g.tile_third]
  exact Clocks.mean_congr fun _ => h.later g.hard_tile _ _ _ hz

end Shows

/-! ## Generators and crossed formula -/

omit [Press] [Chief] in
abbrev atTone (θ : Dials) : Clocks g.tune.key :=
  Function.update (0 : Clocks g.tune.key) g.tone θ

def tileRay (s : g.Session) (θ : Dials) : Ray (Stamp e.toParcel) Tick :=
  s.frameRay g.tile (g.atTone θ)

def toneRay (s : g.Session) : Ray (Stamp e.toParcel) (Fin 5) :=
  s.frameRay g.tone 0

namespace Shows

variable {g} {f : Item e.y} {v : K} {s : g.Session}
variable (h : g.Shows f v s)
include h

theorem tileW (neg θ) :
    freeze ((g.tremor f v).tileW neg) θ = (g.tileRay s θ).H (g.d neg) := by
  unfold tileRay; rw [s.frame_input, VM.Session.ham, h.score, h.ink, g.tile_third]
  rfl

theorem toneW (neg) :
    (g.tremor f v).toneW neg = (g.toneRay s).H (g.d neg) := by
  unfold toneRay; rw [s.frame_input, VM.Session.ham, h.score, h.ink]
  funext z
  simp only [tremor, g.zero_tile]
  rfl

theorem tileG (neg θ) :
    freeze ((g.tremor f v).tileG neg) θ = (g.tileRay s θ).G none 0 (g.d neg) := by
  refine Eq.trans ?_ (h.plays.frame_gen g.tile (g.atTone θ) 0 (g.d neg)).symm
  rw [VM.Session.gen, h.score, h.ink]
  rfl

theorem toneG (neg) :
    (g.tremor f v).toneG neg = (g.toneRay s).G none 0 (g.d neg) := by
  refine Eq.trans ?_ (h.plays.frame_gen g.tone 0 0 (g.d neg)).symm
  rw [VM.Session.gen, h.score, h.ink]
  funext z; simp only [tremor, g.zero_tile]; rfl

variable [Score.Theory] [ArcTheory] [Avg.SolverTheory]
variable (hot : g.hot)
include hot

theorem tileTwin (θ) : (g.tileRay s θ).Twin zone g.twin g.d := by
  rw [← h.port]
  exact (h.twin hot).twin g.mask_tile.not_ge (g.atTone θ)

theorem toneTwin : (g.toneRay s).Twin zone g.twin g.d := by
  rw [← h.port]
  exact (h.twin hot).twin (g.mask_tile.trans g.tile_tone).not_ge 0

theorem tileReady (θ) : (g.tileRay s θ).Ready zone g.twin := by
  rw [← h.port]
  exact (h.twin hot).ray g.tile (g.atTone θ)

theorem toneReady : (g.toneRay s).Ready zone g.twin := by
  rw [← h.port]
  exact (h.twin hot).ray g.tone 0

/-- The tone sees exactly tile mean at singles. -/
theorem mean (neg θ z) (hz : z ∈ zone) :
    (g.tremor f v).toneW neg (θ, z) = Clock.mean (freeze ((g.tremor f v).tileW neg) θ) z := by
  rw [h.tileW, h.toneW]
  calc
    _ = s.ham (Iio g.tone) (g.d neg) (g.atTone θ, z) := rfl
    _ = (g.tileRay s θ).turn (g.d neg) z := by rw [g.tone_fourth]; exact s.turn ..
    _ = _ := ((h.tileTwin hot θ).atom neg).turn (h.tileReady hot θ) hz

/-- Tile homological equation. -/
theorem tile_eq (neg θ t z) (hz : z ∈ zone) :
    Avg.br (inert (Gig.Q e v)) (freeze ((g.tremor f v).tileG neg) θ) (t,z) =
      -(s.pilot g.tile (g.atTone θ)).device.χ z *
        Clock.osc (freeze ((g.tremor f v).tileW neg) θ) (t,z) := by
  rw [h.tileG, h.tileW, ← h.Q]
  have tw := h.tileTwin hot θ
  exact (tw.atom neg).equation (h.tileReady hot θ) (tw.le _) hz

theorem tone_eq (neg θ z) (hz : z ∈ zone) :
    Avg.br (inert (Gig.Q e v)) ((g.tremor f v).toneG neg) (θ,z) =
      -(s.pilot g.tone 0).device.χ z *
        Clock.osc ((g.tremor f v).toneW neg) (θ,z) := by
  rw [h.toneG, h.toneW, ← h.Q]
  have tw := h.toneTwin hot
  exact (tw.atom neg).equation (h.toneReady hot) (tw.le _) hz

theorem step_tile (θ z) (hz : z ∈ zone) :
    s.trail (Iio g.tone) g.twin (g.atTone θ, z) =
      Clock.mean (Function.uncurry (g.Z f v θ)) z +
      (g.tremor f v).tileFlux θ z := by
  rw [g.tone_fourth, s.trail_step, g.tile_third,
    (s.frameRay ..).turn_plain _ (h.noTile _), Pi.add_apply, add_sub_cancel_left]
  congr 1
  · exact Clock.mean_congr fun t => congrFun (h.z θ t).symm z
  · unfold Tone.Tremor.tileFlux
    simp_rw [h.tileW, h.tileG]
    exact (h.tileTwin hot θ).gain (h.tileReady hot θ) hz

/-- Twin formula for the effective coefficient. -/
theorem flux (z) (hz : z ∈ zone) :
    (g.item f).2 v z = (g.Z f).mean v z + (g.tremor f v).flux z := by
  have hp := h.twin hot
  have hn : g.twin ≠ 0 := MI.size_pos.mp (hp.ok.size.symm ▸ (by decide : 0 < 50))
  unfold item Venue.item Parcel.select
  dsimp only
  rw [ite_eq_left hot]
  rw [h.finalHam hp.member hn, ← g.tone_last, s.trail_step,
    (s.frameRay ..).turn_plain _ (h.noTone _), Pi.add_apply, add_sub_cancel_left,
    Tone.Tremor.flux, Pi.add_apply, ← add_assoc]
  congr 1
  · rw [Report.mean, ← Pi.add_apply, ← Clock.mean_add]
    exact Clock.mean_congr fun θ => h.step_tile hot θ z hz
  · rw [funext h.toneW, funext h.toneG]
    exact (h.toneTwin hot).gain (h.toneReady hot) hz

end Shows

/-! ## Prices -/

omit [Press] [Chief] in
theorem fee_room (e : Venue) : 10^4 * cost e ≤ fee e.y / 4 := by
  unfold cost fee
  yearprice []

abbrev Theater.session {g : Gig e} (s : g.Theater) (v : K) : g.Session :=
  ⟨s.H, s.L, s.G, s.k, Parcel.point v⟩

def guarded (f : Item e.y) (v) (s : g.Session) :=
  ∀ neg θ, ((g.starlet v neg).off (g.offer f v s) g.twin θ).Barrier s

structure Starring (w : ℝ) (f : Item e.y) (s : g.Theater) : Prop
    extends Theater.Admitted g w f s where
  shows (v) : g.Shows f v (s.session v)
  guard (v) : g.hot → g.guarded f v (s.session v)
  upper (neg) : g.hot → s.τ.p (g.d neg) ≤ g.value w + fee e.y / 4

namespace Starring
variable {g} {w : ℝ} {f : Item e.y} {s : g.Theater}
variable (h : g.Starring w f s)
include h

theorem budget (v) : (s.session v).Budget s.τ (cost e) :=
  ⟨(h.shows v).plays, h.price, h.funds _⟩

variable [Score.PriceTheory]

variable [RawTheory] [Score.Theory] {G : ℝ} {v : K}

omit [Score.PriceTheory] in
set_option backward.isDefEq.respectTransparency.types false in
theorem tiny (ht : g.tiny w f G v) (neg) :
    Price (g.value w + G) ((s.session v).react g.cut (g.d neg)) := by
  have a := h.shows v
  have hf := g.free_atClocks (a.plays.reaction_free (a.member neg) (h.single neg).1 g.cut)
  rintro ⟨c, x⟩
  have p := ht neg (c g.tone) (c g.tile) x
  rw [a.vac, ← hf] at p
  exact p

theorem boost [ArcTheory] [Avg.SolverTheory]
    (hot : g.hot) (ht : g.tiny w f G v) : g.Boost w f G v := by
  have a := h.shows v
  have zone' : zone ⊆ (s.session v).Ω := a.port.ge
  have p := a.twin hot
  constructor
  · intro neg θ t z hz
    have b := p.feedback (b := neg) (h.tiny ht neg)
    rw [a.w]
    change Price _ ((g.score v).ham (g.request f v) g.cut _ _ - _)
    rw [← a.score, ← a.ink]
    apply (b _ (zone' hz)).mono
    linarith only [fee_room e, h.price.vac, h.price.opt, (h.budget v).pos]
  · intro neg θ t z hz hc
    rw [a.z]
    let δ := G - fee e.y / 2
    have e₁ : s.τ.p (g.d neg) + δ ≤ g.value w + G - s.H.w := by
      unfold δ
      linarith only [h.upper neg hot, fee_room e, h.price.vac, (h.budget v).pos]
    rw [← g.starlet_slip _ _ _ (s.session v)] at hc
    let U := ((g.starlet v neg).off (g.offer f v (s.session v)) g.twin (g.atClocks θ t)).U
    apply (p.estimate (b := neg) (h.tiny ht neg) e₁ (h.budget v)
      (h.twin hot).2.1 (θ := g.atClocks θ t) (U := U)
      (h.guard v hot neg _) (zone' hz) hc).mono
    change _ ≤ s.τ.p g.twin + (G - fee e.y / 2)
    linarith only [(h.twin hot).2.2]

end Starring
end Gig
end

/-!
# Hiring for the four-note calculation

With an eligible gig we can hire a troupe for it, complete with
prices, optical visibility, and the charge and sharp width guarantees at
the hard-mask cut. The VM is now available for use. In particular:

* Every wallet single is an isolated order on this stage.
* Settlement at the hard-mask cut knocks out every unpaid term
  below the twin degree.
* Shots off coverage have the barrier property for boosting.
-/

section
namespace VM.Session

open ZoomCalc

variable [Zoom] {t : Tune} {σ β ρ : Type} [Finite σ]

theorem trail_formula (a : Session t σ β ρ) (u n) :
    a.trail u n = a.ham u n - Clocks.before u (a.ham ∅ n - a.trail ∅ n) := by
  let D := Score.dq (Θ := Clocks t.key) a.ink.lead
  change a.ham u n - D (a.score.h a.ink u n) = a.ham u n - Clocks.before u
    (a.ham ∅ n - (a.ham ∅ n - D (a.score.h a.ink ∅ n)))
  rw [sub_sub_cancel, Score.h_empty]
  congr 1
  funext ⟨θ,z⟩
  exact (Clocks.before_map_congr (x := z.1) (y := z)
    (f := a.score.fabric a.ink n) (k := D _)
    ((VM.dqLinear a.ink.lead z).restrictScalars K) (fun _ _ => rfl)).symm

end VM.Session
end

namespace Gig

open ZoomCalc Pen Credit Crown Set

variable [Request] [Design] [Forecast] [Zoom]

variable {e : Venue} (g : Gig e)

abbrev cast := e.trialCast g.cell
abbrev sample (f : Item e.y) := e.sample g.a f
abbrev orders (f) := g.board.plays (g.sample f)
abbrev agent (l) := e.agent g.board l
abbrev weight (e : Venue) := e.trialFee
abbrev τ (l) (w) := (g.agent l).tariff (g.agent l).D (weight e w)

structure Stage (l : Lease) (w : ℝ) (f : Item e.y) where
  t : Troupe e g.board l
  G : (g.agent l).board.Stack

variable {g} {l : Lease} {w : ℝ} {f : Item e.y}

namespace Play
variable (h : g.Play l w f)
include h

theorem legal : g.cast.Legal l :=
  Venue.trial_legal h.ok (Parcel.active_through h.active) h.lease

theorem buys : g.board.Buys e l w (g.sample f) :=
  Venue.sample_buys h.ok h.lease h.eligible

theorem face (neg) : MI.weight (weight e w) (g.d neg) = g.value w := by
  rw [d, weight, Parcel.trialFee_degree, (Parcel.mem_active.mp h.active).2]
  unfold value
  cases g.a.task.solo
  · exact add_comm (24 * _) w
  · exact add_comm (2 * _) w

end Play
variable (g)

theorem depth (e : Venue) : 50 ≤ e.y.depth := by yearprice []

theorem d_ne (neg) : g.d neg ≠ 0 := Parcel.degree_nonzero _ _ _ _

theorem twin_ne : g.twin ≠ 0 :=
  fun h => g.d_ne _ ((add_eq_zero.mp h).1)

theorem size_d (neg) : (g.d neg).size ≤ 25 := Parcel.size_degree_le ..

theorem size_twin : g.twin.size ≤ 50 := by
  rw [twin, MI.size_add]; exact Nat.add_le_add (g.size_d _) (g.size_d _)

theorem d_small (neg) : (g.d neg).size ≤ e.y.depth :=
  (g.size_d neg).trans ((by decide : 25 ≤ 50).trans (depth e))

theorem twin_small : g.twin.size ≤ e.y.depth := g.size_twin.trans (depth e)

theorem price (l w n) :
    (g.τ l w).p n = MI.weight (weight e w) n - n.size * (e.y.x * c 155.1) +
      (e.y.x * c 155.1) / 2 := by
  let q := (g.agent l).meter
  change q.wt (weight e w) n + q.half = _
  rw [q.wt_eq]
  rfl

theorem estimate (l w) {n : e.Index} (hn : n.size ≤ 50) :
    MI.weight (weight e w) n - fee e.y / 2 ≤ (g.τ l w).p n ∧
    (g.τ l w).p n ≤ MI.weight (weight e w) n + fee e.y / 4 := by
  rw [g.price]; unfold fee
  constructor <;> yearprice [hn]

variable {g}

namespace Play
variable (h : g.Play l w f)
include h

theorem d_price (neg) :
    g.value w - fee e.y / 2 ≤ (g.τ l w).p (g.d neg) ∧
    (g.τ l w).p (g.d neg) ≤ g.value w + fee e.y / 4 :=
  (h.face neg) ▸ g.estimate l w ((g.size_d neg).trans (by decide))

theorem twin_price : 2 * g.value w - fee e.y / 2 ≤ (g.τ l w).p g.twin := by
  simpa only [twin, MI.weight_add, h.face, two_mul] using (g.estimate l w g.size_twin).1

end Play

variable [Press] [Chief]

namespace Stage
variable (s : g.Stage l w f)

abbrev u := s.t.user

abbrev hall : g.Theater where
  H := (g.agent l).hall
  L := s.u.lines 0
  G := (g.agent l).board.cuts s.G
  k := s.u.ink 0 (g.orders f)
  τ := g.τ l w

abbrev session (v) := s.hall.session v

structure Ready : Prop extends g.Play l w f where
  permit : s.t.Permit s.G g.cast

theorem make [Credit.Theory] (h : g.Play l w f) :
    ∃ s : g.Stage l w f, s.Ready := by
  obtain ⟨t,G,hg⟩ := h.legal.admit
  exact ⟨⟨t,G⟩, h, hg⟩

namespace Ready
variable {s} (h : s.Ready)
include h

theorem built : s.u.Built 0 s.G := h.permit.built

theorem use : s.u.Use (g.orders f) := h.permit.use h.toPlay.buys

theorem bill (b) :
    s.u.Bill (g.orders f) b (g.agent l).D (weight e w) :=
  h.permit.test_bill h.eligible e.nom b

theorem played : s.hall.H.Played s.hall.L s.hall.G s.hall.k :=
  h.built.played h.use

theorem score (b) : s.hall.H.score s.hall.L b = g.score (b.2 ()) :=
  (h.built.booking.score 0 _).trans (h.permit.badge.assigned.score b)

theorem request (b) : s.hall.k b = g.request f (b.2 ()) :=
  h.permit.badge.assigned.ink _ _

end Ready

theorem lead (b) : (s.hall.k b).lead = e.nom.cx (b.2 ()) :=
  Parcel.series_zero e.toParcel (g.sample f) _

theorem bed (b) {m} (hm : m ≠ 0) : (s.hall.k b).bed m = 0 := by
  change e.series (e.test e.nom g.a f) (b.2 ()) m = 0
  rw [Parcel.series_test, Series.single_apply]
  exact ite_eq_right hm

theorem quiet (b m a) (ha : a ≠ g.hard) : (s.hall.k b).seed a m = 0 := by
  change (s.u.ink 0 (g.orders f) b).seed a m = 0
  rcases g.notes a with rfl|rfl|rfl|rfl
  · exact (ha rfl).elim
  · erw [s.u.seed_pen 0 _ b g.leaf 1]; rfl
  · erw [s.u.seed_pen 0 _ b g.leaf 2]; rfl
  · erw [s.u.seed_tone 0 _ b g.board.rings (0 : Fin 1)]; rfl

omit [Press] [Chief] in
theorem pre (g : Gig e) : Iio g.leaf.seat.packet = ∅ := by
  refine eq_empty_of_forall_notMem fun i => ?_
  cases i using g.board.plan.packetCases with
  | pen i =>
    rw [g.leaf_unique i]
    exact lt_irrefl g.leaf.seat.packet
  | tone => exact (g.leaf.lt_tone _).not_gt
  | guest h => cases h

abbrev rig (g : Gig e) (l) := (g.agent l).rig 0 g.leaf

theorem pilot (j) :
    (s.hall.L (g.leaf.seat.note j)).pilot = (rig g l).pilot j :=
  congrArg Score.Line.pilot (s.u.lines_pen 0 g.leaf j)

namespace Ready
variable {s} (h : s.Ready)
include h

theorem bonus :
    (rig g l).Bonus ((g.agent l).setup s.u.book g.leaf)
      (g.agent l).board (s.G ∅) (s.G (Iic g.leaf.seat.packet)) := by
  rw [← pre g]
  exact h.built.bonus g.leaf

theorem hard :
    AxisVisible g.key g.liberated .hard g.tileClock
      s.hall.H.D (s.hall.G ∅) g.hard (s.hall.L g.hard).pilot := by
  erw [s.pilot 0]
  exact h.bonus.hard

theorem mask :
    AxisVisible g.key g.liberated .mask g.tileClock
      s.hall.H.D (s.hall.G ∅) g.mask (s.hall.L g.mask).pilot := by
  erw [s.pilot 1]
  exact h.bonus.mask

theorem tile :
    AxisVisible g.key g.liberated .tile (fun _ => 0)
      s.hall.H.D (s.hall.G ∅) g.tile (s.hall.L g.tile).pilot := by
  erw [s.pilot 2]
  exact h.bonus.tile

theorem illum [FocusTheory] (b) : (g.liberated b).IllumAt g.key g.gear zone := by
  have a := (h.built.approved.prepared g.leaf b.1).free
  have m := h.built.licensed.aperture.relax true
  exact FocusTheory.illum a.good a.aligned a.mill (m.deserves _ _) b.2 zone
    (fun z hz => (ExactPrice.price hz).mono (neg_nonpos.mpr (g.key.pos 0).le))
    (m.ports.low b)

theorem admitted [FocusTheory] : Theater.Admitted g w f s.hall where
  played := h.played
  price := (h.bill (Parcel.point 0)).pricePlan
  funds b := (h.bill b).funds h.built.credible h.built.allows
  single neg := ⟨g.d_ne _, g.d_small _, (h.toPlay.d_price neg).1⟩
  twin _ := ⟨g.twin_ne, g.twin_small, h.toPlay.twin_price⟩
  score := h.score
  request := h.request
  lead := s.lead
  port _ := rfl
  wide := wide_zone (g.key.pos 10).le
  illum := h.illum
  hard := h.hard
  mask := h.mask

theorem tone (b θ) : (s.hall.L g.tone).pilot b θ = e.pilot (b.2 ()) := by
  change (s.u.lines 0 _).pilot b θ = _
  erw [s.u.lines_tone 0 g.board.rings (0 : Fin 1), h.permit.badge.assigned.part]
  rfl

omit h in
private theorem paint {kind ct a}
    (ha : AxisVisible g.key g.liberated kind ct s.hall.H.D (s.hall.G ∅) a
      (s.hall.L a).pilot)
    (b θ) : Ray.Paint ((s.hall.L a).pilot b θ).device := by
  obtain ⟨_,_,ha⟩ := ha
  rw [(ha b θ).2.1]
  exact ⟨_,rfl⟩

theorem painted (v) : (s.session v).Painted := by
  intro a θ
  change Ray.Paint ((s.hall.L a).pilot (Parcel.point v) θ).device
  rcases g.notes a with rfl|rfl|rfl|rfl
  · exact paint h.hard _ _
  · exact paint h.mask _ _
  · exact paint h.tile _ _
  · rw [h.tone]
    exact ⟨_,rfl⟩

theorem settles : s.u.Settles (g.orders f) g.cut :=
  h.permit.mask h.toPlay.buys g.leaf (e.trial_last g.cell) (isLowerSet_Iic _) self_mem_Iic

theorem scores (v) : (s.session v).score = s.u.score (Parcel.point v) :=
  h.built.booking.score 0 _

theorem plays (v) : (s.session v).Plays := h.played

omit [Press] [Chief] h in
private theorem member {m : e.Index} (hm : m ≤ g.twin) : m.size ≤ e.y.depth :=
  (MI.size_mono hm).trans g.twin_small

theorem twin (v) (hot : g.hot) : g.pair.Holds (s.session v) g.cut where
  plays := h.plays v
  paint := h.painted v
  ok := g.pair_ok hot
  lower := isLowerSet_Iic _
  member := g.twin_small
  bed _ := s.bed _
  slow _ a ha := s.quiet _ _ a (by rintro rfl; exact ha g.hard_mask.le)
  metric hm hp := by
    rw [h.scores]
    exact not_not.mp fun hne => hp (h.settles.h (i := g.leaf) (member hm) (Board.loose _) hne)
  ham hm hp := by
    rw [VM.Session.ham, h.scores]
    exact not_not.mp fun hne => hp (h.settles.ham (i := g.leaf) (member hm) (Board.loose _) hne)

theorem cert_pen (v j θ) :
    Certified g.key (g.snap v) ((g.snap v).Read (g.tileClock θ))
      ((s.session v).pilot (g.leaf.seat.note j) θ) := by
  change Certified _ _ _ ((s.u.lines 0 _).pilot (Parcel.point v) θ)
  rw [User.pilot_pen]
  exact (h.built.approved.static g.leaf (Parcel.point v)).pilot g.leaf.seat j θ

theorem cert (v) {a} (ha : a ≤ g.mask) (θ) :
    Certified g.key (g.snap v) ((g.snap v).Read (g.tileClock θ)) ((s.session v).pilot a θ) := by
  rcases g.notes a with rfl|rfl|rfl|rfl
  · exact h.cert_pen _ 0 θ
  · exact h.cert_pen _ 1 θ
  · exact (g.mask_tile.not_ge ha).elim
  · exact ((g.mask_tile.trans g.tile_tone).not_ge ha).elim

end Ready

/-! ## Isolated orders -/

abbrev order (v : K) (neg : Bool) : WZ.Order s.u where
  b := Parcel.point v
  i := g.leaf
  book := g.a.batch
  neg := neg

omit [Press] [Chief] in
theorem order_d (v neg) : (s.order v neg).d = g.d neg := g.singleHead_eq _

namespace Ready
variable {s} (h : s.Ready)
include h

theorem isolated (v neg) : (s.order v neg).Isolated (g.orders f) where
  use := h.use
  bed _ := s.bed _
  tone _ _ _ _ := rfl

variable [Equations] [Armor.Theory] [FourierTheory]

theorem opened (v neg) : (s.order v neg).Open s.G :=
  (s.order v neg).opened h.built (by rw [s.order_d]; exact g.d_small _)

theorem first (v neg) : (g.starlet v neg).First (g.offer f v (s.session v)) where
  toHolds := (h.opened v neg).holds (h.isolated v neg) (s.lead _)
  first := g.hard_first
  painted := h.painted v

theorem shows (v) : g.Shows f v (s.session v) where
  score := h.score _
  ink := h.request _
  port := rfl
  single := h.first v
  twin := h.twin v
  noTile θ := h.tile.traceM (Parcel.point v) θ
  hardM θ := h.hard.traceM (Parcel.point v) θ
  noTone θ := by
    change ((s.hall.L g.tone).pilot (Parcel.point v) θ).device.M = _
    rw [h.tone]; rfl

variable [SpotTheory] [Stave.ShadeTheory]

theorem guard (v) : g.guarded f v (s.session v) :=
  fun neg θ => (h.first v neg).toHolds.barrier g.hard_first g.twin θ
    (fun _ _ => s.bed _)
    (fun _ _ => s.quiet _ _)
    (fun m _ cm => (s.order v neg).seed h.use (e.nom.cx v) θ cm m)
    (fun _ ha => h.cert v ha)

theorem starring [FocusTheory] : g.Starring w f s.hall where
  shows := h.shows
  guard v _ := h.guard v
  upper neg _ := (h.toPlay.d_price neg).2
  __ := h.admitted

end Ready

abbrev offer (v) := g.offer f v (s.session v)
abbrev coupon (v neg θ) := (g.starlet v neg).coupon (s.offer v) θ
abbrev view (v neg θ) := (g.starlet v neg).view (s.offer v) θ

/-- Summary: stage with VM credentials, ready to read. -/
structure Live : Prop extends s.Ready, g.Starring w f s.hall where
  badge (v neg) : (g.starlet v neg).Badge (s.offer v)
  good (v neg θ) : (s.coupon v neg θ).Good

theorem Ready.live {s} (h : (s : g.Stage l w f).Ready)
    [Equations] [Armor.Theory] [FourierTheory] [SpotTheory]
    [Stave.ShadeTheory] [FocusTheory] [ArcTheory] [Score.Theory]
    [Logic.Theory] [RawTheory] :
    s.Live where
  toReady := h
  toStarring := h.starring
  badge v neg := (h.opened v neg).badge h.use (e.nom.cx v)
  good v neg θ := (h.first v neg).toHolds.good
    ((h.opened v neg).badge h.use (e.nom.cx v))
    (h.opened v neg).tests (by
      change (g.snap v).Accepts _ (e.nom.cx v)
      rw [← s.lead (Parcel.point v)]
      exact h.use.accepts.pen g.leaf (Parcel.point v)) θ

/-! ## Grammar placement including excision

The fastest scalar grammar is sliced over spectators. The optical
one is the corresponding tint.
-/

open DSL Lucid Avg

abbrev G₀ := s.hall.G ∅
abbrev optics := s.hall.H.opt s.G₀
abbrev D := s.hall.H.D

/-- Session with arbitrary panel parameter. -/
abbrev atCase (b : Parcel.Case) : g.Session := { s.session (b.2 ()) with b }

abbrev ham (u n b) := (s.atCase b).ham u n
abbrev react (u n b) := (s.atCase b).react u n
abbrev gen (a ℓ n b) := (s.atCase b).gen a ℓ n
abbrev trail (u n b) := (s.atCase b).trail u n
abbrev gain (a n b) := (s.atCase b).gain a n

structure Rating (n) (p : ℝ) : Prop where
  mem : n ∈ s.D
  nonzero : n ≠ 0
  cost (b) :
    (s.atCase b).score.Cost (s.atCase b).ink zone n p p p

/-- Paid optical field in the tinted grammar. -/
structure Satin (n) (p : ℝ) (F : Parcel.Case → GO g.tune.key) : Prop where
  mem : n ∈ s.D
  tint : s.optics.G n F
  paid (b) : Raw.Above zone p (F b)

namespace Live
variable {s} (h : s.Live)
include h

theorem runs (b) : (s.atCase b).Plays := h.toStarring.played

theorem hall_ok : s.hall.H.OK := h.toStarring.played.chain.ok

theorem base : s.hall.H.Stage (g.tune.cut ∅) s.G₀ :=
  h.toStarring.played.chain.stage isLowerSet_empty

section
variable [Score.PriceTheory]

theorem rating {n p} (hn : n ∈ s.D) (hn0 : n ≠ 0)
    (hp : p ≤ s.hall.τ.p n - 10^4 * cost e) :
    s.Rating n p where
  mem := hn
  nonzero := hn0
  cost b := by
    have k := h.toStarring.played.cost h.toStarring.price (h.toStarring.funds b) hn hn0
    exact k.mono hp (by linarith only [hp, (h.toStarring.budget 0).pos]) (by
      linarith only [hp, h.toStarring.price.reserve, (h.toStarring.budget 0).pos])

theorem single_rating (neg) : s.Rating (g.d neg) (g.value w - fee e.y) :=
  let k := h.toStarring.single neg
  h.rating k.2.1 k.1 (by linarith only [k.2.2, fee_room e, (h.toStarring.budget 0).pos])

theorem twin_rating (hot : g.hot) : s.Rating g.twin (2 * g.value w - fee e.y) :=
  let k := h.toStarring.twin hot
  h.rating k.2.1 k.1 (by linarith only [k.2.2, fee_room e, (h.toStarring.budget 0).pos])

omit [Press] [Chief] [Score.PriceTheory] h in
private theorem empty_cut (u) : g.tune.cut ∅ ⊆ u := fun _ ha => ha.elim

theorem gen_tint {n} (hn : n ∈ s.D) (a ℓ) :
    s.optics.G n (s.gen a ℓ n) :=
  h.toStarring.played.generator_ok isLowerSet_empty (empty_cut _) hn ℓ

theorem gen {n p} (r : s.Rating n p) (a ℓ) : s.Satin n p (s.gen a ℓ n) :=
  ⟨r.mem, h.gen_tint r.mem a ℓ, fun b => (r.cost b).generator a ℓ⟩

end

variable [Score.Theory]

theorem master : Logic.Master s.D s.G₀.sliced s.hall.H.w :=
  (h.runs (Parcel.point 0)).master

theorem optics_master : s.optics.Master :=
  (h.runs (Parcel.point 0)).guided.opt isLowerSet_empty

theorem ham_tint {u} (hu : IsLowerSet u) {n} (hn : n ∈ s.D) :
    s.optics.G n (s.ham u n) :=
  ((h.runs (Parcel.point 0)).correct.ham isLowerSet_empty hu (empty_cut _)).ok n hn

theorem ham {u} (hu : IsLowerSet u) {n p} (r : s.Rating n p) : s.Satin n p (s.ham u n) :=
  ⟨r.mem, h.ham_tint hu r.mem, fun b => (r.cost b).ham hu⟩

theorem add {n p F G} (hf : s.Satin n p F) (hg : s.Satin n p G) : s.Satin n p (F + G) :=
  ⟨hf.mem, h.optics_master.add hf.mem hf.tint hg.tint,
    fun b x hx => (hf.paid b x hx).add (hg.paid b x hx)⟩

theorem neg {n p F} (hf : s.Satin n p F) : s.Satin n p (-F) :=
  ⟨hf.mem, by simpa using h.optics_master.smul hf.mem hf.tint (-1),
    fun b x hx => (hf.paid b x hx).neg⟩

theorem sub {n p F G} (hf : s.Satin n p F) (hg : s.Satin n p G) : s.Satin n p (F - G) := by
  rw [sub_eq_add_neg]; exact h.add hf (h.neg hg)

theorem gain [Score.PriceTheory] {n p} (r : s.Rating n p) (a) :
    s.Satin n p (s.gain a n) := by
  let F := fun ℓ b => (s.atCase b).score.flux (s.atCase b).ink a ℓ n
  have e : s.gain a n = ∑ ℓ ∈ Finset.range n.size, F ℓ :=
    funext fun b => (Finset.sum_apply b _ F).symm
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => h.add)
    ⟨r.mem, h.optics_master.zero r.mem, fun _ _ _ => Price.zero⟩ (fun ℓ _ => ?_)
  exact ⟨r.mem, h.toStarring.played.flux_ok isLowerSet_empty (empty_cut _) r.mem ℓ,
    fun b => (r.cost b).flux a ℓ⟩

theorem sheet_before {u} (hu : IsLowerSet u) {n Y} (hn : n ∈ s.D) (hy : s.G₀ n Y) :
    s.G₀ n (Sheet.before u Y) := by
  have hy' : s.G₀.sliced n Y.slice := hy
  simpa only [Grammar.sliced, Sheet.gather_before] using! h.master.before hn hy' hu

theorem react_OK [RawTheory] {u} (hu : IsLowerSet u) {n} (hn : n ∈ s.D) (hn0 : n ≠ 0) :
    Logic.OK s.G₀.sliced n (s.react u n) := by
  have k := h.runs (Parcel.point 0)
  have e := funext fun b => (h.runs b).reaction hn hn0 u
  rw [show s.react u n = _ from e]
  exact h.master.ok_before hn (h.master.ok_dens _ k.works.lambda (k.fits_excise hn0 none) hn) hu

variable [LucidTheory]

theorem before [RawTheory] {u} (hu : IsLowerSet u) {n p F} (hf : s.Satin n p F) :
    s.Satin n p (fun b => Clocks.before u (F b)) where
  mem := hf.mem
  tint := Lucid.before hf.tint (fun _ => h.sheet_before hu hf.mem)
  paid b := by
    rintro ⟨c,z⟩ hz
    have hw := (h.optics_master.well hf.mem hf.tint b).lifts
    exact RawTheory.before_price_at (f := F b) (x := z)
      (hw.comp (.pair .id (.const z)) (fun _ _ => hz))
      (fun _ => hf.paid b _ hz) u c

omit [Score.Theory] in
/-- A polynomial example of a weave. -/
theorem quadratic {n} {F : Parcel.Case → GM g.tune.key}
    (hn : n ∈ s.D) (hf : Logic.OK s.G₀.sliced n F) :
    weave s.hall.H.ether (s.G₀ n) (Vista.gather
      (fun b z => Score.form (F b (z.1,z.2.1)) z.2.2)) := by
  let Y := fun i j => Sheet.gather (fun b z => F b z i j)
  let P := fun i j => (Backdrop.momentum i * Backdrop.momentum j : Backdrop ℕ Unit)
  have e : Vista.gather (fun b z => Score.form (F b (z.1,z.2.1)) z.2.2) =
      ∑ i, ∑ j, (P i j).showOn * record (Y i j) := by
    funext b z
    simp only [Vista.gather, Score.form, Finset.sum_apply, mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [e]
  refine Hull.sum fun i _ => Hull.sum fun j _ => ?_
  have a := h.hall_ok.fluid
  have hp : s.hall.H.ether (P i j) := a.mul (a.momentum _) (a.momentum _)
  obtain ⟨_,b⟩ := a.width
  exact Lucid.simple hp (hf i j) (fun c => (b _ hp c).lifts)
    (fun c => (h.base.vigil.uniform hn (hf i j) c).lifts)

theorem trail₀ [RawTheory] {n p} (r : s.Rating n p) : s.Satin n p (s.trail ∅ n) := by
  have paid b : Raw.Above zone p (s.trail ∅ n b) := (r.cost b).trailing isLowerSet_empty
  refine ⟨r.mem, tint.of_weave ?_ paid, paid⟩
  have e : s.trail ∅ n = fun b => (s.atCase b).blank n n :=
    funext fun b => (h.runs b).blank r.nonzero
  rw [e]
  exact h.quadratic r.mem (h.master.ok_upper
    ((h.runs (Parcel.point 0)).fits_excise r.nonzero none) r.mem)

theorem trail [RawTheory] {u} (hu : IsLowerSet u) {n p} (r : s.Rating n p) :
    s.Satin n p (s.trail u n) := by
  have e : s.trail u n =
      s.ham u n - (fun b => Clocks.before u ((s.ham ∅ n - s.trail ∅ n) b)) := by
    exact funext fun b => (s.atCase b).trail_formula u n
  rw [e]; exact h.sub (h.ham hu r) (h.before hu (h.sub (h.ham isLowerSet_empty r) (h.trail₀ r)))

end Live

/-! ## Peeling and visibility of the single -/

abbrev ticket (v neg θ) := (g.starlet v neg).slip (s.offer v) θ

namespace Live
variable {s} (h : s.Live)
include h

theorem first (v neg) : (g.starlet v neg).First (s.offer v) :=
  (h.toStarring.shows v).single neg

variable {v : K} {neg : Bool} (θ : Clocks g.tune.key)

theorem bill_mem (v neg) : (g.starlet v neg).bill ∈ s.D := (h.first v neg).member

theorem wallet_mem (v neg S) : (g.starlet v neg).wallet S ∈ s.D :=
  h.hall_ok.down.mem (h.bill_mem v neg) (Purse.wallet_le _ _)

variable [LucidTheory] [Score.Theory]

/-- Periodicity and regularity at the mask clock come from evaluating
optical fields in the tint. -/
private theorem visible {n F} {S f'} (hn : n ∈ s.D) (hf : s.optics.G n F)
    (eq : ∀ cm z, z ∈ zone → f' cm z = F (Parcel.point v) ((g.starlet v neg).play θ cm 0, z))
    (shows : ∀ cm z, z ∈ zone → f' cm z ≠ 0 → (s.ticket v neg θ).Shows cm S z.1) :
    Coupon.View.Visible (s.ticket v neg θ) zone S f' where
  shows := fun {_ _} => shows _ _
  bounded := by
    obtain ⟨p,hp⟩ := h.optics_master.bound hn hf
    exact ⟨p,fun cm z hz => eq cm z hz ▸ hp _ _ hz⟩
  periodic {z} hz cm r hr := by
    dsimp only
    rw [eq _ _ hz, eq _ _ hz]
    refine LucidTheory.eqAt hf hz hz (fun _ _ => rfl) (fun Y hY => ?_)
    have he : (s.session v).Entry (Y.slice (Parcel.point v)) :=
      ⟨n,hn,Y.slice,hY,rfl⟩
    exact ((h.badge v neg).period (h.first v neg).plays he
      (by rw [show Iio _ = ∅ from g.hard_first]; exact fun _ ha => ha.elim)).play θ 0 z.1 cm r hr
  well := by
    let k := s.optics.w
    have hw := h.optics_master.well hn hf (Parcel.point v)
    let φ : K × (K4 × K4) → _ := fun x => ((g.starlet v neg).play θ x.1 0, x.2)
    have hu : UniformZ k φ :=
      ((g.starlet v neg).play_wide θ 0 (.fst .id)).pair (.snd .id)
    refine ⟨k, ?_, ?_⟩
    · exact (hw.lifts.comp (hu.lifts.mono (subset_univ _)) (fun _ hx => hx)).congr
        (fun _ hx => (eq _ _ hx).symm)
    · intro x hx
      refine ((hw.hol (φ x) hx).comp (hu.hol x) ?_).congr ?_
      · intro y hy
        exact ((g.starlet v neg).play_high θ 0 (High.fst hy)).pair (High.snd hy)
      · exact fun _ hy => (eq _ _ (h.optics_master.wide (Parcel.point v) _ hx (High.snd hy))).symm

end Live

/-! ### Peeling optical profiles

Peeling passes from the scalar badge to the tint, by hard Fourier
extraction with a single character (we can therefore use the ordinary
mean transport). -/

namespace Character
variable (g)

def modulator (i : Label) (c : Clocks g.tune.key) : KC :=
  waveZ (-i.band) (c g.hard)

def shift (i : Label) (Y : Sheet ℕ g.tune.key Unit) : Sheet ℕ g.tune.key Unit :=
  fun b z => modulator g i z.1 * Y b z

def modulate (i : Label) (F : Parcel.Case → GO g.tune.key) : Parcel.Case → GO g.tune.key :=
  fun b z => modulator g i z.1 * F b z

def multiply (i : Label) : Vista ℕ g.tune.key Unit :=
  fun _ z => modulator g i z.1

omit [Press] [Chief]

set_option backward.isDefEq.respectTransparency.types false in
theorem good (i) : Hull.Good (multiply g i) := by
  intro b
  unfold multiply
  simp only [modulator, waveZ, pairZ_pi, pairZ_k]
  apply LiftsOn.wave
  apply LiftsOn.sum
  intro j _
  apply LiftsOn.mul (.const _)
  have hl : Lifts (fun z : Clocks g.tune.key × Screen Unit => (z.1 g.hard : Hard)) :=
    LiftsOn.id.fst.apply g.hard
  exact hl.apply j

variable {g} {P P' : Sheet ℕ g.tune.key Unit → Prop} {A : Ether ℕ Unit}
  {Ω : Parcel.Case → Port} [HullTheory]

theorem weave_mul (i) (h : ∀ Y, P Y → P' (shift g i Y))
    {H} (hf : weave A P H) : weave A P' (multiply g i * H) := by
  refine Hull.map hf (Hull.normal_mul (good g i)) (fun H hH hG => Hull.mem ?_
    (fun b => (good g i b).mul (hG b)))
  obtain ⟨c,Y,hc,hY,rfl⟩ := hH
  exact ⟨c,_,hc,h _ hY,funext fun _ => funext fun _ => mul_left_comm _ _ _⟩

theorem tint_mul (i) (h : ∀ Y, P Y → P' (shift g i Y))
    {F} (hf : tint A P Ω F) : tint A P' Ω (modulate g i F) where
  bound := by
    obtain ⟨p,hp⟩ := Shade.bound hf
    exact ⟨0+p,fun b z hz => (Price.waveZ _ _).mul (hp b z hz)⟩
  approx p := by
    obtain ⟨H,hH,hp⟩ := Shade.approx hf p
    refine ⟨_,weave_mul i h hH,fun b z hz => ?_⟩
    change Price p (modulator g i z.1 * Vista.gather F b z -
      modulator g i z.1 * H b z)
    rw [← mul_sub, ← zero_add p]
    exact (Price.waveZ _ _).mul (hp b z hz)

def wave (g : Gig e) (i : Label) (Y) := Sheet.before {g.hard} (shift g i Y)

def color (g : Gig e) (i : Label) (F) b := Clocks.before {g.hard} (modulate g i F b)

theorem tint_wave [LucidTheory] (i) {F} (hf : tint A P Ω F) :
    tint A (fun Z => ∃ Y, P Y ∧ wave g i Y = Z) Ω (color g i F) := by
  let P'' := fun Z => ∃ Y, P Y ∧ shift g i Y = Z
  refine Lucid.before (tint_mul (P' := P'') i (fun _ h => ⟨_,h,rfl⟩) hf) ?_
  rintro _ ⟨Y,hY,rfl⟩
  exact ⟨_,hY,rfl⟩

end Character
open Character

namespace Live

variable (θ : Clocks g.tune.key)

omit [Chief] in
set_option backward.isDefEq.respectTransparency.types false in
private theorem wave_listen (v neg i cm z) (Y) :
    (wave g i Y).slice (Parcel.point v) ((g.starlet v neg).run θ cm,z) =
      (g.starlet v neg).listen (Y.slice (Parcel.point v)) θ i cm z := by
  unfold Sheet.slice wave Sheet.before VM.Single.listen
  rw [Clocks.before_singleton, Clock.mode_apply, fourierCoeffZ_apply]
  unfold Clocks.mean
  apply integralZ_congr'
  intro t _
  simp only [Clocks.focus, shift, modulator, Function.update_self]
  rfl

variable [FourierTheory]

omit [Chief] in
private theorem listen_proj (v neg) {i : Label} (hi : i.band ≠ 0) (F) :
    (g.starlet v neg).listen (Clocks.proj g.hard F) θ i =
      (g.starlet v neg).listen F θ i := by
  rw [Clocks.proj_eq, g.hard_first, Clocks.before_empty]
  funext cm x
  let ℓ (Y : Logic.Scalar g.tune.key) (t : Hard) := Y ((g.starlet v neg).play θ cm t,x)
  let K := Clocks.before (Iic g.hard) F
  have e : ℓ K = fun _ => K ((g.starlet v neg).run θ cm,x) :=
    funext fun _ => Clocks.free_before _ F g.hard self_mem_Iic _ _ _
  change fourierCoeffZ (fun t => ℓ F t - ℓ K t) i.band = fourierCoeffZ (ℓ F) i.band
  rw [fourierCoeffZ_sub, e, fourierCoeffZ_const _ i.whole_band, ite_eq_right hi, sub_zero]

variable {s} (h : s.Live) [Score.Theory]

include h

private theorem read (v neg) {i : Label} (hi : i.band ≠ 0) {n Y}
    (hn : n ∈ s.D) (hy : s.G₀ n Y) :
    (g.snap v).HReads g.key (g.tileClock θ) i
      (fun cm x => (wave g i Y).slice (Parcel.point v) ((g.starlet v neg).run θ cm,x)) := by
  have he : (s.session v).Entry (Y.slice (Parcel.point v)) := ⟨n, hn, Y.slice, hy, rfl⟩
  erw [funext fun _ => funext fun _ => wave_listen θ v neg i _ _ Y]
  rw [← listen_proj θ v neg hi]
  exact (h.badge v neg).hard ((h.runs _).entry_proj he _) (Clocks.only_proj ..) θ i

omit [Score.Theory] [FourierTheory] in
private theorem angle_width : (g.agent l).wA ≤ g.key.w 10 :=
  (h.permit.built.licensed.aperture.entry g.leaf).trans (g.key.mono (by decide))

variable [LucidTheory] [HullTheory] [ScopeTheory]

private theorem peel_of_color {v neg} {i : Label} (hi : i.band ≠ 0) {n F}
    (hn : n ∈ s.D) (hf : s.optics.G n F) {J : K → OH}
    (eq : ∀ cm z, z ∈ zone →
      color g i F (Parcel.point v) ((g.starlet v neg).run θ cm, z) = J cm z)
    (side) {lane} (ht : (Print.staff e.y.menu).Takes lane i) :
    Coupon.View.Peel (s.ticket v neg θ) zone i J side lane := by
  intro q hq ct r z q' ar hr az hz ez hit
  let cm t := (g.snap v).clkM side (q' t)
  let b := Parcel.point v
  let u t := ((g.starlet v neg).run θ (cm t), b.2, z t)
  let m t := ((g.snap v).rep side lane i (q' t))⁻¹
  have tm (t) (ht : t ∈ delta) : z t ∈ zone := h.toStarring.wide _ hz (ez ht)
  refine (tint.arc_mul (b := b.1) (u := u) (m := m) (tint_wave i hf)
    (fun t ht => tm t ht) ?_ ?_).congr ?_
  · intro c hc
    have a := h.permit.built.licensed.aperture.bandwidth.covers c hc b (z 0) hz
    exact a az (fun _ ht => disc_anti h.angle_width (ez ht))
  · rintro _ ⟨Y,hY,rfl⟩
    refine ((h.read θ v neg hi hn hY).peel side lane ht q hq ct ar hr).congr ?_
    intro t hd
    change (wave g i Y).slice b ((g.starlet v neg).run θ (cm t), _) / _ =
      m t * (wave g i Y).slice b ((g.starlet v neg).run θ (cm t), (z t).1)
    rw [hit t hd, div_eq_inv_mul]
  · intro t hd
    change m t * color g i F (Parcel.point v) ((g.starlet v neg).run θ (cm t), z t) = _
    rw [eq _ _ (tm t hd)]
    exact (div_eq_inv_mul ..).symm

omit h [Chief] [Score.Theory] [HullTheory] [LucidTheory] [ScopeTheory] in
private theorem color_eq (v neg) (i : Label) (cm z) (F : Parcel.Case → GO g.tune.key) (b)
    (hw : ∀ t, F b ((g.starlet v neg).play θ cm t,z) =
      KC.wave (i.band ⬝ᵥ t) • F b ((g.starlet v neg).play θ cm 0,z)) :
    color g i F b ((g.starlet v neg).run θ cm,z) = F b ((g.starlet v neg).play θ cm 0,z) := by
  unfold color
  rw [Clocks.before_singleton]
  refine Eq.trans ?_ (VM.Single.hard_coeff
    (f := fun t => F b ((g.starlet v neg).play θ cm t,z)) (h := i) hw)
  rw [fourierCoeffZ_apply]
  unfold Clocks.mean
  apply integralZ_congr'
  intro t _
  simp only [Clocks.focus, Character.modulate, modulator, Function.update_self]
  rfl

end Live
namespace Live
variable {s} (h : s.Live)
include h

omit h in
private theorem read_g (s : g.Stage l w f) (v neg θ cm ℓ S)
    (hne : S ≠ Finset.univ) (z) :
    (s.view v neg θ).g cm ℓ S z =
      s.gen g.hard ℓ ((g.starlet v neg).wallet S) (Parcel.point v)
        ((g.starlet v neg).play θ cm 0,z) := by
  dsimp only [view, VM.Single.view]
  rw [ite_eq_right hne]; rfl

variable [LucidTheory] [Score.Theory] [Score.PriceTheory] [RawTheory]
  [FourierTheory] [SpotTheory] [Stave.ShadeTheory] [ArcTheory]

theorem ham_visible (v neg θ S) :
    Coupon.View.Visible (s.ticket v neg θ) zone S (fun cm => (s.coupon v neg θ).ham cm S) := by
  let a := g.starlet v neg
  have k := h.first v neg
  have shows := fun cm z (_ : z ∈ zone) => k.ham_shows θ cm S z
  by_cases eS : S = Finset.univ
  · subst S
    have r : s.Rating a.bill _ := g.starlet_bill v neg ▸ h.single_rating neg
    refine h.visible θ r.mem (h.trail₀ r).tint (fun cm z _ => ?_) shows
    exact (congrFun (k.toHolds.ham_eq θ cm Finset.univ) z).trans
      (congrFun (k.plays.blank k.toHolds.ne) _).symm
  · refine h.visible θ (h.wallet_mem v neg S)
      (h.ham_tint isLowerSet_empty (h.wallet_mem v neg S)) (fun cm z _ => ?_) shows
    exact (congrFun (k.toHolds.ham_eq θ cm S) z).trans
      (congrFun ((s.session v).blank_lt (k.toHolds.sound.wallet_lt eS)) _).symm

variable [SolverTheory]

theorem gen_visible (v neg θ ℓ S) :
    Coupon.View.Visible (s.ticket v neg θ) zone S (fun cm => (s.view v neg θ).g cm ℓ S) := by
  have shows := fun cm z (hz : z ∈ zone) => (h.first v neg).g_shows θ cm ℓ S hz
  have m := h.wallet_mem v neg S
  by_cases e : S = Finset.univ
  · subst S
    exact h.visible θ m (h.optics_master.zero m)
      (fun cm z _ => congrFun (VM.Single.First.full θ cm ℓ) z) shows
  · exact h.visible θ m (h.gen_tint m g.hard ℓ) (fun _ _ _ => read_g s _ _ _ _ _ _ e _) shows

theorem gain_visible (v neg θ) :
    Coupon.View.Visible (s.ticket v neg θ) zone Finset.univ (s.view v neg θ).gain := by
  have k := h.first v neg
  have r : s.Rating (g.starlet v neg).bill _ := g.starlet_bill v neg ▸ h.single_rating neg
  refine h.visible θ r.mem (h.gain r g.hard).tint (fun cm z hz => ?_)
    (fun cm z hz => k.gain_shows θ cm hz)
  refine (k.gain θ cm hz).trans ?_
  exact (k.fee_free g.hard self_mem_Iic _ 0 z).symm

variable [ScopeTheory] [HullTheory]

theorem valid (v neg θ) : (s.view v neg θ).Valid zone where
  wide := h.toStarring.wide
  ham := h.ham_visible v neg θ
  g := h.gen_visible v neg θ
  gain := h.gain_visible v neg θ
  peel ℓ S side i hp ht := by
    have m := h.wallet_mem v neg S
    refine h.peel_of_color θ (mt Label.band_eq_zero.mp ((s.ticket v neg θ).label_proper hp))
      m (h.gen_tint m g.hard ℓ) (fun cm z hz => ?_) side ht
    refine (color_eq θ v neg _ cm z _ _ ?_).trans (read_g s _ _ _ _ _ _ hp.2 _).symm
    exact ((h.first v neg).gen_color θ cm ℓ hp hz).wave ()
  equation cm ℓ _ hp z hz := by
    refine ((h.first v neg).equation θ cm ℓ hp hz).trans ?_
    have cut := h.toStarring.hard.cut (Parcel.point v) ((g.starlet v neg).run θ cm)
    erw [cut]; rfl
  tail := (h.first v neg).tail θ
  full cm ℓ z _ := congrFun (VM.Single.First.full θ cm ℓ) z

theorem present (v neg θ t) :
    ∃ (c : Coupon (g.slip f neg v θ t)) (view : c.View),
      c.Good ∧ view.Valid zone ∧
      g.Vac f neg v θ t = c.vac ∧
      EqOn (g.Bare f neg v θ t) c.bare zone ∧
      EqOn (g.V f neg v θ t) view.mean zone := by
  have k := h.toStarring.shows v
  let η := g.atClocks θ t
  rw [k.vac, k.bare, k.bright, ← g.starlet_slip v neg f (s.session v)]
  refine ⟨_, _, h.good v neg η, h.valid v neg η, ?_,
    fun z _ => congrFun ((h.first v neg).bare η) z,
    (h.first v neg).bright η⟩
  rw [← g.starlet_bill v neg, ← g.tile_third]
  exact ((h.first v neg).toHolds.vac_eq η).symm

end Live
end Stage
end Gig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ
