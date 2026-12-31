module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.TrainerTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Guarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Minting the active continuation at a station

Use final annulus as the rack geometry (no feedback updates). This
file handles both

* fresh continuation (positive age); and
* startup, where we already have a continuation for Λ = 0 with
  the needed comparison to the prepared Hot. Here polishing gives
  one for the correct Λ.

In the former case we obtain also larger-domain information for
storing a recoverable form at the stage boundary.

Then put together with the codec specification for leasing. See
`Lease` (`dstations` in ADS); the tokens here are real witnesses of
validity and agreement between successive stages, not the tree
occurrences called tokens in `janchor`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Anchor

variable [Request] [Design] [Forecast]

section
variable [Zoom]

/-- Station data using the final annulus. -/
structure Station where
  p : Params
  clk : Clk
  a : Ann K
  spot : Spot K
  lam : K
  ε : ℝ

namespace Station

variable (s : Station)

abbrev rack : Rack :=
  ⟨s.p, s.clk, s.a.toSpine, s.spot, s.lam, s.ε⟩

structure Valid : Prop where
  rack : s.rack.Valid
  place : s.spot.Placed s.a s.p.m s.p.weight

abbrev Z := zone s.a.toSpine s.spot.pJ

abbrev field := reach s.a (outWidth s.p)

/-- Information for storage. -/
structure Grip (g : Metric) : Prop where
  patch : Patch (2 * ceiling s.p) (s.Z (ceiling s.p)) s.lam g
  close : Close (s.Z (ceiling s.p)) (s.p.fy (1.8 * s.p.cost)) g s.a.gCart

namespace Valid

variable {s}

lemma reg (hs : s.Valid) : s.a.toSpine.Regular s.ε := hs.rack.spine

lemma small (hs : s.Valid) : s.ε ≤ ceiling s.p / 10 :=
  hs.rack.width.trans (show s.p.fy ((s.p.v 243)⁻¹) ≤ _ by eprice [s.p.weight_pos])

lemma depth (hs : s.Valid) : High (outWidth s.p) (s.a.x s.spot.pJ) := by
  have bound : Price (s.p.fy s.p.w) (2 * mon (s.p.fy s.p.w)) := by zprice []
  have hp : 0 ≤ s.a.x s.spot.pJ :=
    (div_nonneg (mon_pos _).le (by norm_num)).trans hs.place.x_lo
  exact (bound.of_le hp hs.place.x_hi).high (by eprice [s.p.weight_pos])

variable {u v : ℝ} {x : KV 4}

lemma level_eq :
    s.a.level x = s.a.a * (s.a.pitch x - s.spot.pJ) + s.a.x s.spot.pJ := by
  unfold Ann.level Ann.x
  ring

lemma to_level (hs : s.Valid) (hu : u ≤ outWidth s.p) (hx : x ∈ s.Z u) :
    High u (s.a.level x) := by
  have ha : Price 0 s.a.a := Price.one.of_le hs.reg.a.pos.le hs.reg.a_le
  rw [level_eq]
  exact High.add (zero_add u ▸ (ha.mul_high hx)) (hs.depth.mono hu)

lemma of_level (hs : s.Valid) (hv : v ≤ outWidth s.p) (e : u + s.ε ≤ v)
    (hx : High v (s.a.level x)) : x ∈ s.Z u := by
  have h := hs.reg.a.inv.mul_high (hx.sub (hs.depth.mono hv))
  rw [level_eq, add_sub_cancel_right, inv_mul_cancel_left₀ hs.reg.a.pos.ne'] at h
  exact h.mono (by linarith only [e])

lemma tube (hs : s.Valid) (hu : ceiling s.p ≤ u) (hx : x ∈ s.Z u) :
    x ∈ s.a.tube := by
  apply hs.reg.near_wide
  apply hs.reg.quiet_near
  have h : High s.ε (s.a.pitch x - s.spot.pJ) :=
    (show High u _ from hx).mono (by linarith only [hs.reg.width, hs.small, hu])
  have l : Low s.ε (s.a.quiet / 2) := by zprice [hs.reg.quiet.pos, hs.reg.quiet.inv]
  have e := h.abs_lt l
  rw [abs_of_pos (div_pos hs.reg.quiet.pos two_pos)] at e
  refine (abs_sub_le _ s.spot.pJ _).trans_lt ?_
  linarith only [e, hs.place.j.interior]

lemma thick (hs : s.Valid) (hu : ceiling s.p ≤ u) (hx : x ∈ s.Z u)
    {y : KV 4} (hy : Price (2*u) (y - x)) : y ∈ s.Z u := by
  let r := mon (1.5*u)
  have lip := hs.reg.pitch_lip y x r (fun i => by
    change |(y-x) i| ≤ _
    have l : Low (1.5*u) r := (ExactPrice.mon _).low
    rw [← abs_of_pos (show 0 < r from mon_pos _)]
    exact (((hy.apply i).high (by linarith only [hs.rack.pos, hs.small, hu])).abs_lt l).le)
  have h : High u (s.a.pitch y - s.a.pitch x) := by
    apply High.of_abs_le _ (lip.trans (le_abs_self _))
    unfold r
    rw [div_eq_mul_inv]
    zprice [hs.reg.len.inv, hs.rack.pos, hs.small, hu]
  change High u (s.a.pitch y - s.spot.pJ)
  rw [← sub_add_sub_cancel _ (s.a.pitch x) _]
  exact h.add hx

omit [Request] [Design] [Forecast] in
open scoped Matrix in
private lemma perturb {A B : KMat 4 4} {r : ℝ}
    (ha : A.det ≠ 0) (hb : High r (B-A)) (hi : Price (-r) A⁻¹) : B.det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have e : A⁻¹ *ᵥ ((B-A) *ᵥ v) = -v := by
    rw [Matrix.sub_mulVec, hz, zero_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ha.isUnit, Matrix.one_mulVec]
  zprice [e, hb, hi, hv]

lemma stable (hs : s.Valid) {g : KMat 4 4}
    (hx : x ∈ s.a.tube) (h : High s.ε (g - s.a.gCart x)) :
    Price (-s.ε) g ∧ g.det ≠ 0 := by
  refine ⟨?_, perturb (hs.reg.cart_det hx).ne h (hs.reg.cart_inv_reg.val _ hx _ mem_disc_self)⟩
  zprice [h, hs.reg.width, hs.reg.cart_reg.val _ hx _ mem_disc_self]

lemma still (hs : s.Valid) {x : KV 4} (hx : x ∈ s.field) (t : K) : AxK.shiftT t x ∈ s.field := by
  change High _ (s.a.x _)
  rw [hs.reg.pitch_time]
  exact hx

end Valid

private lemma zone_mono {s : Station} {u v : ℝ} (e : u ≤ v) : s.Z v ⊆ s.Z u :=
  fun _ h => High.mono h e

omit [Request] [Design] [Forecast] in
private lemma patch_mono {U V : Set (KV 4)} {p q : ℝ} {lam : K} {g : Metric}
    (h : Patch p U lam g) (i : V ⊆ U) (pq : p ≤ q) : Patch q V lam g := by
  have r := h.rate.mono pq
  exact ⟨⟨⟨r.lifts.mono i, fun x e => r.hol x (i e)⟩, fun x e => r.val x (i e)⟩,
    fun x e => h.symm x (i e), fun x e => h.toric x (i e),
    fun x e => h.rev x (i e), fun x e => h.vac x (i e)⟩

variable {s}

lemma field_polish (hs : s.Valid) : s.field ⊆ s.Z (polishOut s.p) := by
  intro x hx
  exact hs.of_level le_rfl (by unfold polishOut toll; eprice [hs.small, s.p.weight_pos]) hx

lemma field_polishIn (hs : s.Valid) : s.field ⊆ s.Z (polishIn s.p) :=
  (field_polish hs).trans (zone_mono (by unfold polishOut toll; eprice [s.p.weight_pos]))

lemma field_mint (hs : s.Valid) : s.field ⊆ s.Z (ceiling s.p) :=
  (field_polishIn hs).trans (zone_mono (by eprice [s.p.weight_pos]))

lemma Grip.charged {g : Metric} (h : s.Grip g) (hs : s.Valid) :
    Charged s.p s.a s.lam g :=
  ⟨patch_mono h.patch (field_mint hs) (by eprice [s.p.weight_pos]),
   fun x hx => (h.close x (field_mint hs hx)).mono (by eprice [s.p.weight_pos])⟩

/-- Fresh mint. -/
theorem fresh [Oracle] [Laws] (hs : s.Valid) :
    ∃ g, s.Grip g ∧ Ready s.p s.clk s.a.toSpine s.spot.pJ s.lam g := by
  obtain ⟨_, h, -⟩ := Laws.seed hs.rack
  obtain ⟨_, h, -⟩ := Laws.advance hs.rack h .reserve
  obtain ⟨g, h, -⟩ := Laws.advance hs.rack h .tanner
  have k := Laws.regular hs.rack h
  have room : toll * s.ε ≤ ceiling s.p := k.narrow
  have inc := zone_mono (s := s) room
  refine ⟨g, ⟨?_, ?_⟩, s.rack, hs.rack, rfl, rfl, rfl, ?_, _, g, h, ?_⟩
  · exact patch_mono k.hot inc (mul_le_mul_of_nonneg_left room (by norm_num))
  · exact fun x hx => k.jump x (inc hx)
  · constructor <;> intros <;> rw [sub_self] <;> exact Price.zero
  · intro x _; rw [sub_self]; exact Price.zero

variable [PolishTheory]

theorem repair {g : Metric} (hs : s.Valid) (h : Approx s.rack g) :
    ∃ g', Charged s.p s.a s.lam g' ∧ Close s.field (s.p.fy (s.p.v 234.25)) g' g := by
  obtain ⟨g', hp, hc⟩ := PolishTheory.polish hs.rack h
  have rate : 2 * polishOut s.p ≤ outWidth s.p := by
    unfold polishOut toll; eprice [s.p.weight_pos]
  have cost : s.p.fy (s.p.v 234.25) ≤ s.p.fy (s.p.v 234.3) := by eprice [s.p.weight_pos]
  have clo : Close s.field (s.p.fy (s.p.v 234.25)) g' g :=
    fun x hx => (hc x (field_polish hs hx)).mono cost
  refine ⟨g', ⟨patch_mono hp (field_polish hs) rate, ?_⟩, clo⟩
  intro x hx
  rw [← sub_add_sub_cancel _ (g x)]
  exact ((clo x hx).mono (by eprice [s.p.weight_pos])).add
    ((h.close x (field_polishIn hs hx)).mono (by eprice [s.p.weight_pos]))

/-- Startup mint. The precision at which the polished metric
agrees with the startup input more than covers `Ready`. -/
theorem initial [Oracle] {g : Metric} (hs : s.Valid)
    (h : Startup s.p s.clk s.a s.spot.pJ s.lam g)
    (hl : Price (s.p.fy (s.p.v 235)) s.lam) :
    ∃ g', Charged s.p s.a s.lam g' ∧
      Ready s.p s.clk s.a.toSpine s.spot.pJ s.lam g' ∧
      Close s.field (s.p.fy (s.p.v 234.25)) g' g := by
  have inc : s.Z (polishIn s.p) ⊆ reach s.a (startWidth s.p) :=
    fun x hx => (hs.to_level (by eprice [s.p.weight_pos]) hx).mono (by eprice [s.p.weight_pos])
  have wide : startWidth s.p ≤ 2 * polishIn s.p := by eprice [s.p.weight_pos]
  have hp := patch_mono h.toPatch inc wide
  have app : Approx s.rack g := by
    refine ⟨hp.rate, hp.symm, hp.toric, hp.rev, ?_, ?_⟩
    · exact fun x hx => (h.close x (inc hx)).mono (by eprice [s.p.weight_pos])
    · intro x hx
      rw [hp.vac x hx, zero_smul]
      exact Price.zero.sub ((hl.smul (hp.rate.val x hx x mem_disc_self)).mono
        (by eprice [s.p.weight_pos]))
  obtain ⟨g', hg, hc⟩ := repair hs app
  obtain ⟨b, v, p, c, j, m, w, g₀, k, d⟩ := h.ready
  refine ⟨g', hg, ⟨b, v, p, c, j, m, w, g₀, k, ?_⟩, hc⟩
  intro x hx
  rw [← sub_add_sub_cancel _ (g x)]
  exact ((hc x (hs.to_level le_rfl hx)).mono (by eprice [s.p.weight_pos])).add (d x hx)

end Station
end

/-! ## Codec specification -/

open Ultra

/-- Information on the real side: annulus, menu, frequency, Λ. -/
structure Mirror where
  ann : Ann ℝ
  m : Menu
  f : ℝ
  lam : ℝ

structure Station.Link [Zoom] (s : Station) (m : Hy Mirror) : Prop where
  ann : s.a.Link m.ann
  menu : Ev (m.m = s.p.m)
  freq : Ev (m.f = stepR (-s.p.weight))
  lam : Reads s.lam m.lam

abbrev Fiber := V 4 → Mat 4 4

/-- A **real** test on a year-boundary token.

At positive age we store a field modeling on the germ, satisfying
the test. Any passing field decodes on a possibly smaller germ to a
metric, close enough to vacuum to restore by polishing.

Also includes simple storage as used for age zero (never decoded).
-/
class Codec where
  test : Mirror → Fiber → Prop
  encode [Zoom] {s : Station} {m : Hy Mirror} {g : Metric} :
    s.Valid → s.Link m → s.Grip g →
    ∃ f : Hy Fiber, ModelsOn g f s.field ∧
      Ev (∀ x, Ax.StationaryAt f x) ∧ Ev (test m f)
  decode [Zoom] {s : Station} {m : Hy Mirror} {f : Hy Fiber} :
    s.Valid → s.Link m → Ev (test m f) →
    ∃ g, Approx s.rack g ∧ ModelsOn g f s.field
  store [Zoom] {s : Station} {g : Metric} :
    s.Valid → Charged s.p s.a s.lam g →
    ∃ f : Hy Fiber, ModelsOn g f s.field ∧ Ev (∀ x, Ax.StationaryAt f x)

end
end

/-! ## The tokens -/

noncomputable section
section
open Ultra ZoomCalc T.Glide Silo
open Ext.Stage
open Stage.Scenario Anchor
open Calendar (slip)

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Codec]

private def mirror (p : Input) : Mirror :=
  ⟨p.env.ann, p.mark.page, p.mark.F, p.hall.lam⟩

private def Sound (p : Input) (g : Fiber) : Prop :=
  (∀ x, Ax.StationaryAt g x) ∧ (p.mark.i ≠ 0 → Codec.test (mirror p) g)

public section

def Validity (p : Input) (t : Bus) : Prop := Sound p t.ga

stage_valid Validity

end

variable [Bell] [AlmanacTables] [Oracle] [Script]
attribute [local instance] Scenario.calendar

section

omit [Codec] [Oracle]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

private abbrev hub (i : ℤ) : Station :=
  ⟨(slip i).year.junction, (slip i).junction hall.mz, ann, spot i, hall.lam,
    T.Glide.fee (Desk.xw i) (Desk.menu i)⟩

section
omit [Bell] [AlmanacTables]

private lemma nu : hall.lam = -3 * Calendar.mass ^ 2 := by
  have e : hall.m = Calendar.mass := Calendar.read_mass.of_eq
  unfold Hall.lam
  rw [e]

private lemma nu_reads : Reads hall.lam point.hall.lam := by
  rw [nu]
  exact (Reads.ofNat 3).neg.mul (Calendar.read_mass.pow _)

private lemma nu_price : Price (2 * Calendar.mw) hall.lam := by
  rw [nu]
  zprice [Calendar.stamp_mass.price]

private lemma nu_small : Price 0 hall.lam :=
  nu_price.mono (by eprice [Calendar.dw_nonneg])

end

private lemma nu_big [Forecast.Ready] (h : (slip 0).age = 0) :
    Price ((hub 0).p.fy ((hub 0).p.v 235)) hall.lam := by
  have early := Calendar.today.early (h ▸ by decide)
  have := Calendar.initial early
  have pg : (slip 0).page = firstMenu := Desk.Initial.all_first _
  have x : (slip 0).x = Calendar.lane.startWt := Calendar.xw_start (Calendar.today.start h)
  apply nu_price.mono
  change ((slip 0).x * _) * ((slip 0).page.v 235 : ℝ) ≤ _
  unfold Calendar.mw
  rw [x, pg, Calendar.dw_early early]
  cases Calendar.lane <;> dsimp only [Lane.startWt] <;> eprice []

private lemma weight (i : ℤ) : (hub i).p.weight = Desk.fw i := Calendar.f_eq i

private lemma hub_link [Safe] (i : ℤ) :
    (hub i).Link (mirror (point.shift i)) :=
  ⟨Safe.holds.link, Desk.page_shift i, weight i ▸ Desk.F_shift i, nu_reads⟩

private lemma here_link [Safe] : (hub 0).Link (mirror point) :=
  ⟨Safe.holds.link, Desk.page_eq, weight 0 ▸ Desk.F_eq, nu_reads⟩

end

variable [Exhibits] [Safe] [Positions] [Forecast.Ready]

omit [Codec] in
private lemma hub_valid [Zoom] [Desk] [Desk.Compact] [Scenario] {i : ℤ} (hi : 0 ≤ i) :
    (hub i).Valid := by
  have run := Calendar.run hi
  have tick := Calendar.timing run
  have ax := Exhibits.axle i hi
  have place : (spot i).Placed ann (hub i).p.m (hub i).p.weight :=
    weight i ▸ Positions.holds.placed i run
  refine ⟨⟨?_, ?_, (Safe.holds.regular i run).toRegular, Safe.holds.flown i run,
    place.j, tick.junction_valid ax, ax.int, tick.junction_fast, nu_small,
    Exhibits.vac⟩, place⟩
  · change 0 < T.Glide.fee (Desk.xw i) (Desk.menu i)
    eprice [Desk.xw_pos i]
  · change T.Glide.fee (Desk.xw i) (Desk.menu i) ≤
      ((Desk.xw i) * (Desk.menu i).ratio) * ((Desk.menu i).v 243 : ℝ)⁻¹
    eprice [Desk.xw_pos i]

variable [PolishTheory]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

private structure Issue where
  g : Metric
  charged : Charged (hub 0).p ann hall.lam g
  ready : Ready (hub 0).p (hub 0).clk ann.toSpine (spot 0).pJ hall.lam g
  dawn : (slip 0).age = 0 →
    Close (hub 0).field ((hub 0).p.fy ((hub 0).p.v 234.25)) g venue
  raw : Hy Fiber
  models : ModelsOn g raw (hub 0).field
  sound : Ev (Sound point raw)

private theorem can_issue [Laws] : Nonempty Issue := by
  have hs := hub_valid (i := 0) le_rfl
  by_cases h : (slip 0).age = 0
  · obtain ⟨g, hg, hr, hc⟩ := Station.initial hs (Exhibits.startup h) (nu_big h)
    obtain ⟨f, m, w⟩ := Codec.store hs hg
    refine ⟨g, hg, hr, fun _ => hc, f, m, ?_⟩
    have start : Ev (point.mark.i = 0) := (Calendar.today.start h).mono fun hz => by
      rw [add_zero] at hz
      exact hz
    filter_upwards [w, start] with _ w' e using ⟨w', fun n => (n e).elim⟩
  · obtain ⟨g, k, r⟩ := Station.fresh hs
    obtain ⟨f, m, w, t⟩ := Codec.encode hs here_link k
    refine ⟨g, k.charged hs, r, fun u => (h u).elim, f, m, ?_⟩
    filter_upwards [w, t] with _ w' t' using ⟨w', fun _ => t'⟩

/-! ## Use of incoming token -/

variable [Cast] [Hand]

private structure Return where
  g : Metric
  charged : Charged (hub 1).p ann hall.lam g
  still : Ev (∀ x, Ax.StationaryAt Hand.incoming.ga x)
  close : ∀ x ∈ (hub 1).field, ∀ {X : Hy (V 4)}, Reads x X →
    ∃ v, Reads v (Hand.incoming.ga X) ∧
      Price ((hub 1).p.fy ((hub 1).p.v 234.25)) (g x - v)

private theorem can_return [Validity.Read] : Nonempty Return := by
  have hs := hub_valid (i := 1) (by decide)
  have sound : Ev (Sound point.next Hand.incoming.ga) :=
    Hand.legal.mono fun h => Validity.Read.get _ _ h
  have ht : Ev (Codec.test (mirror point.next) Hand.incoming.ga) := by
    filter_upwards [sound, Scenario.stage] with _ s h
    exact s.2 (show Desk.here.i + 1 ≠ 0 by omega)
  obtain ⟨g, hg, hm⟩ := Codec.decode hs (hub_link 1) ht
  obtain ⟨g', hc, e⟩ := Station.repair hs hg
  exact ⟨g', hc, sound.mono (fun s => s.1),
    fun x hx _ hr => ⟨g x, hm hx hr, e x hx⟩⟩

end

/-! ## Wiring -/

variable [Laws]

private def issued [Zoom] [Desk] [Desk.Compact] [Scenario] : Issue := Classical.choice can_issue

public def token [Zoom] [Desk] [Desk.Compact] [Scenario] : Hy Fiber := issued.raw

public section
stage_token 410000 token
end

variable [Cast] [token.Packed]

private lemma packed [Zoom] [Desk] [Desk.Compact] [Scenario] [u : UIdx] :
    Cast.token.ga = issued.raw :=
  Bus.get_eq token.Packed.eqn

public theorem valid : Validity.Write := by
  constructor
  intro _ _ _ _
  apply issued.sound.mono
  intro _ h
  unfold Validity
  rw [packed]
  exact h

variable [Validity.Read]

private def returned [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Return :=
  Classical.choice can_return

@[instance_reducible]
public def lease : Lease where
  now := issued.g
  incoming := returned.g
  now_charged := issued.charged
  incoming_charged := returned.charged
  ready := issued.ready
  dawn := issued.dawn
  now_raw := by
    intro _ _ _ _ _ _ x hx _ hr
    exact (issued.models hx hr).congr (.of_forall (congrFun packed.symm _))
  incoming_raw := returned.close
  now_still := issued.sound.mono (fun s => packed ▸ s.1)
  incoming_still := returned.still

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.J.Trainer.valid SmoothBranching.ADS.Ext.J.Trainer.lease

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer
