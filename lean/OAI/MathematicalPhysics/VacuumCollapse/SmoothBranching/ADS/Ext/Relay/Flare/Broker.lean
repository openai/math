module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare.Knot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastUnary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Vault

/-!
# Relay activation checks

End product `Report`. See ADS breact for angle cutoffs and repairing
incidence. We collect the incidence plan and the layer-local `Litmus`
tests; deduce illumination.

* `Lamp`: a take dressed up for the role and with a passing Litmus test.
  At a snapshot we can use single-stave glass and velocity calculus (Knot).
  Of note: here is where we pass from positive local signals on `Half`
  (pre-glue) to gatewise tests. The hard velocity corresponds to negative
  ruling (`ruler`); for tiles it's an inverse metric times gradient up to
  sign, the normalization lining up via `tau` (see `gap`).
* `beam`: given local tests at every role, the illumination (`Focused`
  and `ClearAt`) checks for all relay actors.
* `collect`: dispatch the tests to layers, with haze only on glide.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare.Broker

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Stave DSL Pen.Glass Silo Silo.Passport Stage
open scoped Matrix

/-! ## From gate to speed to clearance -/

section
variable [Zoom]

theorem lift_label {c : Chart K} {x} (h : c.Legal) (a : 0 < c.pad x) :
    ∃ b, c.pos b = x ∧ 0 < c.light b := by
  have ex : ∃ j, 0 < c.share j x := by
    by_contra! m
    exact one_pos.not_ge ((h.sum_share a).symm.le.trans (Finset.sum_nonpos fun j _ => m j))
  obtain ⟨j,m⟩ := ex
  exact ⟨_, h.pos_back a m, (h.light_back a m).symm ▸ a⟩

theorem low_momentum {ξ : KV 3} (h : ξ ⬝ᵥ ξ = 1) (t) : Low 0 (ktx t ξ) := by
  intro k
  have e (i) : High 0 (ξ i) := k.apply (Fin.succ i)
  have d : High 0 (ξ ⬝ᵥ ξ) :=
    High.sum fun i _ => (zero_add (0 : ℝ)) ▸ (e i).mul (e i)
  exact bright_one.low (h ▸ d)

variable [Request] [Design] [Forecast] [PiecerAll]

/-- Angle certificate over all spectators. -/
structure Lamp (a : Take) (t : Toll) (haze : Mask) : Prop where
  litmus : Litmus a haze
  solo : a.Solo t
  dressed : (a.costume t).Dressed a.band

abbrev glass (a : Take) (v) :=
  make a.tau (a.b.nom v) (a.stave v) (a.band v)

abbrev vel (a : Take) (v) :=
  Pen.Glass.V a.tau (a.b.nom v) (a.stave v)

abbrev momentum (a : Take) (v x ξ) :=
  ktx (-OpticK.root (a.b.nom v x) ξ) ξ

namespace Lamp

variable {a : Take} {t haze} (h : Lamp a t haze)
include h

theorem groom (e v) : (a.half e v).Groom (a.gear t) :=
  (h.solo.fit.broad e).groom v

theorem cast (v) :
    Half.Cast (cleared (a.gear t)) (a.gear t) (fun e => a.half e v) := h.dressed.calm v

theorem pos : 0 < a.tau := (h.solo.tau false 0) ▸ (h.groom false 0).fit.tau_pos

theorem guarded :
    Guard (a.gear t) a.tau (Passport.base a.b.nom) (Passport.stave a.stave)
      (Passport.band a.band) := by
  have m : (a.booth t).stave = Passport.stave a.stave := h.dressed.stave
  rw [← m]
  exact ⟨h.dressed.entry.stave,h.pos,(h.solo.tau false 0) ▸ (h.groom false 0).fit.tau,h.dressed.band⟩

theorem chart (v e) : ((a.stave v).wing e).chart.Legal := by
  rw [← stave_calm v a.stave]
  exact ((h.guarded.quality.wing e).chart.legal _)

variable [Geod.LensTheory]

/-- Identify the core ruling's velocity on an open gate. -/
theorem ruler {v e x} (g : 1/16 ≤ Gate (a.stave v) (some e) x) :
    ∃ b, (a.half e v).win.pos b = x ∧ 0 < (a.half e v).light b ∧
      vel a v (some e) x = -(a.half e v).guide.heading b := by
  have c := h.chart v e
  obtain ⟨b,rfl,m⟩ := lift_label c (bright g).pos
  refine ⟨b,rfl,m,?_⟩
  rw [vel, V_pos c m, neg_inj]
  have j : (a.half e v).ink b = 1 := (h.groom e v).aperture.extend m
  exact ((h.cast v).dif (j.symm ▸ bright_one)).trans ((h.groom e v).head (j.symm ▸ bright_one))

theorem gap {v j x} (g : 1/16 ≤ Gate (a.stave v) j x) :
    Gap a haze v x (vel a v j x) := by
  cases j with
  | some e =>
    obtain ⟨b,rfl,m,w⟩ := h.ruler g
    rw [w]
    intro ξ u s c d p
    rw [dotProduct_neg, neg_sq]
    exact h.litmus.hard m ξ u s c d
  | none =>
    have p : 0 < (a.stave v).sail.flag x := (bright g).pos
    obtain ⟨e,b,rfl,_,m⟩ := (h.cast v).lift p
    have f := pos_of_mul_pos_right (p.trans_le m) (by norm_num)
    have i := (h.groom e v).check (.inl (.inr f))
    have freq := (h.cast v).freq f
    rw [(h.groom e v).gradient (i.symm ▸ bright_one), h.solo.tau] at freq
    intro ξ u s c d q
    unfold vel Pen.Glass.V velocity
    change _ ≤ (q ⬝ᵥ _ *ᵥ a.tau • (a.stave v).sail.freq _) ^ 2
    change (a.stave v).sail.freq _ = _ at freq
    rw [freq, smul_smul, mul_div_cancel₀ _ h.pos.ne', Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, mul_pow]
    rw [show (Wing.sign e : K) ^ 2 = 1 by cases e <;> simp [Wing.sign], one_mul]
    exact h.litmus.tile f ξ u s c d

theorem siblings {v} (e e' x) (g : 1/16 ≤ Gate (a.stave v) (some e) x)
    (g' : 1/16 ≤ Gate (a.stave v) (some e') x) :
    ∃ c : K, vel a v (some e') x = c • vel a v (some e) x := by
  by_cases l : e' = e
  · exact ⟨1, by rw [l, one_smul]⟩
  obtain ⟨_,m,j,w⟩ := h.ruler g
  obtain ⟨_,m',j',w'⟩ := h.ruler g'
  obtain ⟨c,p⟩ := h.litmus.duo l j' j (m'.trans m.symm)
  exact ⟨c, by rw [w',w,p,smul_neg]⟩

variable [ArcTheory] [Pen.Glass.Theory] [Stave.Theory]

omit [Geod.LensTheory] in
theorem snapshots (v) :
    Flash (a.gear t) a.tau (a.b.nom v) (a.stave v) (a.band v) (glass a v) := by
  simpa only [base_calm, stave_calm, band_calm] using beacon h.guarded (calm v)

theorem time {v} (e x) (g : 1/16 ≤ Gate (a.stave v) (some e) x) :
    10^10 * a.band v x ≤ |vel a v (some e) x 0| := by
  obtain ⟨_,rfl,m,w⟩ := h.ruler g
  rw [w, Pi.neg_apply, abs_neg]
  refine le_trans ?_ (h.litmus.time m)
  exact mul_le_mul_of_nonneg_right (by norm_num) ((h.snapshots v).soft g).1.le

theorem white {v x ξ} (unit : ξ ⬝ᵥ ξ = 1) (scan : a.b.hall.Scan a.b.slip.X 0.03 x)
    (cone : a.b.hall.Cone (a.b.hall.coneWidth a.b.slip.X 0.03) x ξ)
    (clear : haze v (x, ξ) ≤ 0.99) (i) :
    Act.White ((glass a v).χ i) (x, momentum a v x ξ) := by
  have u := h.snapshots v
  have b := (u.rich.pen false).valid
  exact u.white ((low_momentum unit _).mono (b.η_nonneg.trans b.η_le))
    (fun _ _ g => h.gap g ξ unit scan cone clear)

end Lamp
end

/-! ## On stage -/

variable [Request] [Design] [Forecast] [Block]
variable [PiecerAll] [Press] [Head] [D.Geo.Widget] [T.Disk.Engine]
variable [Loom] [Pen.Press]

section
variable [Zoom]

/-- Put the certificate on the corresponding actor. -/
structure ID (a : Take) (t : Toll) : Prop where
  stave : (actor a.b .full t a.cell).stave = a.stave
  gear : (actor a.b .full t a.cell).gear = a.gear t
  glass : (actor a.b .full t a.cell).glass = Broker.glass a

omit [Loom] in
theorem Lamp.id [Harmony] {a : Take} {t haze} (h : Lamp a t haze)
    (z : sector a.b.hall.lane a.cell = .relay) (crop : a.crop = .full) :
    ID a t := by
  have r : a.crop = Survey.full.crop := crop
  have m : a.b.stave .full a.cell = a.stave := by
    funext v
    simp only [Brochure.stave, Ticket.stave, z, ← r, a.press_stave]
  have b : a.b.band .full a.cell = a.band := by
    funext v
    simp only [Brochure.band, Ticket.band, z, ← r, a.press_band]
  refine ⟨m, ?_, ?_⟩
  · have u : (folio a.b .full).stave a.cell = (a.booth t).stave :=
      (congrArg Passport.stave m).trans h.dressed.stave.symm
    change (folio a.b .full).gear t a.cell = _
    rw [Portfolio.gear, u]; rfl
  · funext v
    change make a.tau (a.b.nom v) (a.b.stave .full a.cell v) (a.b.band .full a.cell v) = _
    rw [m,b]

/-- The illumination obligations at this rank. -/
structure Beam (s : Act.Scene) (c : Year.Cell) : Prop where
  focused : (s.now c).Focused s.nom
  clear {v z} : Act.Query s.toGeography c.rank v z →
    (s.now c).ClearAt v (Plate.shell (s.energy v) z)

variable [ArcTheory] [Pen.Glass.Theory] [Stave.Theory] [KnotFrame.Theory] [Geod.LensTheory]

omit [Loom] in
theorem Lamp.focus {a : Take} {t haze} (h : Lamp a t haze) (d : ID a t)
    (wh : ∀ v x, Wholesome 1e-7 (a.b.nom v x)) :
    (actor a.b .full t a.cell).Focused a.b.nom := by
  intro v e z b l
  obtain ⟨band,_,canvas⟩ := l
  rw [d.gear] at band
  rw [Act.Actor.wing,d.stave] at canvas
  rw [Act.Actor.wing,d.stave,d.gear,d.glass]
  exact (h.snapshots v).focus (wh v) h.time h.siblings
    (lt_of_lt_of_le (by norm_num) canvas) band

theorem Lamp.beam {a : Take} {plan : Year.Rank → Incidence.Plan}
    (h : Lamp a (Toll.base a.b.slip.year) (plan a.cell.rank).haze)
    (d : ID a (Toll.base a.b.slip.year))
    (wh : ∀ v x, Wholesome 1e-7 (a.b.nom v x)) (z) :
    Beam (troupe a.b z plan) a.cell where
  focused := h.focus d wh
  clear {v Z} q := by
    have m : a.b.hall.Scan a.b.slip.X (K.real 0.03) Z.1 := q.test.1
    have n : a.b.hall.Cone (a.b.hall.coneWidth a.b.slip.X (K.real 0.03)) Z.1 Z.2 := q.cone
    rw [Act.map_ofScientific] at m n
    have w := h.white q.unit m n (v := v) q.haze
    rw [← d.glass] at w
    exact ⟨fun e _ => w (some e), fun _ _ => w none⟩

variable [Aperture] [Vista] [Bell] [Rider] [Harmony] [Cash] [Unary] [Ember]
variable [AlmanacTables] [Desk] [Calendar]

/-- Litmus test remains to be done on the layers. -/
theorem beam {p : Province} {s : Stagebill} (hp : p.OK) (hs : s.OK p)
    {plan : Year.Rank → Incidence.Plan}
    (roles : ∀ a : Take, a.plays → a.b = s.b → a.crop = .full →
      Litmus a (plan a.role.rank).haze)
    (wh : ∀ v x, Wholesome 1e-7 (s.b.nom v x))
    {z c} (hc : c ∈ (troupe s.b z plan).active) (r : 3 ≤ c.rank.val) :
    Beam (troupe s.b z plan) c := by
  have u : sector s.b.hall.lane c = .relay :=
    sector_relay.mpr ⟨r, by rw [hs.edition.hall]; exact hp.main⟩
  have m := (mem_cells_relay (q := .full) u).mp hc
  obtain ⟨a,b,e,k,_,rfl⟩ := take_exists s.b .full false m
  have g : a.At s (Toll.base a.b.slip.year) :=
    ⟨b,e,by rw [e]; exact (Cash.audit hp hs).base ..⟩
  have h : Lamp a (Toll.base a.b.slip.year) (plan a.cell.rank).haze :=
    ⟨roles a b e k, Unary.runs _ hp hs rfl g, Ember.dressed hp hs g.pays⟩
  rw [← e] at u wh ⊢
  exact h.beam (h.id u k) wh z

end

/-! ## Collect layers -/

open Fly.Armor

variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables]
variable [RimArc] [ArcArc] [TwinArc] [PoleArc] [WallArc]

/-- Light is for the gliders; all other layers solve the Litmus
conditions without haze. -/
theorem roles
    [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill}
    (hp : p.OK) (hs : s.OK p) (i : s.i = 0) {plan z}
    (strat : Strategy s.b z plan)
    (a : Take) (play : a.plays) (b : a.b = s.b) (crop : a.crop = .full) :
    Litmus a (plan a.role.rank).haze := by
  have hard (r : Role) (e : a.role = r) (u : Always r) (hr : r.rank ≠ 4) :
      Litmus a (plan r.rank).haze := by
    rw [strat.zero hr]; exact u hp hs i e play b crop
  cases e : a.role with
  | fly => exact strat.litmus e play b crop
  | rim => exact hard _ e RimArc.ok (by decide)
  | arc => exact hard _ e ArcArc.ok (by decide)
  | bridge => exact hard _ e TwinArc.bridge (by decide)
  | mate => exact hard _ e TwinArc.mate (by decide)
  | pole => exact hard _ e PoleArc.ok (by decide)
  | wall => exact hard _ e WallArc.ok (by decide)

variable [ArcTheory] [Pen.Glass.Theory] [Stave.Theory] [KnotFrame.Theory] [Geod.LensTheory]
variable [Harmony] [Cash] [Unary] [Ember] [Fly.Armor.Light]

theorem collect
    [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill}
    (hp : p.OK) (hs : s.OK p) (i : s.i = 0) (call : Call s.b) (z) :
    ∃ plan, Clouds s.b z plan := by
  obtain ⟨plan,u⟩ := Fly.Armor.Light.get hp hs i call z
  refine ⟨plan,?_,u.wind,u.route,fun hc r => ?_,fun hc r => ?_⟩
  · intro j hj; apply u.zero; rintro rfl; revert hj; decide
  · exact (beam hp hs (roles hp hs i u) call.wholesome hc r).focused
  · exact (beam hp hs (roles hp hs i u) call.wholesome hc r).clear

/-! ## Actual stage -/

variable [T.Glide.Early] [Script] [RSky.Lamp] [Cast] [NomNow] [NomNext]
variable [Cordial] [Draw] [Warden.Archive] [Warden.Now]

attribute [local instance] Scenario.calendar

/-- Relay report from Litmus and incidence inputs on the layers. -/
theorem provider : Report where
  get main settles := by
    apply collect (Cordial.ok main) (Draw.today.relay main) rfl
    exact {
      settles := settles
      main := main
      order := ite_eq_left main
      period := by
        intro s t hr v
        exact Draw.today.nom (by rwa [add_sub_cancel_left])
      wholesome := Warden.Now.paid.wholesome
    }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Flare.Broker.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare.Broker
