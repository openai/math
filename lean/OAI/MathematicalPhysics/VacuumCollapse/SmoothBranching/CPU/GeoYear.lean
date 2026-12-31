module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Sepia
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.WireAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.PermitAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.CartoonClose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CorePlan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Actual itineraries and red poses

Ch–k. Actual medium near a ticket. The medium, stamp cuts and
badge eligibility are **global**; locally we explain them using
any current trial (`Era`). So no window-switching axioms are
needed for pin licenses.

* `CabinActual`: context bundle including local agreement
  with the clean medium. Thus actual travel really gives
  clean travel and floats. We immediately get `TravelAPI`.
* `Slide`: correspondence of standard sights with actual beams
  (infinitesimal gap in event and projective momentum). A travel
  sample has a slide iff it has that `View`, and if it is red the
  slide can also be tested directly on the reference sheet.
* `seek`: if `Seen` then on the first quarter red-charge-length
  we can use the high-kick rule, and frequency still drops ahead
  so we really are red throughout this piece. Thus very precise
  initial depth and pose, giving `PoseAPI`.
* `PermitAPI` except the order rules: using this picture for
  sparsity; using the splice for push and pull; imprint tests.
* Badge eligibility: certifies integrality, else defocus is not
  small enough to gain any power.

Also discharging the plan circuit and gap/rate hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Geo
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.LocalTactic Ultra.UPar
open Ultra Param Code _root_.Set _root_.Filter Geometry Bichar
open Hb hiding Phase
open Stab (Venue Bench Stock Scope Display generic factory)
open scoped Topology

local notation "ly" => Budget.level YY

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Years -/

section
variable [Cal.Device] [Annual]

def trip : Hy (ℝ → Trial) := fun t => actual (cal.label (cal.cycle t))

structure Era [Scale] (s : Hy ℝ) (τ : Hy Trial) : Prop where
  alive : Alive s
  here : Here s τ
end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum]

/-- Context bundle for travel in an era. -/
class CabinActual : Prop where
  device : Cal.DeviceOK
  year : AnnualOK
  sky : Sky
  ceiling : Ceiling
  sepia : SepiaAPI
  cabin : CabinAPI
  cells : CellAPI
  ends : EndAPI
  dag : DAGAPI
  reel : ReelAPI
  air [Scale] {s : Hy ℝ} : Alive s → Medium s g₀
  near [Scale] {s : Hy ℝ} {τ : Hy Trial} :
    Ch.Airing τ s → MediumNear s g₀ (wind τ) (3*A)

theorem makeCabinActual [Cal.DeviceOK] [AnnualOK] [Sky] [Ceiling] [SepiaAPI] [CabinAPI]
    [CellAPI] [EndAPI] [DAGAPI] [ReelAPI] [Ch.Gait] [Ch.Master] [Ch.Soundstage]
    [Ch.CartoonCloseAPI] : CabinActual where
  device := inferInstance
  year := inferInstance
  sky := inferInstance
  ceiling := inferInstance
  sepia := inferInstance
  cabin := inferInstance
  cells := inferInstance
  ends := inferInstance
  dag := inferInstance
  reel := inferInstance
  air h := (Ch.art_lc h).medium
  near h := h.art_near.medium

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeCabinActual

end

namespace CabinActual
attribute [scoped instance] device year sky ceiling sepia cabin cells ends dag reel
end CabinActual

variable {s t l r a : Hy ℝ} {τ : Hy Trial} {f : Hy Track}

section
variable [Cal.Device] [Annual] [Scale]

lemma Era.ok (h : Era s τ) : Scale.Ok := h.alive.ok

variable [Cal.DeviceOK]

lemma era (h : Alive s) : Era s (trip s) :=
  ⟨h, cal.cycle s, .of_lim h.ok (cycle_brief s).symm.lim, .of_forall rfl⟩

lemma Era.atTime (h : Era s τ) (k : NearTime s t) : Era t τ :=
  have ⟨i, m, e⟩ := h.here
  ⟨k.alive h.alive, i, k.symm.trans m, e⟩

lemma Era.shift (h : Era s τ) (k : Brief s t) : Era t τ := h.atTime (.of_lim h.ok k.lim)

lemma Era.anchor (h : Era s τ) : ∃ t : Hy ℝ, NearTime s t ∧ Ch.Airing τ t := by
  obtain ⟨i, m, e⟩ := h.here
  refine ⟨_, m, m.alive h.alive, ?_⟩
  simpa only [Calendar.cycle_time] using e

omit [Annual] in
lemma cycle_time {i : Hy ℤ} : AliveCycle i ↔ Alive (cal.time i) := by
  simp only [← aliveYear_iff_alive, Calendar.year_time]

lemma Era.cycle (h : Era s τ) {i : Hy ℤ} (k : NearTime s (cal.time i)) : AliveCycle i :=
  cycle_time.mpr (k.alive h.alive)

lemma Era.live [Built] [Cal.Program] [AnnualOK] (h : Era s τ) : Trial.Live τ :=
  have ⟨_, m, e⟩ := h.here
  (h.cycle m).live.congr (e.mono Eq.symm)
end

/-! ### Accuracy -/

section
open scoped Ultra.LocalTools
variable [Scale]

def Charge (a x : Hy ℝ) : Prop := x ≲[sub] hh ^ a

@[local_rule] lemma locCharge : local_pred% YY Charge := by show_local

/-- Range for invoice calculations. -/
structure Flash (a : Hy ℝ) : Prop where
  ok : Scale.Ok
  low : Ev (0.001 ≤ a)
  high : Ev (a ≤ 0.32)

lemma flash (ok : Scale.Ok) (a : ℝ) (l : 0.001 ≤ a) (u : a ≤ 0.32) : Flash a :=
  ⟨ok, .of_forall l, .of_forall u⟩

lemma impulse (ok : Scale.Ok) (low : Ev (0.001 ≤ a)) : hh ^ a ≺[sub] 1 :=
  fun z => ok.strict_rpow (.const 0.001) (by upar) (z.trans (ok.rpow_le low))

lemma Charge.mono {c x : Hy ℝ} (h : Charge a x) (ok : Scale.Ok) (k : Ev (c ≤ a)) :
    Charge c x := Budget.Bound.trans h (ok.rpow_le k)

namespace Flash
variable (m : Flash a)
include m
lemma impulse : hh ^ a ≺[sub] 1 := Geo.impulse m.ok m.low
def dust := Dust.fare m.impulse

lemma pay {x : Hy ℝ} (k : Charge a x) : m.dust.Has x := k

lemma of {x : Hy ℝ} (k : m.dust.Has x) : Charge a x := k

lemma ink {x : Hy ℝ} (k : x ≲[sub] hh ^ (3*(A:ℝ))) : m.dust.Has x :=
  k.trans (m.ok.rpow_le (filter_all _ => (¡(m.high)).trans ¡(show Ev (0.32 ≤ 3*(A:ℝ)) by upar)))

end Flash
end

open scoped CabinActual

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [CabinActual]

namespace Era
variable [Scale] (h : Era s τ)
include h

lemma air : Medium s g₀ := CabinActual.air h.alive

lemma cabin : Cabin τ := CabinAPI.cabin h.live

lemma near : MediumNear s g₀ (wind τ) (3*A) := by
  obtain ⟨o, k, e⟩ := h.anchor
  exact ⟨fun t => (CabinActual.near e).cov (k.symm.trans t),
    fun t => (CabinActual.near e).ray (k.symm.trans t)⟩

lemma meet (m : Flash a) : Meet m.dust s g₀ (wind τ) :=
  .of_mediumNear h.air h.near (fun k => m.ink k)

lemma meets : Meet .snow s g₀ (wind τ) :=
  .of_mediumNear h.air h.near (fun k => Dust.fare_snow h.ok (h.ok.strict_rpow (by upar) (by upar)) k)

lemma beats (q : Travels g₀ s t f) : Beats h.air .snow s t f := .slow _ (.refl _) q

lemma clean (q : Travels g₀ s t f) : Travels (wind τ) s t f :=
  ((h.beats q).switch (h.cabin.medium _) h.meets).travels

lemma fast (m : Flash a) (q : Travels g₀ s t f) (g : FastBeat g₀ a s t f) :
    Beats (h.cabin.medium s) m.dust s t f :=
  (Beats.of_fast h.air (.refl _) m.impulse q g).switch _ (h.meet m)

lemma floats (q : Travels g₀ s t f) : Floats s t f := h.cabin.floats (h.clean q)

lemma discount (q : Travels g₀ s t f) : Discount s t f :=
  h.cabin.discount (h.clean q) (h.floats q)
end Era

theorem makeTravelAPI : TravelAPI where
  discount h := (era h).discount

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeTravelAPI
end

/-! ## Reference pose -/

section
variable [Cal.Device] [Annual] [Bench] [Stock] [Venue]

/-- Badges: link echo samples the defocus coefficient; Horizon
always tested against the limiting sheet. We use log-to-**third** for
the threshold so that scale comparability suffices. -/
@[instance_reducible] def makeBadges : Badges where
  eligible := fun e i =>
    let u := actual (cal.label i)
    u.Q e.src.bank * (Real.log u.req.h⁻¹)^3 ≤ 1
  red := fun x => pose day ⟨x, 0⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeBadges
end

attribute [local instance] makeBadges

variable {b b' : Hy Beam} {d : Dust} {i : Hy ℤ} {v : Hy Sight} {e : Hy Phase}

lemma unit_ne {x : V 3} (h : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (by rw [h]; norm_num)

lemma Sight.Ok.ne {w : Sight} (h : w.Ok) : w.e.2 ≠ 0 := unit_ne h.unit

lemma cov_ne {u : Phase} (g : Met) (t : ℝ) (h : u.2 ≠ 0) : cov g t u ≠ 0 :=
  fun z => h (by rw [← sp_cov g t u, z, sp_zero])

lemma Echo.cov_eq {P : ℝ} {g : Met} (h : Bichar.shift P g = g)
    (t : ℝ) (u : Phase) (i : ℤ) :
    cov g (t-i*P) u = cov g t u := by
  calc cov g (t-i*P) u = cov (Bichar.shift (i*P) g) (t-i*P) u := by rw [Echo.shift h]
       _ = _ := by rw [cov_shift, sub_add_cancel]

section
variable {E : Type*} [NormedAddCommGroup E] {x y : Hy E}

lemma std_lower (h : Std YY x) (k : Ev (x ≠ 0)) : 1 ≲[ly] ‖x‖ := by
  ugrow [nz_iff.mp k, (h.map fun z => ‖z‖⁻¹).level_bound]

lemma Bud.like (h : Bud x y) (k : Ev (x ≠ 0)) : Like .fine y x :=
  (Like.of_close (std_lower h.std k) h.limit.symm).symm

lemma Bud.exists [ProperSpace E] (h : Lim ‖x‖) : ∃ x₀, Bud x₀ x :=
  have ⟨_, s, k⟩ := Close.exists_close h
  ⟨_, .join (.refl s) k⟩
end

lemma Bud.angle {x y : Hy (V 3)} (h : Bud x y) (k : Ev (x ≠ 0)) :
    Bud (angle x) (angle y) :=
  h.map (.const _) (k.mono fun k => (contDiffAt_angle (k := 0) k).continuousAt)

lemma Bud.wav {g₀ g : Hy (Mat 4 4)} {p₀ p : Hy (V 3)}
    (a : Bud g₀ g) (b : Bud p₀ p) (h : Ev (Sliced g₀)) (k : Ev (p₀ ≠ 0)) :
    Bud (wav g₀ p₀) (wav g p) :=
  (a.prod b).map (.const _) (filter_all _ => (cd_wav (n := 0) ¡h ¡k).continuousAt)

lemma Bud.tx {x y : Hy (V 3)} (a : Bud s t) (b : Bud x y) :
    Bud (tx s x) (tx t y) :=
  (a.prod b).map_const (continuous_fst.tx continuous_snd)

/-! ### Casting a beam on the sky -/

lemma time_back (s t a : Hy ℝ) :
    Close .fine (s-a) t ↔ Close .fine s (t+a) := by
  unfold Close; simp only [sub_add_eq_sub_sub_swap]

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]

def castBeam [UIdx] (i : ℤ) (v : Sight) : Beam :=
  ⟨tx (v.t + i*cal.P) v.e.1, cov sky.g v.t v.e⟩

/-- Sky limit of a beam, relative to a chosen echo. -/
structure Slide (i : Hy ℤ) (v : Hy Sight) (b : Hy Beam) : Prop where
  std : Std YY v
  ok : Ev v.Ok
  glint : Glint .fine b (castBeam i v)

namespace Slide
variable (h : Slide i v b)
include h

lemma time : Bud v.t (b.time - i*cal.P) :=
  .join (.refl (h.std.map _)) ((time_back ..).mpr h.glint.time)

lemma place : Bud v.e.1 (sp b.x) := by
  refine .join (.refl (h.std.map fun v => v.e.1)) ?_
  simpa only [castBeam, sp_tx] using h.glint.pos.sp

lemma axis : axisErr b.k (cov sky.g v.t v.e) ≺[ly] 1 := h.glint.axis

lemma hit (g : Glint .fine b' b) : Slide i v b' :=
  ⟨h.std, h.ok, g.trans h.glint⟩

lemma join (k : Slide i v b') : Glint .fine b b' := h.glint.trans k.glint.symm

end Slide

structure Epitome (i : Hy ℤ) (v : Hy Sight) (t : Hy ℝ) (e : Hy Phase) : Prop where
  time : Bud v.t (t-i*cal.P)
  dir : Bud v.e e
  ok : Ev v.Ok

namespace Epitome
variable (h : Epitome i v t e)
include h

section
omit [Built] [Bench] [Stock] [Venue] [Stone]
lemma std : Std YY v := by
  exact h.time.std.map₂ h.dir.std Sight.mk

lemma place : Bud (tx v.t v.e.1) (tx (t-i*cal.P) e.1) := h.time.tx h.dir.fst

lemma ne : Ev (v.e.2 ≠ 0) := h.ok.mono Sight.Ok.ne

lemma nz : Ev (e.2 ≠ 0) := (Bud.like h.dir.snd h.ne).1

lemma tube₀ : Ev (tx v.t v.e.1 ∈ tube 0.1327) :=
  filter_all _ => by rw [tube, mem_ofPred, sp_tx]; exact (¡(h.ok)).rad.trans_lt (by norm_num)

lemma tube' : Ev (tx t e.1 ∈ tube 0.1327) := by
  have a := h.dir.fst.map_const continuous_rad
  have z := Bud.lt a (.refl (.const 0.1327))
    (filter_all _ => (¡(h.ok)).rad.trans_lt (by norm_num))
  simpa only [tube, mem_ofPred, sp_tx]

end

lemma slide {g : Hy Met} (k : Bud (cov sky.g v.t v.e) (cov g t e)) :
    Slide i v (onRay g t e) :=
  ⟨h.std, h.ok, .mk (((time_back ..).mp h.time.limit).tx (Bud.limit h.dir.fst))
    (k.like (h.ne.mono (cov_ne _ _))).dirErr.axisErr⟩

end Epitome
end

/-! ### The red pose -/

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]

structure Lift (i : Hy ℤ) (v : Hy Sight) (b : Hy Beam) : Prop where
  time : Bud v.t (b.time-i*cal.P)
  center : Bud (angle v.e.1) (angle (sp b.x))
  red : Ev (v.Red sky)

lemma Slide.lift [Sky] (h : Slide i v b) (k : Ev (v.Red sky)) : Lift i v b :=
  ⟨h.time, h.place.angle (filter_all _ => by
    rw [¡(read_red k)]; exact (¡Sky.firm).valid.phase_ne _ _), k⟩

lemma lift [Sky] (b : Hy Beam) {u : Hy ℝ} (a : Bud u (b.time-i*cal.P)) :
    ∃ v, Lift i v b := by
  obtain ⟨x, k⟩ := Bud.exists (unit_norm (.of_forall (rad_angle (sp b.x)))).1
  have n : Ev (rad x = 1) :=
    k.limit.symm.rad.eq (k.std.map _) (by simp; exact .const _)
    |>.mono fun e => e.trans (rad_angle _)
  refine ⟨⟨u, sky.H.phase u x⟩, a, k.rename ?_,
    Sky.firm.mono fun g => g.valid.defect_phase ..⟩
  exact filter_all _ => ((¡Sky.firm).valid.angle_phase _ _ |>.trans (angle_eq ¡n)).symm

lemma lift_day [Sky] [Cal.DeviceOK] (b : Hy Beam) :
    ∃ i v, Lift i v b := by
  obtain ⟨_, a⟩ := Bud.exists (x := b.time-cal.cycle b.time*cal.P) (cycle_brief b.time).lim.abs
  exact ⟨_, lift b a⟩

namespace Lift
variable [Sky] (h : Lift i v b)
include h

lemma regular : Ev (Bichar.Regular sky.g (tx v.t v.e.1)) :=
  filter_all _ => by
    rw [¡(read_red h.red)]
    exact ((¡Sky.firm).valid.lives _ _ 0).start.1

lemma ok [Ceiling] : Ev v.Ok := by
  filter_upwards [read_red h.red, Sky.firm, Ceiling.dome] with _ k g d
  constructor
  · rw [k]; exact g.valid.unit _ _
  · rw [k, g.valid.rad_phase]; exact (d.band ..).2.le.trans (by norm_num)

lemma phase {g : Hy Met} {H : Hy Sheet} (s : Ev (Silhouette cal.P g H))
    (k : Bud (sky.H.state (v.t, angle v.e.1))
      (H.state (b.time-i*cal.P, angle (sp b.x)))) :
    Bud v.e (H.phase b.time (angle (sp b.x))) := by
  have w := k.congr (filter_all _ => Echo.state ¡s b.time (angle (sp b.x)) i)
  have p := (w.fst.prod h.center).map_const (continuous_fst.smul continuous_snd)
  have q := Bud.rename (p.prod w.snd) (by
    filter_upwards [read_red h.red] with _ r
    simpa only [Sheet.phase, Sheet.toPhase, angle_angle] using! r.symm)
  simpa only [Sheet.phase, Sheet.toPhase, angle_angle] using! q

lemma day_ep [Ceiling] : Epitome i v b.time (sky.H.phase b.time (angle (sp b.x))) :=
  ⟨h.time, h.phase (Sky.firm.mono fun g => ⟨g.valid, g.per⟩)
    ((h.time.prod h.center).map (by ustd [Sky.std])
      (Sky.firm.mono fun g => (g.valid.reg _ (rad_angle _)).continuousAt)), h.ok⟩

lemma slide [Ceiling] : Slide i v (pose day b) := by
  have p := h.day_ep
  have m := p.place.map (Sky.std.map _) (h.regular.mono fun g => g.cd.continuousAt)
  apply p.slide (g := sky.g)
  apply (Bud.wav m p.dir.snd (h.regular.mono Bichar.Regular.sliced) p.ne).congr
  exact Sky.firm.mono fun g => Echo.cov_eq g.per.metric _ _ _

end Lift

variable [Sky] [Ceiling] [Annual]

lemma Slide.horizon (h : Slide i v b) (n : Ev (b.k ≠ 0)) (k : Ev (v.Red sky)) : Horizon b :=
  ⟨n, h.join (h.lift k).slide⟩

lemma horizon_slide [Cal.DeviceOK] (h : Horizon b) :
    ∃ i v, Slide i v b ∧ Ev (v.Red sky) :=
  have ⟨_, _, p⟩ := lift_day b
  ⟨_, _, p.slide.hit h.2, p.red⟩

lemma transfer_horizon [Cal.DeviceOK] (h : Horizon b) (g : Glint .fine b b')
    (n : Ev (b'.k ≠ 0)) : Horizon b' :=
  have ⟨_, _, p, k⟩ := horizon_slide h
  (p.hit g.symm).horizon n k

end

/-! ### Detuned beams and poses -/

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [CabinActual] [Scale]

lemma Epitome.pane (p : Epitome i v t e) (h : Era t τ) :
    Bud (cov sky.g v.t v.e) (cov (bay τ).i t e) := by
  have m : Bud (sky.g (tx v.t v.e.1)) ((bay τ).i (tx (t-i*cal.P) e.1)) := by
    apply Bud.make (by ustd [Sky.std, p.std])
    filter_upwards [h.cabin.metric, p.tube₀, p.place.fiber] with _ g k w
    have z := (g _ k).tendsto.comp (tendsto_id.prodMk w)
    simp only [Function.comp_def, id_eq] at z
    exact z
  apply (m.wav p.dir.snd (filter_all _ =>
    ((¡(h.cabin.reg)) _ ¡(p.tube₀)).sliced) p.ne).congr
  exact h.cabin.tilt.mono fun g => Echo.cov_eq g.periodic _ _ _

lemma Era.port (h : Era t τ) (p : Epitome i v t e) (m : Flash a) :
    Glint m.dust (onRay g₀ t e) (onRay (bay τ).i t e) := by
  apply ((h.meet m).glint (.refl _) p.nz).trans
  apply Glint.of_eq
  filter_upwards [h.cabin.tilt, p.tube'] with _ g k
  unfold onRay
  rw [g.cov_eq k]

lemma Epitome.actual (p : Epitome i v t e) (h : Era t τ) :
    Slide i v (onRay g₀ t e) :=
  (p.slide (p.pane h)).hit (h.port p (flash h.ok 0.1 (by norm_num) (by norm_num))).tiny

lemma Lift.tinted (p : Lift i v b) (h : Era b.time τ) :
    Epitome i v b.time ((tint τ).phase b.time (angle (sp b.x))) :=
  ⟨p.time, p.phase (SepiaAPI.sheet h.live)
    (water h.live p.time p.center (.of_forall (rad_angle _))), p.ok⟩

lemma Lift.at_bay (p : Lift i v b) (h : Era b.time τ) : Slide i v (pose (bay τ) b) :=
  (p.tinted h).slide ((p.tinted h).pane h)

lemma Era.horizon (h : Era b.time τ) :
    Horizon b ↔ Ev (b.k ≠ 0) ∧ Glint .fine b (pose (bay τ) b) := by
  obtain ⟨_, _, p⟩ := lift_day b
  have g := p.slide.join (p.at_bay h)
  exact ⟨fun z => ⟨z.1, Glint.trans z.2 g⟩, fun z => ⟨z.1, z.2.trans g.symm⟩⟩
end

/-! ### Slides and views -/

lemma Glint.to_dir (nz : Ev ((f t).2 ≠ 0)) (g : Hy Met) :
    Glint d (f.beam g t) (onRay g t (f.dir t)) :=
  (Glint.gain (nz.mono fun n => inv_pos.mpr (rad_pos_iff.mpr n)) t f).symm

lemma beam_nz (g : Hy Met) (k : Ev (f.Ok t)) :
    Ev ((f.beam g t).k ≠ 0) :=
  k.left.mono fun n => cov_ne _ _ n

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [CabinActual] [Scale]

lemma Era.view_iff (h : Era t τ) (k : Ev (f.Ok t)) :
    View t f i v ↔ Slide i v (f.beam g₀ t) := by
  constructor
  · intro z
    have p : Epitome i v t (f.dir t) := ⟨z.bud.1, z.bud.2, z.ok k⟩
    exact (p.actual h).hit (.to_dir k.left g₀)
  · intro z
    have p : Epitome i v t v.e := ⟨z.time, .refl (z.std.map _), z.ok⟩
    let u : Hy Track := fun _ => v.e
    have blur : Blur t f t u := (blur_glint h.air (.refl _) k.left p.nz).mpr
      (z.join (p.actual h))
    refine ⟨z.std, z.time.limit.real, blur.dir.trans (.of_eq ?_)⟩
    exact z.ok.mono fun k => normed_eq k.unit

lemma Era.red (h : Era t τ) (k : Ev (f.Ok t)) :
    Horizon (f.beam g₀ t) ↔ Red t f := by
  constructor
  · intro m; obtain ⟨_, _, z, a⟩ := horizon_slide m
    exact ⟨_, _, (h.view_iff k).mpr z, a⟩
  · rintro ⟨_, _, z, a⟩; exact ((h.view_iff k).mp z).horizon (beam_nz _ k) a

end

/-! ### Accurate projection -/

lemma vary {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y x₀ : Hy E} (a : Bud x₀ x) (g : Close d x y)
    (f : E → F) (k : Ev (ContDiffAt ℝ 1 f x₀)) :
    Close d (f x) (f y) :=
  (lip_close (k.mono fun k => k.tendsCAt) (.const _) a g.symm).symm

section
open Geometry.Sheet (toPhase toState)
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [CabinActual] [Scale]

lemma focus_pose (m : Flash a) (h : Era s τ) (k : Ev (f.Ok s)) (z : Red s f)
    (depth : m.dust.Has (Hull.depth τ f s))
    (g : Glint m.dust (f.beam g₀ s) b) :
    Glint m.dust b (pose (bay τ) b) := by
  obtain ⟨i, v, q, red⟩ := z
  have p : Pool s (f.dir s) i v := ⟨q.bud.1, q.bud.2, red⟩
  have l := (((h.view_iff k).mp q).hit g.symm.tiny).lift red
  have hb := h.shift g.time.brief
  have space : Close m.dust (f.dir s).1 (sp b.x) := by
    simpa only [Track.beam, onRay, sp_tx] using! g.pos.sp
  have cen := vary p.dir.fst space angle (p.nonzero.mono contDiffAt_angle)
  have u : Close m.dust (s-i*cal.P) (b.time-i*cal.P) := by
    simp only [Close, sub_sub_sub_cancel_right]; exact g.time
  have w : Close m.dust (toState (f.dir s)) ((tint τ).state (b.time, angle (sp b.x))) := by
    have test := lip_close
      (filter_all _ => (¡(SepiaAPI.limit h.live)) _ (rad_angle _))
      (Sky.std.map fun d => d.H.state)
      (p.time.prod p.center) (u.pair cen).symm
    exact Close.trans depth (test.symm.val.congr (by
      filter_upwards [SepiaAPI.sheet h.live] with _ d
      rw [Echo.state d, Echo.state d]))
  have y : Close m.dust (f.dir s) ((tint τ).phase b.time (angle (sp b.x))) := by
    have z := vary (p.z.fst.prod p.center) (w.fst.pair cen)
      (fun x => x.1 • x.2) (.of_forall (contDiffAt_fst.smul contDiffAt_snd))
    simpa only [toState, Sheet.phase, toPhase, angle_angle, rad_smul_angle, Prod.mk.eta]
      using z.pair w.snd
  have n : Ev (rad (f.dir s).2 = 1) := k.left.mono rad_dir
  exact g.symm.trans ((Glint.to_dir k.left g₀).trans
    ((Alike.glint h.air (.refl _) ⟨y.fst, Like.of_close (unit_norm n).2 y.snd⟩ g.time).trans
      (hb.port (l.tinted hb) m)))

end

/-! ## Detecting red -/

section
variable [Scale]

def seek : Hy ℝ := 0.25*Splan*L

lemma seek_bound (ok : Scale.Ok) (k : Ev (t ≤ s+seek)) :
    Real.exp (1.2 / Splan * (t-s)) ≲[sub] hh ^ (-0.3 : ℝ) := by
  refine Budget.Bound.of_le (.of_forall (Real.exp_pos _).le) ?_
  filter_upwards [ok.pos, k, show Ev (0 < Splan) by upar] with _ h k p
  rw [Real.rpow_def_of_pos h, Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr k) (by positivity)).trans ?_
  rw [seek, L, Real.log_inv]; exact le_of_eq (by field_simp; ring)

lemma seek_high [Built] (ok : Scale.Ok) (k : Ev (t ≤ s+seek))
    (d : Discount s t f)
    (h : hh ^ (-0.998 : ℝ) ≲[sub] f.freq s) :
    hh ^ (-0.50 : ℝ) ≲[sub] f.freq t := by
  have e : hh ^ (-0.50 : ℝ) * hh ^ (-0.3 : ℝ) ≲[sub] hh ^ (-0.998 : ℝ) :=
    (Budget.Bound.trans (.of_ev_eq (ok.pos.mono fun p => (Real.rpow_add p ..).symm))
      (ok.rpow_le (by upar)))
  ugrow [e, h, d.backward, level_le_sub, seek_bound ok k, ok.rpow_pos (-0.3)]

lemma seek_price (ok : Scale.Ok) : Charge 0.15 (normalRate Splan (s+seek-s)) := by
  refine Budget.Bound.trans (.of_ev_eq ?_) (ok.rpow_le (show Ev ((0.15:ℝ) ≤ 0.2) by upar))
  filter_upwards [ok.pos, show Ev (0 < Splan) by upar] with _ h p
  rw [Real.rpow_def_of_pos h, normalRate, add_sub_cancel_left, seek, L, Real.log_inv]
  congr 1; field_simp; ring

omit [Scale] in
lemma extend_mem (lr : Ev (l ≤ r)) (k : Ev (t ∈ Icc s l)) : Ev (t ∈ Icc s r) :=
  filter_all _ => ⟨(¡k).1, (¡k).2.trans ¡lr⟩
end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [CabinActual]

namespace Era
variable [Scale]

lemma drop (h : Era s τ) (q : Travels g₀ s t f)
    (d : f.freq t ≺[sub] f.freq s) : Red s f :=
  h.cabin.drop (h.clean q) (h.floats q) d

lemma seen (hb : Era b.time τ) (z : Seen b) :
    Charge 0.15 (b.gap (pose (bay τ) b)) := by
  obtain ⟨s, t, f, q, hit, hi, lo, fast⟩ := z
  have m := flash hb.ok 0.15 (by norm_num) (by norm_num)
  have g : Glint m.dust b (f.beam g₀ s) := hit.2
  have h : Era s τ := hb.shift g.time.brief
  let r : Hy ℝ := s + seek
  have less := (h.ok.rpow_lt_rpow (.const (-0.01)) (.const (-0.50))).mpr (by upar)
  have rt : Ev (r ≤ t) := by
    by_contra e
    exact less ((seek_high h.ok ((ev_not.mpr e).mono le_of_not_ge) (h.discount q) hi).trans lo)
  have sr : Ev (s ≤ r) := filter_all _ => le_add_of_nonneg_right
    (mul_nonneg ¡(show Ev (0 ≤ 0.25*Splan) by upar) (¡(h.ok.L_pos)).le)
  have qr := q.mono (.of_forall le_rfl) sr rt
  have high {u : Hy ℝ} (k : Ev (u ∈ Icc s r)) : hh ^ (-0.50 : ℝ) ≲[sub] f.freq u :=
    seek_high h.ok k.right (h.discount (qr.mono (.of_forall le_rfl) k.left k.right)) hi
  have beat := h.fast m qr (fun u v a b e =>
    (fast u v (extend_mem rt a) (extend_mem rt b) e (high a)).trans (h.ok.rpow_le (by upar)))
  have red (u : Hy ℝ) (k : Ev (u ∈ Icc s r)) : Red u f :=
    (h.atTime (beat.near k)).drop
      (q.mono k.left (extend_mem rt k).right (.of_forall le_rfl))
      (fun v => less ((high k).trans (v.trans lo)))
  refine focus_pose m h (q.follows.ok q.left) (red _ qr.left) ?_ g.symm
  obtain ⟨_, sep⟩ := SepiaAPI.sepia
  exact (h.cabin.fade sep beat red).elim id fun k => (m.pay (seek_price h.ok)).down k

lemma seen_red (h : Era b.time τ) (z : Seen b) : Horizon b := by
  have p := ((flash h.ok 0.15 (by norm_num) (by norm_num)).pay (h.seen z)).tiny
  obtain ⟨_, _, _, _, hit, _⟩ := z
  exact h.horizon.mpr ⟨hit.1, p⟩
end Era

theorem makePoseAPI : PoseAPI where
  criterion h := (era h).horizon
  proximity h := (era h).seen

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makePoseAPI
end

/-! ## Red transport, sparse constraints -/

lemma Avoid.clean {F : Hy (Finset ℝ)} (h : Avoid F l r) (lr : Ev (l ≤ r)) :
    CleanCut F l r := by
  intro u m
  refine or_iff_not_imp_left.mpr fun lo => ?_
  have k := h r u (lr.mono right_mem_Icc.mpr) m
  have ru : Ev (r ≤ u) := by
    by_contra z
    apply h u u (filter_all _ => ⟨le_of_not_gt ¡(ev_not.mpr lo), le_of_not_ge ¡(ev_not.mpr z)⟩) m
    simp; ugrow []
  exact (brief_or ru).resolve_left fun b => k b.symm.lim

section
variable [Scale] {g : Hy Met} (q : Travels g s t f)
include q

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Travels.ok_in_span (k : Ev (r ∈ Icc s t)) : Ev (f.Ok r) := q.follows.ok k

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Travels.ok_left : Ev (f.Ok s) := q.ok_in_span q.left
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Travels.ok_right : Ev (f.Ok t) := q.ok_in_span q.right

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Travels.lastPart (k : Ev (r ∈ Icc s t)) : Travels g r t f :=
  q.mono k.left k.right (.of_forall le_rfl)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Travels.initPart (k : Ev (r ∈ Icc s t)) : Travels g s r f :=
  q.mono (.of_forall le_rfl) k.left k.right
end

lemma to_glint [Scale] (h : OnBeam a b b') (ok : Scale.Ok) (k : Ev (0.001 ≤ a)) :
    Glint .fine b b' :=
  (Glint.tiny (d := .fare (impulse ok k)) h.2)

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [CabinActual] [Scale]

namespace Era
variable (h : Era s τ) (q : Travels g₀ s t f)
include h q

lemma finish : Era t τ := h.atTime q.duration

lemma back (k : Horizon (f.beam g₀ t)) : Horizon (f.beam g₀ s) :=
  (h.red q.ok_left).mpr ((h.floats q).red_back (((h.finish q).red q.ok_right).mp k))

omit h q in
lemma ray (z : Era b.time τ) (k : RayRel 0.001 b b') (m : Horizon b') : Horizon b := by
  obtain ⟨s, _, _, q, _, l, r⟩ := k
  have x := to_glint l z.ok (.of_forall le_rfl)
  exact transfer_horizon ((show Era s τ from z.shift x.time.brief).back q
    (transfer_horizon m (to_glint r z.ok (.of_forall le_rfl)) (beam_nz _ q.ok_right)))
    x.symm l.1
lemma stitch_red (p : Stitch f s t r b) (red : Red t f) : Horizon b := by
  obtain ⟨g, s', t', u, q', _, j, k, _, e⟩ := p
  have y := transfer_horizon (((h.finish q).red q.ok_right).mpr red) j (beam_nz _ q'.ok_right)
  have z : Era t' τ := (h.finish q).shift (Glint.time (d := .fine) j).brief
  have q'' := q'.lastPart k
  exact transfer_horizon ((z.atTime (q''.dur q''.right q''.left)).back q'' y) (Glint.of_eq e).symm
    (filter_all _ => by rw [show (b:Beam) = _ from ¡e]; exact ¡(beam_nz g₀ q''.ok_left))

lemma stitch (kr : Ev (r ∈ Icc s t)) (p : Stitch f s t r b)
    (span : Brief s t ∨ ∃ n : Hy Node, Mid s t f (some n)) :
    Glint .fine (f.beam g₀ r) b := by
  obtain ⟨g, s', t', u, q', i, j, k, c, e⟩ := p
  have l := (blur_glint h.air (.refl _) q.ok_left.left q'.ok_left.left).mpr i
  have w := (h.shift l.time.brief).floats q'
  refine Glint.trans ((blur_glint h.air (q.initPart kr).duration (q.ok_in_span kr).left
    (q'.ok_in_span k).left).mp ?_) (Glint.of_eq e).symm
  have d : Close .fine r u := (Close.of_real c).symm
  rcases span with a | ⟨_, m⟩
  · exact (h.floats q).blur w q.left q'.left kr k l (a.sub (kr.mono fun k => Icc_subset_uIcc k)) d
  · exact (h.floats q).interpolate w m l
      ((blur_glint h.air q.duration q.ok_right.left q'.ok_right.left).mpr j) kr k d

lemma sparse : ∃ F : Hy (Finset ℝ), Std YY F.card ∧ Fuse s t f F := by
  obtain ⟨_, k, span⟩ := (h.floats q).sparse
  refine ⟨_, k, ?_⟩
  intro l r u mem a b c i j nr
  have ku : Ev (u ∈ Icc l r) := mem.right.left.and mem.right.right.left
  have lr := ku.mono fun k => k.1.trans k.2
  have lt := filter_all _ => (¡lr).trans ¡(mem.right.right.right)
  have h' := h.finish (q.initPart (mem.left.and lt))
  have q' := q.mono mem.left lr mem.right.right.right
  exact h'.stitch q' ku j (or_iff_not_imp_left.mpr fun nb =>
    (span mem.left ((brief_or lr).resolve_left nb) mem.right.right.right
      (a.clean lr)).resolve_left fun red => nr (h'.stitch_red q' i red))

end Era
end

/-! ## Splicing pins -/

section
variable {g : Hy Track} {v : Hy ℝ} {x p y : Hy Spark}

def Copy (f g : Hy Track) (s : Hy ℝ) : Prop :=
  ∃ w : Hy ℝ, Ev (0 < w) ∧ Ev (gain w f s = g s)

lemma Copy.same (e : Ev (f s = g s)) : Copy f g s := by
  exact ⟨1, .of_forall one_pos, by simpa [gain, rescale]⟩

lemma Copy.pos (h : Copy f g s) : Ev (f.x s = g.x s) :=
  have ⟨_, _, k⟩ := h
  k.mono (congrArg fun p : Phase => tx s p.1)

lemma Copy.glint {m : Hy Met} (h : Copy f g s) : Glint d (f.beam m s) (g.beam m s) :=
  have ⟨_, p, k⟩ := h
  (Glint.gain p s f).symm.trans (.of_eq (k.mono (congrArg (onRay m s))))

variable [Clock] [Drum] [Ribbons] [Built]

lemma Copy.hits (k : Copy f g p.time) (h : Hits f p) : Hits g p :=
  ⟨h.1, k.glint.symm.trans (d := .fine) h.2⟩

variable [Badges] [Scale]

structure Pin (v s t : Hy ℝ) (f : Hy Track) (x p y : Hy Spark) : Prop where
  sx : Long s x.time
  xp : Long x.time p.time
  py : Long p.time y.time
  yt : Long y.time t
  prev : Hits f x
  hit : Hits f p
  next : Hits f y
  eligible : Ev p.Eligible
  cost : Ev (p.voltsHere = v)
  read : Charge (0.70 * σpin) (p.read f)

lemma pin (h : Fired a v s t f) : ∃ x p y, Pin v s t f x p y :=
  have ⟨_, _, _, A, B, C, D, X, P, Y, E, R⟩ := h.2.2
  ⟨_, _, _, A, B, C, D, X, P, Y, E.left, E.right, R⟩

namespace Pin
variable (h : Pin v s t f x p y)
include h

lemma sp : Long s p.time := h.sx.trans h.xp
lemma pt : Long p.time t := h.py.trans h.yt
lemma long : Long s t := h.sp.trans h.pt

lemma fired (q : Travels g₀ s t f) (k : FastBeat g₀ a s t f) : Fired a v s t f :=
  ⟨q, k, _, _, _, h.sx, h.xp, h.py, h.yt, h.prev, h.hit, h.next,
    h.eligible.and h.cost, h.read⟩

lemma copy (A : Long l x.time) (B : Long y.time r)
    (k : ∀ u : Hy ℝ, Long s u → Long u t → Copy f g u) :
    Pin v l r g x p y :=
  have m := k _ h.sp h.pt
  ⟨A, h.xp, h.py, B, (k _ h.sx (h.xp.trans h.pt)).hits h.prev,
    m.hits h.hit, (k _ (h.sp.trans h.py) h.yt).hits h.next, h.eligible, h.cost,
    Budget.Bound.trans (.of_ev_eq (m.pos.mono fun e =>
      congrArg p.face.phase e.symm)) h.read⟩
end Pin

variable (M : Medium b.time g₀)
include M

lemma push (k : Ev (0.001 ≤ a)) (ray : RayRel a b b') (h : Fire a v b) : Fire a v b' := by
  have z := impulse M.ok k
  obtain ⟨l, r, f, fire, _, u⟩ := h
  obtain ⟨x, p, y, h⟩ := pin fire
  obtain ⟨s, t, g, q, fast, ⟨_, w⟩, nz, end'⟩ := ray
  change Glint (.fare z) b (f.beam g₀ r) at u
  change Glint (.fare z) b (g.beam g₀ s) at w
  have lh : NearTime b.time l :=
    (NearTime.of_lim M.ok u.time.brief.lim).trans (fire.1.dur fire.1.right fire.1.left)
  have sh : NearTime b.time s := .of_lim M.ok w.time.brief.lim
  have j := u.symm.trans w
  have gap : Brief r s := j.time.brief
  obtain ⟨_, F, e, cut⟩ := (Beats.of_fast M lh z fire.1 fire.2.1).splice
    (.of_fast M sh z q fast) j ((h.long.brief gap).after q.le).lt
  have fin : Copy g F t := ⟨_, cut.left, cut.right.right.left.mono Eq.symm⟩
  refine ⟨_, _, F, (h.copy h.sx ((h.yt.brief gap).after q.le) ?_).fired e.snow.travels e.fast,
    nz, Glint.trans (d := .fare z) end' fin.glint⟩
  exact fun u _ hu => .same (filter_all _ =>
    ((¡cut).2.2.2.1 _ (lt_min ¡(hu.lt) ¡((hu.brief gap).lt))).symm)

lemma pull (k : Ev (0.001 ≤ a)) (ray : RayRel a b b') (h : Catch a v b') : Catch a v b := by
  have z := impulse M.ok k
  obtain ⟨l, r, f, q, fast, ⟨nz, u⟩, _, a₂⟩ := ray
  obtain ⟨s, t, g, fire, _, w⟩ := h
  obtain ⟨x, p, y, h⟩ := pin fire
  change Glint (.fare z) b (f.beam g₀ l) at u
  change Glint (.fare z) b' (f.beam g₀ r) at a₂
  have j := a₂.symm.trans w
  have gap : Brief r s := j.time.brief
  have lh : NearTime b.time l := .of_lim M.ok u.time.brief.lim
  have sh : NearTime b.time s := (lh.trans q.duration).trans (.of_lim M.ok gap.lim)
  obtain ⟨_, F, e, cut⟩ := (Beats.of_fast M lh z q fast).splice
    (.of_fast M sh z fire.1 fire.2.1) j ((gap.long h.long).before q.le).lt
  have fst : Copy f F l := .same (cut.right.left.mono Eq.symm)
  refine ⟨_, _, F, (h.copy ((gap.long h.sx).before q.le) h.yt ?_).fired e.snow.travels e.fast,
    nz, u.trans fst.glint⟩
  exact fun v k _ => ⟨_, cut.left, filter_all _ =>
    ((¡cut).2.2.2.2 _ (max_lt ¡((gap.long k).lt) ¡(k.lt))).symm⟩

end

/-! ## Imprint tolerances -/

section
variable [Scale]

structure Purse (w : Hy ℝ) : Prop where
  ok : Scale.Ok
  pos : Ev (0 < w)
  same : w ≐[ly] hh

lemma purse [Clock] [ClockOK] (h : Alive s) : Purse (hc s) := ⟨h.ok, hc_pos _, h.same⟩

namespace Purse
variable {w : Hy ℝ} (p : Purse w)
include p

lemma logPos : Ev (0 < Real.log w⁻¹) := by
  have lt : Ev (w < 1) := by ugrow [p.same, level_le_sub, p.ok.strict]
  exact filter_all _ => Real.log_pos ((one_lt_inv₀ ¡(p.pos)).mpr ¡lt)

lemma log : Real.log w⁻¹ ≐[ly] L := by
  have l {x y : Hy ℝ} (hx : Purse x) (hy : Purse y) : Real.log x⁻¹ ≲[ly] Real.log y⁻¹ := by
    have hi : Ev (y*y ≤ x) := by
      ugrow [hx.pos, hx.same, hy.same, level_le_sub, hx.ok.strict]
    apply Budget.Bound.trans (.of_le (hx.logPos.mono le_of_lt) _)
      ((Budget.Bound.refl _).add (.refl _))
    filter_upwards [hx.pos, hy.pos, hi] with _ a b k
    rw [← Real.log_mul (inv_ne_zero b.ne') (inv_ne_zero b.ne'), ← mul_inv]
    exact Real.log_le_log (inv_pos.mpr a) (inv_anti₀ (mul_pos b b) k)
  have q : Purse hh := ⟨p.ok, p.ok.pos, .refl _, .refl _⟩
  exact ⟨l p q, l q p⟩

lemma log_huge : Huge YY (Real.log w⁻¹) :=
  p.ok.huge.log.of_le_level p.log.2 p.logPos

lemma sqrt : Huge YY (Real.sqrt (Real.log w⁻¹)) := by
  simp only [Real.sqrt_eq_rpow]
  exact p.log_huge.rpow (.const _) (by upar)

lemma long (k : Ev (Real.sqrt (Real.log w⁻¹) ≤ t-s)) : Long s t := p.sqrt.mono k

lemma delay (k : Ev (Separated s t)) : Ev (Real.sqrt (Real.log w⁻¹) ≤ t-s) := by
  have e : Ev (Real.sqrt (Real.log w⁻¹) * Real.sqrt (Real.log w⁻¹) = Real.log w⁻¹) :=
    p.logPos.mono fun h => Real.mul_self_sqrt h.le
  have m := huge_stride p.ok (show Std YY (0.3*Param.t) by upar) (by upar)
  have z := std_lower (show Std YY (0.3*Param.t) by upar) (by upar)
  simp only [Real.norm_eq_abs] at z
  change Ev (0.3*Param.t*L ≤ t-s) at k
  ugrow [e, k, p.ok.one_strict_L, p.log, z, m.pos]

lemma exp (ha : Std YY a) : w ^ a ≐[sub] hh ^ a :=
  have k := p.same.rpow (Budget.level_powers _) ha p.pos p.ok.pos
  ⟨k.1.mono level_le_sub, k.2.mono level_le_sub⟩

lemma pay {x : Hy ℝ} (ha : Std YY a) (nn : Ev (0 ≤ x)) (k : Ev (x ≤ w ^ a)) :
    Charge a x :=
  Budget.Bound.trans (.of_le nn k) (p.exp ha).1

lemma covered {c x : Hy ℝ} (k : Charge a x) (ha : Std YY a) (hc : Std YY c)
    (lt : Ev (c < a)) : Ev (|x| ≤ w ^ c) := by
  have pos : Ev (0 < w ^ c) := p.pos.mono fun h => Real.rpow_pos_of_pos h _
  unfold Charge at k
  ugrow [k, p.exp hc, (p.ok.rpow_lt_rpow ha hc).mpr lt, pos]

end Purse

lemma Charge.tiny {x : Hy ℝ} (h : Charge a x) (ok : Scale.Ok) (ha : Std YY a)
    (pos : Ev (0 < a)) : x ≺[ly] 1 :=
  fun k => ok.strict_rpow ha pos ((k.mono level_le_sub).trans h)

lemma separated_long (ok : Scale.Ok) (k : Ev (Separated s t)) : Long s t :=
  (huge_stride ok (show Std YY (0.3*Param.t) by upar) (by upar)).mono k
end

lemma err_nonneg (f : Track) (g : Met) (s t : ℝ) : 0 ≤ f.err g s t := by
  unfold Track.err phaseErr Track.freq; positivity

lemma ev_le {x y : Hy ℝ} (k : Ev (|x| ≤ y)) : Ev (x ≤ y) :=
  k.mono fun h => (le_abs_self _).trans h

section
variable [Scale] [Clock] [ClockOK] [Drum] [Badges] [Ribbons] [Built]

lemma imprinted (h : Alive b.time) (M : Medium b.time g₀) (near : NearTime b.time b'.time)
    (k : Ev (imprint b b')) :
    hh ^ (-1 + 20 / Λ) ≲[sub] b'.freq ∧ Long b.time b'.time ∧
    ∃ v : Hy ℝ, Catch 0.31 v b ∧ Fire 0.31 v b' := by
  simp only [imprint, ev_and, ev_exists] at k
  obtain ⟨n, n', freq, s, t, f, le, ok, err, g, g',
    x, q, y, d, d', d'', d''', hx, hq, hy, eligible, read⟩ := k
  have p := purse h
  have hits {x : Hy Spark} (k : Ev x.Valid ∧
      Ev (x.gap f ≤ hc b.time ^ (0.5 * σpin * ι))) : Hits f x :=
    ⟨k.1, (p.pay (by upar) (.of_forall (Beam.gap_nonneg ..)) k.2).tiny
      h.ok (by upar) (by upar)⟩
  have r : Charge (0.90*σpin) |q.read f| := p.pay (by upar) (.of_forall (abs_nonneg _)) read
  have pin : Pin q.voltsHere s t f x q y :=
    ⟨p.long d, p.long d', p.long d'', p.long d''', hits hx, hits hq, hits hy, eligible,
      .of_forall rfl, Budget.Bound.trans (.of_abs_le (.of_forall (le_abs_self _)))
        (r.mono h.ok (by upar))⟩
  have l : OnBeam 0.31 b (f.beam g₀ s) := ⟨n, p.pay (.const _) (.of_forall (Beam.gap_nonneg ..)) g⟩
  have r : OnBeam 0.31 b' (f.beam g₀ t) := ⟨n', p.pay (.const _) (.of_forall (Beam.gap_nonneg ..)) g'⟩
  have ls : Brief b.time s := (to_glint l h.ok (by upar)).time.brief
  have rt : Brief b'.time t := (to_glint r h.ok (by upar)).time.brief
  have m := flash h.ok 0.31 (by norm_num) (by norm_num)
  have beat : Beats M (.fare m.impulse) s t f := by
    apply Beats.of_unit _ _ (.of_lim h.ok ls.lim) (near.trans (.of_lim h.ok rt.lim)) (le.and ok)
    · intro u v hu hv d
      exact p.pay (.const _) (.of_forall (err_nonneg ..))
        (filter_all _ => (¡err) u ¡hu v ¡hv ¡d)
    · change Local YY (Charge 0.31)
      show_local
  have fire := pin.fired beat.snow.travels beat.fast
  exact ⟨(p.exp (by upar)).2.trans (.of_le (p.pos.mono fun h => Real.rpow_nonneg h.le _) freq),
    (ls.long pin.long).brief rt.symm, _, ⟨_, _, _, fire, l⟩, ⟨_, _, _, fire, r⟩⟩

structure Medal (f : Hy Track) (q : Hy Spark) : Prop where
  gold : Gold f q
  centered : Charge (0.60 * σpin * ι) (q.gap f)

/-- Converse: for later use after obtaining the angle and centering
estimates for each interior spark in the five. -/
lemma record (h : Alive s) (v : Travels g₀ s t f) (fast : FastBeat g₀ 0.32 s t f)
    {x q y : Hy Spark}
    (l : OnBeam 0.32 b (f.beam g₀ s)) (r : OnBeam 0.32 b' (f.beam g₀ t))
    (d : Ev (Separated s x.time)) (j : Ev (Separated x.time q.time))
    (k : Ev (Separated q.time y.time)) (z : Ev (Separated y.time t))
    (a : Medal f x) (m : Medal f q) (c : Medal f y) :
    Catch 0.31 q.voltsHere b ∧ Fire 0.31 q.voltsHere b' ∧
    (hh ^ (-1 + 19 / Λ) ≲[sub] b'.freq → Ev (imprint b b')) := by
  have read : Charge (0.95 * σpin) (q.read f) := m.gold.2.2
  have pin : Pin q.voltsHere s t f x q y :=
    ⟨separated_long h.ok d, separated_long h.ok j, separated_long h.ok k, separated_long h.ok z,
      a.gold.1, m.gold.1, c.gold.1, m.gold.2.1, .of_forall rfl, read.mono h.ok (by upar)⟩
  have e : Ev ((0.31:ℝ) ≤ 0.32) := by upar
  have fire := pin.fired v (fast.of_le h.ok e)
  refine ⟨⟨_, _, _, fire, l.of_le h.ok e⟩, ⟨_, _, _, fire, r.of_le h.ok e⟩, fun high => ?_⟩
  have ns : NearTime s b.time :=
    .of_lim h.ok (to_glint l h.ok (by upar)).time.brief.symm.lim
  have p := purse (ns.alive h)
  have pay {x : Hy ℝ} (g : Charge 0.32 x) : Ev (x ≤ hc b.time ^ (0.31:ℝ)) :=
    ev_le (p.covered g (.const _) (.const _) (by upar))
  have hits {x : Hy Spark} (g : Medal f x) :
      Ev x.Valid ∧ Ev (x.gap f ≤ hc b.time ^ (0.5*σpin*ι)) :=
    ⟨g.gold.1.1, ev_le (p.covered g.centered (by upar) (by upar) (by upar))⟩
  simp only [imprint, ev_and, ev_exists]
  refine ⟨l.1, r.1, ?_, _, _, f, v.le, Ev.right v.follows, ?_, pay l.2, pay r.2,
    x, q, y, p.delay d, p.delay j, p.delay k, p.delay z,
    hits a, hits m, hits c, pin.eligible, p.covered read (by upar) (by upar) (by upar)⟩
  · have s : Std YY (-1+20/Λ) := by upar
    have k := (h.ok.rpow_lt_rpow s (show Std YY (-1+19/Λ) by upar)).mpr (by upar)
    have n : Ev (0 ≤ b'.freq) := .of_forall (norm_nonneg _)
    ugrow [p.exp s, k, high, n]
  · simp only [ev_forall, ev_imp]
    exact fun _ a _ b c => pay (fast a b (by ugrow [c]))

end

/-! ## Badge eligibility -/

section
variable [Cal.Device] [Annual] [Built] [Scale]

/-- Integral slip at this trial. -/
def Slotted (τ : Hy Trial) (n : Hy Node) : Prop :=
  Ev (∃ w : ℕ, τ.N n.bank = w)

variable [Cal.DeviceOK] [Cal.Program] [AnnualOK]

lemma Era.close (h : Era s τ) (k : NearTime s (cal.time i)) :
    Trial.Close (actual (cal.label i)) τ := by
  obtain ⟨j, q, e⟩ := h.here
  have x := h.cycle k
  refine (x.plate.close (h.cycle q).plate (x.year.adj ?_)).congr
    (.of_forall rfl) (e.mono Eq.symm)
  simpa only [Calendar.cycle_time] using cycle_sub_moderate ((k.symm.trans q).moderate h.ok)

variable [Bench] [Stock] [Venue]

lemma Era.badge (h : Era s τ) {e : Hy Spark} (k : NearTime s (cal.time e.echo)) :
    (Ev e.Eligible → Slotted τ e.link.src) ∧
    (¬ Ev e.Eligible → τ.Q e.link.src.bank ≐[sub] 1) := by
  let x : Hy Trial := actual (cal.label e.echo)
  let b : Hy Bool := e.link.src.bank
  have u : Trial.Live x := (h.cycle k).live
  have p : Purse x.req.h := ⟨h.ok, u.h_pos, u.h⟩
  have d := (h.close k).Q b
  change x.Q b - τ.Q b ≺[powb] 1 at d
  change (Ev (x.Q b * (Real.log x.req.h⁻¹)^3 ≤ 1) → _) ∧
    (¬ Ev (x.Q b * (Real.log x.req.h⁻¹)^3 ≤ 1) → τ.Q b ≐[sub] 1)
  constructor
  · intro good
    refine (ev_or.mp (h.live.off b)).resolve_right fun high => ?_
    have small : (x.Q b - τ.Q b) * L^2 ≺[ly] 1 := by
      ugrow [d, h.ok.L_sub, sub_le_powb, level_le_sub]
    apply small
    ugrow [h.ok.one_strict_L, h.ok.L_pos, high, p.logPos, p.log, u.nonneg b, good]
  · intro bad
    refine ⟨(h.live.defocus b).bound.mono level_le_sub, ?_⟩
    have big := (ev_not.mpr bad).mono fun k => le_of_not_ge k
    ugrow [d, big, p.log, h.ok.L_sub, sub_le_powb, level_le_sub]

end

/-! ## License API subject to the order rules -/

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons]

class TicketOrder : Prop where
  not_red [Scale] {v : Hy ℝ} {b : Hy Beam} :
    Alive b.time → Fire 0.001 v b → ¬ Horizon b
  order [Scale] {u v : Hy ℝ} {b : Hy Beam} :
    Alive b.time → Fire 0.001 u b → Catch 0.001 v b → Ev (v ≤ u)

theorem makePermitAPI [CabinActual] [TicketOrder] : PermitAPI where
  sparse h := (era h).sparse
  drop h q d := ((era h).red q.ok_left).mpr ((era h).drop q d)
  seen h := (era h).seen_red
  red h := (era h).back
  transfer := transfer_horizon
  red_ray h := (era h).ray
  push h := push (era h).air
  pull h := pull (era h).air
  not_red := TicketOrder.not_red
  order := TicketOrder.order
  imprinted h := imprinted h (era h).air

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makePermitAPI

end

/-! ## Plan projection used in the quarry -/

theorem makeFit [Cal.CoreSeed] [Cal.BootPlan] [Built] [WriterMap]
    [Cal.BootSpecs] [Cal.CorePlan] : Fit where
  circuit := filter_all _ => (congrArg (·.circuit) ¡Cal.CorePlan.plan).trans ¡Cal.BootSpecs.circuit
  rate := filter_all _ => (congrArg (·.design.rate) ¡Cal.CorePlan.plan).trans ¡Cal.BootSpecs.rate
  gap := filter_all _ => (congrArg (·.design.gap) ¡Cal.CorePlan.plan).trans ¡Cal.BootSpecs.gap

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeFit

end Geo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
