module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Taut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineGlideTour
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Turning the lever

ADS dann, F.D9–10. Under a tour certificate and the radial
estimates, an edit can be performed, preserving reality and
movement, and satisfying support constraints.

In particular, when toggling the early loads to pass to a shadow,
the new configuration agrees with the old on the earlier region.
For such exactness we keep track of the support of the pedal trials
along the iterations. This will be useful again for propagation
with a gate.

We then put the actuator through the validation tests; this is
the main work needed for certifying stations and the gantry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place Engine Rotate
open scoped ComplexConjugate

variable [Zoom]

/-! ## Invariants for pedal iteration -/

namespace Pedal.Primed

variable {i : Type} [Finite i] [BoilerTheory] [RawTheory]
  {h : Hearth i} {f : Furnace i} {A : Pedal} {gain : ℝ}
  {l l' : Load} {k x : Fuel i}

/-- A closed property maintained by pedal iteration holds for the
drift. -/
theorem retain (r : Primed h f A gain l l' k x) (P : Bass → Prop)
    (start : P 0)
    (next : ∀ v ∈ ball h f, P v → P (step f A l l' k x v))
    (lim : ∀ s v, Convs s v → (∀ n, P (s n)) → P v) :
    P (drift f A l l' k x) := by
  let u := step f A l l' k x
  have H (n : ℕ) : u^[n] 0 ∈ ball h f ∧ P (u^[n] 0) := by
    induction n with
    | zero => exact ⟨zero_ball r.last, start⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨r.step_mem ih.1, next _ ih.1 ih.2⟩
  exact lim _ _ r.convs_drift (fun n => (H n).2)

end Pedal.Primed

/-! ## Two example closed properties -/

def Hush (U : Set K4) (v : Bass) : Prop := ∀ a, Set.EqOn (v a) 0 U

theorem Hush.zero {U} : Hush U 0 := fun _ _ _ => rfl

theorem Hush.lim {U} (s v) (hs : Convs s v) (h : ∀ n, Hush U (s n)) :
    Hush U v := by
  intro a x hx
  exact ((hs.limZ.apply a).apply x).uniq
    ((LimZ.const 0).congr (.of_forall fun n => (h n a hx).symm))

private def Origin (a b : Air) (φ : Rotate.Map) (v : Bass) : Prop :=
  FieldMatch φ Set.univ (v a) (v b)

private theorem Origin.lim {a b φ} (s v) (hs : Convs s v) (h : ∀ n, Origin a b φ (s n)) :
    Origin a b φ v := by
  intro x hx
  exact ((hs.limZ.apply b).apply _).uniq
    ((((hs.limZ.apply a).apply x).linear φ.mat.toLinearMap).congr
      (.of_forall fun n => (h n hx).symm))

variable [Request] [Design] [Forecast] [E.Size] [Socket]
variable {b : Book} (o : Office b) (e : Age) (t : Ret)

local notation "hh" => o.hearth e
local notation "ff" => o.rig.furnace t

/-- Working hypotheses for an edit. -/
structure Wheel : Prop where
  radial : Radial o e
  forge : Forge o e t
  tour : o.Tour
  finish {l} {Y Y' : Page b} : (hh).Done ff l Y.1 Y.2 → (hh).Done ff l Y'.1 Y'.2 →
    o.Exchange l Y.1 Y.2 (out o l Y) Y'.1 Y'.2 (out o l Y')
  solve {l k k'} : (hh).Paid ff l k → (hh).Paid ff l k' →
    o.Exchange .full k.1 k.2 ((ff).solve l k) k'.1 k'.2 ((ff).solve l k')

namespace Wheel

variable {o e t} (g : Wheel o e t)
variable {a a' : Air} {φ : Rotate.Map} {U : Set K4} {l r : Load} {Y X : Page b}

include g in
theorem coat_match [Axis.Theory] [AfterTheory] {k}
    (dy : (hh).Done ff l Y.1 Y.2) (dx : (hh).Done ff r X.1 X.2)
    (wy : (hh).Wave Y.2) (wx : (hh).Wave X.2)
    (turns : o.rig.dock.Turns φ U)
    (wave : ProfileMatch φ U (Shift k) (Y.2 a) (X.2 a'))
    (F : ProfileMatch φ U (Shift k) ((out o l Y).F a) ((out o r X).F a'))
    (eff : FieldMatch φ U ((out o l Y).eff a) ((out o r X).eff a')) :
    ProfileMatch φ U (Shift k) (coat o t l Y a) (coat o t r X a') :=
  AdditiveMatch.add (AdditiveMatch.sub wave
    (turns.C t ((g.forge.lit l).wave_fine wy a).fineM_basic
      ((g.forge.lit r).wave_fine wx a').fineM_basic wave))
    (turns.T t ((g.forge.lit l).fine (out_hot (Y := Y) (g.forge.lit l).warm dy).F a).fineM_basic
      ((g.forge.lit r).fine (out_hot (Y := X) (g.forge.lit r).warm dx).F a').fineM_basic
      (AdditiveMatch.sub F eff.inert))

/-! ## Global motion and reality -/

private def Beat (a a' : Air) (φ : Rotate.Map) (Y : Page b) : Prop :=
  FieldMatch φ Set.univ (Y.1 a) (Y.1 a') ∧ ProfileMatch φ Set.univ (Shift 0) (Y.2 a) (Y.2 a')

omit [Socket] in
private theorem beat_iff :
    OnBeat b Y ↔ ∀ ⦃a a' φ⦄, Dance b a a' φ → Beat a a' ⟨φ, false⟩ Y := by
  simp only [Beat, show (Shift 0 : Clock (Knobs b) → _ → Prop) = Eq by
    funext _ _; simp [Shift, eq_comm]]
  exact ⟨fun h _ _ _ d => ⟨h.1 d, h.2 d⟩, fun h => ⟨fun _ _ _ d => (h d).1, fun _ _ _ d => (h d).2⟩⟩

omit [Socket] in
private theorem whole_iff :
    Whole b Y ↔ ∀ a, Beat a a .real Y := by
  simp only [Whole, Beat, FieldMatch, ProfileMatch, Set.mem_univ, forall_true_left,
    Shift, add_zero, forall_eq, Map.iso_real, Iso.pos_ident, Map.mat_real, ← Matrix.ext_iff, Matrix.map_apply]
  exact ⟨fun h a => ⟨fun x i j => (h.1 a x i j).symm, fun θ x i j => (h.2 a (θ,x) i j).symm⟩,
    fun h => ⟨fun a x i j => ((h a).1 (x := x) i j).symm, fun a z i j => ((h a).2 (θ := z.1) (x := z.2) i j).symm⟩⟩

variable [Axis.Theory] [RawTheory] [GraftTheory] [BoilerTheory] [AfterTheory] [Cal.ZoomTheory]

local notation "kk" => clad o t l Y

include g

theorem primed (hy : Legal o e Y) (hx : Command o e X) (l r : Load) :
    Pedal.Primed hh ff (pedal o) (b.d/2) l r (clad o t l Y) X :=
  g.forge.primed (g.radial.springs t) l r hy hx

private theorem edit_beat (hy : Legal o e Y) (hx : Command o e X) (d : Dance b a a' φ.iso)
    (ym : Beat a a' φ Y) (xm : Beat a a' φ X) :
    Beat a a' φ (edit o t l r Y X) := by
  have p := g.primed hy hx l r
  have km : Beat a a' φ kk :=
    let u := g.forge.done hy l
    let m := (g.finish u u).around d one_pos .one ym.1 ym.2
    ⟨ym.1, g.coat_match u u hy.wave hy.wave (g.tour.turns d.axial) ym.2 m.F m.eff⟩
  have tm {v} (hv : Origin a a' φ v) : Beat a a' φ (Pedal.trial kk X v) :=
    ⟨AdditiveMatch.add (AdditiveMatch.add km.1 xm.1) hv,
      AdditiveMatch.add (AdditiveMatch.add km.2 xm.2) (show ProfileMatch _ _ _ 0 0 from AdditiveMatch.zero)⟩
  suffices h : Beat a a' φ (Pedal.drive ff (pedal o) l r kk X) from
    ⟨h.1, ((g.solve p.drive_paid p.drive_paid).around d one_pos .one h.1 h.2).y⟩
  refine tm (p.retain (Origin a a' φ) ?_ ?_ Origin.lim)
  · exact show FieldMatch _ _ 0 0 from AdditiveMatch.zero
  intro v hd hv
  have n := (g.solve (p.paid hd) (p.paid hd)).around d one_pos .one (tm hv).1 (tm hv).2
  have m := (g.solve p.fromFuel p.fromFuel).around d one_pos .one km.1 km.2
  exact g.radial.lesson.match_global (g.radial.sky hd.1 a) (g.radial.sky (p.ripe hd) a)
    (g.radial.sky hd.1 a') (g.radial.sky (p.ripe hd) a')
    hv (AdditiveMatch.sub n.eff m.eff) d.axial

theorem stroke (hy : Legal o e Y) (hx : Command o e X) :
    Stroke o e t l r Y X (edit o t l r Y X) where
  legal := g.forge.legal (g.radial.springs t) l r hy hx
  clad := g.forge.coat_turn (g.radial.springs t) l r hy hx
  balance := by
    have p := g.primed hy hx l r
    rw [edit, Forge.turn, Forge.out_start, ← g.forge.fuel_out hy l, sub_sub,
      show (start o t r _).1 = Y.1 + X.1 + Pedal.drift ff (pedal o) l r kk X from rfl,
      add_sub_cancel_left]
    exact ⟨p.drift_mem.1, p.ripe p.drift_mem, p.step_drift⟩
  funds := g.forge.turn_opening (g.radial.springs t) l r hy hx
  moves m n := beat_iff.mpr fun _ _ _ d => g.edit_beat hy hx d (beat_iff.mp m d) (beat_iff.mp n d)
  real m n := whole_iff.mpr fun a => g.edit_beat hy hx Dance.refl (whole_iff.mp m a) (whole_iff.mp n a)

end Wheel

/-! ## Support -/

section
omit [Request] [Design] [Forecast] [E.Size] [Socket]

def Same {i : Type} (U : Set K4) (y z : Air → MP i) : Prop :=
  ∀ a θ x, x ∈ U → y a (θ,x) = z a (θ,x)

namespace Same
variable {i : Type} {U : Set K4} {y z y' z' : Air → MP i}

theorem refl : Same U y y := fun _ _ _ _ => rfl

theorem symm (h : Same U y z) : Same U z y := fun _ _ _ hx => (h _ _ _ hx).symm

theorem trans (h : Same U y z) (k : Same U z y') : Same U y y' :=
  fun _ _ _ hx => (h _ _ _ hx).trans (k _ _ _ hx)

theorem sub (h : Same U y z) (k : Same U y' z') :
    Same U (y - y') (z - z') :=
  fun _ _ _ hx => congrArg₂ (· - ·) (h _ _ _ hx) (k _ _ _ hx)

theorem add (h : Same U y z) (k : Same U y' z') :
    Same U (y + y') (z + z') :=
  fun _ _ _ hx => congrArg₂ (· + ·) (h _ _ _ hx) (k _ _ _ hx)

theorem lim {s} (hs : Convs s y) (h : ∀ n, Same U (s n) z) : Same U y z :=
  fun a _ _ hx => ((hs.limZ.apply a).apply _).uniq
    ((LimZ.const _).congr (.of_forall fun n => (h n _ _ _ hx).symm))

theorem iff_match :
    Same U y z ↔ ∀ a, ProfileMatch .ident U (Shift 0) (y a) (z a) := by
  simp only [ProfileMatch, Shift, add_zero, forall_eq, Map.iso_ident, Iso.pos_ident, Map.mat_ident]
  exact ⟨fun h a θ _ hx => h.symm a θ _ hx, fun h _ _ _ hx => (h _ hx).symm⟩

theorem eff [Finite i] {r r' : Output i} (h : Same U r.F r'.F) :
    Hush U (r.eff - r'.eff) :=
  fun a _ hx => sub_eq_zero.mpr (Clock.mean_congr fun θ => h a θ _ hx)

end Same
end

/-- A through-region where nothing shall change. -/
structure Apart (l r : Load) (Y X : Page b) (U : Set K4) : Prop where
  closed : Closed b .full U
  upper : Pin.Upper o.a U
  quiet : Same U (out o r Y).F (out o l Y).F
  command : Within Uᶜ X

namespace Wheel

local notation "Wave" => (Air → MP (Knobs b))

/-- An additional pair of closed invariants for an edit.
Maintenance need only be checked for trials with the prescribed
support. The last clause in `keep` is used only upon completing
an inner solve, so we may assume ripeness of the change of
effective density there. -/
structure Lock (l r : Load) (Y X : Page b) (U : Set K4)
    (P : Bass → Prop) (Q : Wave → Prop) : Prop where
  init : P 0
  seed : Q Y.2
  soft (s v) : Convs s v → (∀ n, P (s n)) → P v
  hard (s y) : Convs s y → (∀ n, Q (s n)) → Q y
  keep (Z : Page b) (v) :
    Z.1 = Y.1 + X.1 + v →
    (hh).Done ff r Z.1 Z.2 →
    Same U (out o r Z).F (out o l Y).F →
    Pedal.Ripe hh v → Hush U v → P v →
    (hh).Wave Z.2 → Same U Z.2 Y.2 → Q Z.2 →
    Q (Z.2 + X.2 - (coat o t r Z - coat o t l Y)) ∧
    ∀ f, f = (out o r Z).eff - (out o l Y).eff → Pedal.Ripe hh f → Hush U f → P (pedal o v f)

variable {o e t} {l r : Load} {Y X : Page b} {U : Set K4}
variable {P : Bass → Prop} {Q : (Air → MP (Knobs b)) → Prop} {v : Bass}
variable (g : Wheel o e t) (hy : Legal o e Y) (hx : Command o e X)
  (h : Apart o l r Y X U) (k : Lock o e t l r Y X U P Q)

local notation "kk" => clad o t l Y
local notation "tk" => Pedal.trial kk X v

omit [Socket] in
private theorem step (y : Wave) :
    (ff).step r tk y = y + X.2 - (coat o t r ((tk).1,y) - coat o t l Y) := by
  have id (A B C D E : MP (Knobs b)) : A+B+0+C-D = E+B-(E-C+D-A) := by abel
  unfold coat
  rw [as_finish t]
  exact funext fun a => id (coat o t l Y a) (X.2 a) _ _ (y a)

omit [Socket] in
include h in
private theorem metric (hv : Hush U v) (a) :
    Set.EqOn ((tk).1 a) (Y.1 a) U := by
  intro x hx
  change Y.1 a x + X.1 a x + v a x = _
  rw [h.command.1 a x (fun h' => h' hx), hv a hx]
  simp

variable [Axis.Theory] [AfterTheory]
include g hy h k

/-- Both reports from a trial. -/
private theorem report {y : Wave}
    (dr : Pedal.Ripe hh v) (dv : Hush U v ∧ P v)
    (done : (hh).Done ff r (tk).1 y)
    (w : (hh).Wave y) (dy : Same U y Y.2 ∧ Q y) :
    (Same U ((ff).step r tk y) Y.2 ∧ Q ((ff).step r tk y)) ∧
    ∀ f, f = (out o r ((tk).1,y)).eff - (out o l Y).eff →
      Pedal.Ripe hh f → Hush U f ∧ P (pedal o v f) := by
  let Z : Page b := ((tk).1,y)
  have same : Same U (out o r Z).F (out o l Y).F := by
    refine Same.trans (Same.iff_match.mpr fun a => ?_) h.quiet
    exact ((g.finish (Y := Z) done (g.forge.done hy r)).inside
      h.closed.of_full h.upper.wide (.inl rfl)
      (fun _ hx => by simpa using (metric (t := t) h dv.1 a hx).symm)
      (Same.iff_match.mp dy.1 a)).F
  obtain ⟨w₁,w₂⟩ := k.keep Z v rfl done same dr dv.1 dv.2 w dy.1 dy.2
  rw [step]
  refine ⟨⟨?_, w₁⟩, by rintro _ rfl rf; exact ⟨same.eff, w₂ _ rfl rf same.eff⟩⟩
  have coat_ok : Same U (coat o t r Z) (coat o t l Y) := by
    refine Same.iff_match.mpr fun a => g.coat_match done (g.forge.done hy l) w hy.wave
      (g.tour.local_turns h.closed h.upper.wide)
      (Same.iff_match.mp dy.1 a) (Same.iff_match.mp same a) ?_
    intro x hx
    simpa using (sub_eq_zero.mp (same.eff a hx)).symm
  intro a θ x hx
  simp only [Pi.sub_apply, Pi.add_apply, dy.1 a θ x hx,
    h.command.2 a (θ,x) (fun hx' => hx' hx), add_zero]
  rw [show ((tk).1, y) = Z from rfl, coat_ok _ _ _ hx, sub_self, sub_zero]

variable [RawTheory] [GraftTheory] [BoilerTheory] [Cal.ZoomTheory]
include hx

private theorem inner (mv : v ∈ Pedal.ball hh ff) (dv : Hush U v ∧ P v) :
    Same U ((ff).solve r tk).y Y.2 ∧ Q ((ff).solve r tk).y := by
  have paid := (g.primed hy hx l r).paid mv
  have lit := g.forge.lit r
  obtain ⟨good,lim⟩ := lit.orbit_solve paid hy.wave (hy.cash.mono (by
    change o.oracle.floor r + o.oracle.w ≤ _
    linarith only [g.forge.opening_ge, g.forge.budget_ge, g.radial.oracle.floor_le r, g.radial.oracle.pos]))
  let y := fun n => ((ff).step r tk)^[n] Y.2
  have loop (n) : Same U (y n) Y.2 ∧ Q (y n) := by
    induction n with
    | zero => exact ⟨.refl,k.seed⟩
    | succ n ih =>
      unfold y; rw [Function.iterate_succ_apply']
      exact (g.report hy h k mv.1 dv
        (lit.done paid.metric (good n).1 (good n).2) (good n).1 ih).1
  exact ⟨Same.lim lim (fun n => (loop n).1), k.hard _ _ lim (fun n => (loop n).2)⟩

/-- Solve with lock and support. -/
theorem locked :
    let Z := edit o t l r Y X
    Within Uᶜ (Z - Y) ∧ P (Z.1 - (Y.1 + X.1)) ∧ Q Z.2 := by
  have p := g.primed hy hx l r
  have dv := p.retain (fun v => Hush U v ∧ P v) ⟨Hush.zero,k.init⟩ (by
    intro v mv dv
    have cp := p.ripe mv
    have sd := g.inner hy hx h k mv dv
    have paid := p.paid mv
    obtain ⟨hush,next⟩ := (g.report hy h k mv.1 dv
      ((g.forge.lit r).solve_done paid) ((g.forge.lit r).ticket paid).graded.y sd).2 _
        (by rw [Pedal.changeEff, g.forge.fuel_out hy l]; congr 2; exact (Forge.out_start _).symm) cp
    exact ⟨fun a => g.radial.lesson.zero_on (g.radial.sky mv.1 a) (g.radial.sky cp a)
      h.upper (dv.1 a) (hush a), next⟩)
    (fun s v hs hh' => ⟨Hush.lim _ _ hs (fun n => (hh' n).1), k.soft _ _ hs (fun n => (hh' n).2)⟩)
  have dy := g.inner hy hx h k p.drift_mem dv
  exact ⟨⟨fun a _ hx => sub_eq_zero.mpr (metric (t := t) h dv.1 a (not_not.mp hx)),
      fun a z hx => sub_eq_zero.mpr (dy.1 a z.1 z.2 (not_not.mp hx))⟩,
    (show P ((Y.1 + _ + _) - _) by rw [add_sub_cancel_left]; exact dv.2), dy.2⟩

omit k in
theorem support : Within Uᶜ (edit o t l r Y X - Y) :=
  (g.locked hy hx h (P := fun _ => True) (Q := fun _ => True) (by constructor <;> simp)).1

end Wheel

/-! ## Through-regions -/

section
omit [E.Size] [Socket]

theorem trip_floor (b : Book) : Fuzzy (1e-25 * b.dial.Ldiam) (floor b) :=
  .of_le (mul_le_mul_of_nonneg_right (by norm_num) b.yr.nextScale.Ldiam_pos.le)

theorem ten_gap (b : Book) : Gap b (floor b) (10 * b.dial.Odiam) := by
  rw [floor_near]
  simpa only [map_ofNat] using! near_gap b (s := 1e-32) (t := 10) (by norm_num) (by norm_num)

theorem zone_closed : Closed b .full (zone b) :=
  (Closed.fuzzy_low (trip_floor b)).inter
    ((Closed.fuzzy_high (Fuzzy.refl _)).inter (Closed.admit (by norm_num) (by norm_num)))

theorem earlier_closed : Closed b .full (earlier b) :=
  Closed.fuzzy_low ((trip_floor b).trans_right (ten_gap b).lt.le)

variable {a : Atlas b} {r α : ℝ}

namespace Shelter

variable (h : Shelter a)
include h

theorem wide_zone : WideZ (zone b) :=
  ⟨_, fun _ hx => h.zone_width hx⟩

theorem earlier_upper : Pin.Upper a (earlier b) where
  wide := ⟨_, fun _ hx _ => h.lower_width (ten_gap b).right.cost.low hx⟩
  reaches hp hq _ _ _ f hx := by
    rw [← Door.level_chart h.regular hp, ← Door.level_chart h.regular hq] at f
    exact Fuzzy.trans hx f

theorem earlier_gap (r : ℝ) (hr : r < dayMax b) : Gap b (10*b.dial.Odiam) (a.depth (K.real r)) := by
  simpa only [map_ofNat] using! h.near_day (s := 10) (by norm_num) hr

theorem beyond_closed (br : Border b r α) : Closed b .full (aperture a r α)ᶜ := by
  intro x y hx t hy
  have lo : (540 : K) ≤ K.real α := by
    simpa only [map_ofNat] using K.real_strictMono.monotone br.2.1
  have hi : K.real α ≤ 980 := by
    simpa only [map_ofNat] using K.real_strictMono.monotone br.2.2
  apply hx
  refine ⟨t.start.neg.trans_right (neg_abs_le _), ?_, (t.ap lo hi).mpr hy.2.2⟩
  by_contra hm
  exact Closed.fuzzy_strict ((trip_floor b).trans_right (h.floor_day br.1).lt.le) hm t hy.2.1

theorem beyond_upper (br : Border b r α) : Pin.Upper a (aperture a r α)ᶜ where
  wide := WideZ.compl ⟨_, fun _ => h.aperture_width br.1⟩
  reaches hp hq ph _ ang f hx := by
    rw [← Door.level_chart h.regular hp, ← Door.level_chart h.regular hq] at f
    intro hy
    apply hx
    refine ⟨.of_le ((neg_nonpos.mpr ?_).trans (Pin.mark_home h ph).pos.le), f.trans hy.2.1, ?_⟩
    · exact mul_nonneg (by norm_num) b.yr.nextScale.Hdiam_pos.le
    · rw [Dial.admit_pocket h.regular hp, ang]
      exact (Dial.admit_pocket h.regular hq).mp hy.2.2

end Shelter
end

/-! ## Actuation -/

theorem Wheel.lever [Axis.Theory] [RawTheory] [GraftTheory] [BoilerTheory] [AfterTheory]
    [Cal.ZoomTheory] [ArcTheory] {o : Office b} {e t} (g : Wheel o e t) : Lever o e t where
  forge := g.forge
  stroke _ _ := g.stroke
  arc l r := g.forge.arc_turn (g.radial.springs t) l r
  stability l r _ _ _ _ _ hy hx := g.forge.stability (g.radial.springs t) l r hy hx
  price hy hx hp :=
    (g.forge.turn_price (g.radial.springs t) (.inl rfl) hy hx hp).mono
      (by unfold tariff; linarith only [g.radial.oracle.pos])
  support hy hx br hw := by
    rw [← compl_compl (aperture _ _ _)]
    exact g.support hy hx ⟨g.radial.shelter.beyond_closed br,
      g.radial.shelter.beyond_upper br, .refl, by rwa [compl_compl]⟩

/-! ## Validation hypotheses -/

abbrev rank : Load → Year.Rank
  | .full => 2
  | .second => 1
  | _ => 0

structure Fees (z : Slip) : Prop where
  x : z.x = b.f
  next : b.page.Next z.page
  cost (l) : o.oracle.cost l = 0.9 * z.year.cheap (rank l)
  width : o.oracle.w = b.d * c 13.55
  top : b.pay (Rung.steps b.page) Rung.order ≤ 201 * z.year.P 1

variable (z : Slip)

/-- The setup used across all the edits, over all the days. -/
structure Yard : Prop where
  fees : Fees o z
  proviso : Proviso o z
  widths : Assay.Open o.rig.dock (fund o.a) o.rig.cost
  only : Assay.TTOnly o.rig.dock (fund o.a) .wall
  color {k} : o.plan.Has k → Assay.Held o.rig.dock .wall k →
    eh k = 0 ∧ gh k ≠ 0
  clean_zero : Clean o 0
  clean {e : Age} : Running b e → ∀ {F}, (e.showing o.toJar).Contract F → Clean o (o.seed F)
  wall {e : Age} : Running b e → Wheel o e .wall
  mac {e : Age} : Running b e → Forge o e (.mac none)
  full {e : Age} : Running b e → e.stage = .cut → Wheel o e .full
  finish {e e' : Age} {Y Y'} : Running b e → Running b e' → Legal o e Y → Legal o e' Y' →
    ∀ l, o.Exchange l Y.1 Y.2 (out o l Y) Y'.1 Y'.2 (out o l Y')
  absent {e : Age} {Y} : Running b e → Legal o e Y →
    Same (earlier b) (out o .second Y).F (out o .bare Y).F

abbrev peak (z : Slip) := 9.67 * z.year.P 2

/-- The record we start from. -/
structure Mount (Y : Page b) : Prop where
  moves : OnBeat b Y
  real : Whole b Y
  legal {e : Age} : Running b e → e.stage = .cut → Legal o e Y
  peak (a) : Raw.Above (zone b) (peak z) ((out o .full Y).F a)

/-! ## Fees -/

abbrev spare (z : Slip) := 300 * z.year.P 1

namespace Fees
omit [Socket]

variable {o z} (h : Fees o z)
include h

theorem width_le : 100 * o.oracle.w ≤ z.x := by
  rw [h.width,h.x]
  eprice [b.yr.pos]

private theorem kernel : 10^40 * o.oracle.w ≤ z.year.f * z.year.menu.v 234.5 ∧
    0 ≤ z.year.f * z.year.menu.v 234.5 := by
  eprice [z.pos,h.width_le]

private theorem bill : b.bill (Rung.steps b.page) ≤
    (z.year.f * z.year.menu.v 234.5) / 10^20 := by
  have ho : 10^85 ≤ (Rung.order : ℝ) := by eprice []
  have ht := h.top
  unfold Book.pay Year.P Year.p at ht
  rw [show (1 : Year.Rank).val = 1 from rfl] at ht
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by norm_num) ho)
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right ho (div_nonneg h.kernel.2 (by norm_num))))
  change 201 * ((z.year.f * z.year.menu.v _ * _) * _) ≤ _
  linarith only [h.kernel.2]

/-- Price separation chart. -/
theorem chart :
    high z + 10^8 * o.oracle.w ≤ strong z ∧
    strong z + 10^8 * o.oracle.w ≤ peak z ∧
    9.62 * z.year.P 2 + 10^8 * o.oracle.w ≤ high z ∧
    spare z + 10^8 * o.oracle.w ≤ 9.62 * z.year.P 2 ∧
    spare z + 10^8 * o.oracle.w ≤ o.oracle.cost .full := by
  rw [h.cost, rank]
  unfold spare strong high peak Year.P Year.cheap Year.p
  rw [show (1 : Year.Rank).val = 1 from rfl, show (2 : Year.Rank).val = 2 from rfl]
  rcases h.kernel with ⟨hw,hp⟩
  generalize z.year.f * (z.year.menu.v _ : ℝ) = a at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hw,hp]

theorem backlog_le : backlog b + 10^8 * o.oracle.w ≤ spare z := by
  have ht := h.top
  obtain ⟨hw,hp⟩ := h.kernel
  have hb := h.bill
  unfold backlog spare Book.pay Year.P Year.p at *
  rw [show (1 : Year.Rank).val = 1 from rfl] at ht ⊢
  generalize z.year.f * (z.year.menu.v _ : ℝ) = a at *
  linarith only [hw,hp,hb,ht]

theorem gift_le (l) : gift b + 10^8 * o.oracle.w ≤ o.oracle.cost l := by
  rw [h.cost]
  obtain ⟨hw,hp⟩ := h.kernel
  have hb := h.bill
  unfold gift Book.pay Year.cheap Year.p
  generalize z.year.f * (z.year.menu.v _ : ℝ) = a at *
  have low : 1 ≤ ((10:ℝ)^32)^(rank l).val := one_le_pow₀ (by norm_num)
  generalize ((10:ℝ)^32)^(rank l).val = s at low ⊢
  linarith only [hw,hp,hb,mul_le_mul_of_nonneg_left low hp]

end Fees

variable {o z e t}

/-! ## At late hours -/

omit [Size] [Socket] in
theorem supper_border : Border b 0.5 640 :=
  ⟨by unfold dayMax; linarith, by constructor <;> norm_num⟩

omit [Socket] in
theorem not_open (h : Shelter o.a) (hs : e.stage = .late) {x}
    (hx : Fuzzy (b.ann.level x) (o.a.depth (K.real 0.5))) :
    ¬ (e.showing o.toJar).Open x := by
  rintro (n | k)
  · exact n hs
  have l := (h.after _ supper_border.1 _).mp hx 0.48 (by norm_num)
  change max (date o.a (b.ann.level x) - 0.45) 0 ≺ₖ 1 at k
  have w := lt_of_le_of_lt
    ((le_max_left _ _).trans (le_abs_self _)) (kstrict_one_iff.mp k 0.01 (by norm_num))
  rw [real_scientific] at l w
  linarith

namespace Yard

variable (h : Yard o z) (run : Running b e)

include h run in
theorem clear_late [IntegrationTheory] [FourierTheory]
    (hs : e.stage = .late) {F : Air → MP (Knobs b)} (hf : (hh).Has F)
    (supp : Same {x | ¬ Fuzzy (b.ann.level x) (o.a.depth (K.real 0.5))} F 0) (a) {k}
    (hk : o.plan.Has k) (held : Assay.Held o.rig.dock .wall k) :
    Clock.mode (F a) k = 0 := by
  obtain ⟨he,hg⟩ := h.color hk held
  obtain ⟨ie,ig,_⟩ := cartInt_decode.mp hk.int
  funext x
  by_cases hx : Fuzzy (b.ann.level x) (o.a.depth (K.real 0.5))
  · have hl : Lifts (Function.uncurry F) :=
      (UniformZ.matrix (fun i j => (hf i j).1.regular.width)).lifts
    have zero (θ : K) : seat (Function.uncurry F) (a,θ,x) (eh k,gh k) = 0 := by
      ext i j : 1
      rw [seat_entry]
      by_contra hz
      have c := (hf i j).1.carries (l := (eh k,gh k)) (d := (a,θ,x))
        (cartInt_prod.mpr ⟨ie,ig⟩) hz
      exact hg (c.zero (not_open (h.wall run).radial.shelter hs hx) he)
    exact (mode_seat hl a k x).trans (by simp [zero]; exact fourierCoeffZ_zero _)
  · simp [Clock.mode, fun θ => supp a θ x hx]
    exact fourierCoeffZ_zero _

end Yard

/-! ## Through-differences -/

section General
omit [Request] [Design] [Forecast] [Size] [Socket]
variable {i : Type} {U V : Set K4} {x y z : Fuel i}

theorem Within.zero : Within U (0 : Fuel i) := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Within.mono (h : Within U x) (s : U ⊆ V) : Within V x :=
  ⟨fun a u hx => h.1 a u (mt (@s _) hx), fun a u hx => h.2 a u (mt (@s _) hx)⟩

theorem Within.add (h : Within U x) (k : Within U y) : Within U (x + y) :=
  ⟨fun _ _ hx => (congrArg₂ _ (h.1 _ _ hx) (k.1 _ _ hx)).trans (zero_add _),
    fun _ _ hx => (congrArg₂ _ (h.2 _ _ hx) (k.2 _ _ hx)).trans (zero_add _)⟩

theorem Within.sub_trans (h : Within U (x-y)) (k : Within U (y-z)) : Within U (x-z) :=
  sub_add_sub_cancel x y z ▸ h.add k

end General

omit [Size] [Socket] in
theorem jamb_border : Border b (-0.4) 640 :=
  ⟨by unfold dayMax; linarith, by constructor <;> norm_num⟩

omit [Size] [Socket] in
theorem Shelter.supper_jamb {a : Atlas b} (h : Shelter a) :
    aperture a 0.5 640 ⊆ jamb a :=
  fun _ hx => ⟨hx.1, hx.2.1.trans_right (h.day_gap supper_border.1 (by norm_num)).lt.le, hx.2.2⟩

namespace Yard
variable (h : Yard o z) (run : Running b e)
variable {l r : Load} {Y X Z : Page b} {U : Set K4}

include h run

theorem parallel {e'} (run' : Running b e')
    (hy : Legal o e Y) (hz : Legal o e' Z)
    (enclosure : Within U (Y-Z)) (wide : WideZ Uᶜ) (close : Closed b l Uᶜ) (a) :
    (out o l Y).Parallel (out o l Z) a a o.oracle.Ω Uᶜ 0 :=
  (h.finish run run' hy hz l).parallel close wide (.inl rfl)
    (fun _ hx => sub_eq_zero.mp (enclosure.1 _ _ hx))
    (fun θ x hx => by rw [add_zero]; exact sub_eq_zero.mp (enclosure.2 a (θ,x) hx))

theorem beyond {e' r α} (run' : Running b e') (hy : Legal o e Y) (hz : Legal o e' Z)
    (br : Border b r α) (enclosure : Within (aperture o.a r α) (Y-Z)) (a) :
    (out o l Y).Parallel (out o l Z) a a o.oracle.Ω (aperture o.a r α)ᶜ 0 :=
  let s := (h.wall run).radial.shelter
  h.parallel run run' hy hz enclosure (s.beyond_upper br).wide (s.beyond_closed br).of_full a

theorem beyondF {e' r α} (run' : Running b e') (hy : Legal o e Y) (hz : Legal o e' Z)
    (br : Border b r α) (enclosure : Within (aperture o.a r α) (Y-Z)) :
    Same (aperture o.a r α)ᶜ (out o l Y).F (out o l Z).F :=
  fun a θ x hx => ((h.beyond run run' hy hz br enclosure a).F θ x hx).trans (by rw [add_zero])

theorem zero : Command o e 0 :=
  let k := ((h.wall run).forge.lit .bare).full.stable
  ⟨fun _ _ => k.zero, fun _ _ => rfl,
    ⟨fun _ _ => k.zero, fun _ => Clock.mean_zero, fun _ => .zero⟩, .zero⟩

section
variable [Axis.Theory] [AfterTheory]

theorem increment {s} (hy : Legal o e Y) (hx : Command o e X)
    (stroke : Stroke o e t l r Y X Z)
    (clean : Clean o s) (wave : (hh).Wave s)
    (buzz : ∀ a, o.rig.dock.trim t (X.2 a - s a) = 0) (a) :
    Assay.Increment o.rig.dock (fund o.a) t ((out o r Z).F a - (out o l Y).F a) := by
  have w := (h.wall run).forge
  have dy := w.wave_sub stroke.legal.wave hy.wave
  have df := w.has_sub (w.hot stroke.legal r).F (w.hot hy l).F
  have lit := w.lit l
  refine Assay.increment w.sound.safe ((lit.wave_fine dy a).fineM_basic) (dy.sliced a)
    (lit.fine df a).fineM_basic ?_ (clean a)
    (lit.wave_fine (w.wave_sub hx.wave wave) a).fineM_basic (buzz a)
  rw [← Assay.seed_eq_iff, Pi.sub_apply, Assay.seed_sub w.sound.safe]
  change coat o t r Z a - coat o t l Y a = _
  rw [stroke.clad, Pi.add_apply, add_sub_cancel_left]

theorem increment_clean (hy : Legal o e Y) (hx : Command o e X)
    (stroke : Stroke o e t l r Y X Z) (clean : Clean o X.2) (a) :
    Assay.Increment o.rig.dock (fund o.a) t ((out o r Z).F a - (out o l Y).F a) :=
  h.increment run hy hx stroke clean hx.wave
    (fun _ => by rw [sub_self, ((h.wall run).forge.sound.safe.linear_trim t).map_zero]) a

variable [ClockTheory] [Axis.Booster] [GraftTheory] [IntegrationTheory] [FourierTheory]

theorem pass_late (hs : e.stage = .late)
    (hy : Legal o e Y) (hx : Command o e X)
    (stroke : Stroke o e .wall l r Y X Z) (clean : Clean o X.2)
    (supp : Same {x | ¬ Fuzzy (b.ann.level x) (o.a.depth (K.real 0.5))}
      (out o r Z).F (out o l Y).F) {p}
    (checked : Checked o p (out o l Y).F) :
    Checked o p (out o r Z).F := by
  have w := (h.wall run).forge
  have clear := h.clear_late run hs (w.has_sub (w.hot stroke.legal r).F (w.hot hy l).F)
    (fun _ _ _ hx => sub_eq_zero.mpr (supp _ _ _ hx))
  intro a
  rw [← sub_add_cancel ((out o r Z).F a) ((out o l Y).F a)]
  exact ((h.increment_clean run hy hx stroke clean a).valid_absent w.sound.safe
    (fun _ hk _ _ _ _ _ held => congrFun (clear a hk held) _) p).add (checked a)

end

variable [RawTheory]

theorem validated {Y₀} (hy : Valid o z Y₀ e Y)
    (stroke : Stroke o e t .full .full Y X Z) (touch : Within (jamb o.a) (Z - Y))
    (hit : Checked o (high z) (out o .full Z).F) :
    Valid o z Y₀ e Z where
  toLegal := stroke.legal
  funds := stroke.funds.sub_trans hy.funds
  touch := touch.sub_trans hy.touch
  hit := hit
  bare a x hx := by
    rw [← sub_add_sub_cancel _ (out o .full Y).eff _, Pi.add_apply, Pi.add_apply, map_add,
      ((h.wall run).radial.balance_fix stroke.balance).2 a x hx, hy.bare a x hx, add_zero]

/-! ## Shadows -/

variable [Axis.Theory] [GraftTheory] [AfterTheory] [BoilerTheory] [Cal.ZoomTheory]

theorem shadow_stroke (hy : Legal o e Y) : Stroke o e .wall .second .bare Y 0 (shadow o Y) :=
  (h.wall run).stroke hy (h.zero run)

theorem shadow_early (hy : Legal o e Y) : Within (earlier b)ᶜ (shadow o Y - Y) :=
  let w := h.wall run
  w.support hy (h.zero run) ⟨earlier_closed,w.radial.shelter.earlier_upper,
    (h.absent run hy).symm,.zero⟩

theorem shadow_region (hy : Legal o e Y) (a) :
    (out o .bare (shadow o Y)).Parallel (out o .bare Y) a a o.oracle.Ω (earlier b) 0 :=
  by
    have hu := (h.wall run).radial.shelter.earlier_upper.wide
    have m := h.parallel run run (h.shadow_stroke run hy).legal hy (h.shadow_early run hy)
      (by rwa [compl_compl]) (.bare) a
    rwa [compl_compl] at m

theorem shadow_F (hy : Legal o e Y) :
    Same (earlier b) (out o .bare (shadow o Y)).F (out o .second Y).F :=
  Same.trans (fun a θ x hx => ((h.shadow_region run hy a).F θ x hx).trans (by rw [add_zero]))
    (h.absent run hy).symm

theorem gift_pair (hy : Legal o e Y) (l r : Load) :
    Price (gift b) (edit o .wall l r Y 0 - Y) ∧
    (out o r (edit o .wall l r Y 0)).Close o.oracle.Ω (gift b) (out o l Y) := by
  have w := h.wall run
  have i : gift b ≤ gift b + 10^8 * o.oracle.w - 3*10^5 * o.oracle.w := by
    linarith only [w.radial.oracle.pos]
  exact ⟨(w.forge.turn_price (w.radial.springs _) (.inr h.fees.gift_le) hy (h.zero run) .zero).mono i,
    (w.forge.turn_close (w.radial.springs _) (.inr h.fees.gift_le) hy (h.zero run) .zero).mono i⟩

omit [RawTheory] [GraftTheory] [BoilerTheory] [Cal.ZoomTheory] in
theorem toggle (hy : Legal o e Y) :
    (out o .second Y).Close o.oracle.Ω (spare z + 10^6 * o.oracle.w) (out o .full Y) := by
  rw [as_finish .wall, as_finish .wall]
  let g := (h.wall run).forge
  exact ((g.lit .full).warm.toggle_finish (g.done hy _) (g.lit _).warm).symm.mono
    (by change _ ≤ o.oracle.cost .full - 10^5 * o.oracle.w
        linarith only [h.fees.chart, g.sound.valid.pos])

theorem shadow_coat (hy : Legal o e Y) :
    Price (backlog b) (coat o .wall .bare (shadow o Y) - coat o .wall .full Y) := by
  rw [(h.shadow_stroke run hy).clad, Prod.snd_zero, add_zero]
  have g := (h.wall run).forge
  have df := g.has_sub (g.hot hy .second).F (g.hot hy .full).F
  intro a
  simp only [Pi.sub_apply, coat, Assay.seed, add_sub_add_left_eq_sub]
  rw [← (g.sound.safe.linearT _).map_sub, ← Clock.osc_sub]
  exact (Assay.price_T g.sound.safe g.sound.solid
    ((g.lit .full).fine df a).fineM_basic
    (Assay.price_osc (g.width df a).lifts ((h.toggle run hy).F a))
    .wall).mono (by linarith only [g.sound.cost, g.sound.valid.pos, h.fees.backlog_le])

variable [ArcTheory] [IntegrationTheory] [FourierTheory] [ClockTheory] [SW.Theory] [Axis.Booster]

/-- Putting all the tests together gives a station for the day. -/
theorem station : Station o z e := by
  have w := h.wall run
  have g := w.forge
  have hs : high z + 4 * o.rig.cost ≤ strong z := by
    linarith only [g.sound.cost, h.fees.chart, w.radial.oracle.pos]
  refine {
    full := fun s => (h.full run s).lever
    mac := h.mac run
    wall := w.lever
    zero := h.zero run
    clean := h.clean run
    clean_zero := h.clean_zero
    balance_sub := w.radial.balance_sub g
    balance_add := w.radial.balance_add g
    balance_fix := w.radial.balance_fix
    balance_gift := w.radial.balance_gift
    inverse := by
      intro Y hy
      have k := g.reverse (w.radial.springs _) .second .bare hy (h.zero run)
        (by rw [neg_zero]; exact h.zero run)
      rw [neg_zero] at k
      exact k
    shadow_stroke := h.shadow_stroke run
    shadow_early := h.shadow_early run
    shadow_price := fun hy => (h.gift_pair run hy .second .bare).1
    restore_price := fun hy => (h.gift_pair run hy .bare .second).1
    shadow_coat := h.shadow_coat run
    pre := ?_
    hear := ?_
    late := ?_ }
  · intro Y₀ Y X s hy ck hx hw cl
    have k := (h.full run s).lever
    have m := k.stroke .full .full hy.toLegal hx
    have inc := h.increment_clean run hy.toLegal hx m cl
    have now : Checked o (strong z) (out o .full (update o .full Y X)).F := by
      intro a
      simpa only [sub_add_cancel] using! ((inc a).valid_full g.sound.safe _).add (ck a)
    exact ⟨h.validated run hy m (k.support hy.toLegal hx jamb_border hw)
      (fun a => (now a).mono (by linarith only [hs,h.widths.cost])), now⟩
  · rintro Y₀ Y X hy ck hx hw ⟨_,c,v,bz⟩ read
    have m := w.lever.stroke .full .full hy.toLegal hx
    refine h.validated run hy m (w.lever.support hy.toLegal hx jamb_border hw) fun a => ?_
    refine (h.increment run hy.toLegal hx m c v bz a).extinguish
      g.sound.safe h.widths h.only ((ck a).mono hs) ?_
    intro _ hk _ hw _ hz hu held
    obtain ⟨ξ,i,j⟩ := read a hk hw hz hu held
    exact ⟨ξ,i,j.mono hs⟩
  · intro Y₀ Y X s hy hx hw c
    have m := w.lever.stroke .full .full hy.toLegal hx
    have supp := w.lever.support hy.toLegal hx supper_border hw
    exact h.validated run hy m (supp.mono w.radial.shelter.supper_jamb)
      (h.pass_late run s hy.toLegal hx m c
        (fun a θ x hx => h.beyondF run run m.legal hy.toLegal supper_border supp
          a θ x (fun t => hx t.2.1)) hy.hit)

end Yard

/-! ## Vacuum recovery -/

omit [Size] [Socket] in
theorem opening_cut : Running b (Age.cut 0) :=
  ⟨Age.cut_valid _ (by constructor <;> norm_num), by simp [Age.cut]⟩

section
omit [Size] [Socket]

variable {a : Atlas b}

theorem inner {x} (hx : x ∈ zone b) (k : x ∈ jamb a) (h : Shelter a) : x ∈ fund a :=
  ⟨hx.1,k.2.1.trans_right
    (by rw [map_neg, real_scientific]; exact h.edge_fund.lt.le),hx.2.2⟩

theorem shore_beyond (h : Shelter a) {x} (hx : x ∈ shore a (fund a)) : x ∉ jamb a := by
  intro hj
  have m := hj.2.1
  rw [hx.2,map_neg,real_scientific] at m
  exact h.edge_fund.separate m

private theorem shore_earlier (h : Shelter a) {x} (hx : x ∈ shore a (fund a)) :
    x ∈ earlier b := by
  unfold earlier
  rw [Set.mem_ofPred,hx.2]
  simpa only [map_neg,map_one] using Fuzzy.of_le (h.earlier_gap (-1)
    (by unfold dayMax; linarith)).lt.le

private theorem big_earlier (h : Shelter a) {x}
    (hx : ¬ Fuzzy (b.ann.level x) (a.depth (K.real 0.5))) : x ∈ earlier b :=
  .of_le ((h.earlier_gap _ supper_border.1).lt.le.trans (le_of_not_ge fun m => hx (.of_le m)))

end

namespace Yard

variable (h : Yard o z)
include h

theorem radial (run : Running b e) : Radial o e := (h.wall run).radial

theorem shelter : Shelter o.a := (h.radial opening_cut).shelter

theorem pos : 0 < o.oracle.w := (h.radial opening_cut).oracle.pos

variable [Axis.Theory] [AfterTheory] [ClockTheory] [RawTheory]
variable {Y₀ Y : Page b}

section Checks
omit [RawTheory]
variable [Axis.Booster]

theorem checked {p l} (run : Running b e) (hy : Legal o e Y)
    (earn : ∀ a, Raw.Above (fund o.a) (p + o.oracle.w) ((out o l Y).F a)) :
    Checked o p (out o l Y).F :=
  let g := (h.wall run).forge
  fun a => Assay.valid_price g.sound.safe h.widths
    (g.width (g.hot hy l).F a).lifts
    ((earn a).mono (by linarith only [g.sound.cost,h.widths.cost]))

theorem first (m : Mount o z Y₀) :
    Checked o (strong z) (out o .full Y₀).F :=
  h.checked opening_cut (m.legal opening_cut rfl)
    (fun a z' hx => (m.peak a z' (h.shelter.fund_zone hx)).mono
      (by linarith only [h.fees.chart,h.pos]))

end Checks

variable [Cal.ZoomTheory] [ArcTheory] [IntegrationTheory] [SW.Theory]

private theorem pass {e₀ p l r}
    (run₀ : Running b e₀) (run : Running b e)
    (hy₀ : Legal o e₀ Y₀) (hy : Legal o e Y)
    (prev : ∀ a, Raw.Above (fund o.a) p ((out o l Y₀).F a))
    (paid : Checked o p (out o r Y).F)
    (through : Same (shore o.a (fund o.a)) (out o r Y).F (out o l Y₀).F)
    (test : Tested o ((out o r Y).eff - (out o l Y₀).eff))
    (ok : r = .bare ∨ (r = .full ∧ p = high z)) (a) :
    Raw.Above (fund o.a) (p - 2 * o.oracle.w) ((out o r Y).F a) := by
  have k := h.radial run
  refine k.earns (h.wall run).forge hy h.widths paid ?_ a ?_ ?_
  · refine ok.imp id ?_
    rintro ⟨rfl,rfl⟩ g u hu q hq
    simpa only [h.fees.x] using h.proviso u g hu q hq
  · intro x hx
    have t := test a x hx
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, sub_eq_zero] at t
    rw [t]
    obtain ⟨_,s⟩ := k.fund_sector
    have g := (h.wall run₀).forge
    exact ((s.good.paid hx).test
      (Assay.mean_above (g.width (g.hot hy₀ l).F a).lifts (prev a) x hx)).mono
      (by change _ ≤ p - 4 * ((2*b.d) / 10000); linarith only [k.cheap,d_pos b])
  · rintro ⟨θ,x⟩ hx
    rw [through a θ x hx]
    exact prev a _ hx.1

variable (m : Mount o z Y₀)
include m

theorem vacuum (run : Running b e) (hy : Valid o z Y₀ e Y) (a) :
    Raw.Above (zone b) (9.62 * z.year.P 2) ((out o .full Y).F a) := by
  have S := m.legal opening_cut rfl
  have mth := h.beyondF run opening_cut (l := .full) hy.toLegal S jamb_border hy.touch
  rintro ⟨θ,x⟩ hx
  by_cases j : x ∈ jamb o.a
  · have pass := h.pass opening_cut run S hy.toLegal
      (fun a z' hx => (m.peak a z' (h.shelter.fund_zone hx)).mono
        (by linarith only [h.fees.chart,h.pos])) hy.hit
      (fun _ _ _ hx => mth _ _ _ (shore_beyond h.shelter hx))
      hy.bare (.inr ⟨rfl,rfl⟩) a
    exact (pass _ (inner hx j h.shelter)).mono (by linarith only [h.fees.chart,h.pos])
  · rw [mth a θ x j]
    exact (m.peak a _ hx).mono (by linarith only [h.fees.chart,h.pos])

variable [Axis.Booster] [GraftTheory] [BoilerTheory] [FourierTheory]

theorem bare (run : Running b e) (hs : e.stage = .late) (hy : Valid o z Y₀ e Y) (a) :
    Raw.Above (fund o.a) (backlog b) ((out o .bare (shadow o Y)).F a) := by
  have m₂ (a) : Raw.Above (fund o.a) (spare z + o.oracle.w) ((out o .second Y).F a) := by
    rw [← sub_add_cancel ((out o .second Y).F a) ((out o .full Y).F a)]
    exact fun z' hx => (((h.toggle run hy.toLegal).F a z').mono
      (by linarith only [h.pos])).add
        ((h.vacuum m run hy a z' (h.shelter.fund_zone hx)).mono
          (by linarith only [h.fees.chart,h.pos]))
  have st := h.shadow_stroke run hy.toLegal
  have eF := h.shadow_F run hy.toLegal
  have v := h.pass_late run hs hy.toLegal (h.zero run) st h.clean_zero
    (fun _ _ _ hx => eF _ _ _ (big_earlier h.shelter hx))
    (h.checked run hy.toLegal m₂)
  exact (h.pass run run hy.toLegal st.legal
    (fun t => (m₂ t).mono (by linarith only [h.pos])) v
    (fun _ _ _ hx => eF _ _ _ (shore_earlier h.shelter hx))
    ((h.radial run).balance_fix st.balance).2 (.inl rfl) a).mono
      (by linarith only [h.fees.backlog_le,h.pos])

theorem gantry : Gantry o z Y₀ where
  moves := m.moves
  real := m.real
  checked := h.first m
  valid hv hs := {
    toLegal := m.legal ⟨hv, by simp [hs]⟩ hs
    funds := by rw [sub_self]; exact .zero
    hit := fun a => (h.first m a).mono (by linarith only [h.fees.chart,h.pos])
    bare := by rw [sub_self]; exact fun _ _ _ => map_zero _
    touch := by rw [sub_self]; exact .zero }
  vacuum := h.vacuum m
  bare := h.bare m

end Yard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
