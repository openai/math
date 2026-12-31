module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecVerifyCartridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecVerifyUpgrade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationPack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationEquipment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSimple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.SeamLoom

/-!
# Station settings and controls for verification

Interval of work: **ordinary** estimates near the generic station.
See Vq, `Template`, `Cartridge`.

* `Chassis`: fixed station reference with inputs from stabilization.
  `existsChassis`: available from a packed press, its transmission,
  and simple recipes. `staged`, `backed`: actual trial guarantees
  including renewal data.
* Control law of a trial. Settings, wiring limits;
  bounds for linear impulse tape contribution including page budget.
* `Lap`: a test setup at this station, in absolute nonstandard
  analysis. `hears`: trial with good priors.
  `A`: actual trial. For a trial, `O`, `X`, `Y` are its
  base, impulse, and impulse-perturbed orbit. We show `Halo` and
  guard conditions, Lipschitz I test heights.
* If the trial passes window tests (`QuietWindow`; follows from
  low score), bound the I signal through all times, even for
  `Y` (`checks_Y`). Outside the window, use that the trial impulse
  fields are cropped and that far tape contributions are tiny.
  Compare `Y` and `O` after translation to the reference cycle;
  through that cycle, all the signal difference comes just from
  the perturbed tape. Use locality, in particular that for feedback,
  playback, and the slot equation. The moved tape incurs exponentially
  small cost with a modest exponential growth allowance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Ultra.UPar

open Ultra Ground Set Filter Gauge EAlg
open scoped FastInstances Weyl.Fast
variable {θ : Turf} (p : Press θ)

abbrev shot (w : Call) := p.shot w.1 w.2
abbrev cutFreq (w : Call) := (p.feed w.1 w.2).k
abbrev west (w : Call) := (shot p w).toTake

section
variable [Cusp.Engine] [Tracks] [Gear.Climate]

structure Chassis where
  ready : p.base.Ready
  air : p.base.OnAir
  stable : p.base.Stable
  equip : Equipped p.base p.desk.n p.desk.r p.desk.recipe p.desk.plant
  pins : p.desk.r = 0
  depth : MR.depth p.base.cmd ≤ bar θ 1
  props : Props
  price : ℝ
  check : CheckB props p.base.toTake price
  smooth : p.base.Golden
  radius : ℝ
  pos : 0 < radius
  desktop : p.desk.recipe.Tapes p.desk.B p.desk.n (Page.In radius)
  tapes (n) : (p.series n).Tapes p.desk.B p.desk.n (Page.In radius)
  routed (n) : (p.series n).Routed p.base
  band (n) : ∃ K > 0, (p.series n).Tapes p.desk.B p.desk.n (Page.Band K)
  flow {w : Hy Call} : Near p.roll w →
    p.desk.Flow (p.feed w.1 w.2) (p.target w.2) (shot p w)
  moving {w : Hy Call} : Near p.roll w →
    Ev (CheckB props (west p w) price ∧ (west p w).Stable ∧ (west p w).Ready)
  limit {w : Hy Call} : Near p.roll w → p.base.Limit (west p w)

variable {p}

open Cal
variable [SiteCore] [SiteData] [Stage] [StoryAPI] [DeskService] [DeskMaker]
  [Page.Alphabet]

lemma existsChassis {e : Env} {p : Press e.θ}
    (tx : Transmission e p.base p.center p.currentFlow)
    (pack : p.Packed)
    (simp : ∀ n, (p.series n).Simple p.desk.B p.desk.n) :
    Nonempty (Chassis p) := by
  have base := tx.base
  have eqp := DeskMaker.equipped pack.works
  obtain ⟨R, hr, s⟩ := pack.footprint
  obtain ⟨U, hu, b⟩ := eqp.legal.2
  obtain ⟨m, C, ck, late⟩ := tx.check
  have near {w : Hy Call} (hw : Near p.roll w) :
      Near p.currentFlow ((shot p w).toConsole, w.2) :=
    Tendsto.comp
      (show Tendsto (fun x : Call => (p.ticket x.1 x.2, x.2)) p.roll p.currentFlow from
        le_sup_right)
      hw
  refine ⟨⟨base.ready, base.air, base.stable, eqp, pack.pins, ?_, m, C, ck,
    base.golden, max R U, hr.trans_le (le_max_left ..),
    b.mono (fun _ h => h.mono hu (le_max_right ..)),
    (fun n => (s n).mono (fun _ h => h.mono hr (le_max_left ..))),
    pack.routed, (fun n => (simp n).band), (fun hw => pack.flow hw),
    (fun hw => ((near hw).ev (late.and tx.live)).mono
      fun h => ⟨h.1, h.2.stable, h.2.ready⟩),
    (fun hw => tx.limit (near hw))⟩⟩
  rw [MR.depth, tx.keyed.job, tx.bare.story.legit.job_loss]
  upar at base.air.on.valid.tower

end

/-! ## Reading back the actual trial -/

section
variable [Cusp.Engine] [Tracks] [Gear.Climate] {p}

namespace Chassis

variable (c : Chassis p)

def bank : Bank θ := ⟨p.base.toTake, c.props, c.radius⟩

section
include c
lemma valid : θ.Valid := c.air.on.valid
lemma one : 1 ≤ p.base.P := c.air.on.one
lemma P : 0 < p.base.P := c.air.on.pos
lemma cap : p.base.cap ∈ Icc (0.193:ℝ) 0.202 :=
  c.air.union.studio.radius
end

structure Staged (w : Call) : Prop where
  cast : (shot p w).Cast p.base (p.feed w.1 w.2)
  read : (shot p w).read = p.target w.2
  air : (shot p w).OnAir
  check : CheckB c.props (west p w) c.price
  stable : (west p w).Stable
  ready : (west p w).Ready

lemma staged {w : Hy Call} (hw : Near p.roll w) : Ev (c.Staged w) := by
  have f := c.flow hw
  filter_upwards [f.cast, f.read, f.air, c.moving hw]
    with _ h r a g using ⟨h, r, a, g.1, g.2.1, g.2.2⟩

namespace Staged
variable {c} {w : Call} (s : c.Staged w) (l : Pulse)
include s

lemma same : c.bank.Same (west p w) :=
  ⟨s.cast.period.symm, s.cast.cut.symm, c.air.on.shrink.trans s.cast.scene.symm,
    s.cast.damp.symm⟩

lemma tape : (actual p w l).tape w = (shot p w).tape := s.cast.tape.symm

lemma cmd : (actual p w l).cmd w w.2.tilt = (shot p w).cmd := by
  symm; exact Cmd.ext s.cast.job s.cast.kit s.cast.device s.cast.knobs s.cast.slip s.cast.tilt

lemma run : (actual p w l).run w = (shot p w).toRun := by
  symm
  exact Run.ext s.cast.period s.same.scene.symm s.cast.damp s.cast.k s.cast.cut s.cast.rates
    s.cast.tape rfl rfl s.cast.cap s.cast.east s.cast.xi rfl

lemma errors : (actual p w l).errors w w.2.tilt = 0 := by
  rw [Trial.errors, s.run, s.cmd]
  refine Prod.ext (funext fun i => s.cast.zero _ ?_)
    (funext fun i => sub_eq_zero.mpr (congrFun s.read i))
  rw [s.cast.job]
  exact i.2

lemma orb : (actual p w l).orb w = loopOrbit (west p w) := by
  rw [Trial.orb, s.tape, ← s.cast.rates]
  rfl

lemma build : c.bank.build (cutFreq p w) ((actual p w l).orb w) =
    { west p w with tape := p.base.tape } := by
  rw [s.orb]
  exact Take.ext s.same.period s.same.scene s.same.damp s.cast.k.symm s.same.cut
    rfl rfl rfl rfl

end Staged

include c in
lemma allowed {w : Hy Call} (hw : Near p.roll w) : Bank.Allowed (cutFreq p w) :=
  (c.flow hw).variant.range.mono fun h => h.imp And.left And.left

end Chassis
end

section Reindex

variable {b : Budget}

private lemma priced_eq {m n : Hy (Ha.Machine SymIx)} {j : ℝ}
    (e : Ev (m = n)) (h : priced b m j) : priced b n j := by
  intro a z t l r
  have al : Ev (m.Aligned a) := by
    filter_upwards [l, e] with _ l e
    rwa [e]
  obtain ⟨C, g, y⟩ := h a z t al r
  refine ⟨C, g, ?_⟩
  filter_upwards [y, e] with _ h e
  rwa [← e]

private lemma report_eq {x y : Hy (Take θ)} {m : Hy Props}
    (e : Ev (x = y)) (h : Report b m x) : Report b m y where
  slow := h.slow
  check := by
    obtain ⟨C, g, w⟩ := h.check
    refine ⟨C, g, ?_⟩
    filter_upwards [w, e] with _ h e
    rwa [← e]
  para j hj := priced_eq (e.mono fun h => congrArg (·.mach m) h) (h.para j hj)
  real j r hj hr C hc w := by
    have reg : Ev ((x.real m).Regular Ha.shopI r univ C) := by
      filter_upwards [w, e] with _ h e
      rwa [e]
    have u := h.real j r hj hr C hc reg
    exact ⟨priced_eq (e.mono fun g => congrArg (·.real m) g) u.1,
      priced_eq (e.mono fun g => congrArg (·.real m |>.free) g) u.2⟩

private def setTape (u : Page) (x : Take θ) : Take θ := { x with tape := u }

private lemma retape {x : Hy (Take θ)} {m : Hy Props} (u : Page)
    (h : Report b m x) : Report b m (setTape u x) where
  slow := h.slow
  check := let ⟨C, g, w⟩ := h.check; ⟨C, g,
    w.mono fun y => ⟨y.nonneg, y.len, y.ready, y.decay, y.tropical⟩⟩
  para := h.para
  real := h.real

end Reindex

lemma Chassis.backed {p : Press θ} [Cusp.Engine] [Tracks] [Gear.Climate] [Take.Loom]
    (c : Chassis p) {w : Hy Call} (hw : Near p.roll w)
    (l : Hy Pulse) {x : Hy (Orbit θ)} (e : Ev (x = (actual p w l).orb w)) :
    c.bank.Backed (cutFreq p w) x := by
  have st := c.staged hw
  constructor
  · filter_upwards [st, e] with _ s e
    rw [e, s.orb, s.same.period]
    exact s.air.on.period
  · apply report_eq (x := setTape p.base.tape (west p w))
    · filter_upwards [st, e] with _ s e
      rw [e, s.build]
      rfl
    · apply retape
      have f := Take.Loom.near_stack c.air.on ⟨_, c.check⟩
        (c.flow hw).close.near (st.mono (·.air.on.toBasic)) (st.mono (·.check))
      exact f.report ∅ (.of_forall (by intro _ _ hx; exact hx))

/-! ## Dependence on control variables -/

variable {p} {rel : Hy ℝ → Hy ℝ → Prop} {d : Hy ℝ}

section

variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
  {g : Gauge E} {v : Hy (ι → E)} {f : Hy (ι → ℝ)}

lemma columns_bound [GRel rel .base]
    (hg : g.Valid) (hv : ∀ i, v i ≲g[g] 1) (hf : rel ‖f‖ d) :
    GBound rel g (Recipe.columns v f) d := by
  simp only [Recipe.columns_apply]
  refine hg.evValid.sum fun i _ => ?_
  have a : rel (f i) d := GRel.pre
    (Budget.base.of_bound (Bound.of_abs_le (.of_forall <|
      (norm_le_pi_norm f i).trans (le_abs_self _)))) hf
  simpa only [mul_one] using hg.evValid.smul_left a (hv i)

lemma columns_tend (hg : g.Valid) {u : ι → E}
    (hv : ∀ i, v i - u i ≺₀g[g] 1) (a : ι → ℝ) :
    Recipe.columns v a - Recipe.columns u a ≺₀g[g] 1 := by
  simp only [Recipe.columns_apply, ← Finset.sum_sub_distrib, ← smul_sub]
  exact hg.evValid.sum fun i _ => by
    simpa only [one_mul] using hg.evValid.smul (Budget.base.of_bound (.const (a i))) (hv i)
end

def inject : Page →ₗ[ℝ] Entry := LinearMap.inl ..

def wiring (p : Press θ) (k : Recipe) : Ctrl p →ₗ[ℝ] Entry :=
  (inject.comp (k.wind p.desk.n)).coprod (k.blade p.desk.B)

def Trial.input (x : Trial p) (w : Call) : Entry := (x.tape w, x.xi w, x.knobs w)

lemma wiring_apply (k : Recipe) (a : Ctrl p) :
    wiring p k a = inject (k.wind _ a.1) + k.blade _ a.2 := by
  rw [wiring, LinearMap.coprod_apply, LinearMap.comp_apply]

lemma Trial.input_eq (x : Trial p) (w : Call) :
    x.input w = (p.series w.1).seed + wiring p (p.series w.1) x.ctrl := by
  rw [wiring_apply, add_comm (inject _), ← add_assoc]
  change _ = (x.blend w) + _
  exact Prod.ext rfl (add_zero _).symm

lemma Trial.input_sub (x y : Trial p) (w : Call) :
    x.input w - y.input w = wiring p (p.series w.1) (x.ctrl - y.ctrl) := by
  rw [x.input_eq, y.input_eq, add_sub_add_left_eq_sub, map_sub]

variable [Cusp.Engine] [Tracks] [Gear.Climate]

namespace Chassis

variable (c : Chassis p)

def ink := Page.ink (Page.cost θ) c.radius
def gauge := c.ink.prod (slotGauge.prod (dialGauge (ι := Hb.Knob)))

lemma ink_valid : c.ink.Valid := Page.ink_valid ..
lemma gauge_valid : c.gauge.Valid := c.ink_valid.prod (slotGauge_valid.prod dialGauge_valid)

lemma gauge_g [GRel rel .base] {e : Hy Entry} :
    GBound rel c.gauge e d ↔
      GBound rel c.ink e.1 d ∧ GBound rel slotGauge e.2.1 d ∧ GBound rel dialGauge e.2.2 d := by
  unfold gauge
  rw [c.ink_valid.evValid.prod_iff (slotGauge_valid.prod dialGauge_valid).evValid,
    slotGauge_valid.evValid.prod_iff dialGauge_valid.evValid]

lemma pass_inject [GRel rel .base] {u : Hy Page} (h : GBound rel c.ink u d) :
    GBound rel c.gauge (inject u) d :=
  c.gauge_g.mpr ⟨h, slotGauge_valid.evValid.zero, dialGauge_valid.evValid.zero⟩

lemma fixed_page {u : Page} (h : Page.In c.radius u) : u ≲g[c.ink] 1 :=
  Bank.fixed_bound ⟨_, h, le_rfl⟩

lemma fixed {e : Entry}
    (h : e.Ready p.base.P p.base.east p.base.cmd.job) (t : Page.In c.radius e.1) :
    e ≲g[c.gauge] 1 := by
  refine c.gauge_g.mpr ⟨c.fixed_page t, Bank.fixed_bound ?_, Bank.fixed_bound ?_⟩
  · let f : (p.base.east.cells p.base.P) → ℝ := fun i => e.2.1 i.val.1 i.val.2
    refine ⟨‖f‖, norm_nonneg _, fun n => ⟨norm_nonneg _, fun i => ?_⟩⟩
    change ‖e.2.1 n i‖ ≤ _
    by_cases hi : i < p.base.east.na
    · rw [← h.valid.emod n]
      exact norm_le_pi_norm f
        ⟨_,Ha.Setup.emod_cell c.air.union.studio.setup.periodic hi n⟩
    · rw [h.valid.2 _ _ (le_of_not_gt hi), norm_zero]
      exact norm_nonneg _
  · let g : p.base.cmd.job.keys → ℝ := fun j => e.2.2 j
    refine ⟨‖g‖, norm_nonneg _, fun j => ?_⟩
    change ‖e.2.2 j‖ ≤ _
    by_cases hj : j ∈ p.base.cmd.job.keys
    · exact norm_le_pi_norm g ⟨j,hj⟩
    · rw [h.off _ hj, norm_zero]; exact norm_nonneg _

lemma fixed_base : p.base.input ≲g[c.gauge] 1 := by
  simp only [← c.equip.seed]
  exact c.fixed c.equip.legal.1.seed c.desktop.seed

variable {w : Hy Call} (hw : Near p.roll w)
include hw

lemma seed : (p.series w.1).seed - p.base.input ≺₀g[c.gauge] 1 := by
  simp only [← c.equip.seed]
  exact (c.flow hw).variant.recipe.seed.map (.of_forall fun _ h =>
    ⟨⟨(c.tapes _).seed.sub c.desktop.seed,h.1⟩,h.2⟩)

lemma wire (i : Fin p.desk.n) :
    (p.series w.1).wires i - p.desk.recipe.wires i ≺₀g[c.ink] 1 :=
  ((c.flow hw).variant.recipe.wires i).map (.of_forall fun _ h =>
    ⟨((c.tapes _).wires i).sub (c.desktop.wires i), h⟩)

lemma rod (i : p.desk.B) :
    (p.series w.1).rods i - p.desk.recipe.rods i ≺₀g[c.gauge] 1 :=
  ((c.flow hw).variant.recipe.rods i).map (.of_forall fun _ h =>
    ⟨⟨((c.tapes _).rods i).sub (c.desktop.rods i), h.1⟩,h.2⟩)

lemma wire_bound (i : Fin p.desk.n) :
    (p.series w.1).wires i ≲g[c.ink] 1 := by
  simpa only [sub_add_cancel] using
    c.ink_valid.evValid.add (c.wire hw i).bound (c.fixed_page (c.desktop.wires i))

lemma rod_bound (i : p.desk.B) :
    (p.series w.1).rods i ≲g[c.gauge] 1 := by
  simpa only [sub_add_cancel] using c.gauge_valid.evValid.add (c.rod hw i).bound
    (c.fixed (c.equip.legal.1.rods i) (c.desktop.rods i))

lemma wiring_bound [GRel rel .base] {z : Hy (Ctrl p)}
    (h : rel ‖z‖ d) :
    GBound rel c.gauge (wiring p (p.series w.1) z) d := by
  simp only [wiring_apply, Recipe.wind, Recipe.blade]
  refine c.gauge_valid.evValid.add
    (c.pass_inject (columns_bound c.ink_valid (c.wire_bound hw) (f := z.1) ?_))
    (columns_bound c.gauge_valid (c.rod_bound hw) (f := z.2) ?_)
  · exact GRel.pre (Budget.base.of_bound
      (.of_le (.of_forall <| norm_nonneg _) (.of_forall <| norm_fst_le z))) h
  · exact GRel.pre (Budget.base.of_bound
      (.of_le (.of_forall <| norm_nonneg _) (.of_forall <| norm_snd_le z))) h

lemma wiring_tend {z : Hy (Ctrl p)} {a : Ctrl p} (h : ‖z - a‖ ≺₀ 1) :
    wiring p (p.series w.1) z - wiring p p.desk.recipe a ≺₀g[c.gauge] 1 := by
  have e : wiring p (p.series w.1) a - wiring p p.desk.recipe a ≺₀g[c.gauge] 1 := by
    simp only [wiring_apply, Recipe.wind, Recipe.blade, add_sub_add_comm, ← map_sub]
    exact c.gauge_valid.evValid.add
      (c.pass_inject (columns_tend c.ink_valid (c.wire hw) a.1))
      (columns_tend c.gauge_valid (c.rod hw) a.2)
  simpa only [map_sub, sub_add_sub_cancel] using
    c.gauge_valid.evValid.add (c.wiring_bound hw (Budget.little_base.mpr h)) e

variable {x y : Hy (Trial p)}

lemma input_sub [GRel rel .base] (h : rel ‖x.ctrl - y.ctrl‖ d) :
    GBound rel c.gauge (x.input w - y.input w) d := by
  simp only [Trial.input_sub]
  exact c.wiring_bound hw h

lemma input_close (h : ‖x.ctrl‖ ≺₀[Budget.base] 1) :
    x.input w - p.base.input ≺₀g[c.gauge] 1 := by
  have e := c.gauge_valid.evValid.add (c.seed hw) (c.wiring_bound hw h)
  simpa only [Trial.input_eq, sub_add_eq_add_sub] using e

lemma input_bound (h : ‖x.ctrl‖ ≺₀[Budget.base] 1) :
    x.input w ≲g[c.gauge] 1 := by
  simpa only [sub_add_cancel] using
    c.gauge_valid.evValid.add (c.input_close hw h).bound c.fixed_base

include c in
lemma ctrl (l : Hy Pulse) :
    ‖(actual p w l).ctrl‖ ≺₀[Budget.base] 1 := by
  simp only [Prod.norm_def]
  apply Budget.little_base.mpr
  intro r hr
  filter_upwards [(c.flow hw).delta hr, (c.flow hw).z hr] with _ h k
  rcases max_choice ‖(actual p w l).ctrl.1‖ ‖(actual p w l).ctrl.2‖ with e|e
  · rw [e]; exact h
  · rw [e]; exact k

end Chassis

/-! ## Pulse bounds -/

namespace Pulse

omit [Cusp.Engine] [Tracks] [Gear.Climate]
open Weyl
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

variable {H : ℝ} (l : Pulse)

def accel : Pulse → Field
  | .force f => f
  | .tape .. => 0

lemma drive_force (u : Page) : (l.drive θ u).force = l.accel := by cases l <;> rfl

lemma drive_rates (u : Page) : (l.drive θ u).rates = 0 := by cases l <;> rfl

lemma local_force (h : l.good θ H) : LocalForce θ l.accel |H| := by
  cases l with
  | force f =>
    change LocalForce θ f H at h
    exact ⟨h.1, Iso_valid.mono h.2.1 (le_abs_self H),
      fun t r => h.2.2 t ((le_abs_self _).trans_lt r)⟩
  | tape =>
    exact ⟨Thread.zero (c := Ha.shopI) |>.per,
      Iso_valid.mono Iso_valid.zero (abs_nonneg _), fun _ _ => rfl⟩

lemma tape_one (u : Page) (j : ℤ) (hj : j ≠ 0) : (l.drive θ u).tape j = 0 := by
  cases l with
  | force => rfl
  | tape => exact Pi.single_eq_of_ne hj _

lemma tape_sub (u v : Page) :
    (l.drive θ u).tape - (l.drive θ v).tape = (l.drive θ (u-v)).tape := by
  cases l with
  | force => exact sub_zero _
  | tape =>
    simp [drive, pageKick, Pi.single_sub]

lemma unit_bound (i j : Fin 2) : ‖Matrix.single i j (1:ℝ)‖ ≤ 1 := by
  change ‖fun a b => Matrix.single i j (1:ℝ) a b‖ ≤ 1
  simp only [pi_norm_le_iff_of_nonempty, Matrix.single, Matrix.of_apply]
  intro a b
  split <;> simp

lemma depth_le (h : θ.Valid) : θ.S ^ 4 + 2 * θ.B + 3 * θ.L ≤ Page.cost θ := by
  unfold Page.cost
  upar at h.tower

lemma paid (h : θ.Valid) (R : ℝ) :
    ∃ C : ℝ, ∀ {H} (l : Pulse), l.good θ H → ∀ (u : Page), Mom θ.B u →
      ∀ r, Page.ink (Page.cost θ) R u r →
        Page.ink (θ.S ^ 4) R ((l.drive θ u).tape 0) (C * r) := by
  obtain ⟨C, hC, cp⟩ := WOp.size_turn (Fin 2) (Fin 2) (θ.S ^ 4) θ.B θ.L
  refine ⟨C, fun {H} l hl u hu r hr => ?_⟩
  have hr' := (Page.ink_valid ..).nonneg hr
  cases l with
  | force => exact (Page.ink_valid ..).mono (Page.ink_valid ..).zero (mul_nonneg hC hr')
  | tape m i j =>
    let W := WOp.single m (Matrix.single i j (1:ℝ))
    have d : W.depth ≤ θ.B := (WOp.depth_single ..).trans hl
    have mono := hu.mono d
    change Page.ink _ _ ((Pi.single 0 (W.turn θ.L u) : ℤ → Page) 0) _
    rw [Pi.single_eq_same]
    have thick := Thick.angular {z | R⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ R}
    refine ⟨W.support_turn _ (Page.isClosed_ann _) thick mono hr.1,
      (cp W u d mono).trans ?_⟩

    have wu : ‖W‖ ≤ 1 := (WOp.norm_single ..).trans_le (unit_bound i j)
    exact mul_le_mul (mul_le_of_le_one_right hC wu)
      ((size_mono (depth_le h) u).trans hr.2) (size_nonneg ..) hC

lemma marked (u : Page) {r P R η : ℝ} (a : ℤ)
    (h : Page.ink (θ.S ^ 4) R ((l.drive θ u).tape 0) r) :
    Cusp.tape θ P η R (fun j => (l.drive θ u).tape (j + a))
      (r * Real.exp (-(η * |a * P|))) := by
  have hr := (Page.ink_valid ..).nonneg h
  intro j
  dsimp only
  by_cases e : j + a = 0
  · rw [e, eq_neg_of_add_eq_zero_left e, Int.cast_neg, neg_mul, abs_neg, mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact h
  · rw [l.tape_one u _ e]
    exact (Page.ink_valid ..).mono (Page.ink_valid ..).zero (by positivity)

end Pulse

namespace Chassis
variable (c : Chassis p) {H : ℝ} {w : Hy Call} {x y : Hy (Trial p)} {l : Hy Pulse}

include c in
lemma mom (x : Trial p) (w : Call) : Weyl.Mom θ.B (x.tape w) := by
  obtain ⟨K,hK,t⟩ := c.band w.1
  exact (t.band_play x.z x.delta).mom ((c.tapes _).in_play x.z x.delta) hK _

abbrev lightInk := Page.ink (θ.S ^ 4) c.radius

lemma book : c.bank.Book where
  toPlaying := c.air.on
  radius := c.pos
  pages := by
    have t := c.desktop.seed
    rw [c.equip.seed] at t
    exact ⟨_,Cusp.tape_const t le_rfl⟩
  ready := c.check.ready

lemma firm [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] [Cusp.EmitAPI] [Ha.PanelAPI] :
    c.bank.Firm := c.book.firm

lemma ink_pages {u : Hy Page} (h : GBound rel c.ink u d) :
    GBound rel c.bank.pages (fun _ => u) d := by
  have depth : θ.S ^ 4 ≤ Page.cost θ :=
    le_trans (by omega) (Pulse.depth_le c.valid)
  refine h.map (.of_forall fun _ t =>
    (Cusp.tape_valid ..).mono (Cusp.tape_const t.1 le_rfl) ?_)
  exact (Weyl.size_mono depth u).trans t.2

lemma spent [GRel rel .base] (g : Ev (l.good θ H)) {u : Hy Page}
    (m : Ev (Weyl.Mom θ.B u)) (h : GBound rel c.ink u d) :
    GBound rel c.lightInk ((l.drive θ u).tape 0) d := by
  obtain ⟨C,e⟩ := Pulse.paid c.valid c.radius
  obtain ⟨r,b,a⟩ := h
  refine ⟨C*r, ?_, ?_⟩
  · filter_upwards [g,m,b] with i gi mi bi using e l gi u mi r bi
  · simpa only [one_mul] using GRel.mul_right (Budget.base.of_bound (.const C)) a

lemma marked {u : Hy Page} (h : GBound rel c.lightInk ((l.drive θ u).tape 0) d) :
    GBound rel c.bank.pages (l.drive θ u).tape d :=
  h.map (.of_forall fun r hr => by
    simpa using! l.marked (P := p.base.P) (η := 0) u 0 hr)

abbrev loud := c.bank.vol (θ.S+2*θ.B) univ

variable (hw : Near p.roll w)
include hw

lemma spent_trial (g : Ev (l.good θ H)) (h : ‖x.ctrl‖ ≺₀[Budget.base] 1) :
    (x.drive w l).tape 0 ≲g[c.lightInk] 1 :=
  c.spent g (.of_forall (c.mom x w)) (c.gauge_g.mp (c.input_bound hw h)).1

lemma drive (g : Ev (l.good θ H)) (h : ‖x.ctrl‖ ≺₀[Budget.base] 1) :
    x.drive w l ≲g[c.loud] 1 := by
  apply vol_g.mpr
  simp only [Trial.drive, Pulse.drive_force, Pulse.drive_rates]
  exact ⟨(GBound.of_ball (g.mono fun e => (l.local_force e).2.1)).trans_base (.const _),
    c.marked (c.spent_trial hw g h), ofNorm_valid.evValid.zero⟩

lemma drive_sub [GRel rel .base] (g : Ev (l.good θ H))
    (h : rel ‖x.ctrl - y.ctrl‖ d) :
    GBound rel c.loud (x.drive w l - y.drive w l) d := by
  apply vol_g.mpr
  simp only [Trial.drive, map_sub, Pulse.drive_force, Pulse.drive_rates, Pulse.tape_sub, sub_self]
  exact ⟨Iso_valid.evValid.zero,
    c.marked <| c.spent g (.of_forall ((c.mom x w).sub (c.mom y w)))
      (c.gauge_g.mp (c.input_sub hw h)).1,
    ofNorm_valid.evValid.zero⟩

lemma orb_close (h : ‖x.ctrl‖ ≺₀[Budget.base] 1) :
    (x.orb w).drive - c.bank.loop.drive ≺₀g[c.loud] 1 := by
  apply vol_g.mpr
  simp only [map_sub]
  exact ⟨by change GBound _ _ ((0:Field)-0) _; simp only [sub_zero]; exact Iso_valid.evValid.zero,
    c.ink_pages (c.gauge_g.mp (c.input_close hw h)).1,
    gbound_ofNorm_iff.mpr (Budget.little_base.mpr (c.flow hw).variant.rates)⟩

lemma orb_sub [GRel rel .base] (h : rel ‖x.ctrl - y.ctrl‖ d) :
    GBound rel c.loud ((x.orb w).drive - (y.orb w).drive) d := by
  apply vol_g.mpr
  simp only [Trial.orb, map_sub, Orbit.drive_mk, Drive.force_mk, Drive.tape_mk, Drive.rates_mk,
    sub_self]
  exact ⟨Iso_valid.evValid.zero, c.ink_pages (c.gauge_g.mp (c.input_sub hw h)).1,
    ofNorm_valid.evValid.zero⟩

end Chassis

/-! ## A lap of testing -/

structure Lap (p : Press θ) where
  c : Chassis p
  H : ℝ
  w : Hy Call
  l : Hy Pulse
  d : Hy (Dial θ)
  η : Hy Tilt
  Δ : Hy ℝ
  ρ : Hy ℝ
  test : Test p H w l d η Δ ρ

namespace Lap

variable (b : Lap p)

abbrev hears (x : Hy (Trial p)) := Trial.Heard x b.ρ

abbrev B := b.c.bank

section
variable [UIdx]

abbrev A : Trial p := actual p b.w b.l
abbrev a : ℝ := cutFreq p b.w
abbrev O (x : Trial p) := x.orb b.w
abbrev X (x : Trial p) := x.pulse b.w b.l
abbrev Y (x : Trial p) := x.perturbed b.w b.l b.d

abbrev cost := b.d.floorCost + b.Δ
abbrev score (x : Trial p) := x.score b.w b.l b.d b.η
end

lemma heard : b.hears b.A := b.test.heard

lemma allowed : Bank.Allowed b.a := b.c.allowed b.test.near

include b in
lemma valid : θ.Valid := b.test.valid

variable {x y : Hy (Trial p)} (h : b.hears x)

section
include h

lemma close : x.mute - center p ≺₀g[listenGauge] 1 :=
  h.close.trans_rel (Budget.little_base.mpr b.test.tight.little)

lemma close_v : x.v - p.base.v ≺₀g[Iso (bar θ 790) univ] 1 :=
  (distance_g.mp (b.close h)).2.1

lemma ctrl_ρ : ‖x.ctrl‖ ≲[Budget.base] b.ρ := by
  have z : ‖x.ctrl - 0‖ ≲[Budget.base] b.ρ :=
    gbound_ofNorm_iff.mp (distance_g.mp h.close).1
  simpa only [sub_zero] using z

lemma ctrl : ‖x.ctrl‖ ≺₀[Budget.base] 1 :=
  Budget.little_base.mpr ((Budget.bound_base.mp (b.ctrl_ρ h)).trans_strict b.test.tight).little

lemma input : x.input b.w - p.base.input ≺₀g[b.c.gauge] 1 :=
  b.c.input_close b.test.near (b.ctrl h)

lemma xi : x.xi b.w - p.base.xi ≺₀g[slotGauge] 1 :=
  (b.c.gauge_g.mp (b.input h)).2.1

lemma knobs : x.knobs b.w - p.base.cmd.knobs ≲g[dialGauge] b.ρ := by
  have dlt := ofNorm_valid.evValid.sub
    (gbound_ofNorm_iff.mpr (b.ctrl_ρ h)) (gbound_ofNorm_iff.mpr (b.ctrl_ρ b.heard))
  have a : x.knobs b.w - b.A.knobs b.w ≲g[dialGauge] b.ρ :=
    (b.c.gauge_g.mp (b.c.input_sub b.test.near (gbound_ofNorm_iff.mp dlt))).2.2
  simpa only [sub_add_sub_cancel] using! dialGauge_valid.evValid.add a b.test.knobs

lemma O_mode : Ev (Mode (b.O x)) :=
  h.clean.mono fun w => ⟨(Mode.zero (θ := θ)).force,w.base.u,w.base.y⟩

lemma X_mode : Ev (Mode (b.X x)) := by
  filter_upwards [h.clean, b.test.good] with _ e g
  refine ⟨?_,e.kick.u,e.kick.y⟩
  change Per (b.l.drive _ _).force univ
  rw [Pulse.drive_force]
  exact (b.l.local_force g).1

end

abbrev level (i : ℕ) := b.B.level (bar θ i) univ

lemma level_mk {i : ℕ} (hi : i ≤ 790) [GRel rel .base]
    {z : Hy (Orbit θ)} (hd : GBound rel b.c.loud z.drive d)
    (hs : GBound rel (strings (bar θ i) univ) z.strand d) :
    GBound rel (b.level i) z d :=
  let w := vol_g.mp hd
  have low : bar θ i ≤ θ.S+2*θ.B := by
    apply le_trans (b := bar θ 790)
    · unfold bar; gcongr
    · upar at b.valid.tower
  level_g.mpr ⟨vol_g.mpr ⟨w.1.iso_of_le low,w.2⟩,hs⟩

lemma O_sub {i j : ℕ} (hi : i ≤ 790) [GRel rel .base]
    (s : GBound rel (distance (bar θ i) j) (x-y) d) :
    GBound rel (b.level i) (b.O x - b.O y) d :=
  let t := distance_g.mp s
  b.level_mk hi (b.c.orb_sub b.test.near (gbound_ofNorm_iff.mp t.1)) t.2.2.1

lemma X_sub {i j : ℕ} (hi : i ≤ 790) [GRel rel .base]
    (s : GBound rel (distance (bar θ i) j) (x-y) d) :
    GBound rel (b.level i) (b.X x - b.X y) d :=
  let t := distance_g.mp s
  b.level_mk hi (b.c.drive_sub b.test.near b.test.good (gbound_ofNorm_iff.mp t.1)) t.2.2.2

lemma probe : b.d.probe ≺₀ 1 := b.test.toLate.probe_tiny.little

lemma Y_sub {i j : ℕ} (hi : i ≤ 790) [GRel rel .base]
    (s : GBound rel (distance (bar θ i) j) (x-y) d) :
    GBound rel (b.level i) (b.Y x - b.Y y) d := by
  simp only [Y, Trial.perturbed, add_sub_add_comm, ← smul_sub]
  apply level_valid.evValid.add (b.O_sub hi s)
  simpa only [one_mul] using!
    level_valid.evValid.smul (Budget.base.of_bound b.probe.bound) (b.X_sub hi s)

section
include h

lemma O_close : b.O x - b.B.loop ≺₀g[b.level 790] 1 :=
  b.level_mk le_rfl (b.c.orb_close b.test.near (b.ctrl h))
    (distance_g.mp (b.close h)).2.2.1

lemma X_bound : b.X x ≲g[b.level 790] 1 :=
  b.level_mk le_rfl (b.c.drive b.test.near b.test.good (b.ctrl h))
    (distance_g.mp h.bound).2.2.2

lemma O_halo : b.B.Halo (b.O x) :=
  ⟨down (b.O_close h) (by upar at b.valid.tower), b.O_mode h⟩

lemma Y_halo : b.B.Halo (b.Y x) :=
  (b.O_halo h).path b.probe
    (down (b.X_bound h) (by upar at b.valid.tower)) (b.X_mode h)

lemma O_bound [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] [Cusp.EmitAPI] [Ha.PanelAPI] :
    b.O x ≲g[b.level 790] 1 :=
  Bank.enlarge level_valid.evValid (b.O_close h)
    (down (Bank.fixed_bound b.c.firm.level) (by upar at b.valid.tower))

end

end Lap

/-! ## Guards and heights for the I signals -/

variable {C : Hy ℝ}

omit [Cusp.Engine] [Tracks] [Gear.Climate] in
lemma margin_ready {γ k : ℕ} {K : Set (V 3)}
    (big : Near atTop C) {u : Hy Field} (h : Ev (Ha.Ready γ K u))
    (hu : u ≲g[Iso k univ] 1) :
    Ev (∀ t x, x ∈ K → u t x ∈ margin Reduced.Good C) := by
  filter_upwards [h, huge_g Iso_valid big hu, big.ev (eventually_ge_atTop (γ:ℝ))]
    with _ h uC c t x hx
  refine ⟨Iso_eval uC trivial _, fun y hy => ?_⟩
  apply le_trans (b := ((γ:ℝ)+1)⁻¹)
  · exact inv_anti₀ (by positivity)
      (add_le_add_left (c.trans (le_abs_self _)) _)
  rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← edist_dist,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  exact le_trans (h t x hx).le (Metric.infEDist_le_edist_of_mem hy)

namespace Lap

variable (b : Lap p) {z : Hy (Orbit θ)}
variable [Ha.ClipAPI]

abbrev clipped [UIdx] := b.B.signal b.a

lemma clip (g : b.B.Halo z) :
    Ev (∀ t x, x ∈ Ha.ki →
      tap t x (b.clipped z) = tap t x (signal p b.w z)) := by
  filter_upwards [b.c.book.ready_x g] with _ r t x hx
  refine congrArg₂ Prod.mk ?_ rfl
  change (b.B.build b.a z).cF _ t x - _ = (b.B.build b.a z).F t x - _
  rw [b.c.book.beam_eq]
  have sc : Light.stage (-1) b.B.τ.setup 0 = b.B.τ.scene := b.c.book.shrink.symm
  rw [(Light.fed_i b.c.book.studio.setup).beam r hx, sc]
  rfl

variable {x : Hy (Trial p)}

lemma height_both (h : b.hears x) :
    Ev (∀ u : Point4, u.2 ∈ Ha.ki →
      x.height b.w b.l b.d .both u =
        max ‖tap u.1 u.2 (b.clipped (b.O x))‖ ‖tap u.1 u.2 (b.clipped (b.Y x))‖) := by
  filter_upwards [b.clip (b.O_halo h), b.clip (b.Y_halo h)] with _ e f u g
  rw [e _ _ g, f _ _ g]
  rfl

variable [Cusp.FieldBoxAPI]

omit [Ha.ClipAPI] in
open Cusp in
open scoped Cusp.Fast in
lemma lens (big : Near atTop C) (g : b.B.Halo z) :
    Ev (∀ t, (b.B.tip z).lens (depth θ) t ∈
      margin (fun a => a.view.Well b.B.τ.cut) C) := by
  obtain ⟨K, hk, safe, f⟩ :=
    b.c.book.sleeve (D := Box.unit ∅) (i := b.B.tip z)
      .univ (fun _ _ => g.link b.c.book)
  have le : depth θ ≤ focus θ := by unfold depth focus; omega
  have openK : ∀ a ∈ (Lens.lowL le) '' K,
      ∀ᶠ y in nhds a, y.view.Well b.B.τ.cut := by
    rintro _ ⟨v,hv,rfl⟩
    exact (Lens.viewL.continuous.continuousAt (x := Lens.lowL le v)) ((safe _ hv).eventually)
  filter_upwards [eventually_margin big (hk.image (Lens.lowL le).continuous) openK, f]
    with _ e y t
  exact e ⟨_, y.vertex (Finset.empty_subset _) t trivial, Input.low_lens _ le⟩

variable [Cusp.PlaybackAPI] [Cusp.EmitAPI] [Ha.PanelAPI]

lemma guard (big : Near atTop C) (g : b.B.Halo z) :
    Ev (Guard b.w z C p) := by
  have e := level_g.mp (g.level b.c.firm)
  have good := margin_ready big (b.c.book.ready_x g) (strings_g.mp e.2).1
  have tape := huge_g pages_valid big (vol_g.mp e.1).2.1
  filter_upwards [good, tape, b.lens big g, big.ev (eventually_ge_atTop b.B.radius),
    (g.link (T := univ) b.c.book).rad b.c.book] with _ good tape lens r rad
  refine ⟨Cusp.tape_mono tape b.c.pos r le_rfl, lens, fun t => ?_, good⟩
  change SmoothBranching.rad _ ≤ 0.133
  apply le_trans (rad t trivial _ ⟨0,Metric.mem_closedBall_self b.c.book.reg.pos.le,?_⟩).le
  · norm_num
  · exact (sp_tx ..).symm

variable [RegAPI] [Micro.MoserAPI] [Ha.Wiring.API] [He.DampAPI]

lemma clipped_bound (g : b.B.Halo z) :
    b.clipped z ≲g[strings 1 univ] 1 :=
  have low : 1 + Cusp.buffer θ ≤ bar θ 10 := by
    upar at b.valid.tower [(Bank.buf_margin b.valid).1]
  have hz : b.B.BoxHalo (Cross.two 1 1) z := ⟨fun _ _ => g⟩
  (hz.signal b.c.book b.allowed.bound (.of_forall rfl)
    ((down (g.level b.c.firm) low).const_box level_valid.evValid _)
    (by upar at b.valid.tower)).of_const_box

def Lips [UIdx] (x : Trial p) (c : Check) (C : ℝ) : Prop :=
  ∀ u v : Point4, u.2 ∈ c.region p → v.2 ∈ c.region p →
    dist (x.height b.w b.l b.d c u) (x.height b.w b.l b.d c v) ≤ C * dist u v

lemma lips_both (big : Near atTop C) (h : b.hears x) :
    Ev (b.Lips x .both C) := by
  filter_upwards [b.height_both h,
    huge_g strings_valid big (b.clipped_bound (b.O_halo h)),
    huge_g strings_valid big (b.clipped_bound (b.Y_halo h))]
    with _ e o y u v hu hv
  rw [e u hu, e v hv, Real.dist_eq, dist_eq_norm]
  exact (abs_max_sub_max_le_max ..).trans (max_le
    ((abs_norm_sub_norm_le ..).trans (tap_lip le_rfl o u v))
    ((abs_norm_sub_norm_le ..).trans (tap_lip le_rfl y u v)))

end Lap

/-! ## I tests through the window and beyond -/

namespace Bank
open scoped VacuumCollapse.Extensions.Matrix

omit [Tracks] [Gear.Climate]

open scoped Topology

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
set_option synthInstance.maxSize 2048
lemma Book.local_signal [Cusp.EmitAPI] [Cusp.LocatorAPI]
    {B : Bank θ} (h : B.Book) (a : ℝ) {x z : Orbit θ} (r : x.rates = z.rates)
    (eqs : ∀ t ∈ Icc 0 B.τ.P, ∀ᶠ u in 𝓝 t, x.force u = z.force u ∧ x.u u = z.u u ∧
      x.q u = z.q u ∧ x.y u = z.y u)
    {t : ℝ} (ht : t ∈ Icc 0 B.τ.P) (v : V 3) :
    tap t v (B.signal a x) - tap t v (B.signal a z) =
      (0, 0,
        -(Cusp.emit θ B.τ.cut B.τ.P (x.tape - z.tape)) (tx t v, (B.tip z).view t)) := by
  have germ {w : V 4} (hw : w 0 ∈ Icc 0 B.τ.P) :
      x.u.uncurry =ᶠ[𝓝 w] z.u.uncurry :=
    ((continuous_apply 0).continuousAt.eventually (eqs _ hw)).mono
      fun _ e => congrFun e.2.1 _
  obtain ⟨f,u,q,y⟩ := (eqs _ ht).self_of_nhds
  have tip : (B.tip x).tip t = (B.tip z).tip t := congrArg (·.frame.pt t) q
  have lens : (B.tip x).lens (Cusp.depth θ) t = (B.tip z).lens (Cusp.depth θ) t := by
    rw [Cusp.Input.lens, Cusp.Input.lens, tip]
    exact Prod.ext r (Prod.ext q (Jar.jar_congr
      ((germ (w := (B.tip z).tip t) ht).mono fun _ e => Prod.ext rfl e)))

  have view : (B.tip x).view t = (B.tip z).view t := by
    simpa only [Cusp.Input.view_lens] using congrArg Cusp.Lens.view lens
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · let D := Ha.clip B.props.γ
    have sh : Ha.Shape ⊤ B.τ.scene := by rw [h.shrink]; exact h.studio.setup.shape
    have e := sh.env_congr h.studio.periodic.listens D (u := x.u) (u' := z.u) (by
      intro w hw
      rw [uncurry_j1, uncurry_j1]
      exact WJ.j1_congr (germ hw.2))
    have j : x.u.j2 t v = z.u.j2 t v := by
      rw [← uncurry_tx x.u.j2, ← uncurry_tx z.u.j2, uncurry_j2, uncurry_j2]
      exact WJ.j2_congr (germ ht)
    have dt : x.u.dt t = z.u.dt t := funext fun v =>
      EventuallyEq.deriv_eq ((eqs _ ht).mono fun _ e => congrFun e.2.1 v)
    have dl : B.τ.damp.op a x.u t = B.τ.damp.op a z.u t := by
      rw [He.Damp.op_eq, He.Damp.op_eq, He.Damp.paint_apply, He.Damp.paint_apply, u, dt]
    change D.eval B.τ.scene x.u t v + B.τ.damp.op a x.u t v - x.force t v -
        (D.eval B.τ.scene z.u t v + B.τ.damp.op a z.u t v - z.force t v) = 0
    rw [Ha.Doctrine.eval, Ha.Doctrine.eval, Ha.Doctrine.state, Ha.Doctrine.state,
      e ht, j, dl, f, sub_self]

  · have d : (B.tip x).q =ᶠ[𝓝 t] (B.tip z).q := (eqs _ ht).mono fun _ e => e.2.2.1
    change (B.tip x).err t - (B.tip z).err t = 0
    rw [Cusp.Input.err, Cusp.Input.err, d.deriv_eq, Cusp.LocatorAPI.field (B.tip x),
      Cusp.LocatorAPI.field (B.tip z), lens, sub_self]
  · change x.u t v - (B.cusp x) t v - x.y t v - (z.u t v - (B.cusp z) t v - z.y t v) = -_
    rw [y, u, sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
    rw [cusp, cusp, Cusp.EmitAPI.play, Cusp.EmitAPI.play, view, map_sub, Pi.sub_apply, neg_sub]

lemma Book.local_small [Cusp.EmitAPI] [Cusp.FieldBoxAPI] [Cusp.LocatorAPI]
    {B : Bank θ} (h : B.Book) (a : Hy ℝ) {x z : Hy (Orbit θ)}
    (g : B.Halo z) (r : Ev (x.rates = z.rates))
    (eqs : Ev (∀ t ∈ Icc 0 B.τ.P, ∀ᶠ u in 𝓝 t, x.force u = z.force u ∧ x.u u = z.u u ∧
      x.q u = z.q u ∧ x.y u = z.y u))
    (pages : x.tape - z.tape ≲g[Cusp.tape θ B.τ.P 0.001 B.radius] d)
    {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 B.τ.P)) (v : Hy (V 3)) :
    ‖tap t v (B.signal a x) - tap t v (B.signal a z)‖ ≲ d := by
  obtain ⟨K, hk, safe, view⟩ :=
    (h.sleeve (D := Box.unit ∅) (i := B.tip z) .univ (fun _ _ => g.link h)).visor
  have reach : Cusp.Reach θ 0 0.001 := ⟨by norm_num,le_rfl,by upar at h.valid.tower⟩
  obtain ⟨C,e⟩ := Cusp.EmitAPI.bound h.valid h.pos h.radius hk safe reach
  obtain ⟨u, w, p⟩ := pages
  have exp : Real.exp (0.001 * |t|) ≲ 1 := by
    apply Bound.of_at (Real.exp (0.001 * B.τ.P))
    filter_upwards [ht] with _ ht
    rw [abs_one, mul_one, abs_of_pos (Real.exp_pos _), abs_of_nonneg ht.1]
    gcongr
    exact ht.2

  have last := ((Bound.const C).mul exp).mul (Budget.bound_base.mp p)
  simp only [one_mul] at last
  refine Bound.trans (Bound.of_le (.of_forall <| norm_nonneg _) ?_) last
  filter_upwards [ht, w, view, r, eqs] with _ ht w s r eqs
  rw [h.local_signal _ r eqs ht v, Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, norm_neg,
    max_eq_right (norm_nonneg _), max_eq_right (norm_nonneg _)]
  simpa only [norm_iteratedFDeriv_zero] using!
    e _ (s.vertex (Finset.empty_subset _) t trivial) (tx t v) _ u w 0 le_rfl

end Bank

omit [Cusp.Engine] [Tracks] [Gear.Climate] in
lemma Late.exp {d : Hy (Dial θ)} (h : Late d) {a k : ℝ} {z : Hy ℝ} (pos : 0 < a)
    (hz : Ev ((d.n : ℝ) + 1 ≤ z)) :
    Real.exp (-(a*z)) ≲ d.fee k := by
  have e : |Real.exp (-a)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff, neg_lt_zero]; exact pos
  refine Bound.trans (.of_le (.of_forall (Real.exp_pos _).le) ?_) (h.geometric k e)
  filter_upwards [hz] with _ hz
  rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_neg, mul_comm _ a]
  gcongr

namespace Lap

variable (b : Lap p)

lemma big (r : ℝ) : Ev (r < (b.d.n:ℝ)) :=
  (tendsto_natCast_atTop_atTop.comp b.test.big).eventually (eventually_gt_atTop r)

lemma window : Ev (Icc 0 p.base.P ⊆ b.d.window) :=
  (b.big p.base.P).mono fun e => Icc_subset_Icc
    (neg_nonpos.mpr (by positivity)) (e.le.trans (le_mul_of_one_le_left
      (by positivity) (by norm_num)))

variable {t t' : Hy ℝ} {j : Hy ℤ}

lemma far (out : Ev (t ∉ b.d.window))
    (ht : Ev (t' ∈ Icc 0 p.base.P ∧ t' + j * p.base.P = t)) :
    Ev ((b.d.n:ℝ)+1+p.base.P < |j * p.base.P|) := by
  filter_upwards [b.big (1+2*p.base.P), out, ht] with _ h o e
  have a : 2*(b.d.n:ℝ) < |t| := lt_of_not_ge fun l => o (abs_le.mp l)
  rw [← e.2] at a
  have r := a.trans_le (abs_add_le ..)
  rw [abs_of_nonneg e.1.1] at r
  linarith only [r, e.1.2, h]

variable {x : Hy (Trial p)} (h : b.hears x)
include h

lemma O_roll (j : Hy ℤ) : Ev (Orbit.roll p.base.P j (b.O x) = b.O x) :=
  h.charts.mono fun c => Orbit.ext rfl (Strand.ext (funext <| c.looped.u.int_mul j)
    (funext <| c.looped.q.int_mul j) (funext <| c.looped.y.int_mul j))

lemma crop_fee (far : Ev ((b.d.n:ℝ)+1+p.base.P < |j * p.base.P|)) :
    (Orbit.roll p.base.P j (b.X x)).tape ≲g[
      Cusp.tape θ p.base.P 0.001 b.B.radius] b.d.fee 170 := by
  obtain ⟨r,hr,e⟩ := b.c.spent_trial b.test.near b.test.good (b.ctrl h)
  refine ⟨r * Real.exp (-(0.001 * |j*p.base.P|)),
    hr.mono (fun u => b.l.marked _ j u), ?_⟩

  have z := b.test.toLate.exp (k := 170) (by norm_num : (0:ℝ) < 0.001)
    (far.mono fun h => (le_add_of_nonneg_right b.c.P.le).trans h.le)
  simpa only [one_mul] using e.mul (Budget.base.of_bound z)

omit h in
lemma crop_zero (far : Ev ((b.d.n:ℝ)+1+p.base.P < |j * p.base.P|))
    (crop : Ev (x.kick.Cropped b.d)) :
    Ev (let k := Orbit.roll p.base.P j (b.X x)
      k.rates = 0 ∧ ∀ t ∈ Icc 0 p.base.P, ∀ᶠ u in nhds t,
        k.force u = 0 ∧ k.u u = 0 ∧ k.q u = 0 ∧ k.y u = 0) := by
  filter_upwards [b.big |b.H|, far, crop, b.test.good] with _ big z c g
  refine ⟨b.l.drive_rates _, fun t ht => ?_⟩
  have zz : (b.d.n:ℝ)+1 < |t+j*p.base.P| := by
    have r := abs_sub (t+j*p.base.P) t
    rw [add_sub_cancel_left, abs_of_nonneg ht.1] at r
    linarith only [z,r,ht.2]
  have e := (continuous_id.add continuous_const).abs.continuousAt.eventually
    (lt_mem_nhds zz)
  refine e.mono fun u r => ⟨?_,c _ r⟩
  change (b.l.drive _ _).force (u+j*p.base.P) = 0
  rw [Pulse.drive_force]
  exact (b.l.local_force g).2.2 _ ((big.trans (lt_add_one _)).trans r)

variable [Cusp.EmitAPI] [Cusp.FieldBoxAPI] [Cusp.LocatorAPI]

lemma beyond (far : Ev ((b.d.n:ℝ)+1+p.base.P < |j * p.base.P|))
    (crop : Ev (x.kick.Cropped b.d))
    (ht : Ev (t ∈ Icc 0 p.base.P)) (v : Hy (V 3)) :
    ‖tap t v (b.clipped (Orbit.roll p.base.P j (b.Y x))) -
      tap t v (b.clipped (b.O x))‖ ≲ b.d.fee 170 := by
  let k : Hy (Orbit θ) := Orbit.roll p.base.P j (b.X x)
  have e : Ev (Orbit.roll p.base.P j (b.Y x) = b.O x + b.d.probe • k) := by
    filter_upwards [b.O_roll h j] with _ o
    change Orbit.roll _ _ (b.O x + b.d.probe • b.X x) = _
    rw [map_add, map_smul, o]
  have q := b.crop_zero far crop
  refine b.c.book.local_small b.a (b.O_halo h) ?_ ?_ ?_ ht v
  · filter_upwards [e,q] with _ e z
    rw [e]
    change (b.O x).rates + b.d.probe • k.rates = _
    rw [show k.rates = 0 from z.1, smul_zero, add_zero]
  · filter_upwards [e,q] with _ e z u hu
    refine (z.2 u hu).mono ?_
    rintro w ⟨f,s,r,y⟩
    rw [e]
    change k.force w = 0 at f
    change k.u w = 0 at s
    change k.q w = 0 at r
    change k.y w = 0 at y
    simp only [Orbit.force, Orbit.u, Orbit.q, Orbit.y, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, f, s, r, y, smul_zero, add_zero, and_self]
  · have q := (Cusp.tape_valid ..).evValid.smul
      (Budget.base.of_bound b.probe.bound) (b.crop_fee h far)
    simp only [one_mul] at q
    refine q.congr ?_
    filter_upwards [e] with _ e
    simp only [Orbit.tape, Orbit.drive_roll, Drive.tape_shift, e, map_add, map_smul,
      add_sub_cancel_left,k]

end Lap

namespace Trial

omit [Tracks] [Gear.Climate]
variable (x : Trial p) (w : Call) (l : Pulse) (d : Dial θ)

lemma height_nonneg (c : Check) (z : Point4) : 0 ≤ x.height w l d c z := by
  cases c <;> unfold height
  · exact (norm_nonneg _).trans (le_max_left ..)
  all_goals exact norm_nonneg _

lemma window_height {C : ℝ} (hC : 0 ≤ C) (hx : x.Smooth w l d C)
    (η : Tilt) (c : Check) (z : Point4)
    (hz : z ∈ d.window ×ˢ c.region p) :
    x.height w l d c z ≤ x.score w l d η * d.fee 170 := by
  have reg : IsCompact (c.region p) := by
    cases c
    · exact isCompact_rad_le _
    · exact Ha.isCompact_ke _
    · exact Ha.isCompact_ke _
  have m : IsCompact (d.window ×ˢ c.region p) := isCompact_Icc.prod reg
  have lip : LipschitzOnWith ⟨C,hC⟩ (x.height w l d c) (d.window ×ˢ c.region p) :=
    .of_dist_le_mul fun _ ha _ hb => hx _ _ _ ha.2 hb.2
  have h : x.height w l d c z ≤ x.peak w l d c :=
    le_csSup (m.image_of_continuousOn lip.continuousOn).bddAbove (mem_image_of_mem _ hz)
  apply le_trans (h.trans (le_ciSup (finite_range (x.peak w l d)).bddAbove _))
  rw [mul_comm, ← inv_mul_le_iff₀ (d.pos 170), ← d.neg]
  exact le_max_right ..

end Trial

namespace Lap

variable (b : Lap p)

def QuietWindow (x : Hy (Trial p)) : Prop :=
  Ev (∀ (c : Check) (z : Point4), z ∈ b.d.window ×ˢ c.region p →
    x.height b.w b.l b.d c z ≤ b.d.fee 170)

lemma quiet {x : Hy (Trial p)} (sm : Ev (b.score x ≤ 1))
    (lip : Ev (∃ C ≥ 0, x.Smooth b.w b.l b.d C)) :
    b.QuietWindow x := by
  filter_upwards [sm, lip] with _ e h c z hz
  obtain ⟨_,pos,h⟩ := h
  exact (Trial.window_height _ _ _ _ pos h b.η c z hz).trans
    (mul_le_of_le_one_left (b.d.pos _).le e)

include b in
lemma reduce_time (t : Hy ℝ) :
    ∃ (u : Hy ℝ) (j : Hy ℤ), Ev (u ∈ Icc 0 p.base.P ∧ u + j*p.base.P = t) := by
  suffices e : Ev (∃ (u : ℝ) (j : ℤ), u ∈ Icc 0 p.base.P ∧ u + j*p.base.P = t) from
    let ⟨u,h⟩ := ev_exists.mp e
    let ⟨j,w⟩ := ev_exists.mp h
    ⟨u,j,w⟩
  refine .of_forall ?_
  intro i
  obtain ⟨j,h⟩ := (existsUnique_sub_zsmul_mem_Ico b.c.P t 0).exists
  rw [zsmul_eq_mul, zero_add] at h
  exact ⟨_, j, Ico_subset_Icc_self h, sub_add_cancel ..⟩

variable {x : Hy (Trial p)}
variable [Ha.ClipAPI]

lemma window_I (h : b.hears x) (q : b.QuietWindow x)
    {t : Hy ℝ} (ht : Ev (t ∈ b.d.window))
    {v : Hy (V 3)} (hv : Ev (v ∈ Ha.ki)) :
    ‖tap t v (b.clipped (b.O x))‖ ≲ b.d.fee 170 ∧
    ‖tap t v (b.clipped (b.Y x))‖ ≲ b.d.fee 170 := by
  have e : Ev (‖tap t v (b.clipped (b.O x))‖ ≤ b.d.fee 170 ∧
      ‖tap t v (b.clipped (b.Y x))‖ ≤ b.d.fee 170) := by
    filter_upwards [ht, hv, q, b.height_both h] with _ a y z m
    exact max_le_iff.mp ((m (t,v) y).symm.trans_le (z .both _ ⟨a,y⟩))
  exact ⟨.of_le (.of_forall (norm_nonneg _)) (e.mono And.left),
    .of_le (.of_forall (norm_nonneg _)) (e.mono And.right)⟩

variable [Cusp.EmitAPI] [Cusp.FieldBoxAPI] [Cusp.LocatorAPI] [Cusp.PlaybackAPI] [Ha.PanelAPI]

omit [Ha.ClipAPI] in
lemma shift {z : Hy (Orbit θ)} (g : b.B.Halo z)
    {u t : Hy ℝ} {j : Hy ℤ} (e : Ev (u + j * p.base.P = t))
    (v : Hy (V 3)) :
    Ev (tap u v (b.clipped (Orbit.roll p.base.P j z)) = tap t v (b.clipped z)) := by
  filter_upwards [g.roll_signal b.c.firm, e] with _ s e
  rw [← e]
  exact congrArg (tap u v) (s b.a j)

lemma checks_O (h : b.hears x) (q : b.QuietWindow x) :
    Bank.Checks b.d (b.clipped (b.O x)) := by
  intro t v hv
  obtain ⟨u,j,e⟩ := b.reduce_time t
  have g := (b.window_I h q ((b.window.and e).mono fun r => r.1 r.2.1) hv).1
  refine g.congr ?_ (.of_forall rfl)
  filter_upwards [b.shift (b.O_halo h) (e.mono And.right) v, b.O_roll h j] with _ s r
  rw [← s, r]

/-- Chamber I test bound for the impulse-perturbed trial through
all times. Beyond the window, use quiet on the unperturbed trial.
The cropped impulse has disappeared locally except for its
tape contribution; move the tape budget to pay for the latter. -/
lemma checks_Y (h : b.hears x) (q : b.QuietWindow x)
    (crop : Ev (x.kick.Cropped b.d)) :
    Bank.Checks b.d (b.clipped (b.Y x)) := by
  intro t v hv
  by_cases ht : Ev (t ∈ b.d.window)
  · exact (b.window_I h q ht hv).2
  obtain ⟨u,j,e⟩ := b.reduce_time t
  refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((b.beyond h (b.far (ev_not.mpr ht) e) crop (e.mono And.left) v).add
      (b.checks_O h q u v hv))
  filter_upwards [b.shift (b.Y_halo h) (e.mono And.right) v] with _ s
  rw [s]
  exact norm_le_norm_sub_add ..

end Lap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker
