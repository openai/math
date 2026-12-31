module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Slab.Local
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiResidue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabWorkshopBoxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamLoom
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Slab

open scoped Names

open_stabilization_methods

/-!
# Eulerian estimates and completion of the linear slab theory

Hf. Continues `Local`. We first solve the IVP using **field** data.
Triangular regularity reaches the middle — isotropic — levels. We
can then fill slots and bound the cusp pair to the required order.
A second solve achieves **remainder** data (via the initial jet
argument). Everything on boxes. Then we go high with the
cusp-subtracted output, via the para machine. These two stages
are reflected in the structure of this file.

* `Act.ivp`, `Act.estimate`, `Sharp.sharp`: first stage.
* `Backdrop.transit`: the correction (`error`) to forcing upon
  switching from field to remainder.
* `Backdrop.desk`, `Backdrop.desk_box`: high estimate.
* `Backdrop.ice`: smooth perturbation of a power-decaying step.
  For the high estimate of this difference we use `Transit`
  (the high forcing estimate even for data at lower levels).

Most estimates are to a specified scale `c` at a specified budget.
For fixed (non-box) settings or fixed data we will often still
lift to boxes and budgets (using a singleton box `dot`), and
derive ordinary constants from base-budget estimates. Thus
this file suffices both for solution theory and all the needed
estimates on families, both ordinary prices and the more generous
budgets.

This file then passes from the estimates to qualifications for
spectral theory, ending with the proof of `Take.Loom`.
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Set Filter Branching.Ultra SmoothBranching.Ultra Branching.Ha SmoothBranching.Ha Branching.Ground SmoothBranching.Ground Branching.EAlg SmoothBranching.EAlg Phi
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise FastGround Cusp.Fast
sb_fix_matrix
open scoped SmoothBranching.Weyl.Fast

variable {θ : Turf}

local notation "Field" => Ground (Ten ℝ)

section Estimates
open scoped SmoothBranching.RealArith

/-! ## Profiles

Specify target levels `r` for the solution, `k` for slots. `r + 30` is
the required level for initial state. Allow `η` growth on tape.
-/

structure Band (θ : Turf) where
  r : ℕ
  k : ℕ
  η : ℝ
  lo : θ.S * 97 / 100 ≤ r
  hi : r ≤ θ.S
  slot : 2 ≤ k
  gap : k + Cusp.buffer θ ≤ r
  gain : η ≤ θ.gain
  reach : r + (30 : ℝ) ≤ Phi.reach θ η 10

@[upar_def] def Band.q (e : Band θ) : ℝ := e.r + 30

structure Window (B : Hy Box) (τ : HC (Take θ)) (fb : Bool) (a z : ℝ) : Prop where
  order : a < z
  start : Ev (B.At (τ.Start fb a))

structure Act [Cusp.Engine] (b : Budget) (B : Hy Box) (p : Hy Props)
    (τ : HC (Take θ)) (fb : Bool) (a z : ℝ) (e : Band θ) : Prop
    extends Stack b B p τ, Window B τ fb a z where
  small : Ev (B.dim ≤ 10)
  iso : τ.u ≲g[b, (Iso (e.r + 100) univ).box B] 1
  slot : τ.slots ≲g[b, (Gauge.ofNorm.cube e.k univ).box B] 1

structure Costs (b : Budget) (B : Hy Box) (τ : HC (Take θ))
    (T : Set ℝ) (e : Band θ) (d : HC Drive) (c : Hy ℝ) : Prop where
  force : d.force ≲g[b, (shopI.force e.q T).box B] c
  iso : d.force ≲g[b, (Iso (e.r + 100) T).box B] c
  rates : d.rates ≲g[b, Gauge.ofNorm.box B] c
  tape : PassTape b B τ e.η c d.tape

structure Clear [Cusp.Engine] (b : Budget) (B : Hy Box) (τ : HC (Take θ))
    (T : Set ℝ) (e : Band θ) (s : HC (Song θ)) (c : Hy ℝ) : Prop where
  pass : PassSong b B T τ e.η c s
  iso : s.u ≲g[b, (Iso e.r T).box B] c
  slot : s.slots ≲g[b, (Gauge.ofNorm.cube e.k T).box B] c

variable {b : Budget} {B : Hy Box} {p : Hy Props}
  {τ : HC (Take θ)} {fb : Bool} {a z : ℝ} {T : Set ℝ} {e : Band θ}
  {d : HC Drive} {c : Hy ℝ} {s : HC (Song θ)}

lemma Window.span (h : Window B τ fb a z) : Span (Icc a z) :=
  .Icc h.order

lemma Window.left (h : Window B τ fb a z) : a ∈ Icc a z :=
  left_mem_Icc.mpr h.order.le

lemma Band.twenty (e : Band θ) : (20 : ℝ) ≤ e.q := by
  unfold q
  rarith [Nat.cast_nonneg (α := ℝ) e.r]

/-! ## The Euler machine and its coefficients -/

namespace Act

variable [Cusp.Engine] (h : Act b B p τ fb a z e)
include h

lemma backend : Ev (B.At (Backend τ p)) :=
  filter_all _ => fun _ hi => ⟨(¡h.basic) hi, (¡h.ready) hi⟩

variable [CabinetAPI] [RegAPI]

lemma stock (hT : Span T) {q : ℝ} {i : ℕ}
    (hq : 8 ≤ q) (hq' : q + i ≤ e.r + 50) :
    Almanac.Stock b B p τ q i T := by
  refine h.cabinet.stock (.of_forall hT) hq ?_ ?_
  · upar at h.valid.tower [hq', e.hi]
  have ht := h.iso.box_iso_tri (k := e.r + 99) h.per
  have hx := ht.box_tri_j2x (j := e.r + 98) h.smooth (.of_forall .univ)
  refine (hx.box_tri_ws ?_ ?_).box_ws_mono (filter_all _ => subset_univ _)
  · upar at h.valid.tower [hq']
  · upar at h.valid.tower [hq, hq']

lemma plan : Machine.Planned b B (euler τ p fb) shopI e.q a z := by
  have st := h.stock .univ (q := e.q) (i := 0)
    (by upar at h.valid.tower) (by upar at h.valid.tower)
  have disc := st.real (by unfold Machine.threshold; upar at h.valid.tower [e.lo])
  cases fb with
  | false => exact h.planned_free disc (.of_forall h.order) (.const _)
  | true =>
    have aligned : Ev (B.At ((euler τ p true).Aligned a)) :=
      filter_all _ => fun _ hi => ((¡h.backend) hi).deck.align ((¡h.start) hi)
    exact h.planned_real disc (.of_forall h.order) aligned (.const _)

lemma sync_turns {q : ℝ} {i : ℕ}
    (hq : 8 ≤ q) (hq' : q + i ≤ e.r + 50) :
    Machine.SyncAt b B (euler τ p fb) shopI q (Icc a z) ∧
      Machine.Turns b B (euler τ p fb) shopI q i (Icc a z) := by
  have st := h.stock h.span hq hq'
  cases fb with
  | true => exact ⟨.inr st.sync, .inr ⟨st.sync, st.lc, st.sender⟩⟩
  | false =>
    have g := st.sync
    have sync : Machine.SyncActual b B (euler τ p false) shopI q (Icc a z) :=
      ⟨⟨g.st, g.damp, g.knobs⟩, g.actual, g.lc,
        Delay.sync_empty (filter_all _ => fun _ _ => rfl)⟩
    refine ⟨.inr sync, .inr ⟨sync, st.lc, fun j hj => ?_⟩⟩
    obtain ⟨i, hi⟩ := hj.exists
    exact (Nat.not_lt_zero _ (hi.vertex (Finset.empty_subset _))).elim

lemma sync : Machine.SyncAt b B (euler τ p fb) shopI (e.q - 1) (Icc a z) :=
  (h.sync_turns (i := 0) (by upar at h.valid.tower) (by upar at h.valid.tower)).1

lemma turns (i : ℕ) (hi : i ≤ e.r) :
    Machine.Turns b B (euler τ p fb) shopI (e.r + 20 - i - 2) i (Icc a z) :=
  (h.sync_turns (by upar at h.valid.tower [hi]) (by upar at h.valid.tower)).2

end Act

/-! ## Some shortcuts for box bounds -/

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {g g' : Gauge E} {x : HC E} {R : Hy ℝ → Hy ℝ → Prop}

lemma box_mono (hx : GBound R (g.box B) x c)
    (h : ∀ {y : E} {l}, g y l → g' y l) :
    GBound R (g'.box B) x c :=
  hx.map (.of_forall (fun _ hg f hf => h (hg f hf)))

lemma at_mem (hx : GBound R (g.box B) x c) :
    Ev (B.At (g.mem x)) := by
  filter_upwards [hx.mem] with _ h _ hi
  obtain ⟨l, hl⟩ := h
  exact ⟨l, Gauge.box_at hl hi⟩

end

variable {j : ℝ} {x : HC (State θ)}

lemma st_prod [Cusp.Engine] [Tracks] [LawAPI] :
    stGauge θ j = (shopI.state j 0).prod Gauge.ofNorm :=
  Gauge.ext fun _ _ => LawAPI.st_iff

lemma st_box [Cusp.Engine] [Tracks] [LawAPI] :
    (x ≲g[b, (stGauge θ j).box B] c) ↔
      x.pair ≲g[b, (shopI.state j 0).box B] c ∧
      x.slots ≲g[b, Gauge.ofNorm.box B] c := by
  rw [st_prod]
  exact Shop.state_valid.evValid.box_prod_iff Gauge.ofNorm_valid.evValid

lemma box_st_down [Tracks] [Branching.Stab.StateAPI]
    (hx : x ≲g[b, (stGauge θ j).box B] c) {j' : ℝ} (hle : j' ≤ j) :
    x ≲g[b, (stGauge θ j').box B] c :=
  box_mono hx (fun h => st_down h hle)

variable {u : HC Field}

lemma state_box (hu : u ≲g[b, (Wave j T).box B] c) {t : Hy ℝ} (ht : Ev (t ∈ T))
    (hf : Ev (B.At (shopI.FitsOn T u))) :
    u.pair t ≲g[b, (shopI.state j 0).box B] c := by
  apply (hu.box_wave_pair ht).map
  filter_upwards [ht, hf] with _ ht hf l hl
  have hm : ((shopI.state j 0).box B).mem (u.pair t) :=
    Shop.state_valid.box_mem_iff.mpr fun _ hi =>
      ⟨l, hf hi _ ht, Gauge.box_at hl hi⟩
  obtain ⟨_, he⟩ := hm
  exact fun f hg => ⟨(he f hg).1, hl f hg⟩

lemma phase_box {y : HC (Phase (Ten ℝ))}
    (hy : y ≲g[b, (shopI.state j 0).box B] c) :
    y ≲g[b, (Phase.gauge j).box B] c :=
  box_mono hy (fun h => h.2)

lemma Window.stage (h : Window B τ fb a z) : Ev (B.At (τ.StageOn fb (Icc a z))) :=
  filter_all _ => fun _ hi _ => .inr ⟨a, z, rfl, (¡h.start) hi⟩

namespace Costs

variable (hd : Costs b B τ T e d c)
include hd

lemma forceMem : Ev (B.At ((shopI.force 20 T).mem d.force)) :=
  filter_all _ => fun _ hi => Shop.force_mem_of_le ((¡(at_mem hd.force)) hi) e.twenty

lemma per : Ev (B.At (d.force.Per T)) := by
  filter_upwards [hd.forceMem] with _ h _ hi
  obtain ⟨_, hf⟩ := h hi
  exact WS_per hf.ws

lemma spool : Ev (B.At (τ.Spool d.tape)) := by
  obtain ⟨P, R, hP, hR, ht⟩ := hd.tape.bound
  filter_upwards [hP, at_mem ht] with _ hP ht _ hi
  obtain ⟨l, hl⟩ := ht hi
  refine ⟨R, hR, l, ?_⟩
  rw [hP hi]
  exact Cusp.tape_mono hl hR le_rfl e.gain

end Costs

section

variable [Cusp.Engine]

/-! ## Solving for the field -/

namespace Act

variable [CabinetAPI] [RegAPI] [BoxAPI]
  (h : Act b B p τ fb a z e)
include h

/-- From `Sol 20` with estimates for initial field data and force,
get isotropic bounds. First obtain the pair estimate with loss
only in box dimension (here we have 10 axes to spend); then
bootstrap time regularity. -/
lemma boot (hd : Costs b B τ (Icc a z) e d c)
    (hu : Ev (B.At ((euler τ p fb).Sol shopI 20 (Icc a z) d.force u)))
    (hx : u.pair a ≲g[b, (Phase.gauge e.q).box B] c) :
    u ≲g[b, (Iso e.r (Icc a z)).box B] c := by
  have hw : u ≲g[b, (Wave (e.r + 20) (Icc a z)).box B] c := by
    refine h.plan.ivp h.sync ?_ ?_ ?_ h.small hu hx hd.force
    · exact filter_all _ => fun _ _ => .inl (le_add_of_nonneg_right zero_le_one)
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · upar at h.valid.tower
  have hf := hd.iso.box_iso_tri (k := e.r + 99) hd.per
  have ht := BoxAPI.boot h.turns h.plan.fleet le_rfl (.of_forall h.span) h.small hu hw
    (hf.box_tri_of_le (by upar at h.valid.tower) (Nat.le_add_right ..))
  exact (ht.box_tri_of_le (by upar at h.valid.tower) (Nat.le_add_right ..)).box_tri_iso

end Act

omit [Cusp.Engine] in
lemma choose_vertex {E : Type} [Nonempty E] {P : HC (E → Prop)}
    (h : Ev (B.At (∃ y : E, P y))) :
    ∃ y : HC E, Ev (B.At (P y)) :=
  ⟨Classical.epsilon P, filter_all _ => fun _ hi => Classical.epsilon_spec ((¡h) hi)⟩

section

variable [CabinetAPI] [RunAPI] [RegAPI] [He.DampAPI] [DelayAPI] [Cusp.FlowAPI]

/-- At a vertex with `Sol 20` and sufficient isotropic regularity,
upgrade `Class` (changing the field off the slab if necessary)
and fill slots to get a flow. -/
lemma Backend.fill {τ : Take θ} {p : Props} {d : Drive}
    {x : State θ} {u : Field}
    (b : Backend τ p) (hT : Span T) (hg : τ.StageOn fb T) (ha : a ∈ T)
    (hu : (euler τ p fb).Sol shopI 20 T d.force u)
    (hf : (shopI.force 20 T).mem d.force)
    (he : u.pair a = x.pair)
    (hi : (Iso (θ.xt / 100 + 1) T).mem u) :
    ∃ y : Body θ, τ.TuneOn fb T (.mk d y) ∧ rawData a (.mk d y) = x := by
  obtain ⟨_, hi⟩ := hi
  obtain ⟨v, hvu, hc⟩ := Iso_class_rep hi hT
  have hv : v.Class 2 T := hc.of_le (le_trans (by decide) (room b.basic.valid))
  have pair (t) (ht : t ∈ T) :=
    (toOne hv).pair_congr (toOne hu.smooth) hT hvu ht
  have sol : (euler τ p fb).Sol shopI 20 T d.force v := by
    refine ⟨?_, ?_, hv, ?_⟩
    · obtain ⟨_, hw⟩ := hu.wave
      exact ⟨_, Wave_congr hw hT (toOne hv) hvu.symm⟩
    · intro t ht
      change shopI.Fits t (v.pair t).1 ∧ shopI.Fits t (v.pair t).2
      rw [pair t ht]
      exact hu.fits t ht
    · have hop := b.deck.ready.op_congr (b.deck.window hg) hv hu.smooth
        (hv.j2_congr hu.smooth hT hvu)
      intro t ht
      rw [hop ht]
      exact hu.eqn t ht
  obtain ⟨q, hq, hv, -⟩ := fill_slots (s := .mk d (.mk v 0)) b.basic hT hc ha x.slots
  obtain ⟨_, hf⟩ := hf
  refine ⟨.mk v q, b.of_sol hg hT hv sol ?_, State.ext ?_ hq⟩
  · exact fun _ ht => (WS_apply hf.ws ht).continuous
  · exact (hv.raw_pair b.basic ha).trans ((pair a ha).trans he)

/-- Solve for specified raw data (field and slots, without first
subtracting a cusp). -/
lemma Act.raw_ivp [Tracks] [LawAPI] [BoxAPI] (h : Act b B p τ fb a z e)
    (hd : Costs b B τ (Icc a z) e d c)
    (hx : x ≲g[b, (stGauge θ e.q).box B] c) :
    ∃ y : HC (Body θ), Ev (B.At (τ.TuneOn fb (Icc a z) (.mk d y) ∧ rawData a (.mk d y) = x)) := by
  have hy := (st_box.mp hx).1
  let u : HC Field := (euler τ p fb).solve shopI a z (x.pair, d.force)
  have hu : Ev (B.At ((euler τ p fb).Sol shopI 20 (Icc a z) d.force u ∧
      u.pair a = x.pair)) := by
    filter_upwards [h.plan.ready, h.plan.aligned, at_mem hy, hd.forceMem] with
      _ hl ha hy hf _ hi
    exact (hl hi).solve h.order (ha hi) (Shop.state_mem_of_le (hy hi) e.twenty) (hf hi)
  have hi := h.boot (u := u) hd (filter_all _ => fun _ k => ((¡hu) k).1)
    ((phase_box hy).box_congr (filter_all _ => fun _ k => ((¡hu) k).2.symm))
  have hlo : θ.xt / 100 + 1 ≤ e.r := by
    unfold Turf.xt
    upar at h.valid.tower [e.lo]
  refine choose_vertex (P := fun y => τ.TuneOn fb (Icc a z) (.mk d y) ∧ rawData a (.mk d y) = x) ?_
  filter_upwards [h.backend, h.stage, hu, hd.forceMem, at_mem (hi.box_iso_of_le hlo)] with
    _ be hg hu hf hi _ k
  exact (be k).fill h.span (hg k) h.left (hu k).1 (hf k) (hu k).2 (hi k)

end

/-! ## Estimating slots -/

omit [Cusp.Engine] in
lemma box_low [RegAPI] {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] (hv : θ.Valid)
    (hu : GBound R ((Iso (θ.S * 97 / 100) T).box B) u c)
    (hp : Ev (B.At (u.Per T))) :
    GBound R ((Low θ θ.xlo T).box B) u c := by
  have le : (θ.xlo + θ.xt) + 1 ≤ θ.S * 97 / 100 := by
    unfold Turf.xlo Turf.xt
    upar at hv.tower
  refine ((hu.box_iso_of_le le).box_iso_tri hp).box_tri_ws ?_ (Nat.le_add_left ..)
  rw [Nat.cast_add, add_sub_cancel_right]

namespace Act

variable (h : Act b B p τ fb a z e)
include h

lemma focused : Cusp.Focused B T τ.tip := by
  obtain ⟨_, -, sl⟩ := h.seat.sleeve
  obtain ⟨K, hk, hf, g⟩ := sl.focused
  exact ⟨K, hk, hf, filter_all _ => fun _ hi t _ => (¡g) hi t (mem_univ _)⟩

lemma settings :
    τ.tip.s ≲g[b, (Iso (2 * θ.S) univ).box B] 1 := by
  have hw : τ.setup.wires 0 ≲g[(Iso (2 * θ.S) univ).box B] 1 :=
    h.wires.map (filter_all _ => fun _ hg => Gauge.box_map hg (LinearMap.proj 0)
      (fun _ hz => hz.2 0))
  exact (hw.box_iso_clm (.fst ..)).mono b.base_le

lemma sized : Cusp.Sized b B T (e.k + Cusp.buffer θ) e.k τ.tip 1 := by
  refine Cusp.Sized.mono ⟨⟨h.seat.rates, h.settings.box_iso_of_le ?_,
    h.iso.box_iso_of_le ?_⟩, h.slot⟩ (subset_univ _)
  · exact e.gap.trans (e.hi.trans (by omega))
  · exact e.gap.trans (Nat.le_add_right ..)

lemma clear [RegAPI] [Cusp.SolveBoxAPI]
    (hs : Ev (B.At (τ.TuneOn fb (Icc a z) s)))
    (hd : Costs b B τ (Icc a z) e s.drive c)
    (hu : s.u ≲g[b, (Iso e.r (Icc a z)).box B] c)
    (hx : s.slots a ≲g[b, Gauge.ofNorm.box B] c) :
    Clear b B τ (Icc a z) e s c := by
  have hc : Ev (B.At (s.tip.Class (Cusp.buffer θ) (Icc a z))) :=
    filter_all _ => fun _ i => ⟨.zero, ((¡hs) i).smooth.of_le (buffer_le h.valid)⟩
  have load : Cusp.Load b B (Icc a z) (e.k + Cusp.buffer θ) s.tip c :=
    ⟨hd.rates, (Iso_evValid.box _).zero, hu.box_iso_of_le e.gap⟩
  have law : Ev (B.At (τ.tip.DLaw s.tip (Icc a z))) :=
    filter_all _ => fun _ i => ((¡hs) i).law
  have slot := Cusp.SolveBoxAPI.linear h.valid h.dim h.span isCompact_Icc h.focused
    (filter_all _ => fun _ i => ((¡h.basic) i).reg.base.mono (subset_univ _))
    h.sized (filter_all _ => fun _ i t _ =>
      (((¡h.basic) i).slots t (mem_univ _)).continuousAt.continuousWithinAt)
    hc load law (.of_forall h.left) hx
  have slot' : s.slots ≲g[b, (Gauge.ofNorm.cube e.k (Icc a z)).box B] c :=
    box_mono slot (fun h => Gauge.cube_of_le h (Nat.le_succ _))
  refine ⟨⟨hd.tape, ?_, box_mono slot' (fun h => Gauge.cube_of_le h e.slot),
    hd.rates, box_low h.valid (hu.box_iso_of_le e.lo) ?_, law⟩, hu, slot'⟩
  · exact filter_all _ => fun _ i => ⟨(¡hc) i, ((¡hs) i).per, ((¡hs) i).slots⟩
  · exact filter_all _ => fun _ i => ((¡hs) i).per

section

variable [CabinetAPI] [RunAPI] [RegAPI] [He.DampAPI] [DelayAPI]

lemma to_sol (hs : Ev (B.At (τ.TuneOn fb (Icc a z) s)))
    (hd : Costs b B τ (Icc a z) e s.drive c) :
    Ev (B.At ((euler τ p fb).Sol shopI 20 (Icc a z) s.force s.u)) :=
  filter_all _ => fun _ i => ((¡h.backend) i).to_sol ((¡h.stage) i)
    h.span isCompact_Icc ((¡hs) i) ((¡hd.per) i)

/-- If raw data are controlled then so is the solution, through
the required levels for `ResidueAPI`. -/
lemma raw_clear [Tracks] [LawAPI] [Cusp.SolveBoxAPI] [BoxAPI]
    (hs : Ev (B.At (τ.TuneOn fb (Icc a z) s)))
    (hd : Costs b B τ (Icc a z) e s.drive c)
    (hx : rawData a s ≲g[b, (stGauge θ e.q).box B] c) :
    Clear b B τ (Icc a z) e s c := by
  obtain ⟨hy, hq⟩ := st_box.mp hx
  refine h.clear hs hd (h.boot hd (h.to_sol hs hd) ((phase_box hy).box_congr ?_)) hq
  exact filter_all _ => fun _ i => ((¡hs) i).voiced.raw_pair ((¡h.basic) i) h.left

end

/-! ## From field to remainder data -/

variable [ResidueAPI]

lemma shine (hc : Clear b B τ (Icc a z) e s c) :
    Shine θ b B (Icc a z) e.η c (τ.dcusp s) :=
  ResidueAPI.dshine h.toStack (.slab h.order) hc.pass

lemma dcusp (hc : Clear b B τ (Icc a z) e s c) :
    τ.dcusp s ≲g[b, (Wave e.q (Icc a z)).box B] c :=
  ((h.shine hc).level 10 h.small).box_wave_of_le (.of_forall e.reach)

variable [Tracks] [LawAPI] [Cusp.EmitAPI]

/-- The correction of initial data is controlled without having
had to solve for remainder data yet. -/
lemma drift_bound (hs : Ev (B.At (τ.TuneOn fb (Icc a z) s)))
    (hc : Clear b B τ (Icc a z) e s c) :
    drift τ a s ≲g[b, (stGauge θ e.q).box B] c := by
  refine st_box.mpr ⟨?_, (Gauge.ofNorm_valid.evValid.box B).zero⟩
  refine (state_box (h.dcusp hc) (.of_forall h.left) ?_).box_congr ?_
  · exact filter_all _ => fun _ i => ((¡(h.shine hc).regular) i).2.2
  · exact filter_all _ => fun _ i =>
      (((¡hs) i).voiced.drift_pair ((¡h.basic) i) h.left).symm

variable [CabinetAPI] [RunAPI] [RegAPI] [He.DampAPI] [DelayAPI] [Cusp.FlowAPI]
  [BoxAPI] [Branching.Stab.StateAPI] [Cusp.SolveBoxAPI] [Cusp.LocatorAPI]

/-- Determine the initial field data that will achieve the desired
slice, by solving once for slice data read as field data. -/
lemma corrected (hd : Costs b B τ (Icc a z) e d c)
    (hx : x ≲g[b, (stGauge θ e.q).box B] c) :
    ∃ x' : HC (State θ), x' ≲g[b, (stGauge θ e.q).box B] c ∧
      Ev (B.At (∀ s : Song θ, s.drive = d → τ.TuneOn fb (Icc a z) s →
        (τ.slice a s = x ↔ rawData a s = x'))) := by
  obtain ⟨y, hy⟩ := h.raw_ivp hd hx
  let s₀ : HC (Song θ) := .mk d y
  have hs : Ev (B.At (τ.TuneOn fb (Icc a z) s₀)) :=
    filter_all _ => fun _ i => ((¡hy) i).1
  have hc := h.raw_clear hs hd (hx.box_congr (filter_all _ => fun _ i => ((¡hy) i).2.symm))
  refine ⟨x + drift τ a s₀, (st_valid.evValid.box B).add hx (h.drift_bound hs hc), ?_⟩
  filter_upwards [h.backend, h.start, hy] with _ be ha hy _ i s ed ht
  rw [← (hy i).2]
  exact (be i).correct h.order (ha i) ht (hy i).1 ed

lemma ivp (hd : Costs b B τ (Icc a z) e d c)
    (hx : x ≲g[b, (stGauge θ e.q).box B] c) :
    ∃ s : HC (Song θ), Ev (B.At (τ.FlowOn fb (Icc a z) s ∧ s.drive = d ∧ τ.slice a s = x)) := by
  obtain ⟨x', hx', g⟩ := h.corrected hd hx
  obtain ⟨y, hy⟩ := h.raw_ivp hd hx'
  refine ⟨.mk d y, ?_⟩
  filter_upwards [hy, g, h.basic, h.stage] with _ hy g hb hg _ i
  exact ⟨(hy i).1.flow (hb i) (hg i), rfl, (g i _ rfl (hy i).1).mpr (hy i).2⟩

lemma estimate (hs : Ev (B.At (τ.TuneOn fb (Icc a z) s)))
    (hd : Costs b B τ (Icc a z) e s.drive c)
    (hx : τ.slice a s ≲g[b, (stGauge θ e.q).box B] c) :
    Clear b B τ (Icc a z) e s c := by
  obtain ⟨x', hx', g⟩ := h.corrected hd hx
  refine h.raw_clear hs hd (hx'.box_congr ?_)
  filter_upwards [g, hs] with _ g hs _ i
  exact ((g i s rfl (hs i)).mp rfl).symm

end Act

end

lemma force_of_pair [RegAPI] {f : Field} {l : ℝ} {m : ℕ} (ht : Span T) (hm : 1 ≤ m)
    (hw : WS (j - 1) 0 T f l) (hi : Iso m T f l) :
    shopI.force j T f l := by
  obtain ⟨v, he, hc⟩ := Iso_class_rep (k := 0) (Iso_of_le hi hm) ht
  have cv : ContinuousOn v T := continuousOn_pi.mpr fun x _ hs =>
    (hc.time hs x).continuousAt.continuousWithinAt
  exact ⟨fun _ _ _ h => False.elim h, cv.congr he.symm, hw⟩

lemma κ_le [Cusp.Engine] {τ : Take θ} (h : τ.Basic) :
    τ.rates.κ ≤ ((θ.S : ℝ) - 1)⁻¹ := by
  have hb : Cusp.Bright θ τ.rates := h.reg.bright
  have hn := (abs_lt.mp hb.near).1
  unfold Frame.Rates.s at hn
  rw [← inv_inv τ.rates.κ]
  exact inv_anti₀ (by upar at h.valid.tower) (by upar at h.valid.tower [hn])

abbrev dot : Box := Box.unit ∅

lemma at_const {P : Hy Prop} : Ev (B.At P) ↔ Ev P :=
  ⟨fun h => filter_all _ => (¡h).vertex (Finset.empty_subset _),
   fun h => filter_all _ => fun _ _ => ¡h⟩

lemma dim_zero : dot.dim = 0 := rfl

lemma dim_small : Ev (dot.dim ≤ 10) := .of_forall (by intro; rw [dim_zero]; decide)

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

lemma boxed {g : Gauge E} {w : Hy E}
    (hg : g.Valid) (hw : Ev (g w c)) :
    w ≲g[b, g.box B] c :=
  (GBound.of_ball hw).const_box hg.evValid B

lemma uniform {ι : Type} [Nonempty ι] {g : Hy (Gauge E)}
    (b : Budget) (hg : EvValid g) (P : Hy (ι → Prop)) (w : Hy (ι → E)) (l : ι → ℝ)
    (hp : Ev (∀ i, P i → 0 ≤ l i))
    (h : ∀ i : Hy ι, Ev (P i) → w i ≲g[b, g] l i) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (0 ≤ M ∧ ∀ i, P i → g (w i) (M * l i)) := by
  obtain ⟨M, hm, hm₀, est⟩ := hg.uniform P w l h
  refine ⟨M, hm, ?_⟩
  filter_upwards [hm₀, est, hp] with _ hm est hp
  exact ⟨hm.le, fun i hi => by simpa only [abs_of_nonneg (hp i hi)] using est i hi⟩

end

/-! ## Sharp single-vertex Euler estimates -/

variable {k : ℕ} {P R : ℝ}

namespace Sharp

@[upar_def] def target (θ : Turf) (k : ℕ) := θ.S - 400 - k

@[upar_def] def rate (θ : Turf) (k : ℕ) : ℝ := ((k : ℝ) + 2) / θ.S

def band (hv : θ.Valid) (hk : k ≤ θ.B) : Band θ where
  r := target θ k
  k := θ.pitch
  η := rate θ k
  lo := by upar at hv.tower [hk]
  hi := by unfold target; omega
  slot := by unfold Turf.pitch Turf.sound Turf.cash; upar at hv.tower
  gap := by
    unfold Turf.pitch Turf.sound Turf.cash Cusp.buffer Cusp.N
    upar at hv.tower [hk]
  gain := by unfold Turf.gain; upar at hv.tower [hk]
  reach := by unfold reach; upar at hv.tower [hk]

variable [Cusp.Engine]

lemma rate_allowed {τ : Take θ} (h : τ.Basic) (hk : k ≤ θ.B) :
    ((max k 1 : ℕ) : ℝ) * τ.rates.κ ≤ rate θ k := by
  refine (mul_le_mul_of_nonneg_left (κ_le h) (Nat.cast_nonneg (max k 1))).trans ?_
  have le : max k 1 ≤ k + 1 := by omega
  upar at h.valid.tower [hk, le]

lemma make_act {σ : Hy (Take θ)}
    (h : Stack b dot p σ)
    (hu : σ.u ≲g[b, Iso (θ.S - 100) univ] 1)
    (hq : σ.slots ≲g[b, Gauge.ofNorm.cube θ.pitch univ] 1)
    (hk : k ≤ θ.B) (haz : a < z) (ha : Ev (σ.Start true a)) :
    Act b dot p σ true a z (band h.valid hk) := by
  refine ⟨h, ⟨haz, at_const.mpr ha⟩, dim_small,
    (hu.const_box Iso_evValid _).box_iso_of_le ?_,
    hq.const_box (Gauge.ofNorm_valid.cube ..).evValid _⟩
  change target θ k + 100 ≤ _
  upar at h.valid.tower [hk]

variable [Tracks]

/-- Internal problem to which we'll apply uniformization. -/
structure Test (e : Band θ) (P R : ℝ) (τ : Take θ) (a z : ℝ)
    (s : Song θ) (l : ℝ) : Prop where
  tune : τ.TuneOn true (Icc a z) s
  force : shopI.force e.q (Icc a z) s.force l
  iso : Iso (e.r + 100) (Icc a z) s.force l
  rates : ‖s.rates‖ ≤ l
  tape : Cusp.tape θ P e.η R s.tape l
  state : stGauge θ e.q (τ.slice a s) l

end Sharp

def Band.body (e : Band θ) (T : Set ℝ) : Gauge (Body θ) :=
  (Iso e.r T).prod (Gauge.ofNorm.cube e.k T)

lemma body_valid : (e.body T).Valid :=
  Iso_valid.prod (Gauge.ofNorm_valid.cube ..)

variable [Cusp.Engine]

lemma Clear.output (h : Clear b B τ T e s c) :
    s.body ≲g[b, (e.body T).box B] c :=
  (Iso_evValid.box_prod_iff (Gauge.ofNorm_valid.cube ..).evValid).mpr ⟨h.iso, h.slot⟩

namespace Sharp

variable [Tracks] [LawAPI] [Branching.Stab.StateAPI] [RegAPI]

lemma sharpen {τ : Take θ}
    (h : τ.Basic) (hg : τ.StageOn true (Icc a z)) (ht : Span (Icc a z)) (hP : τ.P = P)
    (hk : k ≤ θ.B) (hR : 0 < R)
    {M : ℝ} (hm : 0 ≤ M)
    (est : ∀ s l, Test (band h.valid hk) P R τ a z s l →
      (band h.valid hk).body (Icc a z) s.body (M * l)) :
    τ.SharpEuler a z k R M where
  nonneg := hm
  bound hs hx hp hr hf hi := by
    have le : (band h.valid hk).q ≤ θ.mid := by
      change (target θ k : ℝ) + 30 ≤ _
      unfold Turf.mid
      upar at h.valid.tower [hk]
    have lo : target θ k + 100 ≤ θ.S - 200 - k := by upar at h.valid.tower [hk]
    refine est _ _ ⟨hs.tune h hg, Shop.force_of_le (force_of_pair ht ?_ hf hi) le,
      Iso_of_le hi lo, hr, ?_, st_down hx le⟩
    · omega
    · rw [← hP]
      exact Cusp.tape_mono hp hR le_rfl (rate_allowed h hk)

variable [CabinetAPI] [RunAPI] [He.DampAPI] [DelayAPI] [Cusp.FlowAPI]
  [BoxAPI] [Cusp.SolveBoxAPI] [Cusp.LocatorAPI]
  [Cusp.EmitAPI] [ResidueAPI]

lemma estimate {σ : Hy (Take θ)} {s : Hy (Song θ)}
    (h : Act b dot p σ true a z e)
    (hrange : e.η ∈ Icc (0 : ℝ) (100000 * θ.B / θ.S))
    (hP : Ev (σ.P = P)) (hR : 0 < R) (g : Ev (Test e P R σ a z s c)) :
    s.body ≲g[b, e.body (Icc a z)] c := by
  have hd : Costs b dot σ (Icc a z) e s.drive c :=
    ⟨boxed Shop.force_valid (g.mono fun g => g.force),
      boxed Iso_valid (g.mono fun g => g.iso),
      boxed Gauge.ofNorm_valid (g.mono fun g => g.rates),
      hrange, P, R, at_const.mpr hP, hR, boxed (Cusp.tape_valid ..) (g.mono fun g => g.tape)⟩
  have hc := h.estimate (s := s) (at_const.mpr (g.mono fun g => g.tune)) hd
    (boxed st_valid (g.mono fun g => g.state))
  exact hc.output.of_const_box

lemma sharp {σ : Hy (Take θ)} (h : Stack b dot p σ)
    (hu : σ.u ≲g[b, Iso (θ.S - 100) univ] 1)
    (hq : σ.slots ≲g[b, Gauge.ofNorm.cube θ.pitch univ] 1)
    (hk : k ≤ θ.B) (hR : 0 < R) (haz : a < z) (ha : Ev (σ.Start true a)) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (σ.SharpEuler a z k R M) := by
  have act := make_act h hu hq hk haz ha
  obtain ⟨P, -, hP⟩ := h.period
  have hp := at_const.mp hP
  have range : rate θ k ∈ Icc (0 : ℝ) (100000 * θ.B / θ.S) := by
    constructor <;> upar at h.valid.tower [hk]
  obtain ⟨M, hm, hg⟩ := uniform b body_valid.evValid
    (fun i : Song θ × ℝ => Test (band h.valid hk) P R σ a z i.1 i.2)
    (fun i => i.1.body) Prod.snd
    (filter_all _ => fun _ g => st_valid.nonneg g.state)
    (fun _ g => estimate act range hp hR g)
  refine ⟨M, hm, ?_⟩
  filter_upwards [hg, at_const.mp h.basic, at_const.mp act.stage, hp] with _ est hb hs hp
  exact sharpen hb hs act.span hp hk hR est.1 (fun s l => est.2 (s, l))

end Sharp

/-! ## High spatial estimate

For remainder data (`slice`). We account for derivative loss with
respect to the **number of axes** only. In particular, no loss at
an individual vertex. We also need the high regularity of the para
source itself (see `Transit`): when detaching a smooth term one can
propagate it at the high level.

`N` is an upper level to qualify to (typically roof, or attic with
stronger hypotheses). `j` is the level for the input/output data.
-/

variable {N : ℕ}

structure Backdrop (b : Budget) (B : Hy Box) (p : Hy Props) (τ : HC (Take θ))
    (P : ℝ) (N : ℕ) : Prop extends Stack b B p τ where
  lo : θ.roof ≤ N
  hi : N ≤ θ.attic
  small : Ev (B.dim ≤ 10)
  fixed : Ev (B.At (τ.P = P))
  iso : τ.u ≲g[b, (Iso θ.sound univ).box B] 1
  slot : τ.slots ≲g[b, (Gauge.ofNorm.cube θ.pitch univ).box B] 1
  wave : τ.rem ≲g[b, (Wave (N + 20) univ).box B] 1

def coarse (hv : θ.Valid) : Band θ where
  r := θ.S * 97 / 100
  k := θ.S * 96 / 100
  η := θ.gain
  lo := le_rfl
  hi := by omega
  slot := by upar at hv.tower
  gap := by unfold Cusp.buffer Cusp.N; upar at hv.tower
  gain := le_rfl
  reach := by unfold reach Turf.gain; upar at hv.tower

def error (τ : Take θ) (p : Props) (fb : Bool) (s : Song θ) : Field :=
  (τ.mach p).op (τ.drem s) - τ.clinF p fb s.u

/-- First-stage output: before high propagation of remainder data. -/
structure Transit (b : Budget) (B : Hy Box) (p : Hy Props)
    (τ : HC (Take θ)) (fb : Bool) (T : Set ℝ) (N : ℕ)
    (s : HC (Song θ)) (c : Hy ℝ) : Prop where
  body : s.body ≲g[b, (Body.volume θ T).box B] c
  para : Ev (B.At ((τ.mach p).Sol shopI 20 T (error τ p fb s + s.force) (τ.drem s)))
  high : error τ p fb s ≲g[b, (shopI.force N T).box B] c

namespace Transit

variable [Tracks] [LawAPI] (g : Transit b B p τ fb T N s c)
  {t : Hy ℝ} (ht : Ev (t ∈ T))
include g ht

lemma pair :
    Ev (B.At ((τ.drem s).pair t = (τ.slice t s).pair)) :=
  filter_all _ => fun _ i => (LawAPI.slice_pair (toOne ((¡g.para) i).smooth) ¡ht).symm

lemma slot :
    (τ.slice t s).slots ≲g[b, Gauge.ofNorm.box B] c := by
  suffices s.slots t ≲g[b, Gauge.ofNorm.box B] c from
    this.box_congr (filter_all _ => fun _ _ => (τ.slice_slots t s).symm)
  apply g.body.map
  filter_upwards [ht] with _ ht _ hb
  exact Gauge.box_map hb ((LinearMap.proj t).comp Body.slots) (fun _ h => Gauge.cube_apply h.2 ht)

lemma slice (hw : τ.drem s ≲g[b, (Wave j T).box B] c) :
    τ.slice t s ≲g[b, (stGauge θ j).box B] c := by
  refine st_box.mpr ⟨(state_box hw ht ?_).box_congr (g.pair ht), g.slot ht⟩
  exact filter_all _ => fun _ i => ((¡g.para) i).fits

end Transit

lemma Backend.para_sol [Tracks] [LawAPI] [Cusp.EmitAPI] [CabinetAPI] [RunAPI]
    {τ : Take θ} {p : Props} {s : Song θ} (b : Backend τ p)
    (hg : τ.StageOn fb T) (hT : Span T)
    (hs : τ.TuneOn fb T s) (hp : τ.Spool s.tape)
    (hu : (euler τ p fb).Sol shopI 20 T s.force s.u)
    (hw : (Wave 20 T).mem (τ.dcusp s)) :
    (τ.mach p).Sol shopI 20 T (error τ p fb s + s.force) (τ.drem s) := by
  refine ⟨Wave_valid.sub_mem hu.wave hw, LawAPI.drem_fits b.basic hs hp hT,
    hs.voiced.rem_two b.basic, ?_⟩
  intro t ht y hy
  change _ = _ - τ.clinF p fb s.u t y + s.force t y
  rw [b.clip_op hg hu.smooth ht, hu.eqn t ht hy, sub_add_cancel]

namespace Backdrop

variable (h : Backdrop b B p τ P N)
include h

lemma one : 1 ≤ P := by
  obtain ⟨_, hb, hp⟩ := (h.basic.and h.fixed).exists
  rw [← hp.vertex (Finset.empty_subset _)]
  exact (hb.vertex (Finset.empty_subset _)).one

lemma bottom : θ.Level N θ.bottom := by
  refine ⟨le_rfl, ?_⟩
  upar at h.valid.tower [h.lo]

lemma low_le (hj : θ.Level N j) : (coarse h.valid).q ≤ j := by
  change ↑(θ.S * 97 / 100 : ℕ) + (30 : ℝ) ≤ j
  upar at h.valid.tower [hj.1]

variable (w : Window B τ fb a z)
include w

lemma act : Act b B p τ fb a z (coarse h.valid) := by
  have le : θ.S * 96 / 100 ≤ θ.pitch := by
    unfold Turf.pitch Turf.sound Turf.cash
    upar at h.valid.tower
  refine ⟨h.toStack, w, h.small, h.iso.box_iso_of_le ?_,
    box_mono h.slot (fun h => Gauge.cube_of_le h le)⟩
  change θ.S * 97 / 100 + 100 ≤ θ.sound
  unfold Turf.sound
  upar at h.valid.tower

lemma listens (hf : fb = true) : Ev (B.At (Listens τ.setup.span (Icc a z))) := by
  filter_upwards [h.basic, w.start] with _ hb ha _ i
  obtain ⟨m, he⟩ := ha i hf
  rw [he]
  exact Listens.Icc (hb i).studio.periodic.setup.span_pos m z

lemma propagate [CabinetAPI] [BoxAPI] {n : ℕ} (hn : Ev (B.dim ≤ n)) {j' : ℝ}
    (hj : j' + n ≤ j) (hj' : 20 ≤ j') {f u : HC Field}
    (hu : Ev (B.At ((τ.mach p).Sol shopI 20 (Icc a z) f u)))
    (hf : f ≲g[b, (shopI.force j (Icc a z)).box B] c)
    (hx : u.pair a ≲g[b, (Phase.gauge j).box B] c) :
    u ≲g[b, (Wave j' (Icc a z)).box B] c := by
  refine (h.planned_para (.of_forall w.order) (.const _)).ivp (.inl ?_) ?_ hj' hj hn hu hx hf
  · exact h.cabinet.sync.restrict (filter_all _ => subset_univ _)
  · exact filter_all _ => fun _ _ => .inr (τ.mach_para p)

variable [RegAPI]

section
variable (hd : d ≲g[b, (volume θ P j (Icc a z) R θ.gain).box B] c)
include hd

lemma force : d.force ≲g[b, (shopI.force j (Icc a z)).box B] c := by
  have le : 1 ≤ θ.S * 98 / 100 := by upar at h.valid.tower
  exact hd.map (filter_all _ => fun _ g => Gauge.box_map g Drive.force
    (fun _ y => force_of_pair w.span le y.1.1 y.1.2))

lemma costs (hj : θ.Level N j) (hR : 0 < R) :
    Costs b B τ (Icc a z) (coarse h.valid) d c := by
  have le : θ.S * 97 / 100 + 100 ≤ θ.S * 98 / 100 := by upar at h.valid.tower
  refine ⟨box_mono (h.force w hd) (fun g => Shop.force_of_le g (h.low_le hj)),
    hd.map (filter_all _ => fun _ g => Gauge.box_map g Drive.force
      (fun _ y => Iso_of_le y.1.2 le)),
    hd.map (filter_all _ => fun _ g => Gauge.box_map g Drive.rates (fun _ y => y.2.2)),
    ⟨θ.gain_nonneg, ?_⟩, P, R, h.fixed, hR,
    hd.map (filter_all _ => fun _ g => Gauge.box_map g Drive.tape (fun _ y => y.2.1))⟩
  change (40 : ℝ) * θ.B / θ.S ≤ _
  upar at h.valid.tower

end

variable [Tracks] [LawAPI] [Branching.Stab.StateAPI]
  [CabinetAPI] [RunAPI] [He.DampAPI] [DelayAPI] [Cusp.FlowAPI]
  [BoxAPI] [Cusp.SolveBoxAPI] [Cusp.LocatorAPI]
  [Cusp.EmitAPI] [ResidueAPI]
  (hj : θ.Level N j) (hR : 0 < R)
include hj hR

lemma ivp (hd : d ≲g[b, (volume θ P j (Icc a z) R θ.gain).box B] c)
    (hx : x ≲g[b, (stGauge θ j).box B] c) :
    ∃ s : HC (Song θ), Ev (B.At (τ.FlowOn fb (Icc a z) s ∧ s.drive = d ∧ τ.slice a s = x)) :=
  (h.act w).ivp (h.costs w hd hj hR) (box_st_down hx (h.low_le hj))

variable (hs : Ev (B.At (τ.FlowOn fb (Icc a z) s)))
  (hd : s.drive ≲g[b, (volume θ P j (Icc a z) R θ.gain).box B] c)
  (hx : τ.slice a s ≲g[b, (stGauge θ j).box B] c)
include hs hd hx

lemma transit : Transit b B p τ fb (Icc a z) N s c := by
  have ht : Ev (B.At (τ.TuneOn fb (Icc a z) s)) :=
    filter_all _ => fun _ i => ((¡hs) i).tune ((¡h.basic) i) ((¡w.stage) i)
  have g := h.act w
  have k := h.costs w hd hj hR
  have hc := g.estimate ht k (box_st_down hx (h.low_le hj))
  refine ⟨hc.output, ?_, ?_⟩
  · filter_upwards [g.backend, w.stage, ht, k.spool, g.to_sol ht k, at_mem (g.dcusp hc)]
      with _ hb hg ht hp hu hw _ i
    exact (hb i).para_sol (hg i) w.span (ht i) (hp i) (hu i)
      (Wave_mem_of_le (hw i) (coarse h.valid).twenty)
  · have hr : N + (20 : ℝ) ∈ Icc (θ.S : ℝ) (roof θ) := by
      unfold roof
      constructor <;> upar at h.valid.tower [h.lo, h.hi]
    have he := ResidueAPI.linear h.toStack (.slab w.order) (h.listens w) hc.pass hr h.wave
    exact box_mono he (fun y => Shop.force_of_le y (by upar at h.valid.tower))

lemma estimate {n : ℕ} (hn : Ev (B.dim ≤ n)) {j' : ℝ}
    (hj' : j' + n ≤ j) (hl : 20 ≤ j') {t : Hy ℝ} (ht : Ev (t ∈ Icc a z)) :
    s.body ≲g[b, (Body.volume θ (Icc a z)).box B] c ∧
    τ.slice t s ≲g[b, (stGauge θ j').box B] c := by
  have g := h.transit w hj hR hs hd hx
  refine ⟨g.body, g.slice ht (h.propagate w hn hj' hl g.para ?_ ?_)⟩
  · exact (Shop.force_valid.evValid.box B).add
      (box_mono g.high (fun y => Shop.force_of_le y hj.2)) (h.force w hd)
  · exact (phase_box (st_box.mp hx).1).box_congr
      (filter_all _ => fun _ i => ((¡(g.pair (.of_forall w.left))) i).symm)

end Backdrop

namespace Backdrop

variable [Tracks]

/-- Internal desk estimate, for general output level. -/
def Bill (B : Box) (τ : Cu (Take θ)) (P : ℝ) (fb : Bool) (a z j j' R M : ℝ) : Prop :=
  0 ≤ M ∧
  ∀ (s : Cu (Song θ)) (l : ℝ), B.At (τ.FlowOn fb (Icc a z) s) →
    (volume θ P j (Icc a z) R θ.gain).box B s.drive l →
    (stGauge θ j).box B (τ.slice a s) l →
    (Body.volume θ (Icc a z)).box B s.body (M * l) ∧
      ∀ t ∈ Icc a z, (stGauge θ j').box B (τ.slice t s) (M * l)

omit [Cusp.Engine] in
lemma desk_of_bill [Branching.Stab.StateAPI] {τ : Take θ} {M : ℝ} (hP : τ.P = P)
    (h : Bill dot τ P fb a z j j R M) :
    τ.Desk fb a z j R M where
  nonneg := h.1
  bound {s c} hs hd hx :=
    let wm := volume_valid.box_const hd dot
    let ⟨hy, ho⟩ := h.2 s c (fun _ _ => hs)
      (by rw [← hP]; exact wm) (st_valid.box_const hx dot)
    ⟨Gauge.of_const_box hy, fun t ht => Gauge.of_const_box (ho t ht)⟩

variable [RegAPI] [LawAPI] [Branching.Stab.StateAPI]
  [CabinetAPI] [RunAPI] [He.DampAPI] [DelayAPI] [Cusp.FlowAPI]
  [BoxAPI] [Cusp.SolveBoxAPI] [Cusp.LocatorAPI]
  [Cusp.EmitAPI] [ResidueAPI]

lemma billing (h : Backdrop b B p τ P N) (w : Window B τ fb a z)
    (hj : θ.Level N j) (hR : 0 < R)
    {n : ℕ} (hn : Ev (B.dim ≤ n)) {j' : ℝ} (hj' : j' + n ≤ j) (hl : 20 ≤ j') :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (Bill B τ P fb a z j j' R M) := by
  have vy : EvValid ((Body.volume θ (Icc a z)).box B) :=
    Body.volume_valid.evValid.box B
  have vo : EvValid ((stGauge θ j').box B) := st_valid.evValid.box B
  obtain ⟨M, hm, est⟩ := uniform b
    (filter_all _ => (¡vy.ev).prod ¡vo.ev)
    (fun i : Cu (Song θ) × ℝ × ℝ =>
      B.At (τ.FlowOn fb (Icc a z) i.1) ∧
      (volume θ P j (Icc a z) R θ.gain).box B i.1.drive i.2.1 ∧
      (stGauge θ j).box B (τ.slice a i.1) i.2.1 ∧
      i.2.2 ∈ Icc a z)
    (fun i => (i.1.body, τ.slice i.2.2 i.1))
    (fun i => i.2.1)
    (filter_all _ => fun _ g => (volume_valid.box B).nonneg g.2.1)
    (fun i g => (vy.prod_iff vo).mpr
      (h.estimate (s := i.1) (t := i.2.2) w hj hR (filter_all _ => (¡g).1)
        (.of_ball (filter_all _ => (¡g).2.1))
        (.of_ball (filter_all _ => (¡g).2.2.1))
        hn hj' hl (filter_all _ => (¡g).2.2.2)))
  refine ⟨M, hm, ?_⟩
  filter_upwards [est] with _ est
  exact ⟨est.1, fun s l hs hd hx => ⟨(est.2 (s, l, a) ⟨hs, hd, hx, w.left⟩).1,
    fun t ht => (est.2 (s, l, t) ⟨hs, hd, hx, ht⟩).2⟩⟩

lemma desk_box (h : Backdrop b B p τ P N)
    (haz : a < z) (ha : Ev (B.At (τ.Start fb a))) (hj : θ.Level N j) (hR : 0 < R) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (Take.DeskBox P B τ fb a z j R M) := by
  obtain ⟨M, hm, est⟩ := h.billing (j' := j - 10) ⟨haz, ha⟩ hj hR h.small
    (by upar at h.valid.tower) (by upar at h.valid.tower [hj.1])
  exact ⟨M, hm, est.mono fun g => ⟨g.1, g.2 _ _⟩⟩

variable {σ : Hy (Take θ)}

lemma desk (h : Backdrop b dot p σ P N)
    (haz : a < z) (ha : Ev (σ.Start fb a)) (hj : θ.Level N j) (hR : 0 < R) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (σ.Desk fb a z j R M) := by
  obtain ⟨M, hm, est⟩ := h.billing (j' := j) ⟨haz, at_const.mpr ha⟩ hj hR
    (.of_forall dim_zero.le) (by simp) (by upar at h.valid.tower [hj.1])
  exact ⟨M, hm, filter_all _ => desk_of_bill ¡(at_const.mp h.fixed) ¡est⟩

lemma single_ivp (h : Backdrop b dot p σ P N)
    (haz : a < z) (ha : Ev (σ.Start fb a)) (hj : θ.Level N j) (hR : 0 < R)
    {d : Hy Drive} {x : Hy (State θ)}
    (hd : d ≲g[b, volume θ P j (Icc a z) R θ.gain] c)
    (hx : x ≲g[b, stGauge θ j] c) :
    ∃ s : Hy (Song θ), Ev (σ.FlowOn fb (Icc a z) s ∧ s.drive = d ∧ σ.slice a s = x) := by
  obtain ⟨s, hs⟩ := h.ivp ⟨haz, at_const.mpr ha⟩ hj hR
    (hd.const_box volume_valid.evValid dot) (hx.const_box st_valid.evValid dot)
  exact ⟨vertex ∅ s, filter_all _ => (¡hs).vertex (Finset.empty_subset _)⟩

end Backdrop

/-! ## Smooth perturbation of an operator with power decay

We use pair propagation by the para machine with a high-pass
inserted (the `Drum.step` of the renewal estimates). The difference
from the full evolution is estimated high: for the propagation of
the remainder it comes from the `Transit` error and propagation
of low-pass data.
-/

namespace Freeze

section

variable (τ : Take θ) (p : Props)

def op : Module.End ℝ (State θ) :=
  (((p.drum τ).step (τ.mach p) shopI).comp State.pair).prod 0

omit [Cusp.Engine] in
lemma pow_pair (x : State θ) (n : ℕ) :
    ((op τ p ^ n) x).pair = (((p.drum τ).step (τ.mach p) shopI) ^ n) x.pair := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    rfl

variable {τ p}

omit [Cusp.Engine] in
lemma slot (x : State θ) : (op τ p x).slots = 0 := rfl

variable [RunAPI] [Ha.StateAPI] [PanelAPI]
  (ho : (p.drum τ).Open (τ.mach p) shopI)
include ho

omit [Cusp.Engine] in
lemma pow_mem {x : Phase (Ten ℝ)} (hx : (shopI.state 20 0).mem x) (n : ℕ) :
    (shopI.state 20 0).mem ((((p.drum τ).step (τ.mach p) shopI) ^ n) x) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (ho.can.mono (subset_univ _)).cycle_mem ho.positive ho.para.2.aligned le_rfl
      (ho.good.high_mem PanelAPI.goodI ih)

lemma decay [Tracks] [LawAPI] [Branching.Stab.StateAPI]
    {r C M : ℝ} (hm : C ≤ M) (hM : 1 ≤ M)
    (hd : (p.drum τ).Decay (τ.mach p) shopI j (j - 0.01) r C) (hl : 20 ≤ j) :
    Green.Decay (stGauge θ j) (stGauge θ (j - 0.01)) (op τ p) (r * τ.P) M := by
  intro n
  have hM' := mul_nonneg (zero_le_one.trans hM)
    (Real.exp_pos ((↑(n : ℤ) : ℝ) * (r * τ.P))).le
  refine ⟨hM', fun x c hx => ?_⟩
  have hc := st_valid.nonneg hx
  obtain ⟨hx, hs⟩ := LawAPI.st_iff.mp hx
  refine LawAPI.st_iff.mpr ⟨?_, ?_⟩
  · rw [pow_pair]
    have h20 := Shop.state_mem_of_le ⟨c, hx⟩ hl
    refine ⟨(Shop.state_mem.mp (pow_mem ho h20 n)).1, ?_⟩
    have hw : Green.weight (r * τ.P) n =
        Real.exp (r * (n * (p.drum τ).period)) := by
      unfold Green.weight
      rw [Int.cast_natCast, mul_left_comm]
      rfl
    rw [hw]
    exact hd.mono hm n h20 hx.2
  · cases n with
    | zero => simpa [Green.weight] using hs.trans (le_mul_of_one_le_left hc hM)
    | succ => rw [pow_succ', Module.End.mul_apply, slot, norm_zero]; exact mul_nonneg hM' hc

end

variable [Tracks]

/-- The endpoint correction as a para solve from low-pass data. -/
def correction (τ : Take θ) (p : Props) (P : ℝ) (x : State θ) (f : Field) :
    Phase (Ten ℝ) :=
  Ground.trace P ((τ.mach p).solve shopI 0 P ((p.drum τ).low shopI x.pair, f))

lemma endpoint [LawAPI] [Cusp.EmitAPI] [RunAPI]
    {τ : Take θ} {p : Props}
    (hd : Determined τ) (hb : τ.Basic) (ho : (p.drum τ).Open (τ.mach p) shopI)
    (hp : τ.P = P) {x : State θ} {s : Song θ}
    (hs : τ.FlowOn true (Icc 0 P) s ∧ s.drive = 0 ∧ τ.slice 0 s = x)
    (hg : (τ.mach p).Sol shopI 20 (Icc 0 P) (error τ p true s + s.force) (τ.drem s)) :
    (((τ.A - op τ p) x).pair = correction τ p P x (error τ p true s)) ∧
    (((τ.A - op τ p) x).slots = (τ.slice P s).slots) := by
  subst P
  rcases hs with ⟨hs, hsd, hx⟩
  have hz := hd.step hb (hs.tune hb .zero)
  rw [hsd, map_zero, add_zero, hx] at hz
  rw [LinearMap.sub_apply, ← hz, map_sub, map_sub, slot, sub_zero]
  refine ⟨?_, rfl⟩
  have hf : s.force = 0 := by unfold Song.force; rw [hsd, map_zero]
  rw [hf, add_zero] at hg
  have left := left_mem_Icc.mpr (show 0 ≤ τ.P from ho.positive.le)
  have right : τ.P ∈ Icc 0 τ.P := right_mem_Icc.mpr ho.positive.le
  have he : (τ.drem s).pair 0 = x.pair := by
    rw [← LawAPI.slice_pair hg.class_one left, hx]
  rw [LawAPI.slice_pair hg.class_one right,
    (ho.ready.mono (subset_univ _)).trace_solve (z := τ.P) ho.positive ho.para.2.aligned hg he right]
  change _ - Ground.trace τ.P
    ((τ.mach p).solve shopI 0 τ.P ((p.drum τ).high shopI x.pair, 0)) = _
  have eh : x.pair - (p.drum τ).high shopI x.pair = (p.drum τ).low shopI x.pair :=
    sub_sub_cancel ..
  rw [← map_sub, ← map_sub, Prod.mk_sub_mk, sub_zero, eh]
  rfl

end Freeze

namespace Backdrop

variable {σ : Hy (Take θ)} (h : Backdrop b dot p σ P N)
include h

lemma windowP : Window dot σ true 0 P :=
  ⟨lt_of_lt_of_le zero_lt_one h.one, filter_all _ => fun _ _ => .zero⟩

lemma report₀ : Report b p σ :=
  h.report ∅ (.of_forall (by intro; exact Finset.empty_subset _))

lemma twenty : (20 : ℝ) ≤ N := by upar at h.valid.tower [h.lo]

variable [CabinetAPI]

lemma open_drum :
    Ev ((p.drum σ).Open (σ.mach p) shopI) :=
  (at_const.mp h.operational).mono fun g => g.operates

variable [Ha.StateAPI] [PanelAPI]

lemma low_pass {y : Hy (Phase (Ten ℝ))}
    (hy : y ≲g[b, shopI.state θ.bottom 0] c) :
    (p.drum σ).low shopI y ≲g[b, shopI.state N 0] c := by
  let D : Hy Drum := p.drum σ
  have mild : Drum.Mild b D (σ.mach p) shopI :=
    h.mild (s := ∅) (filter_all _ => Finset.empty_subset _)
  obtain ⟨C, -, he⟩ := Ha.StateAPI.low_bound SymIx shopI.st ballStencil
    (Nat.cast_nonneg N)
  obtain ⟨A, hy, ha⟩ := hy
  refine ⟨C * ((2 : ℝ) ^ (D.n + D.len)) ^ N * A, ?_, ?_⟩
  · filter_upwards [hy, h.open_drum] with _ hy ho
    have hm := Ha.StateAPI.low_state PanelAPI.goodI ho.good ⟨_, hy⟩ (N : ℝ)
    refine ⟨(Shop.state_mem.mp hm).1, ?_⟩
    simpa only [sub_zero, Real.rpow_natCast] using
      he (D := D) PanelAPI.goodI rfl rfl (Phase.gauge_of_le hy.2 (by upar at h.valid.tower))
  · simpa only [one_mul, one_pow] using
      ((show C ≲[b] 1 from .const _).mul (mild.scale.pow N)).mul ha

variable [RunAPI]

lemma correction {x : Hy (State θ)} {f : Hy Field}
    (hx : x.pair ≲g[b, shopI.state θ.bottom 0] c)
    (hf : f ≲g[b, shopI.force N (Icc 0 P)] c) :
    Freeze.correction σ p P x f ≲g[b, shopI.state N 0] c := by
  have hy := h.low_pass hx
  have plan : Machine.Plan b (σ.mach p) shopI 200000 0 P :=
    (h.planned_para (.of_forall h.windowP.order) (.const _)).empty
  have hw := plan.solve h.twenty (filter_all _ => .inr (σ.mach_para p)) hy hf
  apply hw.map
  filter_upwards [plan.ready, plan.order, plan.aligned, hy.mem, hf.mem]
    with _ hr hp ha hy hf _ hw
  have hu := (hr.solve hp ha (Shop.state_mem_of_le hy h.twenty)
    (Shop.force_mem_of_le hf h.twenty)).1
  have hz := right_mem_Icc.mpr hp.le
  unfold Freeze.correction
  rw [hu.class_one.trace_eq hz]
  exact ⟨hu.fits _ hz, hw.pair _ hz⟩

variable [RegAPI] [Tracks] [LawAPI] [Branching.Stab.StateAPI]
  [He.DampAPI] [DelayAPI] [Cusp.FlowAPI]
  [BoxAPI] [Cusp.SolveBoxAPI] [Cusp.LocatorAPI]
  [Cusp.EmitAPI] [ResidueAPI]

lemma smooth_diff {x : Hy (State θ)}
    (hx : x ≲g[b, stGauge θ θ.bottom] c) :
    (σ.A - Freeze.op σ p) x ≲g[b, stGauge θ N] c := by
  have hz : 0 ≲g[b, volume θ P θ.bottom (Icc 0 P) 1 θ.gain] c :=
    volume_valid.evValid.zero
  obtain ⟨s, hs⟩ := h.single_ivp h.windowP.order (at_const.mp h.windowP.start)
    h.bottom zero_lt_one hz hx
  have tr := h.transit (s := s) h.windowP h.bottom zero_lt_one
    (at_const.mpr (hs.mono fun g => g.1))
    ((hz.congr (hs.mono fun g => g.2.1.symm)).const_box volume_valid.evValid dot)
    ((hx.congr (hs.mono fun g => g.2.2.symm)).const_box st_valid.evValid dot)
  have hi := (st_box.mp (hx.const_box st_valid.evValid dot)).1.of_const_box
  have hc := h.correction hi tr.high.of_const_box
  have he : Ev (
      ((σ.A - Freeze.op σ p) x).pair =
        Freeze.correction σ p P x (error σ p true s) ∧
      ((σ.A - Freeze.op σ p) x).slots = (σ.slice P s).slots) := by
    filter_upwards [at_const.mp (h.act h.windowP).backend, h.open_drum,
        at_const.mp h.fixed, hs, at_const.mp tr.para] with _ be ho hp hs hg
    exact Freeze.endpoint be.determined be.basic ho hp hs hg
  rw [st_prod]
  refine (Shop.state_valid.evValid.prod_iff Gauge.ofNorm_valid.evValid).mpr ?_
  exact ⟨hc.congr (he.mono fun g => g.1.symm),
    (tr.slot (.of_forall (right_mem_Icc.mpr h.windowP.order.le))).of_const_box.congr
      (he.mono fun g => g.2.symm)⟩

lemma ice :
    ∃ (H : Hy (Module.End ℝ (State θ))) (M : Hy ℝ),
      M ≲[b] 1 ∧ Ev (σ.Ice N H M) := by
  have hd : ⇑(σ.A - Freeze.op σ p) ≲g[b, (stGauge θ θ.bottom).op (stGauge θ N)] 1 := by
    refine (st_valid.evValid.op_iff st_valid.evValid).mpr (fun x c hx => ?_)
    simpa only [one_mul] using h.smooth_diff hx
  have ck (j : ℕ) (lo : θ.S ≤ j) (hi : j ≤ N) : checkLevel θ j ∧ (20 : ℝ) ≤ j :=
    ⟨.inr ⟨j, ⟨lo, by upar at h.valid.tower [hi, h.hi]⟩, rfl⟩, by upar at h.valid.tower [lo]⟩
  have hl : (20 : ℝ) ≤ θ.tropical := by upar at h.valid.tower
  obtain ⟨D, hd, bd⟩ := hd
  obtain ⟨C, bc, hc⟩ := h.report₀.check
  refine ⟨Freeze.op σ p, D + C + 1, (bd.add bc).add (.const _), ?_⟩
  filter_upwards [h.open_drum, hc, hd] with _ ho hc hd
  have d := hd.1
  have c := hc.nonneg
  have hm : C ≤ D + C + 1 := by rarith [d]
  have hM : 1 ≤ D + C + 1 := by rarith [c, d]
  exact ⟨(st_valid.op st_valid).mono hd (by rarith [c]), fun j lo hi =>
    Freeze.decay ho hm hM (hc.decay j (ck j lo hi).1) (ck j lo hi).2,
    Freeze.decay ho hm hM hc.tropical hl⟩

end Backdrop

end Estimates

/-!
# From the estimates to qualifications for spectral theory

Hf1–2. Supplies `Take.Loom`.

We first qualify ordinary takes with suitable hypotheses. Then the
work is to set up the hypotheses uniformly, and as part of boxes.
In particular, we connect an ordinary take to a nearby one by a short
edge, which implies the needed stability. We do it even when the
ordinary take is slightly less regular (by itself) than the regularity
required of the difference.
-/

variable {N : ℕ} {b : Budget} {B : Hy Box} {P : ℝ}
  {τ : Take θ} {f : Field} {σ : Hy (Take θ)}
  {ρ : HC (Take θ)}

/-! ## Ordinary take -/

lemma sound_low [RegAPI] {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    (hv : θ.Valid) {u : HC Field}
    (hu : GBound R ((Iso θ.sound univ).box B) u 1)
    (hp : Ev (B.At (u.Per univ))) :
    GBound R ((Low θ θ.xlo univ).box B) u 1 :=
  box_low hv
    (box_mono hu fun g => Iso_of_le g (by unfold Turf.sound; upar at hv.tower))
    hp

variable [Cusp.Engine]

section

variable {p : Props}

lemma gamma (h : τ.Basic) : 0 < τ.γ :=
  mul_pos (by upar at h.valid.tower)
    (show Cusp.Bright θ τ.rates from h.reg.bright).valid.κ_pos

lemma warmup (h : τ.Basic) : θ.frost < -100 * τ.γ := by
  have hp : 0 ≤ θ.α ^ 9 := by upar at h.valid.tower
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonpos_left
    (mul_le_mul_of_nonneg_left (κ_le h) hp) (by norm_num))
  upar at h.valid.tower

variable [RegAPI]

lemma trial (h : τ.Basic) (hc : Check p τ)
    (hu : (Iso θ.sound univ).mem τ.u) :
    Trial p τ := by
  have hl := sound_low h.valid
    ((Iso_valid.bound_const hu).const_box Iso_valid.evValid dot)
    (at_const.mpr (.of_forall h.per))
  exact ⟨h.of_le le_top, hc, ev_const.mp hl.of_const_box.mem⟩

variable [Tracks] [LawAPI] [Branching.Stab.StateAPI]
  [CabinetAPI] [RunAPI] [He.DampAPI] [DelayAPI] [Cusp.FlowAPI]
  [BoxAPI] [Cusp.SolveBoxAPI] [Cusp.LocatorAPI]
  [Cusp.EmitAPI] [ResidueAPI]

lemma ordinary_ivp (w : Backdrop .base dot p τ τ.P N)
    {fb : Bool} {a z j R : ℝ} (haz : a < z) (ha : τ.Start fb a)
    (hj : θ.Level N j) (hR : 0 < R) :
    IVP τ fb a z j R :=
  fun hd hx =>
    let ⟨_, h⟩ := w.single_ivp haz (.of_forall ha) hj hR
      (Take.vol_valid.bound_const hd) (st_valid.bound_const hx)
    let ⟨_, hs⟩ := h.exists; ⟨_, hs⟩

variable [Ha.StateAPI] [PanelAPI]

lemma ordinary (w : Backdrop .base dot p τ τ.P N) : τ.Venue N := by
  have h := ev_const.mp (at_const.mp w.basic)
  obtain ⟨_, g⟩ := Backend.from_basic h
  refine {
    valid := h.valid
    one := h.one
    gamma := gamma h
    warmup := warmup h
    roof := w.lo
    start := Take.Start.period_mul h
    restrict := fun hs hm ht hu => ((hs.tune h ht).mono hm).flow h hu
    shift := fun hs _ => (g.realizes.shift .univ (hs.tune h) .univ
      (mapsTo_univ _ _)).flow h .univ
    slice_shift := fun hs hp _ _ =>
      (hs.tune h).voiced.slice_shift h (mapsTo_univ ..) hp (mem_univ _)
    ivp := fun haz ha hj hR => ordinary_ivp w haz ha hj hR
    through := fun hj => through g.realizes g.determined
      (fun _ hR => ordinary_ivp w (mul_pos (by norm_num) h.pos) .zero hj hR)
    desk := fun haz ha hj hR =>
      let ⟨_, _, d⟩ := w.desk haz (.of_forall ha) hj hR
      let ⟨_, hd⟩ := d.exists; ⟨_, hd⟩
    ice :=
      let ⟨_, _, _, d⟩ := w.ice
      let ⟨_, hd⟩ := d.exists; ⟨_, _, hd⟩
  }

variable [StackAPI]

lemma venue (h : τ.Basic) (hc : Check p τ) {r : ℝ}
    (hl : θ.roof ≤ N) (hh : N ≤ θ.attic) (hr : N + 20 ≤ r)
    (hu : (Iso θ.sound univ).mem τ.u)
    (hq : (Gauge.ofNorm.cube θ.pitch univ).mem τ.slots)
    (hw : (Wave r univ).mem τ.rem) :
    τ.Venue N :=
  ordinary
    ⟨StackAPI.stack (trial h hc hu) h, hl, hh, dim_small,
      at_const.mpr (.of_forall rfl),
      (Iso_valid.bound_const hu).const_box Iso_valid.evValid _,
      ((Gauge.ofNorm_valid.cube ..).bound_const hq).const_box
        (Gauge.ofNorm_valid.cube ..).evValid _,
      box_mono ((Wave_valid.bound_const hw).const_box Wave_valid.evValid _)
        fun g => Wave_of_le g hr⟩

lemma ready (h : τ.Playing f) (hc : Check p τ) : τ.Ready :=
  venue h.toBasic hc le_rfl (by upar at h.valid.tower)
    (by unfold Turf.crown; upar at h.valid.tower)
    h.sound h.pitch h.crown

lemma attic (h : τ.Golden) (hc : Check p τ) : τ.Venue θ.attic :=
  venue h.toBasic hc (by upar at h.valid.tower) le_rfl (by upar at h.valid.tower)
    h.sound h.pitch h.high

end

/-! ## Families -/

section

variable {p : Hy Props}

lemma Backdrop.vert [StackAPI] (w : Backdrop b B p ρ P N)
    {s : Hy (Finset ℕ)} (hs : Ev (s ⊆ B.axes)) :
    Backdrop b dot p (vertex s ρ) P N where
  toStack := StackAPI.vertex w.toStack hs
  lo := w.lo
  hi := w.hi
  small := dim_small
  fixed := at_const.mpr (filter_all _ => (¡w.fixed).vertex ¡hs)
  iso := (w.iso.vertex hs).const_box Iso_valid.evValid dot
  slot := (w.slot.vertex hs).const_box (Gauge.ofNorm_valid.cube ..).evValid dot
  wave := (w.wave.vertex hs).const_box Wave_valid.evValid dot

variable [RegAPI] [Ha.StateAPI] [PanelAPI] [StackAPI]
  [Tracks] [LawAPI] [Branching.Stab.StateAPI]
  [CabinetAPI] [RunAPI] [He.DampAPI] [DelayAPI] [Cusp.FlowAPI]
  [BoxAPI] [Cusp.SolveBoxAPI] [Cusp.LocatorAPI]
  [Cusp.EmitAPI] [ResidueAPI]

lemma Backdrop.priced (w : Backdrop b dot p σ P N) : Take.Priced b P σ N where
  period := at_const.mp w.fixed
  desk := w.desk
  ice := w.ice
  venue := by
    obtain ⟨_, -, hc⟩ := w.report₀.check
    filter_upwards [at_const.mp w.basic, hc, w.iso.of_const_box.mem,
      w.slot.of_const_box.mem, w.wave.of_const_box.mem] with _ h hc hu hq hw
    exact venue h ⟨_, hc⟩ w.lo w.hi le_rfl hu hq hw

lemma Backdrop.board (w : Backdrop b B p ρ P N) : Take.Board b P B ρ N where
  dim := w.small
  price _ hs := (w.vert hs).priced
  deskBox := w.desk_box

variable (h : Stack b B p ρ)
  (hd : Ev (B.dim ≤ 10)) (hp : Ev (B.At (ρ.P = P)))
  (hu : ρ.u ≲g[b, (Iso θ.sound univ).box B] 1)
  (hq : ρ.slots ≲g[b, (Gauge.ofNorm.cube θ.pitch univ).box B] 1)
include h hd hp hu hq

lemma board (hw : ρ.rem ≲g[b, (Wave θ.crown univ).box B] 1) :
    Take.Board b P B ρ θ.roof :=
  Backdrop.board
    ⟨h, le_rfl, by upar at h.valid.tower, hd, hp, hu, hq,
      box_mono hw fun g => Wave_of_le g (by unfold Turf.crown; upar at h.valid.tower)⟩

lemma board_attic (hw : ρ.rem ≲g[b, (Wave ((θ.S : ℝ) + 80000 * θ.B) univ).box B] 1) :
    Take.Board b P B ρ θ.attic :=
  Backdrop.board
    ⟨h, by upar at h.valid.tower, le_rfl, hd, hp, hu, hq,
      box_mono hw fun g => Wave_of_le g (by upar at h.valid.tower)⟩

end

/-! ## A short edge yields closeness -/

omit [Cusp.Engine] in
lemma edge_at {B : Box} (he : B.axes = {0}) {p : Cu Prop}
    (h : vertex ∅ p) (h' : vertex {0} p) : B.At p := by
  apply onCube_iff.mpr
  rw [he]
  intro s hs
  rcases Finset.subset_singleton_iff.mp hs with rfl | rfl
  · exact h
  · exact h'

section
omit [Cusp.Engine]

variable [Tracks] [Branching.Stab.StateAPI]

lemma rub {B : Box} {ρ : Cu (Take θ)} {fb : Bool} {a z j R M : ℝ}
    (he : B.axes = {0}) (hp : (vertex ∅ ρ).P = P)
    (h : Take.DeskBox P B ρ fb a z j R M) :
    Take.Rub (vertex ∅ ρ) (vertex {0} ρ) fb a z j R (B.len 0 * M) := by
  subst P
  refine ⟨mul_nonneg (B.pos 0).le h.nonneg, ?_⟩
  intro s s' c hs hs' ed ex hd hx
  let u : Cu (Song θ) := cjoin 0 s s'
  obtain ⟨g, f⟩ := h.bound (s := u)
    (edge_at he hs hs')
    (Gauge.box_congr (volume_valid.box_const hd _) (edge_at he rfl ed.symm))
    (Gauge.box_congr (st_valid.box_const hx _) (edge_at he rfl ex.symm))
  have hi : 0 ∈ B.axes := by rw [he]; exact Finset.mem_singleton_self _
  rw [mul_assoc, mul_comm]
  have he' := Finset.empty_subset B.axes
  have hg := Body.volume_valid.box_edge g hi he'
  have hf := fun t ht => st_valid.box_edge (f t ht) hi he'
  exact ⟨hg, hf⟩

lemma close (h : Take.Board b P B ρ N) (he : Ev (B.axes = {0}))
    (hl : B.len 0 ≺[b] 1) :
    Take.Close b (vertex ∅ ρ) (vertex {0} ρ) N := by
  have hp := (h.price ∅ (filter_all _ => Finset.empty_subset _)).period
  have hp' := (h.price {0} (filter_all _ => (¡he).symm.subset)).period
  refine ⟨filter_all _ => (¡hp').trans (¡hp).symm, ?_⟩
  intro fb a z j R haz ha ha' hj hR
  obtain ⟨M, hm, hb⟩ := h.deskBox haz
    (filter_all _ => edge_at ¡he ¡ha ¡ha') hj hR
  refine ⟨B.len 0 * M, ?_, filter_all _ => rub ¡he ¡hp ¡hb⟩
  intro h
  apply hl (h.trans _)
  simpa only [mul_one] using
    (show B.len 0 ≲[b] B.len 0 from .rfl).mul hm

end

/-! ## Building stacks from near data -/

variable {p : Props} {C R : ℝ}

section
omit [Cusp.Engine]

lemma sound_le (h : θ.Valid) : θ.sound ≤ θ.S - 100 := by
  unfold Turf.sound; upar at h.tower

lemma pitch_two (h : θ.Valid) : 2 ≤ θ.pitch := by
  unfold Turf.pitch Turf.sound Turf.cash; upar at h.tower

lemma iso_valid (n) : (Setup.iso n).Valid :=
  Gauge.pi_valid fun _ => Iso_valid

end

/-- Either actually near, or being chosen (pointwise) between the
base and a near target — e.g., a vertex during construction of an edge. -/
def Next (τ : Take θ) (σ : Hy (Take θ)) : Prop :=
  ∃ σ' : Hy (Take θ), τ.Near σ' ∧ Ev (σ = τ ∨ σ = σ')

lemma neighbor [RegAPI] (h : τ.Basic) (hn : Next τ σ) (hb : Ev σ.Basic) :
    Neighbor τ σ := by
  obtain ⟨σ', hn, he⟩ := hn
  have him : σ.image - τ.image ≺₀g[Take.brightness θ] 1 := by
    apply hn.image.map
    filter_upwards [he] with _ e _ hx
    rcases e with e | e
    · rw [e, sub_self]
      exact (Take.brightness_valid θ).zero_of_nonneg ((Take.brightness_valid θ).nonneg hx)
    · rw [e]; exact hx
  have hu : σ.u - τ.u ≺₀g[Iso θ.sound univ] 1 :=
    him.map (filter_all _ => fun _ hx => Iso_of_le hx.1 (sound_le h.valid))
  refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [he, hn.period, hn.cut, hn.damp] with _ e hp hc hd
    rcases e with e | e
    · rw [e]; exact ⟨rfl,rfl,rfl⟩
    · rw [e]; exact ⟨hp,hc,hd⟩
  · filter_upwards [he, hn.setup.keys] with _ e hk
    rcases e with e | e
    · rw [e]; exact .refl _
    · rw [e]; exact hk
  · apply hn.setup.wires.map
    filter_upwards [he] with _ e _ hx
    rcases e with e | e
    · rw [e, sub_self]
      exact (iso_valid _).zero_of_nonneg ((iso_valid _).nonneg hx)
    · rw [e]; exact hx
  · exact (sound_low h.valid (hu.const_box Iso_valid.evValid dot)
      (at_const.mpr (filter_all _ => fun t ht => ((¡hb).per t ht).sub (h.per t ht)))).of_const_box
  · exact him.map (filter_all _ => fun _ hx =>
      Gauge.cube_of_le hx.2.1 (pitch_two h.valid))
  · refine Bound.trans_little (.of_le (filter_all _ => norm_nonneg _) ?_) hn.rates
    filter_upwards [he] with _ e
    rcases e with e | e
    · rw [e, sub_self, norm_zero]; exact norm_nonneg _
    · rw [e]

lemma build [RegAPI] [StackAPI] (h : τ.Playing f) (hc : Check p τ)
    (hd : Ev (B.dim ≤ θ.B)) (hR : 0 < R)
    (hn : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → Next τ (vertex s ρ))
    (hb : Ev (B.At ρ.Basic))
    (hc' : Ev (B.At (CheckB p ρ C)))
    (hk : Ev (∃ i j : ℝ, B.At (ρ.k = i ∨ ρ.k = j)))
    (hi : ρ.k⁻¹ ≲g[Gauge.ofNorm.box B] 1)
    (hw : ρ.setup.wires ≲g[(Setup.iso (2 * θ.S)).box B] 1)
    (hu : ρ.u ≲g[(Iso θ.sound univ).box B] 1)
    (hq : ρ.slots ≲g[(Gauge.ofNorm.cube θ.pitch univ).box B] 1)
    (hr : ρ.rates ≲g[Gauge.ofNorm.box B] 1)
    (ht : ρ.tape ≲g[(Page.ink (θ.S ^ 4) R).box B] 1) :
    Stack .base B p ρ :=
  StackAPI.build (trial h.toBasic hc h.sound) h.toBasic hd hR
    (fun s hs => neighbor h.toBasic (hn s hs)
      (filter_all _ => (¡hb).vertex ¡hs))
    hc' hk hi hw
    (sound_low h.valid hu (filter_all _ => fun _ i => ((¡hb) i).per))
    (box_mono hq fun g => Gauge.cube_of_le g (pitch_two h.valid))
    hr ht

/-! ## Creating the short edge

We want a width both infinitesimal and at least as big in scale as
each of finitely many changes. Use a filter on possible widths,
to avoid threading an explicit common rate through hypotheses.
-/

section
omit [Cusp.Engine]

structure Width where
  d : Hy ℝ
  pos : ∀ [UIdx], 0 < d
  le : ∀ [UIdx], d ≤ 1
  small : d ≺ 1

namespace Width

instance : Preorder Width where
  le x y := x.d ≲ y.d
  le_refl _ := Bound.refl _
  le_trans _ _ _ := Bound.trans

instance : Std.Total (α := Width) (· ≤ ·) :=
  ⟨fun _ _ => bound_total ..⟩

lemma realize {d : Hy ℝ} (hd : d ≺ 1) (hp : Ev (0 < d)) :
    ∃ w : Width, Ev (d = w.d) := by
  let r : Hy ℝ := if d ∈ Ioc (0 : ℝ) 1 then d else 1
  have he : Ev (d = r) := by
    filter_upwards [hp, hd.lt] with _ hp hl
    rw [abs_of_pos hp, abs_one] at hl
    exact (ite_eq_left ⟨hp,hl.le⟩).symm
  have hr : ∀ [UIdx], r ∈ Ioc (0 : ℝ) 1 := by
    intro
    unfold r
    split
    · assumption
    · exact ⟨zero_lt_one, le_rfl⟩
  have hl : r ≲ d := (Bound.refl d).congr he (.of_forall rfl)
  exact ⟨⟨r, hr.1, hr.2, hl.trans_strict hd⟩, he⟩

instance : Nonempty Width :=
  let ⟨_, hd, hp⟩ := Budget.base.exists_eps
  let ⟨w, _⟩ := realize hd.strict hp
  ⟨w⟩

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {g : Gauge E}

lemma covers (hg : g.Valid) {x : Hy E} (h : x ≺₀g[g] 1) :
    ∀ᶠ w : Width in atTop, x ≲g[g] w.d := by
  obtain ⟨d, hd, hp, hx⟩ := hg.evValid.out h
  obtain ⟨w, he⟩ := realize
    ((Budget.little_base.mp hd).strict (.of_forall one_ne_zero)) hp
  have hb : x ≲g[g] w.d := .of_ball (by
    filter_upwards [hx, he] with _ hx he
    rwa [abs_one, mul_one, he] at hx)
  exact (eventually_ge_atTop w).mono fun _ h => hb.trans_base h

def box (w : Width) [UIdx] : Box :=
  dot.extend 0 w.d w.pos w.le

lemma len (w : Width) : w.box.len 0 ≺ 1 := by
  simpa only [box, Box.len_extend] using w.small

lemma bridge (τ : Take θ) (σ : Hy (Take θ)) (hg : g.Valid)
    (a : Take θ → E) (h : a τ ≲g[g] 1)
    (hx : a σ - a τ ≺₀g[g] 1) :
    ∀ᶠ w : Width in atTop, a (cjoin 0 τ σ) ≲g[g.box w.box] 1 := by
  filter_upwards [covers hg hx] with w hw
  have hb : cjoin 0 (a τ) (a σ) ≲g[g.box w.box] 1 := by
    unfold box
    rw [hg.evValid.box_cjoin_iff (.of_forall (by intro; decide))]
    simp only [one_mul]
    exact ⟨h.const_box hg.evValid _, hw.const_box hg.evValid _⟩
  exact hb.box_congr (filter_all _ => edge_at rfl rfl rfl)

end Width
end

section

omit [Cusp.Engine] in
lemma check_mono (h : CheckB p τ C) {D : ℝ} (hD : C ≤ D) :
    CheckB p τ D :=
  ⟨h.nonneg.trans hD, h.len, h.ready, fun j hj => (h.decay j hj).mono hD, h.tropical.mono hD⟩

variable (h : τ.Playing f) (hc : Check p τ) (hn : τ.Near σ)
include h hn

lemma tape_near : ∃ R : ℝ, 0 < R ∧
    τ.tape ≲g[Page.ink (θ.S ^ 4) R] 1 ∧
    σ.tape - τ.tape ≺₀g[Page.ink (θ.S ^ 4) R] 1 := by
  obtain ⟨r, hr, hm⟩ := h.tape
  obtain ⟨l, hl, ht⟩ := hn.tape
  have hk : θ.S ^ 4 ≤ Page.cost θ :=
    pow_le_pow_right₀ (by upar at h.valid.tower) (by decide)
  refine ⟨max r l, lt_max_of_lt_left hr,
    (Page.ink_valid ..).bound_const ⟨_, hm.mono hr (le_max_left ..), le_rfl⟩, ?_⟩
  exact ht.map (filter_all _ => fun _ hx =>
    ⟨hx.1.mono hl (le_max_right ..), (Weyl.size_mono hk _).trans hx.2⟩)

variable [RegAPI] [StackAPI]
include hc

lemma bridge (hb : Ev σ.Basic) (hc' : Ev (CheckB p σ C)) :
    ∃ w : Width,
      Backdrop .base w.box p (cjoin 0 τ σ) τ.P θ.roof := by
  have h₀ := StackAPI.stack (trial h.toBasic hc h.sound) h.toBasic
  obtain ⟨R, hR, t, t'⟩ := tape_near h hn

  have hk : ‖σ.k⁻¹ - τ.k⁻¹‖ ≺₀ 1 := by
    refine Bound.trans_little (.of_abs_le ?_) hn.freq
    filter_upwards with _
    rw [Real.norm_eq_abs, abs_abs]
  have bk := Width.bridge τ σ Gauge.ofNorm_valid (fun x => x.k⁻¹)
    h₀.freq.of_const_box
    (gbound_ofNorm_iff.mpr (Budget.little_base.mpr hk))
  have br := Width.bridge τ σ Gauge.ofNorm_valid Take.rates
    h₀.seat.rates.of_const_box
    (gbound_ofNorm_iff.mpr (Budget.little_base.mpr hn.rates))
  have bw := Width.bridge τ σ (iso_valid _) (fun x => x.setup.wires)
    h₀.wires.of_const_box hn.setup.wires
  have bt := Width.bridge τ σ (Page.ink_valid ..) Take.tape t t'

  have bu := Width.bridge τ σ Iso_valid Take.u
    (Iso_valid.bound_const h.sound)
    (hn.image.map (filter_all _ => fun _ hx => Iso_of_le hx.1 (sound_le h.valid)))
  have bq := Width.bridge τ σ (Gauge.ofNorm_valid.cube ..) Take.slots
    ((Gauge.ofNorm_valid.cube ..).bound_const h.pitch)
    (hn.image.map (filter_all _ => fun _ hx => hx.2.1))
  have bs := Width.bridge τ σ Wave_valid (fun x => x.rem)
    (Wave_valid.bound_const h.crown)
    (hn.image.map (filter_all _ => fun _ hx => hx.2.2))

  apply Eventually.exists (f := atTop)
  filter_upwards [bk, br, bw, bt, bu, bq, bs] with w ik ir iw it iu iq is'

  have dim : Ev (w.box.dim = 1) := .of_forall rfl
  refine ⟨?_, le_rfl, by upar at h.valid.tower, dim.mono (fun e => e.le.trans (by decide)),
    filter_all _ => edge_at rfl rfl ¡hn.period, iu, iq,
    box_mono is' fun g => Wave_of_le g (by unfold Turf.crown; upar at h.valid.tower)⟩

  obtain ⟨D, hD⟩ := hc
  refine build (C := max D C) h ⟨_, hD⟩
    (dim.mono fun e => e.le.trans (by upar at h.valid.tower))
    hR ?_ ?_ ?_ ?_ ik iw iu iq ir it
  · intro s _
    refine ⟨σ, hn, ?_⟩
    filter_upwards with _
    change (if 0 ∈ s then σ else τ) = τ ∨ (if 0 ∈ s then σ else τ) = σ
    split
    · exact .inr rfl
    · exact .inl rfl
  · exact filter_all _ => edge_at rfl h.toBasic ¡hb
  · exact filter_all _ => edge_at rfl
      (check_mono hD (le_max_left ..)) (check_mono ¡hc' (le_max_right ..))
  · exact filter_all _ => ⟨τ.k, σ.k, edge_at rfl (.inl rfl) (.inr rfl)⟩

lemma near_backdrop (hb : Ev σ.Basic) (hc' : Ev (CheckB p σ C)) :
    Backdrop .base dot p σ τ.P θ.roof := by
  obtain ⟨w, g⟩ := bridge h hc hn hb hc'
  have v := g.vert (s := {0}) (.of_forall (by intro; exact Finset.Subset.refl _))
  exact v

end

/-! ## Finishing -/

lemma gamma_near (hn : τ.Near σ) : σ.γ - τ.γ ≺₀ 1 := by
  have hk : σ.rates.κ - τ.rates.κ ≺₀ 1 := by
    refine Bound.trans_little (.of_abs_le ?_) hn.rates
    filter_upwards with _
    rw [abs_norm]
    exact le_max_left ‖(σ.rates - τ.rates).1‖ ‖(σ.rates - τ.rates).2‖
  simpa only [Take.γ, mul_sub, mul_one] using
    (Bound.const (θ.α ^ 9)).mul_little hk

omit [Cusp.Engine] in
lemma sharp_mono [Tracks] {a z M N : ℝ} {k : ℕ}
    (h : τ.SharpEuler a z k R M) (hN : M ≤ N) : τ.SharpEuler a z k R N where
  nonneg := h.nonneg.trans hN
  bound hs hx hp hr hf hf' := by
    obtain ⟨hu, hq⟩ := h.bound hs hx hp hr hf hf'
    have le := mul_le_mul_of_nonneg_right hN ((norm_nonneg _).trans hr)
    exact ⟨Iso_valid.mono hu le, (Gauge.ofNorm_valid.cube ..).mono hq le⟩

variable [RegAPI] [StackAPI]
  [Tracks] [LawAPI] [Branching.Stab.StateAPI]
  [CabinetAPI] [RunAPI] [He.DampAPI] [DelayAPI] [Cusp.FlowAPI]
  [BoxAPI] [Cusp.SolveBoxAPI] [Cusp.LocatorAPI]
  [Cusp.EmitAPI] [ResidueAPI]

lemma sharp_near {k : ℕ} (h : τ.Golden) (hc : Check p τ)
    (hn : τ.Near σ) (hb : Ev σ.Basic) (hc' : Ev (CheckB p σ C))
    (hk : k ≤ θ.B) (hR : 0 < R) :
    ∃ M : ℝ, Ev (σ.SharpEuler (-σ.P) (2 * σ.P) k R M) := by
  have w := near_backdrop h.toPlaying hc hn hb hc'
  have hd : σ.u - τ.u ≺₀g[Iso (θ.S - 100) univ] 1 :=
    hn.image.map (filter_all _ => fun _ hx => hx.1)
  have hu : σ.u ≲g[Iso (θ.S - 100) univ] 1 :=
    (Iso_valid.evValid.add hd.bound (Iso_valid.bound_const h.iso)).congr
      (filter_all _ => sub_add_cancel ..)
  have ha : Ev (σ.Start true (-τ.P)) := by
    filter_upwards [hb, hn.period] with _ hb hp
    simpa [hp] using Take.Start.period_mul (fb := true) hb (-1)
  obtain ⟨l, hl, he⟩ := Sharp.sharp w.toStack hu w.slot.of_const_box hk hR
    (show -τ.P < 2 * τ.P by linarith only [h.pos]) ha
  obtain ⟨M, _, hl⟩ := Budget.bound_base.mp hl
  refine ⟨M, ?_⟩
  filter_upwards [hl, he, hn.period] with _ hl he hp
  rw [hp]
  rw [abs_one, mul_one] at hl
  exact sharp_mono he (le_trans (le_abs_self _) hl)

variable [Ha.StateAPI] [PanelAPI]

lemma limit (h : τ.Playing f) (hc : Check p τ)
    (hn : τ.Near σ) (hb : Ev σ.Basic) (hc' : Ev (CheckB p σ C)) :
    τ.Limit σ := by
  obtain ⟨w, g⟩ := bridge h hc hn hb hc'
  have hp := g.board.price {0} (.of_forall (by intro; exact Finset.Subset.refl _))
  have sq := close g.board (.of_forall rfl) (Budget.strict_base.mpr w.len)
  exact ⟨ready h hc, hp, sq, gamma_near hn⟩

public theorem makeLoom : Take.Loom where
  ready := ready
  attic := attic
  limit := limit
  board := board
  board_attic := board_attic
  close := close
  near_stack h hc hn hb hc' := (near_backdrop h hc hn hb hc').toStack
  build h hc hd hR hn := build h hc hd hR
    (fun s hs => ⟨_, hn s hs, filter_all _ => .inr rfl⟩)
  edge h hc hn hb hc' := by
    obtain ⟨w, g⟩ := bridge h hc hn hb hc'
    exact ⟨_, _, .of_forall rfl, w.len.little, .of_forall rfl, .of_forall rfl, g.board⟩
  sharp := Sharp.sharp
  sharp_near := sharp_near

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Slab.makeLoom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Slab
