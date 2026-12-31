module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Correction.Contest
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Repair.ContestInverse
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Repair

/-!
# Playing for exact stations

Hm4.1: win the nonlinear correction by zeroing the source, then using
approximate loading at the linearization of the game score. Use the implicit
solver and the path composition rules of `Contest.Inverse` for the parameter
dependence through a first derivative.
-/

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Repair

open Set SmoothBranching.Ultra Filter Topology
open scoped SmoothBranching.FastInstances

open Branching.EAlg SmoothBranching.EAlg Correction
open scoped SmoothBranching.Weyl.Fast

variable {E F : Type}

/-! ## Meters -/

section

variable [NormedAddCommGroup E]

lemma normMeter [NormedSpace ℝ E] : Meter (Gauge.ofNorm (E := E)) where
  valid := Gauge.ofNorm_valid
  sep := fun _ hx => norm_le_zero_iff.mp hx

lemma normComplete [CompleteSpace E] : (Gauge.ofNorm (E := E)).Complete := by
  intro f _ hf
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (show CauchySeq f from Metric.cauchySeq_iff'.mpr fun ε hε => by
      obtain ⟨n, hn⟩ := hf (ε / 2) (half_pos hε)
      exact ⟨n, fun i hi => (dist_eq_norm ..).trans_lt
        (lt_of_le_of_lt (hn i hi n le_rfl) (half_lt_self hε))⟩)
  exact ⟨x, ⟨_, le_rfl⟩, fun ε he => (Metric.tendsto_nhds.mp hx ε he).mono fun i hi =>
    le_of_lt ((dist_eq_norm ..).symm.trans_lt hi)⟩

end

lemma pull_complete [Sub E] [Sub F] {q : Gauge E} (hq : q.Complete) {f : F → E}
    (hf : Function.Surjective f) (sub : ∀ x y, f (x - y) = f x - f y) :
    (q.pull f).Complete := by
  intro u hu hc
  obtain ⟨x, hm, ht⟩ := hq (f ∘ u) hu fun ε he =>
    (hc ε he).imp fun n hn i hi j hj => (sub ..) ▸ hn i hi j hj
  obtain ⟨x, rfl⟩ := hf x
  exact ⟨x, hm, fun ε he => (ht ε he).mono fun i hi =>
    show q (f _) ε from sub _ _ ▸ hi⟩

abbrev Signal := Ground (Ten ℝ)
abbrev volume (n : ℕ) : Gauge Signal := Ground.Iso n univ
abbrev rhythm (θ : Turf) : Gauge (ℝ → Cusp.Slots θ) := Gauge.ofNorm.cube θ.pitch univ
abbrev ink (θ : Turf) := Page.gauge (fret θ)

variable {θ : Turf} {n : ℕ}

lemma volMeter : Meter (volume n) where
  valid := Ground.Iso_valid
  sep := fun _ hx => funext fun _ => funext fun _ =>
    norm_le_zero_iff.mp (Ground.Iso_eval hx (mem_univ _) _)

lemma volComplete : (volume n).Complete :=
  pull_complete (Gauge.ofNorm_valid.cube_complete normComplete)
    (fun x => ⟨_, Ground.uncurry_curry x⟩) (fun _ _ => rfl)

lemma rhythmMeter : Meter (rhythm θ) where
  valid := Gauge.ofNorm_valid.cube _ _
  sep := normMeter.sep.cube

lemma rhythmComplete : (rhythm θ).Complete :=
  Gauge.ofNorm_valid.cube_complete normComplete

lemma inkMeter : Meter (ink θ) where
  valid := Page.gauge_valid _
  sep := fun _ hx => (Weyl.size_eq_zero _ _).mp (le_antisymm hx (Weyl.size_nonneg ..))

lemma bright : (Take.brightness θ).Valid :=
  volMeter.valid.prod (rhythmMeter.valid.prod Ground.Wave_valid)

def ear : ResponsePair Move :=
  Classical.choice ((hilbert.prod Hilbert.finite).prod hilbert).ear

/-! ## Input size. Dropping the support and periodicity conditions. -/

abbrev song (θ : Turf) := volume (θ.sound - 100)
abbrev loud (θ : Turf) := volume (θ.S - 100)
abbrev hum (θ : Turf) := volume (θ.S + 7000 * θ.B)

def plain (θ : Turf) : Gauge (Band θ) :=
  .both ((song θ).pull Band.u)
  (.both ((ink θ).pull Band.page)
   (.both ((rhythm θ).pull Band.slots)
    ((hum θ).pull Band.source)))

lemma pulled [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) {q : Gauge F} (m : Meter q) : (q.pull L).Valid :=
  m.valid.pull (map_add _) (L.map_smul)

lemma plainMeter : Meter (plain θ) where
  valid := (pulled _ volMeter).both <| (pulled _ inkMeter).both <|
    (pulled _ rhythmMeter).both (pulled _ volMeter)
  sep := by
    rintro x ⟨u, p, s, h⟩
    exact Band.ext (volMeter.sep h) (inkMeter.sep p)
      (Body.ext (volMeter.sep u) (rhythmMeter.sep s))

variable {P R : ℝ}

lemma weaker {x r} (h : level θ P R x r) : plain θ x r :=
  ⟨h.1.2, h.2.1.2, h.2.2.1, h.2.2.2.2⟩

lemma levelMeter (h : (level θ P R).Valid) : Meter (level θ P R) :=
  ⟨h, fun _ h => plainMeter.sep (weaker h)⟩

lemma stronger (x r) (hm : (level θ P R).mem x) (h : plain θ x r) : level θ P R x r := by
  obtain ⟨_, hm⟩ := hm
  exact ⟨⟨hm.1.1, h.1⟩, ⟨hm.2.1.1, h.2.1⟩, h.2.2.1, hm.2.2.2.1, h.2.2.2⟩

lemma join [AddCommGroup E] [Module ℝ E] {x : Hy E} {p q : Gauge E}
    (hp : p.Valid) (hq : q.Valid)
    (h : x ≲g[pulse.poly, p] 1) (k : x ≲g[pulse.poly, q] 1) :
    x ≲g[pulse.poly, p.both q] 1 :=
  (hp.evValid.both_iff hq.evValid).mpr ⟨h, k⟩

lemma rung {b : Hy (Band θ)} (h : Band.Ringing R (θ.S + 7000 * θ.B) b)
    (ht : Ev (Band.Time P b)) : b ≲g[pulse.poly, level θ P R] 1 := by
  have u : b.u ≲g[pulse.poly, song θ] 1 :=
    h.u.map (.of_forall fun _ h => Ground.Iso_of_le h (Nat.sub_le ..))
  have hp : b ≲g[pulse.poly, plain θ] 1 :=
    join (pulled _ volMeter)
      ((pulled _ inkMeter).both ((pulled _ rhythmMeter).both (pulled _ volMeter))) u <|
    join (pulled _ inkMeter) ((pulled _ rhythmMeter).both (pulled _ volMeter)) (h.page _) <|
    join (pulled _ rhythmMeter) (pulled _ volMeter) h.slots h.source.bound
  apply hp.map
  filter_upwards [ht, h.per, h.per_source, h.box] with _ t hu hs hb _ hp
  exact ⟨⟨⟨t.u, hu⟩, hp.1⟩, ⟨hb, hp.2.1⟩, hp.2.2.1, ⟨t.source, hs⟩, hp.2.2.2⟩

/-- Zero the source. -/
def mute : Band θ →ₗ[ℝ] Band θ where
  toFun b := .mk 0 b.page b.body
  map_add' _ _ := Band.ext (zero_add _).symm rfl rfl
  map_smul' _ _ := Band.ext (smul_zero _).symm rfl rfl

lemma mute_fixed {b : Band θ} (h : b.source = 0) : mute b = b := Band.ext h.symm rfl rfl

section

variable (m : Meter (level θ P R))
include m

lemma quieter {b r} (h : level θ P R b r) : level θ P R (mute b) r :=
  ⟨h.1, h.2.1, h.2.2.1, (m.valid.mono m.valid.zero (m.valid.nonneg h)).2.2.2⟩

lemma quieter_mem {b} (h : (level θ P R).mem b) : (level θ P R).mem (mute b) :=
  h.imp fun _ hb => quieter m hb

lemma hum_diff {b : Band θ} (hm : (level θ P R).mem b) {r} (hs : hum θ b.source r) :
    level θ P R (mute b - b) r := by
  apply stronger _ _ (m.valid.sub_mem (quieter_mem m hm) hm)
  have h := weaker (m.valid.mono m.valid.zero (volMeter.valid.nonneg hs))
  constructor
  · change song θ (b.u - b.u) _
    rw [sub_self]
    exact h.1
  refine ⟨?_, ?_, ?_⟩
  · change ink θ (b.page - b.page) _
    rw [sub_self]
    exact h.2.1
  · change rhythm θ (b.slots - b.slots) _
    rw [sub_self]
    exact h.2.2.1
  · change hum θ (0 - b.source) _
    rw [zero_sub]
    exact volMeter.valid.neg hs

end

local notation "K" => pulse.poly

structure Similar [Norm E] [Sub E] (x y : Hy E) : Prop where
  bound : ‖x‖ ≲[K] 1
  close : ‖y-x‖ ≺[K] 1

lemma similar (m : Meter (level θ P R)) {b : Hy (Band θ)}
    (h : Band.Ringing R (θ.S + 7000 * θ.B) b) (ht : Ev (Band.Time P b)) :
    Similar (m.raw b) (m.raw (mute b)) := by
  have hb := rung h ht
  refine ⟨m.bound.mp (hb.congr (hb.mem.mono fun hx => (m.v_raw hx).symm)), ?_⟩
  have hm : ‖m.raw (mute b) - m.raw b‖ ≺₀[K] 1 := by
    apply m.bound.mp
    apply h.source.map
    filter_upwards [hb.mem] with _ hx _ hs
    rw [map_sub, m.v_raw hx, m.v_raw (quieter_mem m hx)]
    exact hum_diff m hx hs
  rcases hm with hz | hs
  · intro hc
    obtain ⟨_, hz, hn⟩ := (hz.and (hc.nz (.of_forall one_ne_zero))).exists_point
    exact hn hz
  · exact hs

/-! ## A simultaneous transfer and comparison rule

Take two nearby paths `x` and `y`, and a map regular along `x`.
Suppose on `x` we already know the instant velocities of the output (perhaps
at lower regularity). Then those on `y` are close to them. -/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]

abbrev disk (X : Type) [NormedAddCommGroup X] := Metric.ball (0 : X) 5

omit [NormedSpace ℝ X] in
lemma disk_mem {x : X} : x ∈ disk X ↔ ‖x‖ < 5 := mem_ball_zero_iff

omit [NormedSpace ℝ X] in
lemma inside {x : Hy X} (hx : Ev (x ∈ disk X)) : Ev (‖x‖ < 5) :=
  hx.mono fun hx => disk_mem.mp hx

omit [NormedSpace ℝ X] in
lemma into {x : Hy X} (hx : Ev (‖x‖ < 5)) : Ev (x ∈ disk X) :=
  hx.mono fun hx => disk_mem.mpr hx

/-- First-order companions. -/
structure Along (x y : Hy (X → E)) : Prop where
  sim (p : Hy X) : Ev (‖p‖ < 5) → Similar (x p) (y p)
  vel : ∃ dx dy : Hy (X → X → E), Ev (Jets .ofNorm (disk X) x dx) ∧
    Ev (Jets .ofNorm (disk X) y dy) ∧
    ∀ p : Hy X, Ev (‖p‖ < 5) → ∀ v : Hy X, ‖v‖ ≲ 1 → Similar (dx p v) (dy p v)

/-- Has velocities, negligibly changed from `du`. -/
def Shadows (q : Gauge F) (w : Hy (X → F)) (du : Hy (X → X → F)) : Prop :=
  ∃ dw : Hy (X → X → F), Ev (Jets q (disk X) w dw) ∧
    ∀ p : Hy X, Ev (‖p‖ < 5) → ∀ v : Hy X, ‖v‖ ≲ 1 → dw p v - du p v ≺₀g[K, q] 1

lemma Along.shadows [FiniteDimensional ℝ X] {q q' : Gauge F}
    {x y : Hy (X → E)} (h : Along x y)
    (m : Meter q) (c : q.Complete) (m' : Meter q') (sub : ∀ {w r}, q w r → q' w r)
    (f : Hy (E → F)) (hf : ∀ p : Hy X, Ev (‖p‖ < 5) → Repair.Reg K q f (x p))
    {u : Hy (X → F)} {du : Hy (X → X → F)}
    (ju : Ev (Jets q' (disk X) u du))
    (eq : Ev (∀ p, ‖p‖ < 5 → f (x p) = u p)) :
    Shadows q (fun p => f (y p)) du := by
  obtain ⟨dx, dy, jx, jy, hd⟩ := h.vel
  have before := m.path c Metric.isOpen_ball jx fun p hp => hf p (inside hp)
  have after := m.path c Metric.isOpen_ball jy fun p hp =>
    (hf p (inside hp)).at_neighbor (h.sim p (inside hp)).close
  refine ⟨_, after, fun p hp v hv => ?_⟩
  have s := hd p hp v hv
  apply ((hf p hp).speed m c (h.sim p hp).close s.bound s.close).congr
  filter_upwards [ju, eq, before, into hp] with _ j e i ip
  have j' := agree (weaker_jets i sub) Metric.isOpen_ball
    (w := u) (fun _ hp => e _ (disk_mem.mp hp)) (fun _ _ => rfl)
  exact congrArg (_ - ·) (speed_unique m' j' j ip v)

end

/-! ## Build the input pair -/

section

variable [Keys] [Cusp.Engine] {e : Cal.Env} {τ : Take e.θ} {a : Arc e (Band e.θ)}
  (h : Round.House τ R a 5) (m : Meter (level e.θ τ.P R))

include h

lemma plain_jets : Ev (Jets (plain e.θ) (disk (Cue e)) a.fn a.vel) := by
  filter_upwards [h.u_jets, h.page_jets (fret e.θ), h.slots_jets, h.source_jets] with _ u p s t
  have vu := pulled (Band.u (θ := e.θ)) (volMeter (n := e.θ.sound - 100))
  have vp := pulled (Band.page (θ := e.θ)) (inkMeter (θ := e.θ))
  have vs := pulled (Band.slots (θ := e.θ)) rhythmMeter
  have vt := pulled (Band.source (θ := e.θ)) (volMeter (n := e.θ.S + 7000 * e.θ.B))
  exact both_jets vu (vp.both (vs.both vt)) ((pull_jets_iff _).mpr u) <|
    both_jets vp (vs.both vt) ((pull_jets_iff _).mpr p) <|
    both_jets vs vt ((pull_jets_iff _).mpr s) ((pull_jets_iff _).mpr t)

lemma level_mem : Ev (∀ x ∈ disk (Cue e), (level e.θ τ.P R).mem (a.fn x) ∧
    ∀ v, ‖v‖ ≤ 1 → (level e.θ τ.P R).mem (a.vel x v)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have hx := inside hx
  refine (rung (h.chair x hx).toRinging (h.time x hx)).mem.and ?_
  refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  have hv : ‖v‖ ≲ 1 := .of_le (.of_forall (norm_nonneg _)) hv
  exact (rung (h.vel x hx v hv).toRinging (h.vel_time x hx v hv)).mem

include m

lemma level_jets : Ev (Jets (level e.θ τ.P R) (disk (Cue e)) a.fn a.vel) :=
  ((plain_jets h).and (level_mem h)).mono fun ⟨j, h⟩ =>
    restrict_jets plainMeter m.valid stronger Metric.isOpen_ball j h

lemma inputs : ∃ x y : Hy (Cue e → m.Space), Along x y ∧
    Ev (∀ p, ‖p‖ < 5 → m.v (x p) = a.fn p ∧ m.v (y p) = mute (a.fn p)) := by
  have j := level_jets h m
  refine ⟨fun p => m.raw (a.fn p), fun p => m.raw (mute (a.fn p)), ⟨?_, ?_⟩, ?_⟩
  · exact fun p hp => similar m (h.chair p hp).toRinging (h.time p hp)
  · refine ⟨fun p v => m.raw (a.vel p v), fun p v => m.raw (mute (a.vel p v)),
      j.mono (fun i => m.raw_jets i Metric.isOpen_ball), ?_, ?_⟩
    · apply j.mono
      intro _ i
      exact m.raw_jets ((pull_jets_iff mute).mp (weaker_jets i (quieter m))) Metric.isOpen_ball
    · exact fun p hp v hv => similar m (h.vel p hp v hv).toRinging (h.vel_time p hp v hv)
  · apply j.mono
    intro _ i p hp
    have hp := i.mem p (disk_mem.mpr hp)
    exact ⟨m.v_raw hp, m.v_raw (quieter_mem m hp)⟩

end

/-! ## Solving locally at one point -/

variable {r : Gear.Rack}

section

variable (m : Meter (level θ P R)) (g : Game θ r)

/-- Move to make. -/
def step (z : m.Space) : Move := solve ear (g.score (m.v z))

/-- Result at the solved move. -/
def play (z : m.Space) : Band θ := g.result (m.v z) (step m g z)

end

/-- The page adjustment for a move. -/
def write (k : Cord) : Move →ₗ[ℝ] Page := k.comp (LinearMap.snd ..)

structure ValidPlay [Cusp.Engine] (τ : Take θ) (r : Gear.Rack)
    (k : Cord) (b c : Band θ) (w : Move) : Prop where
  on : (c.take τ).On
  source : c.source = 0
  tune : (c.take τ).tune r = 0
  fixed : b.source = 0 → c = b
  page : c.page = b.page + write k w

/-- Image readout. -/
def lamp [Cusp.Engine] (τ : Take θ) (b : Band θ) := (b.take τ).image

section

variable [Cusp.Engine] {τ : Take θ} {m : Meter (level θ τ.P R)}

structure Seat (m : Meter (level θ τ.P R)) (k : Hy Cord)
    (g : Hy (Game θ r)) (b : Hy (Band θ)) (x : Hy m.Space) : Prop where
  good : Good τ R b k g
  at_x : Ev (m.v x = b)
  bound : ‖x‖ ≲[K] 1

namespace Seat

variable {k : Hy Cord} {g : Hy (Game θ r)} {b : Hy (Band θ)} {x y : Hy m.Space}
  (h : Seat m k g b x)
include h

lemma wins_here : Ev (step m g x = 0 ∧ play m g x = b) := by
  filter_upwards [h.good.plays, h.at_x] with _ hp hx
  have hs : step m g x = 0 := solve_zero ear (hx ▸ hp.1)
  exact ⟨hs, by rw [play, hs, hx]; exact hp.2⟩

lemma close (hy : ‖y-x‖ ≺[K] 1) : m.v y - b ≺₀g[K, level θ τ.P R] 1 :=
  (m.bound.mpr hy.little).congr (h.at_x.mono fun hx => by rw [map_sub, hx])

lemma patch {B : Hy Ultra.Box} {d : HC m.Space} {w : HC Move}
    (hd : Ev (B.dim ≤ 4)) (sd : Repair.Small K B d) (sw : Repair.Small K B w) :
    Patch τ.P R b B (m.v (x + d)) w where
  dim := hd
  inputs := by
    apply (m.box hd).mpr
    apply (Budget.Bound.of_le (.of_forall (B.N_nonneg _))
      (.of_forall (B.N_add_le ..))).trans
    simp only [Ultra.Box.N_const]
    exact h.bound.add sd.boxed
  moves := gbound_box_of_N sw.boxed
  close s hs := h.close (y := x + vertex s d) (by
    simpa only [add_sub_cancel_left] using sd.tiny s hs)
  tiny s hs := (sw.tiny s hs).little

lemma ready : Ready K (fun (d : m.Space) => g.score (m.v (x + d))) where
  box hd sd w ht hw := by
    have hx := h.good.score (h.patch (w := w) (hd.mono fun d => d.trans (by decide)) sd ⟨ht, hw⟩)
    exact hx.box_N ((Budget.PowClosed.const _).of_le hd)
  center := by
    filter_upwards [h.good.plays, h.at_x] with _ hp hx
    rw [add_zero, hx]
    exact hp.1
  lift w hw := by
    obtain ⟨v, hv, e⟩ := h.good.load w (1/2) (.of_le (.of_forall (norm_nonneg _)) hw)
      (.of_forall (by intro; norm_num)) (.const _)
    refine ⟨v, hv, ?_⟩
    filter_upwards [h.at_x, e] with _ hx he
    rw [add_zero, hx]
    exact he

lemma step_reg : Repair.Reg K .ofNorm (step m g) x where
  valid := normMeter.valid
  box hd sa := gbound_box_of_N (h.ready.cube ear hd sa).boxed

lemma solved (hy : ‖y-x‖ ≺[K] 1) : Ev (g.score (m.v y) (step m g y) = 0) := by
  simpa only [add_sub_cancel, step] using h.ready.solved ear hy

lemma tiny (hy : ‖y-x‖ ≺[K] 1) : ‖step m g y‖ ≺₀[K] 1 := by
  simpa only [add_sub_cancel, step] using (h.ready.tiny ear hy).little

lemma lamp_reg : Repair.Reg K (Take.brightness θ) (fun z => lamp τ (play m g z)) x where
  valid := bright
  box {B a} hd sa := by
    have pa := h.patch (hd.mono fun d => d.trans (by decide)) sa (h.ready.cube ear hd sa)
    apply h.good.bright pa
    exact ev_forall.mpr fun s => ev_imp.mpr fun hs =>
      h.ready.solved ear (sa.tiny (fun [UIdx] => @bits s) hs)

lemma u_reg : Repair.Reg K (loud θ) (fun z => (play m g z).u) x where
  valid := volMeter.valid
  box hd sa := (h.lamp_reg.box hd sa).map (.of_forall fun _ hy => (Gauge.box_prod_iff.mp hy).1)

lemma slots_reg : Repair.Reg K (rhythm θ) (fun z => (play m g z).slots) x where
  valid := rhythmMeter.valid
  box hd sa := (h.lamp_reg.box hd sa).map (.of_forall fun _ hy =>
    (Gauge.box_prod_iff.mp (Gauge.box_prod_iff.mp hy).2).1)

lemma like (hy : ‖y-x‖ ≺[K] 1) :
    Cusp.Like univ ((play m g y).take τ).tip τ.tip :=
  h.good.like (h.close hy) (h.tiny hy) (h.solved hy)

lemma valid (hy : ‖y-x‖ ≺[K] 1) (e : Ev (m.v y = mute b)) :
    Ev (ValidPlay τ r k b (play m g y) (step m g y)) := by
  filter_upwards [e, h.at_x, h.wins_here, h.good.root (h.close hy) (h.tiny hy) (h.solved hy)]
    with _ e hx win acts
  obtain ⟨s, p, t, a⟩ := acts
  have z : (m.v y).source = 0 := congrArg Band.source e
  have pg : (m.v y).page = b.page := (congrArg Band.page e).trans rfl
  rw [z] at a
  rw [pg] at p
  refine ⟨a, s.trans z, t, fun hs => ?_, p⟩
  have eq : y = x := Subtype.ext (e.trans ((mute_fixed hs).trans hx.symm))
  exact eq ▸ win.2

end Seat
end

/-! ## Running on the disk -/

variable {k : Hy Cord}

section
variable [Keys] [Cusp.Engine] {e : Cal.Env} {τ : Take e.θ} {a : Arc e (Band e.θ)}

structure RunOK (τ : Take e.θ) (r : Gear.Rack) (k : Hy Cord)
    (a : Arc e (Band e.θ))
    (f : Hy (Cue e → Band e.θ)) (w : Hy (Cue e → Move)) : Prop where
  moves : Shadows .ofNorm w (fun _ _ => 0)
  fields : Shadows (loud e.θ) (fun p => (f p).u) (fun p v => (a.vel p v).u)
  slots : Shadows (rhythm e.θ) (fun p => (f p).slots) (fun p v => (a.vel p v).slots)
  calm : Ev (∀ p ∈ disk (Cue e), Calm (Take.brightness e.θ) (fun z => lamp τ (f z)) p)
  valid : Ev (∀ p, ‖p‖ < 5 → ValidPlay τ r k (a.fn p) (f p) (w p))
  like (p : Hy (Cue e)) : Ev (‖p‖ < 5) → Cusp.Like univ ((f p).take τ).tip τ.tip
  tiny (p : Hy (Cue e)) : Ev (‖p‖ < 5) → ‖w p‖ ≺₀[K] 1
  near (p : Hy (Cue e)) : Ev (‖p‖ < 5) →
    lamp τ (f p) - lamp τ (a.fn p) ≺₀g[K, Take.brightness e.θ] 1

lemma run (h : Round.House τ R a 5) (m : Meter (level e.θ τ.P R))
    (g : Hy (Game e.θ r)) (good : ∀ p : Hy (Cue e), Ev (‖p‖ < 5) → Good τ R (a.fn p) k g) :
    ∃ f w, RunOK τ r k a f w := by
  obtain ⟨x, y, al, decode⟩ := inputs h m
  have seat (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5)) : Seat m k g (a.fn p) (x p) :=
    ⟨good p hp, (hp.mp (decode.all p)).mono fun h => h.1, (al.sim p hp).bound⟩
  have near (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5)) := (al.sim p hp).close
  have wins : Ev (∀ p, ‖p‖ < 5 → step m g (x p) = 0 ∧ play m g (x p) = a.fn p) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp => (seat p hp).wins_here
  refine ⟨fun p => play m g (y p), fun p => step m g (y p), ?_⟩
  constructor
  · exact al.shadows normMeter normComplete normMeter (fun h => h)
      (step m g) (fun p hp => (seat p hp).step_reg)
      (.of_forall (zero_jets normMeter.valid)) (wins.mono fun w p hp => (w p hp).1)
  · have le : e.θ.sound - 100 ≤ e.θ.S - 100 := by unfold Turf.sound; omega
    exact al.shadows volMeter volComplete volMeter (fun hw => Ground.Iso_of_le hw le)
      (fun z => (play m g z).u) (fun p hp => (seat p hp).u_reg)
      h.u_jets (wins.mono fun w p hp => congrArg _ (w p hp).2)
  · exact al.shadows rhythmMeter rhythmComplete rhythmMeter (fun h => h)
      (fun z => (play m g z).slots) (fun p hp => (seat p hp).slots_reg)
      h.slots_jets (wins.mono fun w p hp => congrArg _ (w p hp).2)
  · obtain ⟨_, _, _, jy, _⟩ := al.vel
    exact path_calm (f := fun z => lamp τ (play m g z)) jy fun p hp =>
      (seat p (inside hp)).lamp_reg.at_neighbor (near p (inside hp))
  · exact ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      (seat p hp).valid (near p hp) ((hp.mp (decode.all p)).mono fun h => h.2)
  · exact fun p hp => (seat p hp).like (near p hp)
  · exact fun p hp => (seat p hp).tiny (near p hp)
  · intro p hp
    apply ((seat p hp).lamp_reg.near (near p hp)).congr
    exact (seat p hp).wins_here.mono fun h => by rw [h.2]

end

/-! ## Page velocities and support -/

section

variable (h : Chord θ R k)
include h

lemma write_bound : write k ≲g[K, Gauge.ofNorm.op (ink θ)] 1 := by
  refine Gauge.ofNorm_valid.evValid.op_of_unit inkMeter.valid.evValid
    (.of_forall fun _ _ _ => map_smul _ _ _) ?_
  intro x hx
  exact h.cost x.2 (.of_le (.of_forall (norm_nonneg _))
    (hx.mono fun h => (norm_snd_le _).trans h))

lemma write_tiny (x : Hy Move) (hx : x ≺₀g[K, Gauge.ofNorm] 1) :
    write k x ≺₀g[K, ink θ] 1 := by
  simpa only [one_mul] using ((write_bound h).apply_right hx)

end

def Fits (R : ℝ) (p : Page) : Prop := Function.support p ⊆ Page.box R

lemma fits (pos : 0 < R) {b : Band θ} (hb : (level θ P R).mem b)
    {p : Page} (hp : Fits (R+1) p) : Fits (R+1) (b.page + p) := by
  obtain ⟨_, hb⟩ := hb
  exact (Page.supported _).add_mem (hb.2.1.1.trans (Page.box_mono pos (le_add_of_nonneg_right
    zero_le_one))) hp

variable [Keys] [Cusp.Engine] {e : Cal.Env} {τ : Take e.θ} {a : Arc e (Band e.θ)}

section

variable {f : Hy (Cue e → Band e.θ)} {w : Hy (Cue e → Move)}
  (runOK : RunOK τ r k a f w)
  (ck : Chord e.θ R k)
include runOK ck

lemma pages_near (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5)) :
    (f p).page - (a.fn p).page ≺₀g[K, ink e.θ] 1 := by
  apply (write_tiny ck (w p) (gbound_ofNorm_iff.mpr (runOK.tiny p hp))).congr
  exact (hp.mp (runOK.valid.all p)).mono fun h => by rw [h.page, add_sub_cancel_left]

lemma pages (pos : 0 < R) (h : Round.House τ R a 5) (m : Meter (level e.θ τ.P R)) :
    ∃ dp : Hy (Cue e → Cue e → Page),
      Ev (Jets (ink e.θ) (disk (Cue e)) (fun p => (f p).page) dp) ∧
      Ev (∀ p ∈ disk (Cue e), Fits (R+1) (f p).page ∧ ∀ v, Fits (R+1) (dp p v)) ∧
      ∀ p : Hy (Cue e), Ev (‖p‖ < 5) → ∀ v : Hy (Cue e), ‖v‖ ≲ 1 →
        dp p v - (a.vel p v).page ≺₀g[K, ink e.θ] 1 := by
  obtain ⟨dw, jw, d⟩ := runOK.moves
  refine ⟨fun p v => (a.vel p v).page + write k (dw p v), ?_, ?_, ?_⟩
  · filter_upwards [h.page_jets (fret e.θ), jw, (write_bound ck).mem, runOK.valid]
      with _ jp j mk valid
    exact agree (add_jets inkMeter.valid jp (linear_jets (write k) inkMeter.valid j mk))
      Metric.isOpen_ball (fun p hp => (valid _ (disk_mem.mp hp)).page.symm) (fun _ _ => rfl)
  · filter_upwards [level_jets h m, ck.box, runOK.valid] with _ j box valid p hp
    rw [(valid _ (disk_mem.mp hp)).page]
    exact ⟨fits pos (j.mem p hp) (box _), fun v => fits pos (j.mem' p hp v) (box _)⟩
  · intro p hp v hv
    apply (write_tiny ck _ (d p hp v hv)).congr
    exact .of_forall (by intro; rw [sub_zero, add_sub_cancel_left])

end

/-! ## Winning -/

variable [Tracks] [GameAPI]

lemma loop (pos : 0 < R) (f : Cue e → Band e.θ) (df : Cue e → Cue e → Band e.θ)
    (fields : Jets (loud e.θ) (disk _) (fun p => (f p).u) (fun p v => (df p v).u))
    (slots : Jets (rhythm e.θ) (disk _) (fun p => (f p).slots) (fun p v => (df p v).slots))
    (pages : Jets (ink e.θ) (disk _) (fun p => (f p).page) (fun p v => (df p v).page))
    (plays : ∀ p ∈ disk _, ((f p).take τ).On ∧ Fits R (f p).page)
    {p} (hp : p ∈ disk _) (v) (hc : Calm (Take.brightness e.θ) (fun p => lamp τ (f p)) p)
    (zero : (df p v).source = 0) (box : Fits R (df p v).page) :
    ((f p).take τ).Loop (df p v).tape (df p v).song := by
  let z t := f (p + (t : ℝ) • v)
  have e : z 0 = f p := by simp [z]
  rw [← e]
  apply GameAPI.loop
  refine ⟨pos, ?_, zero, box, fields.mem' p hp v, slots.mem' p hp v, ?_, ?_, ?_, ?_⟩
  · have h : Tendsto (fun t => p + t • v) (𝓝 (0 : ℝ)) (𝓝 p) := by
      have h : Continuous (fun t : ℝ => p + t • v) :=
        continuous_const.add (continuous_id'.smul continuous_const)
      simpa only [zero_smul, add_zero] using h.tendsto 0
    exact (h.eventually (Metric.isOpen_ball.eventually_mem hp)).mono fun _ hp => plays _ hp
  · rw [e]; exact Repair.slope fields hp v
  · rw [e]; exact Repair.slope slots hp v
  · rw [e]; exact Repair.slope pages hp v
  · rw [e]; exact hc.ray v

theorem win {p : Hy Props} (h : Contest τ r R k p a) : ∃ c, Win τ r R a c := by
  have m := levelMeter (GameAPI.valid e.θ τ.P R)
  obtain ⟨g, good⟩ := GameAPI.playable h
  obtain ⟨f, w, o⟩ := run h.house m g good
  obtain ⟨du, ju, cu⟩ := o.fields
  obtain ⟨ds, js, cs⟩ := o.slots
  obtain ⟨dp, jp, bp, cp⟩ := pages o h.chord h.pos h.house m
  let c : Arc e (Band e.θ) := {
    fn := f
    vel x v := .mk 0 (dp x v) (.mk (du x v) (ds x v))
    -- Only genuine first variations updated here, not nil variations.
    nil := a.nil }
  refine ⟨c, {
    jets_u := ju
    jets_slots := js
    jets_page := jp
    continuous := o.calm.mono fun hc x hx => (hc x (disk_mem.mpr hx)).tends bright
    plays := ?_
    loop := ?_
    exact_at := o.valid.mono fun hv x hx => (hv x hx).fixed
    like := o.like
    difference x hx := ⟨o.near x hx, pages_near o h.chord x hx⟩
    change_vel x hx v hv := ⟨cu x hx v hv, cs x hx v hv, cp x hx v hv⟩ }⟩
  · filter_upwards [o.valid, bp] with _ hv hb x hx
    have hx' := hv x hx
    exact ⟨hx'.on, hx'.source, hx'.tune, (hb x (disk_mem.mpr hx)).1⟩
  · filter_upwards [o.valid, o.calm, bp, ju, js, jp] with _ hv hc hb u s p x hx v
    have hx := disk_mem.mpr hx
    have support := (hb x hx).2 v
    exact ⟨loop (add_pos h.pos zero_lt_one) f c.vel u s p
      (fun x hx => ⟨(hv x (disk_mem.mp hx)).on, (hb x hx).1⟩) hx v (hc x hx) rfl support,
      rfl, support⟩

public theorem provider : Correction.API where
  correct := win

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Repair.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Repair
