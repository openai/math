module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.Push


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Dynamics
open Analysis.AsymptoticField Set Voxel Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

/-!
## Raw fields with parameters
-/

section

open Metric

lemma space_eq {T T' : Tube} (e : T.R = T'.R) : T.space = T'.space := by
  rw [Tube.space, Tube.space, e]

lemma support_eq {T T' : Tube} (e : T.R = T'.R) : T.support = T'.support := by
  rw [Tube.support, Tube.support, e]

variable [Params] {T : Tube} {I : Type} {g : I → Frame} {D : Set I}

/-- Joint field assembled from snapshots. -/
abbrev each {Y : Type} (g : I → Frame)
    (Q : Frame → AsymptoticVector3 → Y) (p : I × AsymptoticVector3) :=
  Q (g p.1) p.2

abbrev tile (f : Frame) (x : AsymptoticVector3) := f.state (f.phase, x)

/-- Snapshots in a common domain. -/
structure Cases (T : Tube) (g : I → Frame) (D : Set I) : Prop where
  radius {i} : i ∈ D → (g i).tube.R = T.R
  good {i} : i ∈ D → ∃ s, FG (g i) s

namespace Cases
variable (h : Cases T g D) {i : I}
include h

lemma space (hi : i ∈ D) : (g i).tube.space = T.space := space_eq (h.radius hi)

lemma mem (hi : i ∈ D) {x} (hx : x ∈ T.space) : x ∈ (g i).tube.space := by
  rwa [h.space hi]

lemma supp (i) (hi : i ∈ D) : T.space ∩ Function.support (g i).payload ⊆ T.support := by
  obtain ⟨s, q⟩ := h.good hi
  rw [← h.space hi, ← support_eq (h.radius hi)]
  exact q.support_payload.trans inter_subset_left

lemma push {y} (hi : i ∈ D) :
    (g i).raw y = chartPush T.space (g i).S (g i).payload y := by
  rw [← h.space hi]
  rfl

variable [FarApart]

lemma change_S (i) (hi : i ∈ D) : IsChange T.space (g i).S := by
  obtain ⟨s, q⟩ := h.good hi
  rw [← h.space hi]
  exact q.change_S

lemma shift_maps :
    MapsTo (fun p => (p.1, (g p.1).shiftX p.2)) (D ×ˢ T.space) (D ×ˢ T.space) := by
  rintro ⟨i, x⟩ ⟨hi, hx⟩
  obtain ⟨s, q⟩ := h.good hi
  rw [← h.space hi]
  exact ⟨hi, q.shift_mem (h.mem hi hx)⟩

end Cases

variable [FarApart]

lemma thick : JetThick T.space (closedBall 0 (dn (-300))) := by
  intro x hx v hv t ht
  rw [mem_closedBall, dist_zero_right] at hv
  apply Tube.space_near hx
  rw [add_sub_cancel_left]
  trop [ht, hv]

variable {I₀ : ℕ → Type} [Model I I₀]

lemma Cases.dirDerivWithin_ni {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {Q : Frame → AsymptoticVector3 → Y} {A}
    (h : Cases T g D)
    (n : NearlyInternalOn (each g Q) (D ×ˢ T.space))
    (r : ∀ i ∈ D, RegularOn (Q (g i)) (g i).tube.space)
    (j : ∀ i ∈ D, ∀ x ∈ (g i).tube.space, JetBound (closedBall 0 (dn (-300))) (Q (g i)) x A)
    (v : AsymptoticVector3) :
    NearlyInternalOn (fun p => dirDerivWithin univ v (Q (g p.1)) p.2) (D ×ˢ T.space) := by
  exact n.cds_cjet_right (f := fun i => Q (g i))
    (fun i hi => by rw [← h.space hi]; exact r i hi)
    (closedBall_mem_nhds _ (Real.exp_pos _)) thick
    (fun i hi x hx => j i hi x (h.mem hi hx)) [v]

/-- Nearly internal family (with fixed geometric domain). The
stress component here will be convenient for `Sound`. -/
structure Fleet (T : Tube) (g : I → Frame) (D : Set I) : Prop extends Cases T g D where
  state : NearlyInternalOn (each g tile) (D ×ˢ T.space)
  pos : NearlyInternalOn (each g Ymap) (D ×ˢ T.space)
  stress : NearlyInternalOn (fun i => (g i).stage.stress) D

namespace Fleet
variable (h : Fleet T g D)
include h

section

omit [FarApart]

lemma w : NearlyInternalOn (each g Frame.w) (D ×ˢ T.space) := h.state.snd.fst
lemma m : NearlyInternalOn (each g Frame.m) (D ×ˢ T.space) := h.state.snd.snd.fst
lemma a : NearlyInternalOn (each g Frame.a) (D ×ˢ T.space) := h.state.snd.snd.snd

end

lemma S : NearlyInternalOn (each g Frame.S) (D ×ˢ T.space) :=
  h.pos.comp (NearlyInternalOn.id.fst.prod
    (NearlyInternalOn.id.snd.add (h.state.fst.fst.clm inj2))) h.shift_maps

lemma J : NearlyInternalOn (each g Frame.J) (D ×ˢ T.space) := by
  refine NearlyInternalOn.of_entry fun i j =>
    (h.dirDerivWithin_ni h.S (A := 1) ?_ ?_ (asymptoticUnitVec j)).apply i
  · intro k hk
    obtain ⟨s, q⟩ := h.good hk
    exact q.reg_S
  · intro k hk x hx
    obtain ⟨s, q⟩ := h.good hk
    exact (q.S_jet hx).mono_set (q.tiny_dirs hx)

lemma payload : NearlyInternalOn (each g Frame.payload) (D ×ˢ T.space) :=
  (h.J.mulVec h.w).prod ((h.J.mulVec h.m).prod h.a)

lemma raw : NearlyInternalOn (each g Frame.raw) (D ×ˢ univ) :=
  (niOn_chartPush (g := fun i => (g i).payload) h.change_S
    T.kSet_support T.support_subset h.S h.payload h.supp).congr
    fun _ hp => h.push hp.1

end Fleet

structure RF (T : Tube) (g : 𝓡 → Frame) (D : Set 𝓡) : Prop
    extends Frame.Family T g D where
  op : IsOpen D

namespace RF
variable {g : 𝓡 → Frame} {D : Set 𝓡} (h : RF T g D)
include h

omit [FarApart] in
lemma cases : Cases T g D := ⟨h.radius, h.good⟩

lemma S : RegularOn (each g Frame.S) (D ×ˢ T.space) :=
  h.pos.comp (RegularOn.id.fst.prod
    (RegularOn.id.snd.add (h.state.fst.fst.clm inj2))) h.cases.shift_maps

lemma J : RegularOn (each g Frame.J) (D ×ˢ T.space) :=
  h.S.jacobianWithin_slice (h.op.prod T.isOpen_space)

lemma payload : RegularOn (each g Frame.payload) (D ×ˢ T.space) :=
  (h.J.mulVec h.state.snd.fst).prod ((h.J.mulVec h.state.snd.snd.fst).prod h.state.snd.snd.snd)

lemma raw : RegularOn (each g Frame.raw) (D ×ˢ univ) :=
  (regularOn_chartPush (g := fun i => (g i).payload) h.cases.change_S
    T.kSet_support T.support_subset h.op.uniqueDiffOn h.S h.payload h.cases.supp).congr
    fun _ hp => h.cases.push hp.1

end RF

omit [FarApart] in
lemma FG.rf {f : Frame} {s} (h : FG f s) : RF f.tube (rephase f) phases where
  radius _ := rfl
  good hi := ⟨s, h.vary hi⟩
  op := phases_open
  state := h.adm.reg
  pos := h.stage.reg

end

/-!
## Analytic family of frames

Allow a simultaneous motion of the observation labels; this way
we handle the probes and ordinary parameter plots uniformly.
-/

section

abbrev discSet : Set 𝓡 := {z | ‖z‖ < 1}

lemma d₀ : (0 : 𝓡) ∈ discSet := by simp [discSet]

variable [Params]

/-- Analytic family with moving observations. Covers plots used
for raw fields; for evolution we'll also need a pair condition. -/
structure Trace (T : Tube) (g : 𝓡 → Frame) (A : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop
    extends Cases T g discSet where
  motion : Motion T.space T.space A
  bij {z} : ‖z‖ < 1 → BijOn (A z) T.space T.space

  state : Along T.space A (fun z => tile (g z))
  pos : Along T.space A (fun z => Ymap (g z))

abbrev chart (g : 𝓡 → Frame) (A : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (z : 𝓡) := (g z).S ∘ A z

variable {T : Tube} {g : 𝓡 → Frame} {A : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

abbrev floorR (x : AsymptoticVector3) := max ‖hor x‖ (dn (-201))

/-- Stronger trace with pair geometry constant along the disc. -/
structure Live (T : Tube) (g : 𝓡 → Frame) (A : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop
    extends Trace T g A where
  iso {z x y} : ‖z‖ < 1 → x ∈ T.space → y ∈ T.space → ‖A z x - A z y‖ = ‖x - y‖
  floor {z x} : ‖z‖ < 1 → x ∈ T.space → floorR (A z x) = floorR x
  pair {z x y} : ‖z‖ < 1 → x ∈ T.space → y ∈ T.space →
    ‖Ymap (g z) (A z x) - Ymap (g z) (A z y)‖ =
      ‖Ymap (g 0) x - Ymap (g 0) y‖

lemma trace_plot (p : Frame.Plot T g) : Trace T g (fun _ => id) where
  radius := p.radius
  good := p.good
  motion := {
    source := T.isOpen_space
    target := T.isOpen_space
    moves := fun _ => mapsTo_id _
    reg := fun _ => .id
    disc := fun _ => .const _
    unit := fun _ _ => by rw [jacobianWithin_id, Matrix.det_one, norm_one] }
  bij := fun _ => bijOn_id _
  state := fun _ => p.state
  pos := fun _ => p.pos

variable {x y : AsymptoticVector3} {z : 𝓡}

abbrev byProbe (f : Frame) (P : Probe) (δ z : 𝓡) := rephase f (P.turn z δ)

lemma FG.live [FarApart] {f : Frame} {s} (h : FG f s) (P : Probe) {δ} (hδ : δ ∈ phases) :
    Live f.tube (byProbe f P δ) (P.move f.tube) where
  radius _ := rfl
  good hz := ⟨s, h.vary (turn_mem P hz hδ)⟩
  motion := probe_motion h.r P
  bij := move_bij h.r P
  state x hx := h.adm.tame P (δ, x) ⟨hδ, hx⟩
  pos x hx := h.stage.tame P (δ, x) ⟨hδ, hx⟩
  iso := move_iso h.r P
  floor := floor_hor_move h.r P
  pair hz hx hy := by
    simp only [byProbe, turn_zero]
    exact h.stage.pair P hz hδ hx hy

namespace Trace
variable (h : Trace T g A)
include h

lemma here (hz : ‖z‖ < 1) (hx : x ∈ T.space) : A z x ∈ (g z).tube.space :=
  h.mem hz (h.motion.moves hz hx)

lemma C : Along T.space A (fun z => (g z).C) :=
  fun _ hx => (h.state hx).fst.fst

lemma label : Along T.space A (fun z => (g z).label) :=
  fun _ hx => (h.motion.disc hx).add (h.state hx).fst.snd

lemma w : Along T.space A (fun z => (g z).w) :=
  fun _ hx => (h.state hx).snd.fst

lemma m : Along T.space A (fun z => (g z).m) :=
  fun _ hx => (h.state hx).snd.snd.fst

lemma a : Along T.space A (fun z => (g z).a) :=
  fun _ hx => (h.state hx).snd.snd.snd

variable [FarApart]

lemma reg_S (z) (hz : ‖z‖ < 1) : RegularOn (g z).S T.space :=
  (h.change_S z hz).reg

/-- Chart position on the trace is analytic. For the unshifted
positions this is assumed; now Taylor-expand in the horizontal
recentering displacement, a disc small enough to stay within jet
control. -/
lemma S : Along T.space A (fun z => (g z).S) := by
  intro x hx
  have r z (hz : ‖z‖ < 1) : RegularOn (Ymap (g z)) T.space := by
    obtain ⟨s, q⟩ := h.good hz
    rw [← h.space hz]
    exact q.reg_Y
  have dp : Disc (fun z => (g z).shiftX (A z x)) :=
    (h.motion.disc hx).add ((Disc.const inj2).clm_apply (h.C hx))
  refine h.motion.taylor_disc r h.pos hx dp (dscale (-1)) ⟨by trop [], by trop []⟩ 1 ?_
  intro z hz v hv s hs
  obtain ⟨s', q⟩ := h.good hz
  rw [Frame.shiftX, add_sub_cancel_left] at hv
  have bv : ‖v‖ ≤ 1 := by rw [hv]; trop [q.C_le (h.here hz hx)]
  have hy : A z x + s • v ∈ T.space := by
    apply Tube.space_near (h.motion.moves hz hx)
    rw [add_sub_cancel_left]
    trop [hs, bv]
  refine ⟨hy, (q.stage.jet (q.pair (h.mem hz hy))).bound_replicate ?_⟩
  refine ⟨(norm_hor_le _).trans bv, ?_⟩
  rw [show v 2 = 0 by simp [hv], norm_zero]
  exact inv_nonneg.mpr (sq_nonneg _)

lemma J : Along T.space A (fun z => (g z).J) :=
  h.motion.jac_along h.reg_S h.S

lemma inv : Along T.space A (fun z y => ((g z).J y)⁻¹) := by
  intro x hx
  have d z (hz : ‖z‖ < 1) : ((g z).J (A z x)).det = 1 := by
    obtain ⟨_, q⟩ := h.good hz
    exact q.det (h.here hz hx)
  exact (h.J hx).matInv_of_norm_le fun z hz => by rw [d z hz, d 0 d₀]

lemma payload : Along T.space A (fun z => (g z).payload) :=
  fun _ hx => ((h.J hx).mulVec (h.w hx)).prodMk (((h.J hx).mulVec (h.m hx)).prodMk (h.a hx))

lemma jac_chart (hz : ‖z‖ < 1) (hx : x ∈ T.space) :
    jacobianWithin univ (chart g A z) x = (g z).J (A z x) * jacobianWithin univ (A z) x :=
  jacobianWithin_comp ((h.reg_S z hz).regAt (T.isOpen_space.mem_nhds (h.motion.moves hz hx))).diff
    ((h.motion.reg hz).regAt (T.isOpen_space.mem_nhds hx)).diff

lemma chart_motion : Motion T.space univ (chart g A) where
  source := T.isOpen_space
  target := isOpen_univ
  moves _ := mapsTo_univ ..
  reg hz := (h.reg_S _ hz).comp (h.motion.reg hz) (h.motion.moves hz)
  disc hx := h.S hx
  unit hz hx := by
    obtain ⟨s, q⟩ := h.good hz
    rw [h.jac_chart hz hx, Matrix.det_mul, q.det (h.here hz hx), one_mul]
    exact h.motion.unit hz hx

lemma raw : Along T.space (chart g A) (fun z => (g z).raw) := by
  intro x hx
  refine (h.payload hx).congr fun z hz => ?_
  obtain ⟨_, q⟩ := h.good hz
  exact (q.raw_S (h.here hz hx)).symm

lemma norm_chart (hz : ‖z‖ < 1) (hx : x ∈ T.space) : ‖chart g A z x‖ ≤ 1 := by
  obtain ⟨_, q⟩ := h.good hz
  exact q.norm_S (h.here hz hx)

end Trace

variable [FarApart]

lemma Live.chart_eq (h : Live T g A) (hz : ‖z‖ < 1) (hx : x ∈ T.space) (hy : y ∈ T.space) :
    ‖chart g A z x - chart g A z y‖ = ‖chart g A 0 x - chart g A 0 y‖ := by
  obtain ⟨_, q⟩ := h.good hz
  obtain ⟨_, q₀⟩ := h.good d₀
  exact ((q.S_pair (h.here hz hx) (h.here hz hy)).trans (h.pair hz hx hy)).trans
    ((q₀.S_pair (h.here d₀ hx) (h.here d₀ hy)).trans (h.pair d₀ hx hy)).symm

lemma Live.width (h : Live T g A) (hz : ‖z‖ < 1) (hx : x ∈ T.space) :
    (g z).width (A z x) = (g 0).width (A 0 x) := by
  have n := T.isOpen_space.mem_nhds hx
  have e z (hz : ‖z‖ < 1) :
      ‖jacobianWithin univ (chart g A z) x‖ = stretch (g z) (A z x) := by
    have o := iso_ortho ((h.motion.reg hz).regAt n)
      (Eventually.mono n fun _ hy => h.iso hz hy hx)
    obtain ⟨_, q⟩ := h.good hz
    rw [h.jac_chart hz hx, o.mul_right]
    exact q.J_norm (h.here hz hx)
  apply congrArg Real.sqrt
  change stretch (g z) _ = stretch (g 0) _
  rw [← e z hz, ← e 0 d₀]
  exact pair_jac ((h.chart_motion.reg hz).regAt n) ((h.chart_motion.reg d₀).regAt n)
    (Eventually.mono n fun _ hy => h.chart_eq hz hy hx)

/-- On a small parameter disc we can even observe raw fields at
*fixed* physical points. For a point in the support for some parameter,
recenter the observation by Taylor from the moving position of the
corresponding label. -/
lemma small_plot (p : Frame.Plot T g) {d : 𝓡} (hd : ‖d‖ ≤ dn (-501)) (y : AsymptoticVector3) :
    Disc (fun z => (g (z*d)).raw y) := by
  have dd := Disc.id.mul (.const d)
  have m (z : 𝓡) (hz : ‖z‖ < 1) : ‖z*d‖ < 1 := by trop [hz, hd]
  let f z := g (z*d)
  have h : Trace T f (fun _ => id) := trace_plot {
    radius := fun hz => p.radius (m _ hz)
    good := fun hz => p.good (m _ hz)
    state := fun hx => (p.state hx).compose_open dd m
    pos := fun hx => (p.pos hx).compose_open dd m }
  by_cases e : ∀ z, ‖z‖ < 1 → (f z).raw y = 0
  · exact (Disc.const _).congr fun z hz => (e z hz).symm
  push Not at e
  obtain ⟨a, ha, n⟩ := e
  obtain ⟨_, q⟩ := h.good ha
  obtain ⟨x, hx, rfl⟩ := q.support n
  have hx' : x ∈ T.space := by rw [← h.space ha]; exact hx.2.1
  have r z (hz : ‖z‖ < 1) : Regular (f z).raw := by
    obtain ⟨_, k⟩ := h.good hz
    exact k.regular_raw

  refine h.chart_motion.taylor_disc r h.raw hx' (.const ((f a).S x)) (dscale (-1))
    ⟨by trop [], by trop []⟩ (dn 2) ?_
  intro z hz v hv b _
  obtain ⟨_, k⟩ := h.good hz
  refine ⟨trivial, (k.raw_jet _).bound_replicate (mem_closedBall_zero_iff.mpr ?_)⟩
  -- Small displacement on the shrunken disc by the full-disc bound.
  have D : BDisc (fun z => (g z).S x) 1 :=
    ((trace_plot p).S hx').bdisc fun _ hz => (trace_plot p).norm_chart hz hx'
  have l := D.norm_sub_le (m _ ha) (m _ hz)
  rw [← sub_mul] at l
  rw [hv]
  simp only [chart, f, Function.comp_apply, id_eq]
  trop [l, ha, hz, hd]

end

/-!
## The regularity invariant

A uniform (often very coarse) bound plus analyticity along plots
and probes, plus nearly internal dependence. Automatically smooth
by tiny probes. Preserved by directional differentiation.
-/

section

open Metric
variable [Params]

/-- Relevant analytic test. The two possibilities for the observer
movement are tracked to also allow restriction to the axis. -/
inductive Lamp : Tube → (𝓡 → Frame) → (𝓡 → AsymptoticVector3 → AsymptoticVector3) → Prop
  | fixed {T g} (h : Live T g (fun _ => id)) (stress : Disc (fun z => (g z).stage.stress)) :
      Lamp T g (fun _ => id)
  | probe {f s} (h : FG f s) (P : Probe) {δ} (hδ : δ ∈ phases) :
      Lamp f.tube (byProbe f P δ) (P.move f.tube)

/-- Regularity and coarsest control; formulated to simply propagate
through the algebra of our dynamics. A sound operation preserves both
analyticity and near internality; the `Lamp` tests capture probe tameness
as well as analyticity of dependence along parameter curves. -/
structure Sound {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (Q : Frame → AsymptoticVector3 → Y) (B : ℝ) : Prop where
  bound {f s} : FG f s → ∀ {x}, x ∈ f.tube.space → ‖Q f x‖ ≤ B
  plot {T g A} : Lamp T g A → Along T.space A (fun z => Q (g z))
  ni {I : Type} {I₀ : ℕ → Type} [Model I I₀] {T} {g : I → Frame} {D} :
    Fleet T g D → NearlyInternalOn (each g Q) (D ×ˢ T.space)

variable {f : Frame} {s : Straight}

lemma FG.fleet (h : FG f s) : Fleet f.tube (rephase f) phases :=
  ⟨h.rf.cases, h.rf.state.ni, h.rf.pos.ni, NearlyInternalOn.const f.stage.stress⟩

lemma Lamp.live [FarApart] {T g A} (p : Lamp T g A) : Live T g A := by
  cases p with
  | fixed h => exact h
  | probe h P hδ => exact h.live P hδ

variable {Y Z : Type} {Y₀ Z₀ : ℕ → Type} [Model Y Y₀] [Model Z Z₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable {Q Q' : Frame → AsymptoticVector3 → Y} {R : Frame → AsymptoticVector3 → Z} {B C : ℝ}

namespace Sound

lemma uniform (q : Sound Q B) (h : FG f s) (x) (hx : x ∈ f.tube.dom) : ‖joint f Q x‖ ≤ B :=
  q.bound (h.vary hx.1) hx.2

lemma tame (q : Sound Q B) (h : FG f s) : f.tube.Tame (joint f Q) := by
  rintro P ⟨δ, x⟩ ⟨hδ, hx⟩
  exact q.plot (.probe h P hδ) hx

lemma mono (q : Sound Q B) (e : B ≤ C) : Sound Q C :=
  ⟨fun h _ hx => (q.bound h hx).trans e, q.plot, q.ni⟩

section
variable [ModelVectorSpace Y Y₀] [FarApart]

lemma strong (q : Sound Q B) (h : FG f s) : Strong f Q where
  phase := h.phase
  tame := q.tame h
  reg := tame_reg (q.tame h) (q.ni h.fleet) (q.uniform h)

lemma jet (q : Sound Q B) (h : FG f s) {x} (hx : x ∈ f.tube.space) :
    JetBound (closedBall 0 (dn (-300))) (Q f) x B :=
  FG.tiny_slice ((tame_map (q.tame h) (q.uniform h)).cjet region
    (q.strong h).reg.ni (h.pair hx))

omit [FarApart] in
lemma axis (q : Sound Q B) : Sound (fun g x => Q g (foot x)) B where
  bound h _ hx := q.bound h (Tube.axis_mem hx)
  plot p := by
    cases p with
    | fixed h t =>
      exact fun _ hx => q.plot (.fixed h t) (Tube.axis_mem hx)
    | @probe f _ h P δ hδ =>
      have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
      exact fun x hx => tame_foot h.r (q.tame h) P (δ, x) ⟨hδ, hx⟩
  ni p := (q.ni p).comp (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.clm foot))
    fun _ hx => ⟨hx.1, Tube.axis_mem hx.2⟩

omit [ModelVectorSpace Y Y₀] in
lemma congr (q : Sound Q B)
    (e : ∀ {f s}, FG f s → ∀ {x}, x ∈ f.tube.space → Q' f x = Q f x) :
    Sound Q' B where
  bound h x hx := by rw [e h hx]; exact q.bound h hx
  plot p _ hx := by
    refine (q.plot p hx).congr fun z hz => ?_
    obtain ⟨_, h⟩ := p.live.good hz
    exact (e h (p.live.here hz hx)).symm
  ni p := (q.ni p).congr fun x hx => by
    obtain ⟨_, h⟩ := p.good hx.1
    exact e h (p.mem hx.1 hx.2)

lemma diff {V : Frame → AsymptoticVector3 → AsymptoticVector3} (q : Sound Q B) (r : Sound V C) :
    Sound (fun f x => dirDerivWithin univ (V f x) (Q f) x) (B * (dn 300 * C)) where
  bound {f} _ h x hx := by
    have j := q.jet h hx
    exact (j.dirDerivWithin_ball (Real.exp_pos _) _).norm.trans (by trop [j.nonneg, r.bound h hx])
  plot p _ hx :=
    p.live.motion.dirDerivWithin_disc (fun z hz => by
      obtain ⟨_, h⟩ := p.live.good hz
      rw [← p.live.space hz]
      exact (q.strong h).slice) (q.plot p) hx (r.plot p hx)

  ni p := by
    have d := p.dirDerivWithin_ni (q.ni p)
      (fun i hi => by obtain ⟨_, h⟩ := p.good hi; exact (q.strong h).slice)
      (A := B) (fun i hi x hx => by obtain ⟨_, h⟩ := p.good hi; exact q.jet h hx)
    exact (NearlyInternalOn.sum (s := Finset.univ)
      (fun i _ => ((r.ni p).apply i).smul (d (asymptoticUnitVec i)))).congr
        fun _ _ => dirDerivWithin_eq_sum_asymptoticUnitVec ..

end

lemma atom (v : AsymptoticVector3) : Sound (fun _ _ => v) ‖v‖ where
  bound _ _ _ := le_rfl
  plot _ _ _ := .const v
  ni _ := .const v

lemma stress : Sound (fun f _ => f.stage.stress) (dn (-1e5)) where
  bound h _ _ := h.stage.stress_le
  plot p := by
    cases p with
    | fixed _ t => exact fun _ _ => t
    | @probe f => exact fun _ _ => Disc.const f.stage.stress
  ni p := p.stress.comp NearlyInternalOn.id.fst fun _ hx => hx.1

section
variable [ModelVectorSpace Y Y₀]

lemma neg (q : Sound Q B) : Sound (fun f x => -Q f x) B where
  bound h x hx := by rw [norm_neg]; exact q.bound h hx
  plot p _ hx := (q.plot p hx).neg
  ni p := (q.ni p).neg

lemma add (q : Sound Q B) (r : Sound Q' C) :
    Sound (fun f x => Q f x + Q' f x) (max B C) where
  bound h _ hx :=
    have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    um_add' (q.bound h hx) (r.bound h hx)
  plot p _ hx := (q.plot p hx).add (r.plot p hx)
  ni p := (q.ni p).add (r.ni p)

lemma sub (q : Sound Q B) (r : Sound Q' C) :
    Sound (fun f x => Q f x - Q' f x) (max B C) := by
  simp only [sub_eq_add_neg]
  exact q.add r.neg

lemma smul {M : Frame → AsymptoticVector3 → 𝓡} (m : Sound M B) (q : Sound Q C) :
    Sound (fun f x => M f x • Q f x) (B * C) where
  bound h _ hx := by
    rw [norm_smul]
    exact mul_le_mul (m.bound h hx) (q.bound h hx) (norm_nonneg _)
      ((norm_nonneg _).trans (m.bound h hx))
  plot p _ hx := (m.plot p hx).smul (q.plot p hx)
  ni p := (m.ni p).smul (q.ni p)

omit [ModelVectorSpace Y Y₀] in
lemma prod (q : Sound Q B) (r : Sound R C) :
    Sound (fun f x => (Q f x, R f x)) (max B C) where
  bound h _ hx := max_le_max (q.bound h hx) (r.bound h hx)
  plot p _ hx := (q.plot p hx).prodMk (r.plot p hx)
  ni p := (q.ni p).prod (r.ni p)

lemma project [FiniteDimensional 𝓡 Y] [ModelVectorSpace Z Z₀]
    (q : Sound Q B) (L : Y →L[𝓡] Z) (b : ∀ y, ‖L y‖ ≤ ‖y‖) :
    Sound (fun f x => L (Q f x)) B where
  bound h _ hx := (b _).trans (q.bound h hx)
  plot p _ hx := (Disc.const L).clm_apply (q.plot p hx)
  ni p := (q.ni p).clm L

end

variable {U V : Frame → AsymptoticVector3 → AsymptoticVector3} {M : Frame → AsymptoticVector3 → M3}

lemma transpose (m : Sound M B) : Sound (fun f x => (M f x)ᵀ) B where
  bound h _ hx := by rw [Matrix.norm_transpose]; exact m.bound h hx
  plot p _ hx := (m.plot p hx).transpose
  ni p := (m.ni p).transpose

lemma mulVec (m : Sound M B) (v : Sound V C) :
    Sound (fun f x => M f x *ᵥ V f x) (B * C) where
  bound h _ hx := norm_mulVec_le_of_le (m.bound h hx) (v.bound h hx)
  plot p _ hx := (m.plot p hx).mulVec (v.plot p hx)
  ni p := (m.ni p).mulVec (v.ni p)

lemma apply (u : Sound U B) (i : Fin 3) : Sound (fun f x => U f x i) B where
  bound h _ hx := (norm_le_pi_norm ..).trans (u.bound h hx)
  plot p _ hx := (u.plot p hx).apply _
  ni p := (u.ni p).apply _

lemma vector (q : ∀ i, Sound (fun f x => U f x i) B) : Sound U B where
  bound h _ hx := (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans ((q 0).bound h hx))).mpr
    fun i => (q i).bound h hx
  plot p _ hx := Disc.pi fun i => (q i).plot p hx
  ni p := NearlyInternalOn.pi fun i => (q i).ni p

lemma cross (u : Sound U B) (v : Sound V C) :
    Sound (fun f x => U f x ⨯₃ V f x) (B * C) := by
  refine vector fun i => ?_
  have e (a b : AsymptoticVector3) : (a ⨯₃ b) i =
      a (i+1)*b (i+2) - a (i+2)*b (i+1) := by fin_cases i <;> rfl
  simp only [e]
  exact (((u.apply _).smul (v.apply _)).sub ((u.apply _).smul (v.apply _))).mono
    (max_le le_rfl le_rfl)

lemma curl [FarApart] (u : Sound U B) :
    Sound (fun f => ccurl univ (U f)) (B * dn 300) := by
  refine vector fun i => ?_
  simp only [ccurl_apply]
  have d j k : Sound (fun f x => dirDerivWithin univ (asymptoticUnitVec j) (U f) x k) (B * dn 300) :=
    ((u.diff (atom (asymptoticUnitVec j))).apply k).mono (by rw [norm_asymptoticUnitVec, mul_one])
  exact ((d ..).sub (d ..)).mono (max_le le_rfl le_rfl)

end Sound

variable [FarApart]

lemma sound_w : Sound Frame.w (dn 1e-22) where
  bound h _ hx := (h.strip_w hx).size.trans
    (mul_le_of_le_one_left (Real.exp_pos _).le (h.r.ell_le hx.1))
  plot p := p.live.w
  ni p := p.w

lemma sound_m : Sound Frame.m 1 where
  bound h _ hx := (h.strip_m hx).size.trans (by rw [mul_one]; exact h.r.ell_le hx.1)
  plot p := p.live.m
  ni p := p.m

lemma sound_a : Sound Frame.a (dn 1e-22) where
  bound h _ hx := h.a_le hx
  plot p := p.live.a
  ni p := p.a

lemma sound_label : Sound Frame.label 1 where
  bound h _ hx := h.label_le hx
  plot p := p.live.label
  ni p := NearlyInternalOn.id.snd.add p.state.fst.snd

lemma sound_J : Sound Frame.J (dn 1.03) where
  bound h _ hx := h.norm_J hx
  plot p := p.live.J
  ni p := p.J

lemma sound_inv : Sound (fun f x => (f.J x)⁻¹) (dn 0.515) where
  bound h _ hx := h.norm_inv hx
  plot p := p.live.inv
  ni p := p.J.adjugate.congr fun _ hx => by
    obtain ⟨_, h⟩ := p.good hx.1
    exact h.inv_eq (p.mem hx.1 hx.2)

end

end HarmonicTransfer.BufferedCylinder.Dynamics

end

end OAI.MathematicalPhysics.NavierStokes
