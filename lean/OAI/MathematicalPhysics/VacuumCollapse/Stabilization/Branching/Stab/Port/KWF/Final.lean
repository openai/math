module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.KWF.IVPigmentKernel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.Mist
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.RoofProof
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF

open scoped Names

open_stabilization_methods

/-!
# Direct kernel: finishing the pulse response

Application in small emitting windows, choosing a tube in the
zoom estimates. Also assembly of the direct-kernel contract.
-/

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port SmoothBranching.Stab.Port.KWF

open Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser SmoothBranching.Stab.Laser Stab.Ray SmoothBranching.Stab.Laser.Ray Laser.GlobalK SmoothBranching.Distr Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances
  SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

attribute [local instance] Node.makeTheory

variable {e : Cal.Env} {n : ℕ} {b : Scope e n} {K : Key} {N : ℕ} {i : Fin K.count}
variable {A : Set Label} {l : Label}

lemma aim_sm (v : Installed b K N) : Sm (aim K i) 0 := by
  unfold aim Fleet.sky
  rw [v.g]
  have h : (K.fleet.node i).Good b.g := v.g ▸ v.core.geometry.good i
  exact (spotSm h).comp (f := fun x => (_, x)) (.of_forall fun _ =>
    contDiffAt_const.prodMk contDiffAt_id)

lemma aim_pin (v : Installed b K N) (p : Patch b K A) :
    Microscope.Pin b (K.fleet.node i) (aim K i 0) :=
  ⟨v.g ▸ v.core.geometry.good i, p.ordinary _ (mem_of_mem_nhds p.large),
   K.fleet.center_zero i⟩

lemma short_aim (c : K.Core) (h : l ∈ K.fleet.labels) : |l.1| < K.fleet.maxT :=
  ((c.geometry.short h).trans (by linarith only [c.geometry.L_pos])).trans (base_len c)

lemma aligned (c : K.Core) (h : l ∈ K.fleet.labels) :
    (aim K i l).1 = spindle K.fleet.g (K.fleet.node i) (aim K i l).t :=
  (clock_spindle c (short_aim c h)).symm

lemma spindle_window (c : K.Core) (p : Patch b K A) :
    ∀ᶠ t in 𝓝 (K.fleet.node i).time, ∃ l ∈ A,
      spindle K.fleet.g (K.fleet.node i) t = (aim K i l).1 := by
  have g := c.geometry.good i
  have r := g.slice_joint.self_of_nhds.cd_proper.continuousAt.tendsto
  have z := g.origin.proper_stamp
  rw [Node.stamp_zero] at z
  dsimp only at r
  rw [z] at r
  have s := r.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [(s.prodMk_nhds (tendsto_const_nhds (x := 0))).eventually p.large]
    with t ht using ⟨_, ht, rfl⟩

lemma tube_window (v : Installed b K N) (p : Patch b K A)
    {I : Set ℝ} (near : I ∈ 𝓝 (K.fleet.node i).time) :
    ∃ D : Tube, tsupport D.χ ⊆ I ∧
      D.χ =ᶠ[𝓝 (K.fleet.node i).time] 1 ∧
      D.Fits K.fleet.g (K.fleet.node i) ∧
      ∀ t ∈ tsupport D.χ, ∃ l ∈ A, spindle K.fleet.g (K.fleet.node i) t = (aim K i l).1 := by
  obtain ⟨χ, t, a, g⟩ := cutoff_pt (inter_mem near
    ((spindle_sm (v.core.geometry.good i)).eventually.and (spindle_window v.core p)))
  have h : {x : V 4 | ‖x‖ < 1} ∈ 𝓝 0 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  obtain ⟨φ, s, r, one⟩ := cutoff_pt h
  exact ⟨⟨χ, φ, t.mono (subset_univ _), s, a, r, one⟩, fun _ m => (t.support m).1, g,
    fun _ m => (t.support m).2.1, fun _ m => (t.support m).2.2⟩

variable [Tracks] [Cal.SiteCore]

lemma plot_match {J m D} (a : Piers b K N i J m) (w : Plot b K i J A m D)
    (fit : D.Fits K.fleet.g (K.fleet.node i))
    (cover : D.χ =ᶠ[𝓝 (K.fleet.node i).time] 1)
    (covers : ∀ l ∈ J, D.χ =ᶠ[𝓝 (aim K i l).t] 1) :
    ∃ U ∈ 𝓝 (K.fleet.node i).event,
      ∀ {C Z p G}, C ⊆ U → Test Z J → Shard K i C Z p G →
        Match b K i b.responses (kernel b) J A Z p G := by
  refine ⟨_, (continuous_apply 0).continuousAt.eventually cover.eventually_nhds,
    fun sub t sh => Cart.matched
      ⟨a, ⟨a.ins.core, sh.sub, fit, fun _ h => sub h⟩, ?_, ?_, sh, t⟩ w⟩
  · intro l h _ _
    rw [sail, path_zero]
    exact fit.hide (covers _ h) (aligned a.ins.core (a.labels h))
  · intro _ _ _ on m eq
    obtain ⟨l, h, e⟩ := w.axis _ m
    rw [eq.trans e] at on
    exact a.ins.core.geometry.no_axis (short_aim a.ins.core (w.patch.labels h)) on

open SmoothBranching.PDE

variable [Propagation] [FinitePropagation] [WaveSmoothAPI]

theorem Terrain.pairs (p : Terrain b) : Pairs b b.responses (kernel b) := by
  intro K N v i W hw
  obtain ⟨A, patch, subW⟩ : ∃ A, Patch b K A ∧ A ⊆ W := by
    obtain ⟨A, p⟩ := v.patch
    exact ⟨A ∩ W, ⟨inter_mem p.large hw, inter_subset_left.trans p.labels,
      fun i _ h => p.ordinary i h.1,
      fun i j n _ _ h g => p.free i j n h.1 g.1⟩, inter_subset_right⟩
  refine ⟨A, subW, ?_⟩
  have pin := aim_pin (i := i) v patch
  have sm := aim_sm (i := i) v
  obtain ⟨m, trip⟩ := p.trip pin.mem
  obtain ⟨I, near, sup⟩ := pin.suppresses p
  obtain ⟨U, nu, cost⟩ := pin.tube_cost p trip.pos
  rw [← v.g] at cost sup
  obtain ⟨D, supp, cover, fit, ax⟩ := tube_window v patch near
  obtain ⟨B, bound⟩ := cost D fit
  have ev : ∀ᶠ l in 𝓝 0, l ∈ A ∧ Sm (aim K i) l ∧ Trip b (aim K i l) m ∧
      aim K i l ∈ U ∧ D.χ =ᶠ[𝓝 (aim K i l).t] 1 ∧
      Suppresses (b.testerR (aim K i l)) K.fleet.g (K.fleet.node i) (tsupport D.χ) := by
    have c := sm.cd.continuousAt
    have t : Tendsto (fun l => (aim K i l).t) (𝓝 0) (𝓝 (K.fleet.node i).time) := by
      rw [← pin.time]
      exact (continuous_apply 0).continuousAt.comp c.fst
    filter_upwards [patch.large, sm.eventually, c.eventually (p.trip_ev trip),
      c.eventually nu, t.eventually cover.eventually_nhds, c.eventually sup] with l a s r u d h
    exact ⟨a, s, r, u, d, (h (aligned v.core (patch.labels a))).mono supp⟩
  obtain ⟨J, ⟨nj, c⟩, sub⟩ := (compact_basis_nhds _).mem_iff.mp ev
  have j : J ⊆ A := fun _ h => (sub h).1
  have a : Piers b K N i J m :=
    ⟨p, v, c, j.trans patch.labels, fun h => (sub h).2.1, fun h => (sub h).2.2.1⟩
  refine ⟨J, nj, plot_match a ⟨patch, j, ax, fun h => (sub h).2.2.2.2.2, B, ?_⟩
    fit cover (fun _ h => (sub h).2.2.2.2.1)⟩
  exact fun _ x _ y => bound _ (sub x).2.2.2.1 _ (sub y).2.2.2.1
    (aligned v.core (a.labels x)) (aligned v.core (a.labels y)) (a.trip x)

/-! ### Assembly -/

theorem kernelAPI [Stage] [Cusp.Engine] [Cal.SiteData] [StoryAPI] [LatchAPI] [PaletteAPI]
    [GeometryAPI] [HutAPI] [TesterAPI] [WavefrontAPI] [ReplyAPI] [Cal.HeaderFace]
    [Geometry.Sheet.ArenaAPI] [Polar.JointSolver] [Polar.JointTheory] [ContactSigns] :
    API where
  kernel {e n b} h zone floor := by
    have pod := h.pod
    have u := pod.hut
    have p : Terrain b := ⟨pod.geom, u, u.once, u.shift_g, pod.per_u, u.shift_gap,
      u.shift_punctured, zone, floor, inferInstance, u.header.arena_f, TesterAPI.testing h,
      WavefrontAPI.wavefront h, ReplyAPI.reply h⟩
    exact ⟨KWF.kernel b, p.sound, p.pairs.pulse, p.sends⟩
  cruise h := ⟨fun t => Trip.cruise t h.hut, trip_of_cruise⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.KWF.kernelAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF
