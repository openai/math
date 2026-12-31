module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public.StatementSound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Physics.Tube
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Classical uniqueness on the exterior cylinder

If the two delayed environments agree on a prefix, the solutions
agree there. Use wave propagation on the disk world tube, with seam
data and the fixed values in a spatial collar as boundary conditions.
The strict signal lag then extends the environment equality past the end
of the prefix. No conditions on the fields outside the time interval.
-/

set_option autoImplicit false
noncomputable section
namespace Stability
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open SmoothBranching.Micro Stabilization.Branching.Micro Stabilization.Public SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Topology

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

-- Reduced system as PDE.Wave (also in PRS.Outward.Emit.Gain)

theorem sliced {u : Ten ℝ} (h : Reduced.Good u) : Sliced (Reduced.psym u)⁻¹ :=
  ⟨h.goodA.1.inv, by rw [h.goodA.1.inv_inv, h.goodA.2]; norm_num⟩

def tympan : PDE.Wave Reduced.Param (Ten ℝ) where
  dom := {z | Reduced.Good z.2}
  g z := (Reduced.psym z.2)⁻¹
  F z := Reduced.form.rhs (z.1.1, z.1.2, z.2)
  open_dom := Reduced.isOpen_good.preimage continuous_snd
  smooth_g := by
    intro z hz
    change Reduced.Good z.2 at hz
    exact ((Reduced.psym_cd contDiffAt_snd hz).matrix_inv hz.goodA.1.det_ne).contDiffWithinAt
  smooth_F := by
    intro z hz
    have hc := (Reduced.form_smoothAt (w := z.1) hz.1).2 z.2
    exact (hc.comp z (contDiffAt_fst.fst.prodMk
      (contDiffAt_fst.snd.prodMk contDiffAt_snd))).contDiffWithinAt
  sliced _ hz := sliced hz

variable {s : Setup} {u v w : U} {b d t : ℝ} {z : V 4}

lemma resid (S : Scene) (p : V 4 → Reduced.Param)
    (hz : Reduced.Good (u.uncurry z)) (he : p z = (S.env u).uncurry z) :
    tympan.resid p u.uncurry z = -(S.F u).uncurry z := by
  rw [PDE.Wave.resid, PDE.Wave.metric, he, tympan, hz.goodA.1.inv_inv]
  simp only [Scene.F, Doctrine.eval, Doctrine.state, Ground.uncurry, Ground.j2, Ground.j1, tx_sp]
  exact (neg_neg _).symm

open Stabilization.Physics

lemma wave_unique [PDE.FinitePropagation] (hd : 0 < d)
    (hs : Shape (1+1) (s.expand 0)) (cu : u.Class 2 (Icc 0 d))
    (hv : NLSol s u (Icc 0 d) v) (hw : NLSol s u (Icc 0 d) w)
    (data : v.pair 0 = w.pair 0)
    (env : EqOn ((s.expand 0).env (u+v)) ((s.expand 0).env (u+w)) (Icc 0 d)) :
    EqOn v w (Icc 0 d) := by
  let S := s.expand 0
  let p := (S.env (u+v)).uncurry
  have cv := cu.add hv.smooth
  have cw := cu.add hw.smooth
  have jet : ∀ z ∈ tube DE d, (u+v).uncurry z = (u+w).uncurry z ∧
      grad (u+v).uncurry z = grad (u+w).uncurry z := by
    refine tympan.unique (p := p) (disk_e.depends (past_e _)) (fun _ _ => (hs.env _ _).cd.contDiffAt)
      (fun z hz => cv.at hz.1) (fun z hz => cw.at hz.1)
      (fun z hz => hv.good _ hz.1 _ hz.2) (fun z hz => hw.good _ hz.1 _ hz.2) ?_ ?_
    · intro z hz
      rw [resid S p (hv.good _ hz.1 _ hz.2) rfl,
        resid S p (hw.good _ hz.1 _ hz.2) (congrFun (env hz.1) _)]
      exact congrArg Neg.neg ((hv.solves _ hz.1 _ hz.2).trans (hw.solves _ hz.1 _ hz.2).symm)
    · intro z hz
      have lo : 1 ≤ (2 : ℕ) := by decide
      suffices (u+v).j1.uncurry z = (u+w).j1.uncurry z by
        rw [uncurry_j1, uncurry_j1] at this
        exact Prod.ext_iff.mp this
      refine disk_e.edge_jet hd (cv.of_le lo).onSpace (cw.of_le lo).onSpace ?_ ?_ hz
      · intro z hz
        exact congrArg (_ + ·) ((hv.blank _ hz.1.1 hz.2).trans (hw.blank _ hz.1.1 hz.2).symm)
      · have ht := left_mem_Icc.mpr hd.le
        rw [(cu.of_le lo).pair_add (hv.smooth.of_le lo) ht,
          (cu.of_le lo).pair_add (hw.smooth.of_le lo) ht, data]
        exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  intro t ht
  funext x
  obtain ⟨k,hk⟩ := exists_norm_add_grid_le x
  rw [← hv.per _ ht x k, ← hw.per _ ht x k]
  rcases le_or_gt 0.123 (radF (x+grid k)) with le|lt
  · have E := (jet _ (tx_mem_slabOn.mpr ⟨ht, le⟩)).1
    rw [uncurry_tx, uncurry_tx] at E
    exact add_left_cancel E
  · have hx : x + grid k ∈ DE.blank := ⟨mem_closedBall_zero_iff.mpr hk,
      lt.trans (by norm_num)⟩
    exact (hv.blank t ht hx).trans (hw.blank t ht hx).symm

public lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public.NLSol.mono {T T' : Set ℝ} (h : NLSol s u T w)
    (sub : T' ⊆ T) : NLSol s u T' w where
  smooth := h.smooth.mono sub
  per _ ht := h.per _ (sub ht)
  blank _ ht := h.blank _ (sub ht)
  good _ ht := h.good _ (sub ht)
  solves _ ht := h.solves _ (sub ht)

/-- Environment germ agreement from field agreement on an aligned slab. -/
lemma echo {S : Scene} (hs : Shape (1+1) S) (hd : 0 < d)
    (hv : v.Class 2 (Icc 0 d)) (hw : w.Class 2 (Icc 0 d))
    (eq : EqOn v w (Icc 0 d)) (ht : t ∈ Icc 0 d) :
    S.env v =ᶠ[𝓝 t] S.env w := by
  have jets := (hv.of_le (by decide)).j1_congr (hw.of_le (by decide)) (Span.Icc hd) eq
  refine (EventuallyEq.refl _ S.envBase).add
    (hs.act_congr_germ (.Icc_zero hs.span_pos d) (fun n h => ?_) ht)
  exact Doctrine.signals_congr _ (fun z hz => congrFun (jets (h hz.1.1)) _)

public lemma residual_congr {S : Scene} (hs : Shape (1+1) S) (hd : 0 < d)
    (hv : v.Class 2 (Icc 0 d)) (hw : w.Class 2 (Icc 0 d))
    (eq : EqOn v w (Icc 0 d)) :
    EqOn (S.F v) (S.F w) (Icc 0 d) := by
  intro t ht
  funext x
  refine congrArg orthodox.form.resid (Prod.ext ?_ ?_)
  · exact congrFun (echo hs hd hv hw eq ht).eq_of_nhds x
  · exact congrFun (hv.j2_congr hw (Span.Icc hd) eq ht) x

set_option synthInstance.maxSize 1024

lemma env_ct {S : Scene} (hs : Shape (1+1) S) (u : U) : Continuous (S.env u) := by
  apply continuous_pi
  intro x
  have e : (fun t => S.env u t x) =
      (S.env u).uncurry ∘ txCLE 3 ∘ (fun t => (t,x)) :=
    funext fun _ => (uncurry_tx ..).symm
  rw [e]
  exact (hs.env _ _).cd.continuous.comp ((txCLE 3).continuous.comp
    (continuous_id.prodMk continuous_const))

public theorem unique [PDE.FinitePropagation] (hs : Shape (1+1) (s.expand 0))
    (hu : u.Class 2 univ) : NLUnique s u := by
  intro b hb v w hv hw data
  have start : (s.expand 0).env (u+v) =ᶠ[𝓝 0] (s.expand 0).env (u+w) := by
    have m : 0 ∈ first (s.expand 0).setup.span 0 := by
      simp [first, (half_pos hs.span_pos).le]
    exact (hs.env_off _ _ m).trans (hs.env_off _ _ m).symm
  refine wave_unique hb hs (hu.mono (subset_univ _)) hv hw data
    (((isClosed_eq (env_ct hs (u+v)) (env_ct hs (u+w))).inter
      isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset start.eq_of_nhds ?_)
  intro d hd env
  apply mem_nhdsWithin_of_mem_nhds
  rcases hd.1.eq_or_lt with h|h
  · rw [← h]; exact start
  have sub : Icc 0 d ⊆ Icc 0 b := Icc_subset_Icc_right hd.2.le
  have hv := hv.mono sub
  have hw := hw.mono sub
  have hu := hu.mono (subset_univ (Icc 0 d))
  have eq := wave_unique h hs hu hv hw data env
  exact echo hs h (hu.add hv.smooth) (hu.add hw.smooth)
    (fun _ ht => congrArg (_ + ·) (eq ht)) (right_mem_Icc.mpr h.le)

end Stability

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
