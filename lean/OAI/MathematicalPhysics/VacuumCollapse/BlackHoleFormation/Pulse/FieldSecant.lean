module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FieldTests
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Parameter secants of tested fields

The C¹ tests imply smoothness of paired infinitesimal secants at any
fixed spacetime point. The families may vary across the pair if they
approach a common reference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Set Filter AP AP.Scri SmoothBranching.Ultra
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {θ : Quad} {w : Hy (Four → Param)} {r : Hy (Bool → ℝ)}

lemma test_quad {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (Bool → Param → F)} {g : Param → F}
    (hw : θ.Smooth w) (hp : ∀ a, Ev (w a ∈ params)) (hr : ∀ i, Near (𝓝 0) (r i))
    (hg : ∀ z ∈ params, ContDiffAt ℝ 1 g z)
    (ht : ∀ i, Ev (∀ z ∈ params, Chest.JetNear 1 (f i) g z (r i))) :
    θ.Smooth (fun a => f a.1 (w a)) := by
  have hz := isCompact_params.isClosed.mem_of_tendsto (hw.near (false,false)).tendsto (hp _)
  let x : Hy (Four → F) := fun a => g (w a)
  let e : Hy (Four → F) := fun a => (f a.1 - g) (w a)
  have he : θ.Smooth e := by
    refine Quad.Smooth.of_near (x := 0) (v := 0) ?_ ?_
    · intro a
      refine squeeze_zero_norm' ?_ (hr a.1).tendsto
      filter_upwards [hp a,ht a.1] with _ ha hi
      exact (norm_le_jnorm 1 (f a.1 - g) (w a)).trans (hi _ ha).2
    · intro i
      have h := (hr i).mul (hw.secant i).norm
      rw [zero_mul] at h
      refine squeeze_zero_norm' ?_ h.tendsto
      filter_upwards [hp (i,false),hp (i,true),ht i] with _ ha hb hi
      rw [Quad.slope,Quad.slope,norm_smul,norm_smul,mul_left_comm (r i)]
      exact mul_le_mul_of_nonneg_left (convex_params.norm_image_sub_le_of_norm_fderiv_le
        (fun _ h => (hi _ h).1.differentiableAt (by decide))
        (fun _ h => (fderiv_le_jnorm le_rfl).trans (hi _ h).2)
        ha hb) (norm_nonneg _)
  have hx : θ.Smooth x := hw.post (hg _ hz)
  have hsum := (he.prod hx).post (contDiffAt_fst.add contDiffAt_snd)
  refine hsum.congr (fun a => ?_)
  exact .of_forall (sub_add_cancel ..)

lemma tested_inv {u : Hy ℝ} (hp : Ev (0 < u)) (h : Near (𝓝 0) u) (x : ℝ) :
    Ev (x ≤ u⁻¹) := by
  filter_upwards [hp,h.mem (ge_mem_nhds (inv_pos.mpr (show 0 < |x|+1 by positivity)))]
    with _ hp hv
  exact le_trans (le_trans (le_abs_self x) (le_add_of_nonneg_right zero_le_one))
    ((le_inv_comm₀ (by positivity) hp).mpr hv)

lemma tested_norm {u : Hy ℝ} (hp : Ev (0 < u)) (h : Near (𝓝 0) u)
    {q : Q} (hq : q ≠ 0) : Ev (‖q‖ ∈ Icc u u⁻¹) := by
  filter_upwards [h.mem (ge_mem_nhds (norm_pos_iff.mpr hq)), tested_inv hp h ‖q‖]
    with _ ha hb
  exact ⟨ha,hb⟩

public lemma Chest.tests_smooth {T : Tank} {k : ℕ} {Z : ℝ} {b : Inlet}
    {c : Hy (Bool → Param → Chest)} {d : Param → Chest}
    (hk : 7 ≤ k) (hZ : 6 < Z) (h : T.Runs k Z b d)
    (hr : ∀ i, Ultra.Near (𝓝 0) (r i)) (hp : ∀ i, Ev (0 < r i))
    (ht : ∀ i, Ev (Chest.Tests Z (c i) d (r i)))
    (hw : θ.Smooth w) (hm : ∀ a, Ev (w a ∈ params)) :
    (∀ p ∈ (late Z).set, θ.Smooth (fun a => (c a.1 (w a)).u p)) ∧
    (∀ p : Sky, 0 ≤ p.1 → p.2 ≠ 0 →
      θ.Smooth (fun a => Spatial.resumed (Z/7) (c a.1 (w a)) p)) := by
  constructor
  · intro p hq
    refine test_quad (g := fun y => (d y).u p)
      (f := fun i y => (c i y).u p) hw hm hr (fun z hz => ?_) (fun i => ?_)
    · exact (((h.at hz).u_joint (h.late_subset hq)).comp z
        (contDiffAt_id.prodMk contDiffAt_const)).of_le
          (show (1 : ℕ∞ω) ≤ k from by exact_mod_cast (show 1 ≤ k by omega))
    · filter_upwards [ht i, tested_norm (hp i) (hr i) hq.2.2] with _ hi hq'
      exact hi.1 p hq hq'
  · intro p hv hq
    refine test_quad (f := fun i y => Spatial.resumed (Z/7) (c i y) p)
      hw hm hr (fun _ hz => Chest.cd_resumed hk hZ h hv hq hz) (fun i => ?_)
    filter_upwards [ht i, tested_norm (hp i) (hr i) hq, tested_inv (hp i) (hr i) p.1]
      with _ hi hq' hv'
    exact hi.2 p ⟨hv,hv'⟩ hq'

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
