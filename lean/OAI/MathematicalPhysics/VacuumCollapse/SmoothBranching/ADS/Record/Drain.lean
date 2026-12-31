module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Issue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Drum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Propagation

/-!
# Draining the triangle

Compatibility of collar and drum geometry; used for PEC sweeps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Sweep

variable {x : V 3} {p : V 4}

lemma rho_eq (x : V 3) : rho x = radius^2 - rad x ^ 2 := by
  rw [rho, rad_sq]

lemma mem_base : x ∈ drum.base ↔ 0 ≤ rho x := by
  rw [rho_eq, sub_nonneg, sq_le_sq₀ (rad_nonneg _) radius_pos.le]; rfl

lemma mem_rim : x ∈ drum.rim ↔ rho x = 0 := by
  rw [rho_eq, sub_eq_zero, sq_eq_sq₀ radius_pos.le (rad_nonneg _), eq_comm]; rfl

lemma mem_tube : p ∈ drum.tube ↔ 0 ≤ depth p := mem_base

lemma mem_wall : p ∈ drum.wall ↔ depth p = 0 := mem_rim

lemma tube_eq_half : drum.tube = half := Set.ext fun _ => mem_tube

lemma grad_rho_normal (x : V 3) :
    grad rho x = (2 * radius) • drum.normal x := by
  rw [grad_rho]
  change _ = _ • ((-radius⁻¹) • x)
  rw [smul_smul, mul_neg, mul_assoc, mul_inv_cancel₀ radius_pos.ne', mul_one]

lemma grad_depth_conormal (p : V 4) :
    grad depth p = (2 * radius) • drum.conormal p := by
  rw [grad_depth, grad_rho_normal, Drum.conormal_eq, ←tx_smul, mul_zero]

namespace Box
variable {B : Box} {g m : Met}

/-- At positive time a short causal past stays in the triangle (wall included).
The metric can even be changed conformally. -/
lemma Ready.drain (r : B.Ready g) (hp : p ∈ B.K) (t : 0 < p 0)
    (scale : ∀ᶠ z in 𝓝[drum.tube] p, ∃ c : ℝ, 0 < c ∧ m z = c • g z) :
    ∃ U ∈ 𝓝[drum.tube] p, ∀ y, (Lor.ofSlice m).Causal U y p →
      (Lor.ofSlice g).Causal B.K y p := by
  let U := {z ∈ drum.tube | z ∈ band B.R ∧ 0 < z 0 ∧
    ∃ c : ℝ, 0 < c ∧ m z = c • g z}
  refine ⟨U, inter_mem self_mem_nhdsWithin (inter_mem
    (mem_nhdsWithin_of_mem_nhds (open_band.mem_nhds (r.K_band hp)))
    (inter_mem (mem_nhdsWithin_of_mem_nhds
      ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds t))) scale)),
    fun y h => ?_⟩
  have c : (Lor.ofSlice g).Causal U y p := by
    refine h.change (fun z hz v => ?_)
    obtain ⟨a,pos,eq⟩ := hz.2.2.2
    change (Cone.ofSlice (m z)).causal v → (Cone.ofSlice (g z)).causal v
    rw [eq, Cone.ofSlice_smul pos, Cone.scale_causal _ pos]
    exact id
  have test : (Lor.ofSlice g).TemporalOn B.beta U :=
    fun _ hz => (r.angles_band _ hz.2.1).plus
  exact c.restrict fun _ _ l => ⟨l.left_mem.2.2.1.le, mem_tube.mp l.left_mem.1,
    (l.temporal_le test).trans hp.2.2⟩

lemma Ready.drained_K (r : B.Ready g)
    (scale : ∀ p ∈ B.K, ∀ᶠ z in 𝓝[drum.tube] p, ∃ c : ℝ, 0 < c ∧ m z = c • g z) :
    Drained drum (Lor.ofSlice m) B.K where
  compact := r.compact_K
  sub _ h := mem_tube.mpr h.2.1
  pos p hp t := by
    obtain ⟨U, mem, h⟩ := r.drain hp t (scale p hp)
    exact ⟨U, mem, fun y c => (h y c).left_mem⟩
  neg _ hp t := (t.not_ge hp.1).elim

lemma Ready.drained_past [Geometry.TubeAPI] (r : B.Ready g) (q : V 4)
    (scale : ∀ p ∈ B.Past g q, ∀ᶠ z in 𝓝[drum.tube] p, ∃ c : ℝ, 0 < c ∧ m z = c • g z) :
    Drained drum (Lor.ofSlice m) (B.Past g q) where
  compact := r.compact_past q
  sub _ h := mem_tube.mpr (Lor.Causal.left_mem h).2.1
  pos p hp t := by
    obtain ⟨U, mem, h⟩ := r.drain (Lor.Causal.left_mem hp) t (scale p hp)
    exact ⟨U, mem, fun y c => (h y c).trans hp⟩
  neg _ hp t := (t.not_ge (Lor.Causal.left_mem hp).1).elim

end Box

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
