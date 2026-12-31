module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tiny
import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion
import OAI.Analysis.VectorCalculus.PlanarTurns
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Flow
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Gevrey
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Bounds
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Algebra

/-!
# The wheel

To localize a shear in a tiny word we use two half-amplitude shears
of opposite signs, separated by a **wheel**, a compact half-turn
preserving the shear phase coordinate even in its taper. Thus in
the core the displacements add; far away they cancel. Moreover, at
every point the total displacement is bounded in terms of the
amplitude **at that phase**; useful for selective displacement.
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Tiny

open scoped FastVector

/-- A compact half-turn at scale r with cost C, inverse slope bound D. -/
structure Wheel (r C D : ℝ) (F : Motion) : Prop where
  move : F.IsMove
  supp : F.SupportedIn (closedBall 0 (2 * r))
  bound : F.Bound C
  axis (x) : F 1 x 2 = x 2
  flip {x : R3} (s : ℝ) : ‖x‖ ≤ r → ‖x + s • unitVec 0‖ ≤ r →
    F 1 (x + s • unitVec 0) = F 1 x - s • unitVec 0
  tame : F.Tame 1 D

open PotentialSynthesis PotentialSynthesis.Build

private theorem initial : ∃ C D F, Wheel 1 C D F := by
  let g y := Real.pi * Real.smoothTransition (2 - y)
  let a : R3 := unitVec 2
  let s (x : R3) := g (dot x x)
  have ha : ‖a‖ = 1 := norm_unitVec _
  have gg : LocallyGevrey g := by intro y; unfold g; fun_prop
  have v : LocallyGevrey (fun p : ℝ × R3 => radial a g p.2) := by
    intro p
    change GevreyAt (fun p : ℝ × R3 => g (dotCLM ℝ p.2 p.2) • crossCLM ℝ a p.2) p
    unfold LocallyGevrey at gg
    fun_prop
  obtain ⟨F, start, velocity, supp⟩ := Motion.exists_velocity_supported
    (v := fun _ => radial a g) v.contDiff
    (fun _ => congrFun (div_radial gg.differentiable a))
    (isCompact_closedBall 0 (2 * 1)) (by
      intro t x hx; rw [mem_closedBall_zero_iff, not_le] at hx
      rw [radial, dot_self, show g (‖x‖ ^ 2) = 0 by
        unfold g; rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), mul_zero],
        zero_smul])

  have turn_eq (u x) : F u x = ISynth.spin a s u x := by
    rw [Motion.eq_flow start]
    apply F.vc.flow_eq' (γ := fun t => ISynth.spin a s t x) (mem_univ _) (mem_univ _)
    · rw [velocity]
      exact fun t _ => (ISynth.spin_ode s ha (by
        intro θ y; unfold s; rw [dot_self, ISynth.norm_turn ha, dot_self]) t x).hasDerivWithinAt
    · simp
  have gev : F.IsGevrey := by
    intro p
    let θ (q : ℝ × R3) := q.1 * g (dotCLM ℝ q.2 q.2)
    change GevreyAt (fun q => F q.1 q.2) p
    simp only [turn_eq]
    change GevreyAt (fun q => Real.cos (θ q) • q.2 + Real.sin (θ q) • crossCLM ℝ a q.2 +
      ((1 - Real.cos (θ q)) * dotCLM ℝ a q.2) • a) p
    have : GevreyAt θ p := by unfold θ; unfold LocallyGevrey at gg; fun_prop
    fun_prop
  let G := F.reparam _ gev_smoothTransition.contDiff
  have m : G.IsMove :=
    ⟨fun t ht => by simp [G, Real.smoothTransition.zero_of_nonpos ht, start],
     fun t ht => by simp [G, Real.smoothTransition.one_of_one_le ht]⟩
  have gs : G.SupportedIn _ := supp.reparam _ _
  obtain ⟨C, b⟩ := m.exists_bound (gev.reparam gev_smoothTransition) (isCompact_closedBall ..) gs
  have eq (x) : G 1 x = ISynth.spin a s 1 x := by simp [G, turn_eq]
  have inner {x} (hx : ‖x‖ ≤ 1) : G 1 x = ISynth.turnL a Real.pi x := by
    rw [eq, ISynth.spin, one_mul]; unfold s g
    rw [dot_self, Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x]), mul_one]
    rfl
  refine ⟨C, 32 * C ^ 3, G, m, gs, b, ?_, ?_, ?_⟩
  · intro x
    rw [eq]
    simpa only [a, dot_unitVec_left] using ISynth.dot_axis_spin s ha 1 x
  · intro x c hx hy
    have f : ISynth.turnL a Real.pi (unitVec 0) = -unitVec 0 := by simp [ISynth.turn, a]
    rw [inner hy, inner hx, map_add, map_smul, f, smul_neg, sub_eq_add_neg]
  · exact b.tame 1

private theorem scale {C D C' D' r} {F} (w : Wheel 1 C D F)
    (hr : 1 ≤ r) (hc : C * r ≤ C') (hd : D ≤ D') :
    Wheel r C' D' (F.dilate r) := by
  have pos := zero_lt_one.trans_le hr
  have eq (x : R3) : ‖r⁻¹ • x‖ = r⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have size : |r⁻¹| ≤ 1 := by simpa [abs_of_pos pos] using inv_le_one_of_one_le₀ hr
  constructor
  · exact w.move.dilate _
  · intro t x hx
    rw [F.dilate_apply pos.ne', w.supp, smul_inv_smul₀ pos.ne']
    rwa [mem_closedBall_zero_iff, eq, inv_mul_le_iff₀ pos,
      mul_one, mul_comm r, ← mem_closedBall_zero_iff]
  · exact (w.bound.dilate hr pos.ne' (abs_of_pos pos).le
      (size.trans hr)).mono hc
  · intro x
    simp [F.dilate_apply pos.ne', w.axis, pos.ne']
  · intro x s hx hy
    rw [F.dilate_apply pos.ne', F.dilate_apply pos.ne', smul_add, smul_smul, w.flip,
      smul_sub, ← smul_smul r⁻¹ s, smul_inv_smul₀ pos.ne']
    · rwa [eq, inv_mul_le_iff₀ pos, mul_one]
    · rwa [← smul_smul, ← smul_add, eq, inv_mul_le_iff₀ pos, mul_one]
  · refine Motion.Tame.mono ?_ hd
    intro x
    simpa only [smul_inv_smul₀ pos.ne', mul_one] using
      (w.tame (r⁻¹ • x)).dilate le_rfl pos.ne' size

/-- An available wheel, radius r, cost C, inverse slope bound D. -/
public def Pivot (r C D : ℝ) : Prop := 1 ≤ r ∧ ∃ F, Wheel r C D F

public theorem pivots :
    ∃ C, 1 ≤ C ∧ ∀ {r B D}, 1 ≤ r → C * r ≤ B → C ≤ D → Pivot r B D := by
  obtain ⟨C, D, _, w⟩ := initial
  refine ⟨max C D, le_max_of_le_left w.bound.one_le, ?_⟩
  intro r B E hr hb he
  exact ⟨hr, _, scale w hr ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hb)
    ((le_max_right ..).trans he)⟩

variable {r C D R h p : ℝ} {a : ℝ → ℝ}

private theorem doubled (w : Pivot r C D) (ha : TinyProfile C a)
    (small : ∀ t, |h * a t| ≤ r / 4) (room : 2 * r ≤ R) :
    ∃ f, Tiny h p R C 4 f 0 ∧ ∀ x : R3,
      let s := h * a (x 2 / p)
      (3 * r < ‖x‖ → f x = x) ∧
      ‖f x - x‖ ≤ 2 * D * |s| ∧
      (‖x‖ ≤ r / 2 → f x = x + (2 * s) • unitVec 0) := by
  obtain ⟨hr, F, w⟩ := w
  have supp := w.supp.mono (closedBall_subset_closedBall room)
  have t := Tiny.comp (h := h) (r := p)
    (.compact w.move.symm supp.symm w.bound.symm)
    (.comp (.shear ha.neg) (.comp (.compact w.move supp w.bound) (.shear ha)))
  rw [zero_add, zero_add, neg_add_cancel] at t
  refine ⟨_, t, ?_⟩
  intro x s
  let v := s • (unitVec 0 : R3)
  have nv : ‖v‖ = |s| := by simp [v, norm_smul]
  have sm : ‖v‖ ≤ r / 4 := nv.trans_le (small _)
  simp only [Function.comp_apply]
  rw [show tinyShear h p a x = x + v from rfl, tinyShear, w.axis,
    show (x + v) 2 = x 2 by simp [v], Pi.neg_apply, mul_neg, neg_smul]
  refine ⟨fun h => ?_, ?_, fun h => ?_⟩
  · rw [w.supp, add_neg_cancel_right, w.supp.symm]
    · rw [mem_closedBall_zero_iff, not_le]
      linarith
    · rw [mem_closedBall_zero_iff, not_le]
      have : ‖x‖ ≤ ‖x + v‖ + ‖v‖ := by simpa using norm_sub_le (x + v) v
      linarith
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (x + v) _).trans ?_
    have h := w.tame.symm.dist_le (F 1 (x + v) + -v) (F 1 (x + v))
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_neg, F.symm_apply_apply, nv] at h
    rw [add_sub_cancel_left, nv, mul_assoc 2, two_mul]
    exact add_le_add h (le_mul_of_one_le_left (abs_nonneg s) w.tame.one_le)
  · rw [two_mul, add_smul, ← add_assoc, ← sub_eq_add_neg,
      ← w.flip, F.symm_apply_apply]
    · linarith [norm_add_le x v]
    · linarith [norm_add_le x v, norm_add_le (x + v) v]

/-- Double in rotated coordinates. -/
public theorem Pivot.double (w : Pivot r C D) (ha : TinyProfile C a)
    (small : ∀ t, |h * a t| ≤ r / 4) (room : 3 * r ≤ R / 2)
    (O : R3 ≃ₗᵢ[ℝ] R3) (det : O.toLinearMap.det = 1) :
    ∃ f, Tiny h p R C 6 f 0 ∧ ∀ x : R3,
      let s := h * a (O.symm x 2 / p)
      (3 * r < ‖x‖ → f x = x) ∧
      ‖f x - x‖ ≤ 2 * D * |s| ∧
      (‖x‖ ≤ r / 2 → f x = x + (2 * s) • O (unitVec 0)) := by
  obtain ⟨f, t, hf⟩ := doubled (p := p) w ha small (show 2 * r ≤ R by linarith [w.1])
  refine ⟨_, t.rotate (fun x hx => (hf x).1 (room.trans_lt hx)) O det, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := O.surjective x
  simp only [Function.comp_apply, O.symm_apply_apply, ← map_smul, ← map_add, ← map_sub,
    O.norm_map, EmbeddingLike.apply_eq_iff_eq]
  exact hf y

end VorticityPreparation.LocalizedVorticity.Tiny

end

end OAI.MathematicalPhysics.NavierStokes
