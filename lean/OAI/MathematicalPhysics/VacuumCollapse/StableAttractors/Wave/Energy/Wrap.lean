module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.EnergyJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Periodic wrapping for local existence

Turn local objects (e.g., coefficients and data) into global, periodic ones
by precomposing with a periodic clamp: see `wave`, `center`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Filter
open Torus
open scoped Topology Real ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d n : ℕ}

lemma slice_per {E : Type} {f : X 4 → E} (h : Per f) (t : ℝ) : Per (slice f t) := by
  intro x k
  have e : X.cons t (x + step k) = X.cons t x + step (Fin.cons 0 k) := by
    funext i
    cases i using Fin.cases <;> simp [step_apply]
  rw [slice, slice, e]
  exact h ..

lemma cube_bound {f : X d → E} (hp : Per f) {M : ℝ}
    (hM : ∀ x ∈ Metric.closedBall 0 π, JetBound n f x M)
    (x : X d) : JetBound n f x M := by
  obtain ⟨k, hk, _⟩ := existsUnique_cube x
  exact (hM _ (cube_subset_ball d hk)).translate.congr (.of_forall fun y => (hp y k).symm)

lemma per_bound {f : X d → E} (hp : Per f) (hf : ContDiff ℝ n f) :
    ∃ M, ∀ x, JetBound n f x M := by
  obtain ⟨M, hM⟩ := exists_jetBound_of_isCompact (isCompact_closedBall (0 : X d) π)
    (show COn n f _ from fun _ _ => by exact_mod_cast hf.contDiffAt)
  exact ⟨M, cube_bound hp hM⟩

lemma compact_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hc : HasCompactSupport f) (hf : ContDiff ℝ n f) :
    ∃ M, ∀ x, JetBound n f x M := by
  obtain ⟨M, hM⟩ := exists_jetBound_of_isCompact hc
    (show COn n f _ from fun _ _ => by exact_mod_cast hf.contDiffAt)
  refine ⟨max 0 M, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hM x hx).mono (le_max_right ..)
  · exact ((JetBound.zero n x).mono (le_max_left ..)).congr (notMem_tsupport_iff_eventuallyEq.mp hx)

variable {r : ℝ}

/-- A smooth clamp: identity to half-radius, range in the open ball,
derivatives bounded. -/
structure Clamp (r : ℝ) (q : E → E) : Prop where
  smooth : ContDiff ℝ ∞ q
  eq (x) (hx : ‖x‖ ≤ r/2) : q x = x
  small (x) : ‖q x‖ < r
  bound (n : ℕ) : ∃ M, ∀ x, JetBound n q x M

/-- A compactly supported clamp preserving lines through zero. -/
lemma clamp_zero [FiniteDimensional ℝ E] (hr : 0 < r) :
    ∃ q : E → E, Clamp r q ∧ HasCompactSupport q ∧
      (∀ x, ∃ a : ℝ, q x = a • x) ∧ ∀ x, r ≤ ‖x‖ → q x = 0 := by
  let χ : ContDiffBump (0 : E) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let q (x : E) := χ x • x
  have h : ContDiff ℝ ∞ q := χ.contDiff.smul contDiff_id
  have hc : HasCompactSupport q := χ.hasCompactSupport.smul_right
  have h0 (x : E) (hx : r ≤ ‖x‖) : q x = 0 := by
    unfold q
    rw [χ.zero_of_le_dist (by simpa using hx), zero_smul]
  refine ⟨q, ⟨h, ?_, ?_, fun n => compact_bound hc (contDiff_infty.mp h n)⟩, hc,
    fun x => ⟨χ x, rfl⟩, h0⟩
  · intro x hx
    unfold q
    rw [χ.one_of_mem_closedBall (by simpa using hx), one_smul]
  · intro x
    rcases le_or_gt r ‖x‖ with hx | hx
    · rw [h0 x hx, norm_zero]; exact hr
    unfold q
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt hx

/-- A **periodic** clamp for small radius. -/
lemma wave (hr : 0 < r) (hπ : r ≤ π) :
    ∃ w : X d → X d, Clamp r w ∧ Per w := by
  obtain ⟨q, hq, hc, _, h0⟩ := clamp_zero (E := X d) hr
  have hs : q.support ⊆ cube d := fun x hx =>
    mem_cube_of_lt ((lt_of_not_ge fun h => hx (h0 x h)).trans_le hπ)
  have h := contDiff_roll hc hq.smooth
  refine ⟨_, ⟨h, ?_, ?_, fun n => per_bound (per_roll q) (contDiff_infty.mp h n)⟩, per_roll q⟩
  · intro x hx
    have hh := mem_cube_of_lt (hx.trans_lt ((half_lt_self hr).trans_le hπ))
    exact (roll_eqOn_cube hs hh).trans (hq.eq x hx)
  · refine Per.of_cube ((per_roll q).comp (fun a => ‖a‖ < r)) fun x hx => ?_
    rw [roll_eqOn_cube hs hx]
    exact hq.small _

/-- Recenter a clamp (the `c_*` lemmas). -/
def center (q : E → E) (x y : E) := q (y + -x) + x

variable {q : E → E} {x y : E}

lemma Clamp.c_smooth (h : Clamp r q) (x : E) : ContDiff ℝ ∞ (center q x) :=
  (h.smooth.comp (contDiff_id.add contDiff_const)).add contDiff_const

lemma Clamp.c_dist_lt (h : Clamp r q) (x y : E) : dist (center q x y) x < r := by
  rw [center, dist_eq_norm, add_sub_cancel_right]
  exact h.small _

lemma Clamp.c_mem (h : Clamp r q) (x y : E) : center q x y ∈ Metric.closedBall x r :=
  (h.c_dist_lt x y).le

lemma Clamp.c_eq (h : Clamp r q) (hy : dist y x ≤ r/2) : center q x y = y := by
  rw [center, ← sub_eq_add_neg, h.eq _ (by rwa [← dist_eq_norm]), sub_add_cancel]

lemma Clamp.pos (h : Clamp r q) : 0 < r :=
  (norm_nonneg _).trans_lt (h.small 0)

lemma Clamp.c_ev (h : Clamp r q) (x : E) : center q x =ᶠ[𝓝 x] id :=
  Metric.eventually_nhds_iff_ball.mpr
    ⟨_, half_pos h.pos, fun _ hy => h.c_eq (Metric.mem_ball.mp hy).le⟩

lemma Clamp.c_bound (h : Clamp r q) (n : ℕ) (B : ℝ) :
    ∃ M, ∀ x, ‖x‖ ≤ B → ∀ y, JetBound n (center q x) y M := by
  obtain ⟨m, hm⟩ := h.bound n
  exact ⟨m+B, fun x hx y => (hm _).translate.add ((JetBound.const n y x).mono hx)⟩

lemma center_per {q : X d → X d} (h : Per q) (p : X d) : Per (center q p) :=
  (h.translate (-p)).add (per_const p)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap
