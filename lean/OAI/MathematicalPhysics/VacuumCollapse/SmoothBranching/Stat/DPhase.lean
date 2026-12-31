module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DStart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DSetting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed

/-!
# Time-frequency branches on a local chart (V.D1)

For a spatial frequency, the two time frequencies (`phase`)
putting the spacetime covector on the cone. `key` is the corresponding
scaled spacetime covector in the physical frame. We label by a Bool
for the sign of the square-root term (true for positive).

These are used to split sources into elliptic outputs and half-wave
outputs. In the case of a propagation chart `c`, we also identify the
branch with `c.root`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
namespace D.Setting

open Matrix EAlg
open scoped Matrix Matrix.Norms.Elementwise ContDiff FastInstances FastInstances.Elementwise
sb_fix_matrix

variable (s : Setting)

/-- Normal covector for natural time. -/
def normal : V 4 := s.W *ᵥ Pi.single 0 1

/-- Lifted spatial covector. -/
def hor (ξ : V 3) : V 4 := s.W *ᵥ tx 0 ξ

/-- Natural-time branch. -/
def branch (σ : Bool) (ξ : V 3) : ℝ :=
  if σ then -minSpeed (mat s.arg.g0) s.normal (s.hor ξ)
  else minSpeed (mat s.arg.g0) s.normal (-(s.hor ξ))

/-- Time frequency, accounting also for the rate. -/
def phase (ν : ℝ) (σ : Bool) (ξ : V 3) : ℝ := s.branch σ ξ / ν

/-- Corresponding scaled physical covector; independent of time compression. -/
def key (σ : Bool) (ξ : V 3) : V 4 :=
  s.W *ᵥ tx (s.branch σ ξ) ξ

theorem hor_neg (ξ : V 3) : s.hor (-ξ) = -s.hor ξ := by
  rw [hor, hor, ← mulVec_neg, ← tx_neg, neg_zero]

theorem hor_smul (r : ℝ) (ξ : V 3) : s.hor (r • ξ) = r • s.hor ξ := by
  rw [hor, hor, ← mulVec_smul, ← tx_smul, mul_zero]

theorem W_tx (τ : ℝ) (ξ : V 3) :
    s.W *ᵥ tx τ ξ = s.hor ξ + τ • s.normal := by
  rw [hor, normal, ← mulVec_smul, ← mulVec_add]
  refine congrArg _ (funext (Fin.cases ?_ fun i => ?_)) <;> simp

variable (ν : ℝ) (σ : Bool) (ξ : V 3) {r : ℝ}

theorem branch_neg : s.branch (!σ) (-ξ) = -s.branch σ ξ := by
  cases σ <;> simp [branch, hor_neg]

theorem branch_smul (hr : 0 ≤ r) : s.branch σ (r • ξ) = r * s.branch σ ξ := by
  rw [branch, branch, hor_smul, ← smul_neg]
  split
  · rw [minSpeed_smul_covector _ _ _ hr, mul_neg]
  · exact minSpeed_smul_covector _ _ _ hr

theorem phase_neg : s.phase ν (!σ) (-ξ) = -s.phase ν σ ξ := by
  rw [phase, phase, branch_neg, neg_div]

theorem phase_smul (hr : 0 ≤ r) : s.phase ν σ (r • ξ) = r * s.phase ν σ ξ := by
  rw [phase, phase, branch_smul s _ _ hr, mul_div_assoc]

theorem phase_one : s.phase 1 σ ξ = s.branch σ ξ := div_one _

theorem matrix_tx (τ : ℝ) :
    s.matrix ν *ᵥ tx τ ξ = s.W *ᵥ tx (ν * τ) ξ := by
  rw [matrix_mulVec, stretch_tx]
  simp

theorem matrix_phase (hν : ν ≠ 0) :
    s.matrix ν *ᵥ tx (s.phase ν σ ξ) ξ = s.key σ ξ := by
  rw [matrix_tx, phase, mul_div_cancel₀ _ hν]
  rfl

theorem key_neg : s.key (!σ) (-ξ) = -s.key σ ξ := by
  rw [key, key, branch_neg, tx_neg, mulVec_neg]

theorem key_smul (hr : 0 ≤ r) : s.key σ (r • ξ) = r • s.key σ ξ := by
  rw [key, key, branch_smul s _ _ hr, tx_smul, mulVec_smul]

theorem key_true :
    s.key true ξ = minCov (mat s.arg.g0) s.normal (s.hor ξ) := by
  rw [key, W_tx, branch, ite_eq_left rfl, neg_smul, minCov, sub_eq_add_neg]

namespace Valid
variable {s}

theorem speed (h : s.Valid) : SpeedMetric (mat s.arg.g0) s.normal :=
  ⟨h.adm.sliced.toLorentz, (h.adm.sliced.temporal_iff.mp h.temporal).1⟩

theorem inject (h : s.Valid) : Function.Injective s.W.mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h.det))

variable {ξ}

theorem data (h : s.Valid) (hx : ξ ≠ 0) : SpeedData (mat s.arg.g0) s.normal (s.hor ξ) := by
  refine ⟨h.speed, ?_⟩
  rintro ⟨c,e⟩
  rw [hor, normal, ← mulVec_smul] at e
  apply hx
  funext i
  simpa using congrFun (h.inject e) i.succ

theorem key_ne (h : s.Valid) (hx : ξ ≠ 0) : s.key σ ξ ≠ 0 := by
  intro hz
  rw [key, ← mulVec_zero s.W] at hz
  exact hx (by simpa using congrArg sp (h.inject hz))

variable (ξ)

theorem key_null (h : s.Valid) : quadChar s.arg.g0 (s.key σ ξ) = 0 := by
  rw [quadChar, ← bil]
  cases σ
  · rw [← neg_neg (s.key false ξ), bil_neg_neg, ← key_neg,
      Bool.not_false, key_true]
    exact h.speed.minCov_null_all _
  · rw [key_true]
    exact h.speed.minCov_null_all _

end Valid

theorem branch_true :
    s.branch true ξ = -(bil (mat s.arg.g0)⁻¹ (s.hor ξ) s.normal +
      √(speedDisc (mat s.arg.g0) s.normal (s.hor ξ))) /
      quadChar s.arg.g0 s.normal := by
  rw [branch, ite_eq_left rfl, minSpeed_eq, neg_div]
  rfl

theorem branch_false :
    s.branch false ξ = -(bil (mat s.arg.g0)⁻¹ (s.hor ξ) s.normal -
      √(speedDisc (mat s.arg.g0) s.normal (s.hor ξ))) /
      quadChar s.arg.g0 s.normal := by
  rw [branch, ite_eq_right (by decide), minSpeed_eq, speedDisc, bil_neg_left, bil_neg_neg,
    neg_sq, neg_sub, sub_eq_add_neg, add_comm]
  rfl

theorem root_offset (τ : ℝ) :
    s.W *ᵥ tx τ ξ = s.key σ ξ + (τ - s.branch σ ξ) • s.normal := by
  rw [W_tx, key, W_tx, add_assoc, ← add_smul, add_sub_cancel]

namespace Valid

variable {s}

theorem timelike (h : s.Valid) : quadChar s.arg.g0 s.normal < 0 := h.speed.neg

theorem distinct {ξ : V 3} (h : s.Valid) (hx : ξ ≠ 0) :
    s.branch false ξ < s.branch true ξ := by
  rw [branch_false, branch_true, div_eq_mul_inv, div_eq_mul_inv]
  refine mul_lt_mul_of_neg_right (neg_lt_neg ?_) (inv_neg''.mpr h.timelike)
  have hs := Real.sqrt_pos.mpr (h.data hx).disc_pos
  exact (sub_lt_self _ hs).trans (lt_add_of_pos_right _ hs)

theorem crossing (h : s.Valid) :
    Wave.crossing s.arg.g0 (s.key σ ξ) s.normal =
      (s.branch σ ξ - s.branch (!σ) ξ) * quadChar s.arg.g0 s.normal := by
  have sum : s.branch σ ξ * quadChar s.arg.g0 s.normal +
        s.branch (!σ) ξ * quadChar s.arg.g0 s.normal =
      -2 * bil (mat s.arg.g0)⁻¹ (s.hor ξ) s.normal := by
    cases σ <;> simp only [Bool.not_true, Bool.not_false, branch_true, branch_false,
      div_mul_cancel₀ _ h.timelike.ne] <;> ring
  rw [Wave.crossing, key, W_tx, ← bil, bil_add_right, bil_smul_right,
    bil_comm h.speed.isSymm.inv s.normal (s.hor ξ)]
  change 2 * (_ + _ * quadChar s.arg.g0 s.normal) = _
  linear_combination sum

theorem crossingSec (h : s.Valid) (τ : ℝ) :
    Wave.crossingSec s.arg.g0 (s.key σ ξ) s.normal (τ - s.branch σ ξ) =
      (τ - s.branch (!σ) ξ) * quadChar s.arg.g0 s.normal := by
  rw [Wave.crossingSec, h.crossing]
  ring

theorem factor (h : s.Valid) (τ : ℝ) :
    quadChar s.arg.g0 (s.W *ᵥ tx τ ξ) =
      (τ - s.branch σ ξ) * ((τ - s.branch (!σ) ξ) * quadChar s.arg.g0 s.normal) := by
  rw [root_offset s σ, Wave.quadChar_sec, h.key_null, zero_add, h.crossingSec]

end Valid

/-! ### Smoothness -/

section
open SmoothBranching.Extensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → Setting} {ξ : E → V 3} {ν : E → ℝ} {x : E} {n : ℕ∞ω}

theorem g0_cd (hs : ContDiffAt ℝ n s x) :
    ContDiffAt ℝ n (fun z => (s z).arg.g0) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mp hs.fst.fst (.val, i)

theorem mat_g0_cd (hs : ContDiffAt ℝ n s x) :
    ContDiffAt ℝ n (fun z => mat (s z).arg.g0) x :=
  mat.contDiff.contDiffAt.comp x (g0_cd hs)

theorem normal_cd (hs : ContDiffAt ℝ n s x) :
    ContDiffAt ℝ n (fun z => (s z).normal) x :=
  hs.snd.fst.matrix_mulVec contDiffAt_const

theorem hor_cd (hs : ContDiffAt ℝ n s x) (hx : ContDiffAt ℝ n ξ x) :
    ContDiffAt ℝ n (fun z => (s z).hor (ξ z)) x :=
  hs.snd.fst.matrix_mulVec (contDiffAt_const.tx hx)

theorem branch_cd (hs : ContDiffAt ℝ n s x) (hx : ContDiffAt ℝ n ξ x)
    (h : (s x).Valid) (hn : ξ x ≠ 0) :
    ContDiffAt ℝ n (fun z => (s z).branch σ (ξ z)) x := by
  cases σ
  · have d := h.data (neg_ne_zero.mpr hn)
    rw [hor_neg] at d
    exact (mat_g0_cd hs).minSpeed (normal_cd hs) (hor_cd hs hx).neg d
  · exact ((mat_g0_cd hs).minSpeed (normal_cd hs) (hor_cd hs hx) (h.data hn)).neg

theorem phase_cd (hs : ContDiffAt ℝ n s x) (hv : ContDiffAt ℝ n ν x)
    (hx : ContDiffAt ℝ n ξ x) (h : (s x).Valid) (hv0 : ν x ≠ 0) (hn : ξ x ≠ 0) :
    ContDiffAt ℝ n (fun z => (s z).phase (ν z) σ (ξ z)) x :=
  (branch_cd σ hs hx h hn).div hv hv0

theorem key_cd (hs : ContDiffAt ℝ n s x) (hx : ContDiffAt ℝ n ξ x)
    (h : (s x).Valid) (hn : ξ x ≠ 0) :
    ContDiffAt ℝ n (fun z => (s z).key σ (ξ z)) x :=
  hs.snd.fst.matrix_mulVec ((branch_cd σ hs hx h hn).tx hx)

theorem branch_cts (hs : ContDiffAt ℝ n s x) (hx : ContDiffAt ℝ n ξ x)
    (h : (s x).Valid) :
    ContinuousAt (fun z => (s z).branch σ (ξ z)) x := by
  have hg := (mat_g0_cd hs).continuousAt
  have hu := (normal_cd hs).continuousAt
  have hh := (hor_cd hs hx).continuousAt
  cases σ
  · exact Filter.Tendsto.minSpeed hg hu hh.neg h.speed
  · exact (Filter.Tendsto.minSpeed hg hu hh h.speed).neg

end
end D.Setting
end

namespace Chart

open Matrix EAlg D
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

private theorem minSpeed_both {r : ℝ} (hr : r ≠ 0) (g : Mat 4 4) (t p : V 4) :
    minSpeed g (r • t) (r • p) = minSpeed g t p := by
  have h : speedDisc g (r • t) (r • p) = (r^2)^2 * speedDisc g t p := by
    simp only [speedDisc, bil_smul_smul]
    ring
  rw [minSpeed_eq, minSpeed_eq, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _),
    bil_smul_smul, bil_smul_smul, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero _ hr)]

variable {c : Chart} {j : ℤ} {a b : ℝ} {d : Core} {y : V 4}

theorem form_g0 (c : Chart) (j : ℤ) (a b : ℝ) (d : Core) (y : V 4) :
    (((c.film j a b).form d).val y).arg.g0 = d.g (c.phys j y) :=
  d.row_g0 (c.phys j y)

theorem Works.form_normal (h : c.Works) (j : ℤ) (a b : ℝ) (d : Core) (y : V 4) :
    (((c.film j a b).form d).val y).normal = c.rho y • Pi.single 0 1 := by
  have e : (Pi.single 0 1 : V 4) = tx 1 0 :=
    funext <| Fin.cases (by simp) (fun i => by simp)
  rw [Setting.normal, e, h.form_W, smul_mulVec, J_mulVec,
    dotProduct_zero, mul_zero, sub_zero, smul_zero]

theorem Works.form_branch (h : c.Works) (hv : (((c.film j a b).form d).val y).Valid)
    (ξ : V 3) :
    (((c.film j a b).form d).val y).branch true ξ = -c.root d.g j y ξ := by
  have hr : c.rho y ≠ 0 := by
    intro hr
    apply hv.det
    rw [h.form_W, hr, zero_smul, det_zero]
  have hs := hv.adm.sliced
  rw [form_g0] at hs
  rw [Setting.branch, ite_eq_left rfl, form_g0, h.form_normal, Setting.hor,
    h.form_W, smul_mulVec, J_mulVec, minSpeed_both hr, hs.minSpeed_tx]
  rw [root, Bichar.ham, zero_sub, add_comm, ← sub_eq_add_neg]

theorem Works.form_phase (h : c.Works) (hv : (((c.film j a b).form d).val y).Valid)
    (ξ : V 3) :
    (((c.film j a b).form d).val y).phase c.D⁻¹ true ξ = -c.D * c.root d.g j y ξ := by
  rw [Setting.phase, h.form_branch hv, div_inv_eq_mul, mul_comm, mul_neg, neg_mul]

theorem Works.form_key (h : c.Works) (hv : (((c.film j a b).form d).val y).Valid)
    (ξ : V 3) :
    (((c.film j a b).form d).val y).key true ξ =
    c.rho y • Bichar.wav (mat (d.g (c.phys j y))) (c.B⁻¹ • ξ) := by
  rw [Setting.key, h.form_branch hv, h.form_W, smul_mulVec, J_mulVec, root,
    neg_sub', sub_neg_eq_add, add_sub_cancel_right]
  rfl

end Chart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
