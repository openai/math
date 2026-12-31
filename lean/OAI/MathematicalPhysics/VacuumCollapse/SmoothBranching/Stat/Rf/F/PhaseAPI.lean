module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# The two null phases

We describe null covectors by the choice of sign and the spatial frequency
(oriented by slice time, not by requiring a sign for their coordinate-time
component). We bridge to the CEFE wave notation: in the internal frame,
a signed size times (1, unit spatial vector).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix VRing

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE

def metric (m : Mat 4 4) := pull (eta 4) m

def root (m : Mat 4 4) (σ : Bool) (ξ : V 3) : V 4 :=
  if σ then Bichar.wav (metric m) ξ else -Bichar.wav (metric m) (-ξ)

def phi (m : Mat 4 4) (σ : Bool) (ξ : V 3) := root m σ ξ 0

def size (m : Mat 4 4) (σ : Bool) (ξ : V 3) := pull₁ m⁻¹ (root m σ ξ) 0

def normal (m : Mat 4 4) (σ : Bool) (ξ : V 3) :=
  (size m σ ξ)⁻¹ • tail (pull₁ m⁻¹ (root m σ ξ))

def raised (m : Mat 4 4) (σ : Bool) (ξ : V 3) := (metric m)⁻¹ *ᵥ root m σ ξ

variable {m : Mat 4 4} {σ : Bool} {ξ : V 3}

lemma push_eq (m : Mat 4 4) (v : V 4) : push m v = m *ᵥ v := by vring

lemma pull₁_eq (m : Mat 4 4) (v : V 4) : pull₁ m v = mᵀ *ᵥ v :=
  push_eq _ _

lemma mdot_eq (v w : V 4) : mdot v w = bil (eta 4) v w := by
  rw [bil_eta]
  vring

lemma inv_metric (m : Mat 4 4) : (metric m)⁻¹ = pull (eta 4) m⁻¹ᵀ := by
  rw [metric, inv_pull, inv_eta, pull, Matrix.transpose_transpose]

lemma sliced (hm : TimeFrame m) : Sliced (metric m) := by
  refine ⟨(lorentz_eta _).pull hm.det, ?_⟩
  rw [inv_metric, pull_apply, ← mdot_eq]
  exact hm.dt.2

section
variable (m σ ξ)

lemma sp_root : sp (root m σ ξ) = ξ := by
  cases σ
  · change -sp (tx _ _) = _
    rw [sp_tx, neg_neg]
  · exact sp_tx _ _

lemma tail_root : tail (root m σ ξ) = ξ := sp_root ..

lemma root_tx : root m σ ξ = tx (phi m σ ξ) ξ :=
  (tx_sp _).symm.trans (congrArg _ (sp_root ..))

lemma root_join : root m σ ξ = join (phi m σ ξ) ξ :=
  (root_tx ..).trans (by generalize phi m σ ξ = t; vring)

lemma root_reverse : root m (!σ) (-ξ) = -root m σ ξ := by
  cases σ <;> simp only [root, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, neg_neg]

lemma phi_reverse : phi m (!σ) (-ξ) = -phi m σ ξ := by
  rw [phi, root_reverse]
  rfl

lemma raised_reverse : raised m (!σ) (-ξ) = -raised m σ ξ := by
  rw [raised, root_reverse, Matrix.mulVec_neg]; rfl

lemma size_reverse : size m (!σ) (-ξ) = -size m σ ξ := by
  rw [size, root_reverse, pull₁_eq, Matrix.mulVec_neg, size, pull₁_eq]; rfl

lemma normal_reverse : normal m (!σ) (-ξ) = normal m σ ξ := by
  rw [normal, size_reverse, root_reverse, pull₁_eq, Matrix.mulVec_neg, normal, pull₁_eq]
  rw [inv_neg]
  exact neg_smul_neg _ _

end

lemma root_ne (hξ : ξ ≠ 0) : root m σ ξ ≠ 0 := by
  intro h
  apply hξ
  have := congrArg sp h
  rwa [sp_root] at this

section
variable (m σ ξ) {r : ℝ}

lemma root_scale (hr : 0 ≤ r) : root m σ (r • ξ) = r • root m σ ξ := by
  cases σ
  · change -Bichar.wav _ _ = r • -_
    rw [← smul_neg, Bichar.wav_smul _ _ hr, smul_neg]
  · exact Bichar.wav_smul _ _ hr

lemma phi_scale (hr : 0 ≤ r) : phi m σ (r • ξ) = r * phi m σ ξ := by
  rw [phi, root_scale _ _ _ hr]; rfl

lemma raised_scale (hr : 0 ≤ r) : raised m σ (r • ξ) = r • raised m σ ξ := by
  rw [raised, root_scale _ _ _ hr, Matrix.mulVec_smul]; rfl

lemma size_scale (hr : 0 ≤ r) : size m σ (r • ξ) = r * size m σ ξ := by
  rw [size, root_scale _ _ _ hr, pull₁_eq, Matrix.mulVec_smul, size, pull₁_eq]; rfl

lemma normal_scale (hr : 0 < r) : normal m σ (r • ξ) = normal m σ ξ := by
  rw [normal, size_scale _ _ _ hr.le, root_scale _ _ _ hr.le, pull₁_eq,
    Matrix.mulVec_smul, normal, pull₁_eq]
  change (_ : ℝ)⁻¹ • r • tail (m⁻¹ᵀ *ᵥ root m σ ξ) = _
  rw [mul_inv_rev, mul_smul, inv_smul_smul₀ hr.ne']

end

section
variable (hm : TimeFrame m) (hξ : ξ ≠ 0)
include hm hξ

lemma raised_true_neg : raised m true ξ 0 < 0 :=
  (Bichar.wav_spec (sliced hm) hξ).neg

lemma raised_false_pos : 0 < raised m false ξ 0 := by
  rw [raised]
  change 0 < (_ *ᵥ -Bichar.wav _ _) 0
  rw [Matrix.mulVec_neg]
  exact neg_pos.mpr (raised_true_neg hm (neg_ne_zero.mpr hξ))

lemma raised_ne : raised m σ ξ 0 ≠ 0 := by
  cases σ
  · exact (raised_false_pos hm hξ).ne'
  · exact (raised_true_neg hm hξ).ne

lemma gap_ne : phi m σ ξ ≠ phi m (!σ) ξ := by
  have h : phi m true ξ ≠ phi m false ξ := by
    intro e
    have eq : root m true ξ = root m false ξ := by rw [root_tx, e, ← root_tx]
    have hn := raised_true_neg hm hξ
    rw [raised, eq] at hn
    exact (raised_false_pos hm hξ).not_gt hn
  cases σ
  · exact h.symm
  · exact h

lemma null : bil (metric m)⁻¹ (root m σ ξ) (root m σ ξ) = 0 := by
  cases σ
  · change bil _ (-Bichar.wav _ _) (-_) = _
    rw [bil_neg_left, bil_neg_right, neg_neg]
    exact (Bichar.wav_spec (sliced hm) (neg_ne_zero.mpr hξ)).null
  · exact (Bichar.wav_spec (sliced hm) hξ).null

lemma null_internal :
    bil (eta 4) (pull₁ m⁻¹ (root m σ ξ)) (pull₁ m⁻¹ (root m σ ξ)) = 0 := by
  rw [pull₁_eq, ← bil_pull, ← inv_metric]
  exact null hm hξ

lemma size_ne : size m σ ξ ≠ 0 := by
  intro h
  have bound := eta_speed (null_internal (σ := σ) hm hξ).le
  rw [← size, h, abs_zero] at bound
  have he := congrArg (pull₁ m) (norm_le_zero_iff.mp bound)
  rw [← pull₁_mul, hm.inv_mul, pull₁_one, pull₁_eq, Matrix.mulVec_zero] at he
  exact root_ne hξ he

lemma internal :
    pull₁ m⁻¹ (root m σ ξ) = size m σ ξ • join 1 (normal m σ ξ) := by
  have h (v : V 4) (hv : v 0 ≠ 0) :
      v = v 0 • join 1 ((v 0)⁻¹ • tail v) := by
    rw [show v 0 • join 1 _ = join (v 0) (v 0 • (v 0)⁻¹ • tail v) by vring,
      smul_inv_smul₀ hv]
    vring
  exact h _ (size_ne hm hξ)

lemma normal_unit : dot (normal m σ ξ) (normal m σ ξ) = 1 := by
  have e : ∀ n : V 3, mdot (join 1 n) (join 1 n) = dot n n - 1 := by
    intro; vring
  have h := null_internal (σ := σ) hm hξ
  rw [internal hm hξ, bil_smul_smul, ← mdot_eq, e] at h
  exact sub_eq_zero.mp (mul_eq_zero.mp h |>.resolve_left
    (pow_ne_zero _ (size_ne hm hξ)))

end

section
open SmoothBranching.Extensions

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {z : Z} {M : Z → Mat 4 4} {P : Z → V 3} {k : ℕ∞ω}
  (σ)
  (cdM : ContDiffAt ℝ k M z)
  (cdP : ContDiffAt ℝ k P z)
  (hM : TimeFrame (M z))
  (hP : P z ≠ 0)
include cdM

lemma cd_metric : ContDiffAt ℝ k (fun y => metric (M y)) z :=
  (cdM.matrix_transpose.matrix_mul contDiffAt_const).matrix_mul cdM

include cdP hM hP

lemma cd_root : ContDiffAt ℝ k (fun y => root (M y) σ (P y)) z := by
  cases σ
  · have h := ((Bichar.cd_wav (sliced hM) (neg_ne_zero.mpr hP)).comp z
      ((cd_metric cdM).prodMk cdP.neg)).neg
    exact h
  · have h := (Bichar.cd_wav (sliced hM) hP).comp z ((cd_metric cdM).prodMk cdP)
    exact h

lemma cd_phi : ContDiffAt ℝ k (fun y => phi (M y) σ (P y)) z :=
  contDiffAt_pi.mp (cd_root σ cdM cdP hM hP) _

lemma cd_raised : ContDiffAt ℝ k (fun y => raised (M y) σ (P y)) z :=
  ((cd_metric cdM).matrix_inv (sliced hM).det_ne).matrix_mulVec
    (cd_root σ cdM cdP hM hP)

private lemma cd_internal :
    ContDiffAt ℝ k (fun y => pull₁ (M y)⁻¹ (root (M y) σ (P y))) z := by
  simp only [pull₁_eq]
  exact (cdM.matrix_inv hM.det).matrix_transpose.matrix_mulVec
    (cd_root σ cdM cdP hM hP)

lemma cd_size : ContDiffAt ℝ k (fun y => size (M y) σ (P y)) z :=
  contDiffAt_pi.mp (cd_internal σ cdM cdP hM hP) _

lemma cd_normal : ContDiffAt ℝ k (fun y => normal (M y) σ (P y)) z :=
  ((cd_size σ cdM cdP hM hP).inv (size_ne hM hP)).smul
    (contDiffAt_pi.mpr fun _ => contDiffAt_pi.mp (cd_internal σ cdM cdP hM hP) _)

end

/-! ## Translation to CEFE notation -/

open CEFE.Wave

lemma slot_eq (k : V 4) : raiseSlot k = eta 4 *ᵥ k := by
  ext i
  rw [eta_mulVec_apply]
  fin_cases i <;> simp <;> rfl

lemma quad_eq (m : Mat 4 4) (k : V 4) : quad m k = bil (metric m)⁻¹ k k := by
  rw [quad, pull₁_eq, mdot_eq, ← bil_pull, inv_metric]

lemma dual_eq (m : Mat 4 4) (k : V 4) : dualVec m k = (metric m)⁻¹ *ᵥ k := by
  rw [dualVec, push_eq, slot_eq, pull₁_eq, inv_metric,
    pull_mulVec, Matrix.transpose_transpose]

lemma freq_eq (hm : TimeFrame m) (hξ : ξ ≠ 0) :
    freq m (size m σ ξ) (normal m σ ξ) = root m σ ξ := by
  rw [freq, ← internal hm hξ, ← pull₁_mul, hm.inv_mul, pull₁_one]

lemma ray_eq (hm : TimeFrame m) (hξ : ξ ≠ 0) :
    Wave.ray m (size m σ ξ) (normal m σ ξ) = raised m σ ξ := by
  rw [← dualVec_freq hm.det, freq_eq hm hξ, dual_eq, raised]

section
variable [FeedbackAPI]

lemma size_pos (hm : Adapt m) (hξ : ξ ≠ 0) : 0 < size m true ξ := by
  have h := raised_true_neg hm.toTimeFrame hξ
  rw [← ray_eq hm.toTimeFrame hξ, FeedbackAPI.ray_time hm, neg_lt_zero] at h
  exact pos_of_mul_pos_right h hm.dt.1.le

private lemma freq_true (hm : Adapt m) (hξ : ξ ≠ 0) :
    freq m (-size m false ξ) (-normal m false ξ) = root m true ξ := by
  have h := raised_false_pos hm.toTimeFrame hξ
  rw [← ray_eq hm.toTimeFrame hξ, FeedbackAPI.ray_time hm] at h
  have u := normal_unit (σ := false) hm.toTimeFrame hξ
  have w : Bichar.Wav (metric m) (freq m (-size m false ξ) (-normal m false ξ)) := by
    constructor
    · rw [← quad_eq]; apply quad_freq hm.det
      exact (show ∀ n : V 3, dot (-n) (-n) = dot n n by intro; vring) _
        |>.trans u
    · rw [← dual_eq, dualVec_freq hm.det, FeedbackAPI.ray_time hm,
        neg_lt_zero, mul_neg]
      exact h
  have eq : sp (freq m (-size m false ξ) (-normal m false ξ)) = ξ := by
    change tail _ = _
    rw [FeedbackAPI.tail_freq_neg hm, freq_eq hm.toTimeFrame hξ, tail_root]
  exact (w.eq (sliced hm.toTimeFrame)).trans (congrArg _ eq)

lemma size_other (hm : Adapt m) (hξ : ξ ≠ 0) : size m (!σ) ξ = -size m σ ξ := by
  have h : size m true ξ = -size m false ξ := by
    rw [size, ← freq_true hm hξ, int_freq hm.det]
    exact mul_one _
  cases σ
  · exact h
  · rw [h, neg_neg]
    rfl

lemma normal_other (hm : Adapt m) (hξ : ξ ≠ 0) : normal m (!σ) ξ = -normal m σ ξ := by
  have h : normal m true ξ = -normal m false ξ := by
    rw [normal, ← freq_true hm hξ, int_freq hm.det]
    have e : size m true ξ = -size m false ξ := size_other (σ := false) hm hξ
    rw [← e, show ∀ (r : ℝ) (n : V 3), tail (r • join 1 n) = r • n by intros; vring,
      inv_smul_smul₀ (size_pos hm hξ).ne']
  cases σ
  · exact h
  · rw [h, neg_neg]
    rfl

end

lemma size_normal_of_eq (hm : TimeFrame m) (hξ : ξ ≠ 0) {t : ℝ} {n : V 3}
    (h : root m σ ξ = freq m t n) :
    size m σ ξ = t ∧ normal m σ ξ = n := by
  have ht : size m σ ξ = t := by rw [size, h, int_freq hm.det]; exact mul_one _
  refine ⟨ht, ?_⟩
  rw [normal, h, int_freq hm.det,
    show tail (t • join 1 n) = t • n by vring, ← ht, inv_smul_smul₀ (size_ne hm hξ)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
