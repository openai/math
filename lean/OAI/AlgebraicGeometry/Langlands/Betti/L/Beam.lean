module

public import OAI.AlgebraicGeometry.Langlands.Betti.Scalar
import OAI.AlgebraicGeometry.Langlands.Betti.Standard

/-!
# FS potential

Given homogeneous coordinates z, the form α = z*dz / ‖z‖².
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L
open Form
open scoped ComplexConjugate ComplexOrder ContDiff

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  {k n : ℕ}

/-- The squared Euclidean length (which we also use to define balls). -/
def size (z : V k) : ℝ := ∑ i, Complex.normSq (z i)

lemma size_eq (z : V k) : (size z : ℂ) = ∑ i, conj (z i) * z i := by
  rw [size, Complex.ofReal_sum]
  simp only [Complex.normSq_eq_conj_mul_self]

lemma size_pos {z : V k} (hz : z ≠ 0) : 0 < size z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, by
    simpa using (Complex.normSq_pos (z := z i)).mpr hi⟩

lemma size_smooth : ContDiff ℝ ∞ (size (k := k)) := by
  unfold size
  simp only [Complex.normSq_apply]
  change ContDiff ℝ ∞ (fun z : V k => ∑ i,
    (Complex.reCLM (z i) * Complex.reCLM (z i) + Complex.imCLM (z i) * Complex.imCLM (z i)))
  fun_prop

structure Beam (X : Type) [TopologicalSpace X] [PlotSpace X] (k : ℕ) where
  z : X → V k
  holo (i : Fin k) : Holo (fun x => z x i)
  ne (x : X) : z x ≠ 0

namespace Beam

variable (b : Beam X k)

def Z (i : Fin k) := c (b.holo i).psmooth

def t (x : X) : ℂ := size (b.z x)

lemma t_pos (x) : 0 < b.t x :=
  Complex.zero_lt_real.mpr (size_pos (b.ne x))

lemma holo_z : Holo b.z := holo_pi.mpr b.holo

lemma sm : PSmooth b.t :=
  b.holo_z.psmoothV.post (Complex.ofRealCLM.contDiff.comp size_smooth)

lemma sm_inv : PSmooth (fun x => (b.t x)⁻¹) :=
  fun _ _ _ _ _ hp => (b.sm.plot hp).inv (b.t_pos _).ne'

def T := c b.sm

lemma T_sum : b.T = ∑ i, cc (b.Z i) * b.Z i :=
  ext fun _ _ _ _ => by
    simp [T, Z, t, size_eq, Blade.cc_smul, Finset.sum_smul, smul_smul, mul_comm]

lemma T_comm (a) : b.T * a = a * b.T := c_comm _ _

lemma T_cancel (a a') : b.T * a = b.T * a' ↔ a = a' :=
  ⟨fun e => ext fun _ p z _ =>
    smul_right_injective _ (b.t_pos (p z)).ne' (by
      simpa [T, ev_c_mul] using congrArg (fun x => x.ev p z) e), by rintro rfl; rfl⟩

lemma cc_T : cc b.T = b.T := cc_c _ _ (by simp [t])

def alpha := c b.sm_inv * ∑ i, cc (b.Z i) * d (b.Z i)

lemma eq : b.T * b.alpha = ∑ i, cc (b.Z i) * d (b.Z i) :=
  ext fun _ _ _ _ => by
    rw [T, alpha, ev_c_mul, ev_c_mul, smul_smul, mul_inv_cancel₀ (b.t_pos _).ne', one_smul]

lemma degree : b.alpha ∈ grade X 1 :=
  mul_mem_grade (c_mem_grade _) ((grade X 1).sum_mem fun _ _ =>
    mul_mem_grade (cc_mem_grade (c_mem_grade _)) (d_mem_grade (c_mem_grade _)))

lemma ccZ_d (i : Fin k) (a : Form X) :
    d (cc (b.Z i) * a) = cc (d (b.Z i)) * a + cc (b.Z i) * d a := by
  rw [Z, d_mul_grade (cc_mem_grade (c_mem_grade _)), pow_zero, one_smul, d_cc]

lemma dT : d b.T = b.T * (cc b.alpha + b.alpha) := by
  rw [mul_add, ← b.cc_T, ← map_mul, eq, cc_T, eq, T_sum,
    map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ccZ_d, map_mul, cc_cc, show b.Z i * _ = _ * b.Z i from c_comm _ _]

lemma dalpha :
    d b.T * b.alpha + b.T * d b.alpha = ∑ i, cc (d (b.Z i)) * d (b.Z i) := by
  rw [T, ← d_c_mul, ← T, eq, map_sum]
  simp only [ccZ_d, d_d, mul_zero, add_zero]

lemma gauge (b' : Beam X k) {f : X → ℂ} (hf : PSmooth f)
    (h : ∀ x, b'.z x = f x • b.z x) :
    c hf * b'.alpha = d (c hf) + c hf * b.alpha := by
  have hz i : b'.Z i = c hf * b.Z i := by
    rw [Z, Z, ← c_mul]
    exact c_congr _ _ (by funext x; simp [h])
  have cz (i : Fin k) (a : Form X) : b.Z i * a = a * b.Z i := c_comm _ _
  have c_comm_assoc (a a' : Form X) : c hf * (a * a') = a * (c hf * a') := by
    rw [← mul_assoc, c_comm, mul_assoc]
  rw [← b'.T_cancel, mul_add, ← mul_assoc, b'.T_comm, mul_assoc, b'.eq,
    Finset.mul_sum, b'.T_sum, Finset.sum_mul]
  have key i : c hf * (cc (b'.Z i) * d (b'.Z i)) =
      (cc (b'.Z i) * b'.Z i) * d (c hf) +
      ((cc (c hf) * c hf) * c hf) * (cc (b.Z i) * d (b.Z i)) := by
    rw [hz, map_mul, d_c_mul, mul_add, mul_add]
    congr 1
    · rw [← mul_assoc, c_comm]
      simp only [mul_assoc, cz _ (d (c hf))]
    · simp only [mul_assoc]
      rw [c_comm_assoc, ← c_comm_assoc (cc (b.Z i))]

  simp only [key, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← b.eq]
  congr 1
  rw [b.T_sum, ← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hz, map_mul]
  simp only [mul_assoc]
  rw [← c_comm_assoc (b.Z i), ← c_comm_assoc (cc (b.Z i)), ← c_comm_assoc (cc (b.Z i))]

lemma natural {f : Y → X} (hf : Holo f) (b' : Beam Y k)
    (hz : b'.z = b.z ∘ f) : pull hf b.alpha = b'.alpha := by
  have h (i) : pull hf (b.Z i) = b'.Z i := by
    rw [Z, Z, pull_c]
    exact c_congr _ _ (by funext x; simp [hz])
  have eq : (fun x => (b'.t x)⁻¹) = (fun x => (b.t x)⁻¹) ∘ f := by
    funext x; simp [t, hz]
  simp only [alpha, map_mul, map_sum, pull_cc, pull_d, pull_c, h,
    c_congr (b.sm_inv.comp hf) b'.sm_inv eq.symm]

end Beam
end OAI.AlgebraicGeometry.Langlands.Betti.L
