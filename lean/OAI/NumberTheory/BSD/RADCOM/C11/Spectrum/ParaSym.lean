module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Para
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymMat

/-!
Polar matrix on a finite list of arguments and its positivity.
Representation of a parallelogram function on integers as a `SymMat`.
Approximation lemma `OAI.NumberTheory.BSD.RADCOM.of_scaled_integers` for extending inequalities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Filter Topology

private lemma floor_grid_limit (x : ℝ) :
    Tendsto (fun r : ℝ => r⁻¹ * (⌊r * x⌋ : ℝ)) atTop (𝓝 x) := by
  have hl : Tendsto (fun r : ℝ => x - r⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [le_inv_mul_iff₀ hr, mul_sub, mul_inv_cancel₀ hr.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop 0] with r hr
    rw [inv_mul_le_iff₀ hr]
    exact Int.floor_le _

variable {ι : Type*}

/-- To check a closed property on real arrays it suffices to check on integer arrays
with one common positive real factor. -/
lemma of_scaled_integers (P : (ι → ℝ) → Prop) (hclosed : IsClosed {x | P x})
    (h : ∀ (r : ℝ), 0 < r → ∀ x : ι → ℤ, P (r • (fun i => (x i : ℝ)))) (x : ι → ℝ) :
    P x := by
  have ht : Tendsto
      (fun r : ℝ => r⁻¹ • (fun i => (⌊r * x i⌋ : ℝ))) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => floor_grid_limit (x i)
  apply hclosed.mem_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact h _ (inv_pos.mpr hr) (fun i => ⌊r * x i⌋)

namespace Energy.SymMat

variable [Fintype ι] {A B : SymMat ι}

lemma nonneg_of_ev_int
    (h : ∀ x : ι → ℤ, 0 ≤ A.ev (fun i => x i) (fun i => x i)) : 0 ≤ A := by
  apply nonneg_iff.mpr
  refine of_scaled_integers _ ?_ ?_
  · apply isClosed_le continuous_const
    simp only [ev_eq, Matrix.mulVec, dotProduct]
    fun_prop
  · intro r hr x
    rw [map_smul, map_smul, LinearMap.smul_apply]
    exact mul_nonneg hr.le (mul_nonneg hr.le (h x))

lemma le_of_ev_int
    (h : ∀ x : ι → ℤ,
      A.ev (fun i => x i) (fun i => x i) ≤ B.ev (fun i => x i) (fun i => x i)) : A ≤ B := by
  apply sub_nonneg.mp
  exact nonneg_of_ev_int (fun x => by simpa using h x)

lemma ext_ev_int
    (h : ∀ x : ι → ℤ,
      A.ev (fun i => x i) (fun i => x i) = B.ev (fun i => x i) (fun i => x i)) : A = B :=
  le_antisymm (le_of_ev_int fun x => (h x).le) (le_of_ev_int fun x => (h x).ge)

end Energy.SymMat

namespace C11
open Energy

variable {G : Type*} [AddCommGroup G]

/-- Polar (Gram) matrix on a list. -/
def polarMat (p : G → ℝ) (x : ι → G) : SymMat ι where
  mat := Matrix.of fun i j => polar p (x i) (x j)
  isSymm := Matrix.ext fun _ _ => polar_comm _ _ _

lemma polarMat_mat (p : G → ℝ) (x : ι → G) (i j : ι) :
    (polarMat p x).mat i j = polar p (x i) (x j) := rfl

namespace Para

variable [Fintype ι] {p : G → ℝ}

lemma polarMat_ev (h : Para p) (x : ι → G) (u v : ι → ℤ) :
    (polarMat p x).ev (fun i => u i) (fun i => v i) =
      polar p (∑ i, u i • x i) (∑ i, v i • x i) := by
  rw [h.polar_sum_left]
  simp only [SymMat.ev_eq, Matrix.mulVec, dotProduct, polarMat_mat, Finset.mul_sum,
    h.polar_sum_right, h.polar_zsmul_left, h.polar_zsmul_right, zsmul_eq_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma polarMat_ev_self (h : Para p) (x : ι → G) (u : ι → ℤ) :
    (polarMat p x).ev (fun i => u i) (fun i => u i) =
      p (∑ i, u i • x i) := by
  rw [h.polarMat_ev, h.polar_self]

lemma polarMat_nonneg (h : Para p) (hp : ∀ x, 0 ≤ p x) (x : ι → G) :
    0 ≤ polarMat p x := by
  apply SymMat.nonneg_of_ev_int
  intro u
  rw [h.polarMat_ev_self]
  apply hp

lemma represent {f : (ι → ℤ) → ℝ} (h : Para f) :
    ∃ A : SymMat ι, ∀ x : ι → ℤ, f x = A.ev (fun i => x i) (fun i => x i) := by
  classical
  refine ⟨polarMat f (fun i => Pi.single i 1), fun x => ?_⟩
  rw [h.polarMat_ev_self]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

end Para
end C11
end OAI.NumberTheory.BSD.RADCOM
