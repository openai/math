module
public import OAI.NumberTheory.BSD.C05.Var.Border.Resolvent
public import OAI.NumberTheory.BSD.C05.Var.Border.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open Resolvent
open Matrix

variable {ι κ ν : Type} [Fintype κ]

namespace Cell

variable (B : Cell ι κ) (X : Herm κ ℝ)

/-- Shifted visible width. -/
def shade : Herm ι ℝ :=
  B.A - (P B.D X).push B.C

theorem shade_apply (i j : ι) :
    B.shade X i j = B.A i j - B.C i ⬝ᵥ (P B.D X).mat *ᵥ B.C j := by
  rw [shade, Herm.sub_apply, Herm.mat_push, conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc]
  rfl

@[simp] theorem shade_zero : B.shade 0 = B.A :=
  Herm.mat_injective (by simp [shade])

theorem res_shade (f : ν → ι) : (B.res f).shade X = (B.shade X).res f := by
  ext i j; rw [shade_apply, Herm.res_apply, shade_apply]; rfl

theorem pad_shade (e : ι ↪ ν) : (B.pad e).shade X = (B.shade X).pad e := by
  ext i j
  rw [shade_apply, pad_A, pad_D]
  by_cases hi : i ∈ Set.range e
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨_,rfl⟩ := hi; obtain ⟨_,rfl⟩ := hj
      rw [Herm.pad_in, pad_C_in, pad_C_in, Herm.pad_in, shade_apply]
    · rw [Herm.pad_out_right _ _ _ hj, pad_C_out _ _ hj, mulVec_zero, dotProduct_zero,
        sub_zero, Herm.pad_out_right _ _ _ hj]
  · rw [Herm.pad_out_left _ _ hi, pad_C_out _ _ hi, zero_dotProduct, sub_zero,
      Herm.pad_out_left _ _ hi]

/-- Updated spectator column after shift. -/
def wave (p : ι → ℝ) (u : κ → ℝ) :=
  p - B.C *ᵥ ((P B.D X).mat *ᵥ u)

variable {B X}

theorem add_shade (h : Ok B.D X) (p : ι → ℝ) (u : κ → ℝ) {m : ℝ} (hm : 0 < m) :
    (B + m⁻¹ • outer p u).shade X = B.shade X +
      (toll B.D X u m)⁻¹ • Herm.outer (B.wave X p u) := by
  ext i j
  have row k : (B + m⁻¹ • outer p u).C k = B.C k + (m⁻¹ * p k) • u := by
    rw [mul_smul]
    rfl
  have shift k : B.wave X p u k = p k - B.C k ⬝ᵥ ((P B.D X).mat *ᵥ u) := rfl
  rw [shade_apply, row, row, add_D, smul_D, outer_D, h.stab_P u hm, add_A, smul_A, outer_A]
  simp only [Herm.add_apply, shade_apply, Herm.smul_apply, Herm.outer_apply, star_trivial, shift]
  rw [Herm.mat_sub, Herm.mat_smul, Herm.mat_outer, star_trivial, sub_mulVec,
    smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_add, mulVec_smul]
  simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, add_dotProduct,
    smul_dotProduct, smul_eq_mul]
  rw [Resolvent.swap _ u (B.C j), dotProduct_comm _ (B.C j),
    dotProduct_comm ((P B.D X).mat *ᵥ u) u]
  have ht := h.toll_pos u hm
  field_simp
  rw [toll, quad]
  ring

end Cell

namespace Resolvent

variable (D X : Herm κ ℝ) (v : κ → ℝ)

/-- Shifted quadratic form on probes. -/
def q := (D.mat *ᵥ v) ⬝ᵥ pull D X v

@[simp] theorem q_zero_shift : q D 0 v = D.quad v := by
  simp [q, pull, quad, dotProduct_comm]

@[simp] theorem q_zero : q D X 0 = 0 := by simp [q]

theorem pull_smul (r : ℝ) : pull D X (r • v) = r • pull D X v := by
  simp [pull, mulVec_smul, smul_sub]

theorem q_smul (r : ℝ) : q D X (r • v) = r^2 * q D X v := by
  rw [q, pull_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, q, pow_two,
    smul_eq_mul, smul_eq_mul, mul_assoc]

variable {D X}

namespace Ok

theorem pull_shear (h : Ok D X) (a : κ → ℝ) :
    pull D X (v + X.mat *ᵥ a) = v + (P D X).mat *ᵥ (a - D.mat *ᵥ v) := by
  rw [h.pull_add, pull, mulVec_sub, sub_add_eq_add_sub, add_sub_assoc]

theorem q_shear (h : Ok D X) (a : κ → ℝ) :
    q D X (v + X.mat *ᵥ a) =
      D.quad v + X.quad a - (P D X).quad (a - D.mat *ᵥ v) := by
  classical
  let w := pull D X (v + X.mat *ᵥ a)
  have he : X.mat *ᵥ (D.mat *ᵥ w) = v + X.mat *ᵥ a - w := by
    rw [mulVec_mulVec]
    rw [eq_sub_iff_add_eq, add_comm]
    simpa [M, add_mulVec] using h.M_pull (v + X.mat *ᵥ a)
  change (D.mat *ᵥ _) ⬝ᵥ w = _
  rw [← swap, add_dotProduct, swap D v w, ← swap X, he]
  have t : (P D X).mat *ᵥ (a - D.mat *ᵥ v) = w - v := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact (h.pull_shear v a).symm
  rw [quad, quad, quad, t, sub_dotProduct, dotProduct_sub, dotProduct_add,
    dotProduct_sub, dotProduct_sub, dotProduct_comm (D.mat *ᵥ v) v]
  ring

theorem toll_shear (h : Ok D X) (a : κ → ℝ) (z : ℝ) :
    toll D X (a - D.mat *ᵥ v) (z - D.quad v) =
      z + X.quad a - q D X (v + X.mat *ᵥ a) := by
  rw [toll, h.q_shear]; ring

variable (h : Ok D X) {l : ℝ} (hl : 0 < l)
variable (h' : Ok D (X + l⁻¹ • Herm.outer v))
include h hl h'

theorem pull_raise :
    pull D (X + l⁻¹ • Herm.outer v) v = (l / (l + q D X v)) • pull D X v := by
  have hd : 0 < l + q D X v := h.raise_pos v hl h'
  rw [pull, h.raise_P v hl h', Herm.mat_add, add_mulVec, Herm.mat_smul, Herm.mat_outer,
    star_trivial, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_comm (pull D X v),
    ← sub_sub]
  change pull D X v - (l + q D X v)⁻¹ • q D X v • pull D X v = _
  have c : l / (l + q D X v) = 1 - (l + q D X v)⁻¹ * q D X v := by
    field_simp
    ring
  rw [smul_smul, c, sub_smul, one_smul]

theorem q_raise :
    q D (X + l⁻¹ • Herm.outer v) v = (l / (l + q D X v)) * q D X v := by
  rw [q, h.pull_raise v hl h', dotProduct_smul]
  rfl

end Ok
end Resolvent

namespace Cell

variable (B : Cell ι κ) (X : Herm κ ℝ)

/-- Negative of the shifted cross column. This sign matches spectator stabilizations. -/
def strand (v : κ → ℝ) := -(B.C *ᵥ pull B.D X v)

@[simp] theorem strand_zero : B.strand X 0 = 0 := by simp [strand, pull]

theorem strand_smul (r : ℝ) (v : κ → ℝ) :
    B.strand X (r • v) = r • B.strand X v := by
  rw [strand, pull_smul, mulVec_smul, ← smul_neg, strand]

variable {B X}

theorem wave_shear (h : Ok B.D X) (v a : κ → ℝ) :
    B.wave X (B.strand 0 v) (a - B.D.mat *ᵥ v) =
      B.strand X (v + X.mat *ᵥ a) := by
  rw [strand, strand, h.pull_shear, mulVec_add, wave]
  simp [pull, sub_eq_add_neg, add_comm]

variable (h : Ok B.D X) (v : κ → ℝ) {l : ℝ} (hl : 0 < l)
variable (h' : Ok B.D (X + l⁻¹ • Herm.outer v))
include h hl h'

theorem strand_raise :
    B.strand (X + l⁻¹ • Herm.outer v) v = (l / (l + q B.D X v)) • B.strand X v := by
  rw [strand, h.pull_raise v hl h', mulVec_smul, ← smul_neg, strand]

theorem shade_raise :
    B.shade (X + l⁻¹ • Herm.outer v) =
      B.shade X - (l + q B.D X v)⁻¹ • Herm.outer (B.strand X v) := by
  ext i j
  rw [shade_apply, Herm.sub_apply, shade_apply, Herm.smul_apply, Herm.outer_apply,
    star_trivial, strand, Pi.neg_apply, Pi.neg_apply, neg_mul_neg,
    h.raise_P v hl h', Herm.mat_add, Herm.mat_smul, Herm.mat_outer, star_trivial,
    add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, dotProduct_comm (pull B.D X v) (B.C j), sub_sub,
    smul_eq_mul, smul_eq_mul, mul_comm (B.C j ⬝ᵥ _)]
  rfl

end Cell
end OAI.NumberTheory.BSD.C05
