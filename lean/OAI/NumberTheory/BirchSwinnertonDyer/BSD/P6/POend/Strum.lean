module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Loft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Isolated
import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-!
# Cost and real functionals in mirrored frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Matrix Filter
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Split

def Cost (t : Split ι) (σ : Side) (g : Matrix ι ι ℂ) (x : t.V → ℤ) (c : ℝ) : Prop :=
  ∃ y, Faces (σ.free t) (t.target x) y ∧ ‖σ.reader g *ᵥ y‖ ≤ c

variable {t : Split ι} {σ : Side} {g : Matrix ι ι ℂ}
  {x x' : t.V → ℤ} {c d : ℝ}

lemma Cost.mono (h : t.Cost σ g x c) (hle : c ≤ d) :
    t.Cost σ g x d := by
  obtain ⟨y, f, b⟩ := h
  exact ⟨y, f, b.trans hle⟩

lemma Cost.add (h : t.Cost σ g x c) (h' : t.Cost σ g x' d) :
    t.Cost σ g (x+x') (c+d) := by
  obtain ⟨y, hy, b⟩ := h
  obtain ⟨y', hy', b'⟩ := h'
  refine ⟨y+y', ?_, by rw [mulVec_add]; exact (norm_add_le ..).trans (add_le_add b b')⟩
  intro i hi
  simp [hy hi, hy' hi, target_cast]

lemma Cost.smul (h : t.Cost σ g x c) (a : ℤ) :
    t.Cost σ g (a • x) (|(a:ℝ)| * c) := by
  obtain ⟨y, hy, b⟩ := h
  refine ⟨(a:ℂ) • y, ?_, ?_⟩
  · intro i hi
    rw [Pi.smul_apply, hy hi, target_cast, target_cast, map_smul, Pi.smul_apply]
    simp
  · rw [mulVec_smul, norm_smul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left b (abs_nonneg _)

omit [Fintype ι] in
lemma target_single (t : Split ι) (u : t.V) (a : ℤ) :
    t.target (Pi.single u a) = Pi.single u.val (a:ℂ) := by
  ext i
  rw [target, embed_apply]
  split
  · simp [Pi.single_apply, Subtype.ext_iff]
  · rename_i h
    symm
    exact Pi.single_eq_of_ne (fun e : i = u.val => h (e ▸ u.property)) _

lemma light_cost {v : t.V} (hv : Isolated v.val g) (hg : IsUnit g.det) (σ : Side) :
    t.Cost σ g (Pi.single v 1) 1 := by
  refine ⟨_, Faces.refl _ _, ?_⟩
  rw [target_single, Int.cast_one]
  cases σ
  · rw [Side.reader, hv.col_norm hg, norm_one]
  · exact hv.row_norm.le

lemma Cost.dot (hx : t.Cost .upper g x c) (hx' : t.Cost .lower g x' d)
    (hg : IsUnit g.det) :
    |((x ⬝ᵥ x' : ℤ) : ℝ)| ≤ Fintype.card ι * (c*d) := by
  obtain ⟨y, h, b⟩ := hx
  obtain ⟨z, h', b'⟩ := hx'
  obtain ⟨hy, dy⟩ := (t.faces_upper ..).mp h
  obtain ⟨hz, dz⟩ := (t.faces_lower ..).mp h'
  have eq : (gᵀ *ᵥ y) ⬝ᵥ (g⁻¹ *ᵥ z) = ((x ⬝ᵥ x' : ℤ) : ℂ) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ hg, one_mulVec, t.drop_dot hy hz, dy, dz]
    exact ((Int.castRingHom ℂ).map_dotProduct ..).symm
  rw [← Complex.norm_intCast, ← eq]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ c*d) ?_).trans (by simp)
  intro i _
  rw [norm_mul]
  exact mul_le_mul ((norm_le_pi_norm _ _).trans b)
    ((norm_le_pi_norm _ _).trans b') (norm_nonneg _) ((norm_nonneg _).trans b)

end Split

/-- Conjugates of frame columns are also cheap in this frame. -/
def Mirror (g : Matrix ι ι ℂ) : Prop :=
  ∀ i, ‖g⁻¹ *ᵥ star (g.col i)‖ ≤ 1

def realRow (g : Matrix ι ι ℂ) (f : (ι → ℂ) →L[ℝ] ℝ) (i : ι) : ℂ :=
  f (g⁻¹ *ᵥ Pi.single i 1)

lemma Mirror.cost {g : Matrix ι ι ℂ} (m : Mirror g) (hg : IsUnit g.det)
    (f : (ι → ℂ) →L[ℝ] ℝ) :
    ‖gᵀ *ᵥ realRow g f‖ ≤ ‖f‖ := by
  let h := StrongDual.extendRCLike (𝕜 := ℂ) f
  let F := h.toLinearMap ∘ₗ g⁻¹.mulVecLin
  let y := fun i => F (Pi.single i 1)
  have eq : realRow g f = (2 : ℂ)⁻¹ • (y + star y) := by
    ext i
    have : (y i).re = f (g⁻¹ *ᵥ Pi.single i 1) :=
      StrongDual.re_extendRCLike_apply (𝕜 := ℂ) ..
    rw [realRow, ← this, Complex.re_eq_add_conj, div_eq_inv_mul]
    rfl
  have bound (z) (hz : ‖g⁻¹ *ᵥ z‖ ≤ 1) : ‖y ⬝ᵥ z‖ ≤ ‖f‖ := by
    rw [show y ⬝ᵥ z = _ from Split.dot_row F z]
    exact (h.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans
      (StrongDual.norm_extendRCLike (𝕜 := ℂ) f).le)
  rw [mulVec_transpose, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  change ‖realRow g f ⬝ᵥ g.col i‖ ≤ _
  rw [eq, smul_dotProduct, norm_smul, norm_inv, Complex.norm_ofNat,
      inv_mul_le_iff₀ (by norm_num), add_dotProduct, two_mul]
  refine (norm_add_le ..).trans (add_le_add (bound _ ?_) ?_)
  · rw [show g.col i = g *ᵥ Pi.single i 1 by simp,
      mulVec_mulVec, nonsing_inv_mul _ hg, one_mulVec, Pi.norm_single, norm_one]
  · rw [Matrix.star_dotProduct, norm_star, dotProduct_comm]
    exact bound _ (m i)

lemma Isolated.mask {g : Matrix ι ι ℂ} {v} (l : Isolated v g) (y : ι → ℂ) :
    ‖gᵀ *ᵥ (fun i ↦ if i = v then 0 else y i)‖ ≤ ‖gᵀ *ᵥ y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  by_cases e : i = v
  · subst i
    simp only [mulVec, dotProduct, transpose_apply]
    rw [Finset.sum_eq_zero]
    · rw [norm_zero]; exact norm_nonneg _
    · intro j _
      by_cases jv : j = v <;> simp [jv, l.col]
  · refine le_trans (le_of_eq (congrArg norm ?_)) (norm_le_pi_norm (gᵀ *ᵥ y) i)
    simp only [mulVec, dotProduct, transpose_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases jv : j = v <;> simp [jv, l.row i e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
