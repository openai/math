module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Positive
public import OAI.NumberTheory.BSD.RADCOM.HMat.BlockBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Schur complements
Elimination on a finite upper-left block; trailing axes may be infinite.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

namespace HMat

variable {ι κ γ : Type} [Finite ι]
variable {A : HMat ι} {B : QMat ι κ} {C : HMat κ}

/-- Correction to the top coordinates, solving `A X + B = 0`. -/
def correction (A : HMat ι) (B : QMat ι κ) : QMat ι κ :=
  -(A⁻¹.mat * B)

theorem mul_correction (h : IsUnit A.mat) (B : QMat ι κ) :
    A.mat * A.correction B = -B := by
  rw [correction, QMat.mul_neg, ← QMat.mul_assoc, mat_inv, QMat.mul_inv h, QMat.one_mul]

theorem mat_schur (A : HMat ι) (B : QMat ι κ) (C : HMat κ) :
    (A.schur B C).mat = C.mat - B.adj * A⁻¹.mat * B := rfl

theorem mat_schur_eq_add (A : HMat ι) (B : QMat ι κ) (C : HMat κ) :
    (A.schur B C).mat = C.mat + B.adj * A.correction B := by
  rw [mat_schur, correction]
  qmat

theorem pull_block (h : IsUnit A.mat) (X : QMat ι γ) (Y : QMat κ γ) :
    (A.block B C).pull (X.vcat Y) =
      A.pull (X - A.correction B * Y) + (A.schur B C).pull Y := by
  hmat [mat_schur_eq_add A B C, mul_correction h B]

theorem pull_block_correction (h : IsUnit A.mat) (Y : QMat κ γ) :
    (A.block B C).pull ((A.correction B * Y).vcat Y) = (A.schur B C).pull Y := by
  rw [pull_block h, sub_self, pull_zero, zero_add]

theorem quad_block (h : IsUnit A.mat) (x : QCol ι) (y : QCol κ) :
    (A.block B C).quad (x.vcat y) =
      A.quad (x - A.correction B * y) + (A.schur B C).quad y := by
  have h' := congrArg tr (pull_block (B := B) (C := C) h x y)
  simpa only [tr_add, pull_col, tr_scalar] using h'

theorem quad_block_correction (h : IsUnit A.mat) (y : QCol κ) :
    (A.block B C).quad ((A.correction B * y).vcat y) = (A.schur B C).quad y := by
  rw [quad_block h, sub_self, quad_zero, zero_add]

theorem block_nonneg_iff (h : A.PosDef) :
    0 ≤ A.block B C ↔ 0 ≤ A.schur B C := by
  rw [nonneg_iff, nonneg_iff]
  constructor
  · intro hc y
    rw [← quad_block_correction h.isUnit]; exact hc _
  · intro hs z
    rw [← QMat.vcat_top_bot z, quad_block h.isUnit]
    exact add_nonneg (quad_nonneg h.nonneg _) (hs _)

theorem posDef_block_iff :
    (A.block B C).PosDef ↔ A.PosDef ∧ (A.schur B C).PosDef := by
  constructor
  · intro h
    have ha : A.PosDef := by simpa only [ul_block] using h.ul
    refine ⟨ha, fun y hy => ?_⟩
    rw [← quad_block_correction ha.isUnit]
    apply h
    simp [QMat.vcat_eq_zero, hy]
  · rintro ⟨ha, hs⟩ z hz
    rw [← QMat.vcat_top_bot z, quad_block ha.isUnit]
    by_cases hb : z.bot = 0
    · rw [hb, quad_zero, add_zero, QMat.mul_zero, sub_zero]
      apply ha
      exact fun ht => hz ((QMat.eq_iff_top_bot ..).mpr ⟨ht, hb⟩)
    exact add_pos_of_nonneg_of_pos (quad_nonneg ha.nonneg _) (hs hb)

theorem le_schur_iff (h : A.PosDef) (D : HMat κ) :
    D ≤ A.schur B C ↔ block 0 0 D ≤ A.block B C := by
  rw [← sub_nonneg, ← sub_nonneg (b := block 0 0 D), sub_block,
    sub_zero, sub_zero, block_nonneg_iff h]
  rw [schur, schur, sub_right_comm]

theorem schur_mono (h : A.PosDef) {A' : HMat ι} {B' : QMat ι κ} {C' : HMat κ}
    (hle : A.block B C ≤ A'.block B' C') :
    A.schur B C ≤ A'.schur B' C' := by
  have ha := ul_mono hle
  rw [ul_block, ul_block] at ha
  rw [le_schur_iff (h.of_le ha)]
  exact ((le_schur_iff h _).mp le_rfl).trans hle

theorem schur_le (h : A.PosDef) : A.schur B C ≤ C :=
  sub_le_self _ (pull_nonneg h.inv.nonneg _)

theorem schur_superadd (h : A.PosDef) {A' : HMat ι} (h' : A'.PosDef)
    (B B' : QMat ι κ) (C C' : HMat κ) :
    A.schur B C + A'.schur B' C' ≤ (A+A').schur (B+B') (C+C') := by
  rw [le_schur_iff (h.of_le (le_add_of_nonneg_right h'.nonneg))]
  have h₁ := (le_schur_iff h (A.schur B C)).mp le_rfl
  have h₂ := (le_schur_iff h' (A'.schur B' C')).mp le_rfl
  have e := add_le_add h₁ h₂
  rw [add_block, add_block, add_zero, add_zero] at e
  exact e

theorem schur_pull (Y : QMat κ γ) :
    A.schur (B * Y) (C.pull Y) = (A.schur B C).pull Y := by
  rw [schur, schur, sub_pull, pull_mul]

@[simp] theorem schur_zero (A : HMat ι) (C : HMat κ) : A.schur 0 C = C := by
  simp [schur]

/-- Unitriangular block-elimination identity; `γ` can differ from `κ`. -/
theorem block_elim (h : IsUnit A.mat) (Y : QMat κ γ) :
    (A.block B C).pull
      (.block (1 : QMat ι ι) (A.correction B * Y) 0 Y) =
      A.block 0 ((A.schur B C).pull Y) := by
  hmat [mat_schur_eq_add A B C, mul_correction h B]

theorem schur_pull_triangular (h : IsUnit A.mat)
    (X : QMat ι γ) (Y : QMat κ γ) {B' : QMat ι γ} {C' : HMat γ}
    (he : (A.block B C).pull (.block (1 : QMat ι ι) X 0 Y) = A.block B' C') :
    A.schur B' C' = (A.schur B C).pull Y := by
  have hi : A.mat * A⁻¹.mat = 1 := QMat.mul_inv h
  unfold schur
  hmat [he, hi]

theorem schur_eq_of_correction (h : IsUnit A.mat) (X : QMat ι κ)
    (hx : A.mat * X + B = 0) :
    (A.schur B C).mat = C.mat + B.adj * X := by
  have hi : A.mat * A⁻¹.mat = 1 := QMat.mul_inv h
  rw [mat_schur]
  hmat [hi, hx]

section Inverse

variable [Finite κ]

theorem elim (h : IsUnit A.mat) (B : QMat ι κ) (C : HMat κ) :
    (A.block B C).pull
      (.block (1 : QMat ι ι) (A.correction B) 0 (1 : QMat κ κ)) =
      A.block 0 (A.schur B C) := by
  simpa only [QMat.mul_one, pull_one] using
    block_elim (B := B) (C := C) h (1 : QMat κ κ)

theorem inv_block (h : IsUnit A.mat) (hs : IsUnit (A.schur B C).mat) :
    (A.block B C)⁻¹ =
      block (A⁻¹ + (A.schur B C)⁻¹.push (A.correction B))
        (A.correction B * (A.schur B C)⁻¹.mat)
        (A.schur B C)⁻¹ := by
  apply ext
  rw [mat_inv]
  apply QMat.inv_eq_of_mul_eq_one
  have hi : A.mat * A⁻¹.mat = 1 := QMat.mul_inv h
  have si : (A.schur B C).mat * (A.schur B C)⁻¹.mat = 1 := QMat.mul_inv hs
  have hc : A.correction B = -(A⁻¹.mat * B) := rfl
  hmat [hi, si, hc, mul_correction h B, mat_schur_eq_add A B C]

theorem PosDef.lr_inv_block (h : (A.block B C).PosDef) :
    (A.block B C)⁻¹.lr = (A.schur B C)⁻¹ := by
  obtain ⟨ha, hs⟩ := posDef_block_iff.mp h
  rw [inv_block ha.isUnit hs.isUnit, lr_block]

end Inverse

theorem schur_scalar (A : HMat ι) (b : QCol ι) (x : ℝ) :
    A.schur b (scalar x) = scalar (x - A⁻¹.quad b) := by
  rw [schur, pull_col, scalar_sub]

theorem aug_nonneg_iff (h : A.PosDef) (b : QCol ι) (x : ℝ) :
    0 ≤ A.aug b x ↔ A⁻¹.quad b ≤ x := by
  rw [aug, block_nonneg_iff h, schur_scalar, scalar_nonneg, sub_nonneg]

theorem posDef_aug_iff (A : HMat ι) (b : QCol ι) (x : ℝ) :
    (A.aug b x).PosDef ↔ A.PosDef ∧ A⁻¹.quad b < x := by
  rw [aug, posDef_block_iff, schur_scalar, posDef_scalar, sub_pos]

open Filter Topology

theorem _root_.Filter.Tendsto.hmat_schur {X : Type*} {l : Filter X}
    {a : X → HMat ι} {b : X → QMat ι κ} {c : X → HMat κ}
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C))
    (h : IsUnit A.mat) :
    Tendsto (fun x => (a x).schur (b x) (c x)) l (𝓝 (A.schur B C)) :=
  hc.sub (continuous_pull.continuousAt.tendsto.comp
    (((continuousAt_inv h).tendsto.comp ha).prodMk_nhds hb) :)

end HMat
end OAI.NumberTheory.BSD.RADCOM
