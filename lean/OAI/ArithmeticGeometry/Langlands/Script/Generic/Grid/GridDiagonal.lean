module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.TPAPI
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Loss
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Blockwise identities
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} {Y D : C}

namespace Grid

open CategoryTheory.Langlands

variable (g : Grid Y D) [Tensor C]

theorem diag_out {R S : C}
    (f : ∀ j, Mor (R ⊗ₒ g.B j) (S ⊗ₒ g.B j)) (j : g.J) :
    g.diag f ≫ₐ S ◁ₐ g.out j = R ◁ₐ g.out j ≫ₐ f j := by
  simp only [diag, Mor.sum_seq, Mor.seq_assoc, ← wl_seq]
  rw [Fintype.sum_eq_single j]
  · simp [g.diagonal]
  · intro k ne
    simp [g.off ne]

private theorem cover (R : C) :
    ∑ j, R ◁ₐ g.out j ≫ₐ R ◁ₐ g.back j = aid _ := by
  simp only [← wl_seq, ← tMap_sum, g.total]
  simp

theorem eq_of_out {X R : C} {a b : Mor X (R ⊗ₒ Y)}
    (h : ∀ j, a ≫ₐ R ◁ₐ g.out j = b ≫ₐ R ◁ₐ g.out j) : a = b := by
  rw [← Mor.seq_aid a, ← Mor.seq_aid b, ← g.cover R]
  simp only [Mor.seq_sum, ← Mor.seq_assoc, h]

variable [Abel C] [Measured C]

omit [Tensor C] in
private theorem volume_le : ∑ j, len C (g.B j) ≤ len C Y := by
  have e : bipro.desc g.back ≫ₐ bipro.lift g.out = aid _ := by
    refine bipro.ext_out fun j => bipro.ext_in fun k => ?_
    rw [← Mor.seq_assoc (bipro.incl _ j), bipro.incl_desc, Mor.seq_assoc, bipro.lift_proj,
      Mor.seq_aid]
    by_cases h : j = k
    · subst k; simp [g.diagonal]
    · simp [g.off h, bipro.incl_proj_ne _ h]
  rw [← (len C).apply_bipro, ← (len C).rk_aid, ← e]
  exact ((len C).rk_seq_le_left ..).trans ((len C).rk_le_tgt ..)

theorem kernel_bound [TensorMeasured C] {R : C} {a : Mor (R ⊗ₒ Y) (R ⊗ₒ Y)}
    {b : ∀ j, Mor (R ⊗ₒ g.B j) (R ⊗ₒ g.B j)}
    (h : ∀ j, a ≫ₐ R ◁ₐ g.out j = R ◁ₐ g.out j ≫ₐ b j)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hb : ∀ j, (len C).sb (b j).ker ≤ δ * len C (R ⊗ₒ g.B j)) :
    (len C).sb a.ker ≤ δ * len C (R ⊗ₒ Y) := by
  rw [← (len C).rk_incl, ← Mor.seq_aid a.ker.incl, ← g.cover R, Mor.seq_sum]
  refine (rk_sum_le ..).trans ?_
  have le : ∑ j, δ * len C (R ⊗ₒ g.B j) ≤ δ * len C (R ⊗ₒ Y) := by
    simp only [len_tObj, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left g.volume_le ((len C).nonneg _)) hd
  refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) le
  rw [← Mor.seq_assoc]
  refine ((len C).rk_seq_le_left ..).trans (le_trans ?_ (hb j))
  apply Length.sb_mono
  rw [Mor.range_le_ker_iff, Mor.seq_assoc, ← h, ← Mor.seq_assoc,
    Mor.ker_incl_seq, Mor.zero_seq]

end Grid

end OAI.ArithmeticGeometry.Langlands.Script.Generic
