module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart
import Mathlib.Algebra.Order.Group.Lattice

/-!
# Disjoint axis widenings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

/-- Two disjoint widenings are available. -/
def Twins (A : Chart P) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∃ e e', e ⊓ e' = 0 ∧ A.width e = r ∧ A.width e' = r

variable [IsOrderedAddMonoid P]
variable {A : Chart P}

/-- Split an increment t so each part admits a disjoint positive-width widening. -/
theorem Twins.split (h : A.Twins) {t : P} (ht : 0 ≤ t) :
    ∃ a b f g : P, t = a + b ∧ f ⊓ a = 0 ∧ g ⊓ b = 0 ∧ 0 < A.width f ∧ 0 < A.width g := by
  have ht' : 0 ≤ A.width t := by simpa using A.mono ht
  have hs := add_pos_of_nonneg_of_pos ht' (show (0:ℝ) < 1 from one_pos)
  obtain ⟨f,e,hd,hf,he⟩ := h _ hs.le
  let a := t ⊓ e
  refine ⟨a, t-a, f, e-a, (add_sub_cancel ..).symm, ?_, ?_, hf.symm ▸ hs, ?_⟩
  · rw [show a = t ⊓ e from rfl, inf_left_comm, hd, inf_eq_right.mpr ht]
  · rw [sub_eq_add_neg, sub_eq_add_neg, ← inf_add, inf_comm e t, add_neg_cancel]
  · rw [map_sub, he]
    exact sub_pos.mpr ((A.mono inf_le_left).trans_lt (lt_add_one _))

variable [PosSMulMono ℝ P]

theorem resize {a b : P} (hd : a ⊓ b = 0) (hp : 0 < A.width a)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ e, e ⊓ b = 0 ∧ A.width e = r := by
  let t := r / A.width a
  have ht : 0 ≤ t := div_nonneg hr hp.le
  refine ⟨t • a, ?_, by rw [map_smul, smul_eq_mul]; exact div_mul_cancel₀ _ hp.ne'⟩
  have ha := hd.ge.trans inf_le_left
  have hb := hd.ge.trans inf_le_right
  refine le_antisymm ?_ (le_inf (smul_nonneg ht ha) hb)
  let u := max 1 t
  have hu : 0 < u := lt_max_of_lt_left one_pos
  have hm : u⁻¹ • (t • a ⊓ b) ≤ a ⊓ b := by
    have local_lt {z : P} (hz : t • a ⊓ b ≤ u • z) : u⁻¹ • (t • a ⊓ b) ≤ z := by
      simpa only [inv_smul_smul₀ hu.ne'] using
        smul_le_smul_of_nonneg_left hz (inv_nonneg.mpr hu.le)
    exact le_inf (local_lt (inf_le_left.trans
        (smul_le_smul_of_nonneg_right (le_max_right ..) ha)))
      (local_lt (inf_le_right.trans ((one_smul ℝ b).symm.le.trans
        (smul_le_smul_of_nonneg_right (le_max_left ..) hb))))
  rw [hd] at hm
  simpa only [smul_inv_smul₀ hu.ne', smul_zero] using smul_le_smul_of_nonneg_left hm hu.le

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart
