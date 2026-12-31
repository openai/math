module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CornerBasic
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Fork and block calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open scoped Ac
open Mor
variable {C : Ac} {X : C}

namespace Fork

variable (b : Fork X) {f g : Mor X X}

@[simp] theorem i_p : b.ker.i ≫ₐ b.quot.p = 0 := by
  rw [← b.ker.i_e, ← b.quot.e_p, seq_assoc, raₐ% ker_quot, zero_seq, seq_zero]

@[simp] theorem i_p' : b.quot.i ≫ₐ b.ker.p = 0 := by
  rw [← b.quot.i_e, ← b.ker.e_p, seq_assoc, raₐ% quot_ker, zero_seq, seq_zero]

def iso : IsoA X (bip b.K b.Q) where
  hom := bip.lift b.ker.p b.quot.p
  inv := bip.desc b.ker.i b.quot.i
  hom_inv := by rw [bip.lift_desc]; exact b.total
  inv_hom := by apply bip.ext_in <;> apply bip.ext_out <;> simp

theorem zero_corner (h : b.ker.IsSub f) : b.ker.i ≫ₐ f ≫ₐ b.quot.p = 0 := by
  rw [raₐ% h.eq, i_p, seq_zero]

variable {b}

theorem IsKernel.quot (h : b.IsKernel f) : b.quot.e ≫ₐ f = f := by
  calc
    _ = (b.ker.e + b.quot.e) ≫ₐ f := by rw [add_seq, h.zero, zero_add]
    _ = f := by rw [total, aid_seq]

theorem IsKernel.inner (h : b.IsKernel f) : ∃ g, f ≫ₐ g ≫ₐ f = f := by
  obtain ⟨g, hg⟩ := h.split
  exact ⟨g, by rw [raₐ% hg, h.quot]⟩

theorem IsKernel.quot_zero (h : b.IsKernel f) (hg : g ≫ₐ f = 0) :
    b.quot.read g = 0 := by
  obtain ⟨u, hu⟩ := h.split
  rw [Corner.read, ← b.quot.e_p, ← hu, seq_assoc, raₐ% hg, zero_seq, seq_zero]

theorem IsKernel.ker_zero (h : b.IsKernel f) : b.ker.read f = 0 := by
  rw [Corner.read, ← b.ker.i_e_seq, raₐ% h.zero, zero_seq, seq_zero]

/-- For a block triangular operator, the diagonal factors through the operator,
provided that its first block has an inner inverse. -/
theorem diagonal_factors (h : b.ker.IsSub f)
    (h' : ∃ u, b.ker.read f ≫ₐ u ≫ₐ b.ker.read f = b.ker.read f) :
    ∃ (v : Mor (bip b.K b.Q) X) (w : Mor X (bip b.K b.Q)),
      bip.map (b.ker.read f) (b.quot.read f) = v ≫ₐ f ≫ₐ w := by
  obtain ⟨u, hu⟩ := h'
  let a := b.ker.read f
  let r := b.quot.i ≫ₐ f ≫ₐ b.ker.p
  have aa : b.ker.i ≫ₐ f ≫ₐ b.ker.p = a := rfl
  have br : b.quot.i ≫ₐ f ≫ₐ b.ker.p = r := rfl
  change a ≫ₐ u ≫ₐ a = a at hu
  refine ⟨bip.desc b.ker.i (b.quot.i - r ≫ₐ u ≫ₐ b.ker.i),
    bip.lift (b.ker.p ≫ₐ u ≫ₐ a) b.quot.p, ?_⟩
  apply bip.ext_in <;> apply bip.ext_out <;> simp [sub_seq]
  · rw [raₐ% aa, hu]
  · rw [raₐ% aa, hu, raₐ% br, sub_self]
  · rw [zero_corner _ h]
  · rw [zero_corner _ h, seq_zero, seq_zero, sub_zero]; rfl

end Fork

variable [SemTensor C] {Y : C} {c : Corner X Y} {f : Mor X X}

theorem Corner.IsSub.pad (h : c.IsSub f) (T) : (c.pad T).IsSub (f ▷ₐ T) := by
  unfold IsSub at *
  rw [pad_e, ← wr_seq, ← wr_seq, ← wr_seq, ← h]
