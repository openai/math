module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Generate
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Rich perturbations

A sufficient condition on tails above the base axes: positive
increments after slight thickening are rich.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

/-- Positive increments after any thickening are rich. -/
def Fills (k : Kinds) (s t : Finset ℕ) : Prop :=
  ∀ ⦃P⦄, k.Valid t true P → 0 ≤ P → ∀ x : ℝ, 0 < x → Rich k s t (P + x • HMat.diagId t)

/-- Real width space. -/
def widths (k : Kinds) (t : Finset ℕ) : Submodule ℝ (HMat ℕ) where
  carrier := {A | k.Valid t true A}
  zero_mem' := Kinds.Valid.zero
  add_mem' := Kinds.Valid.add
  smul_mem' x _ h := Kinds.Valid.real_smul h x

variable {k : Kinds} {s t : Finset ℕ} {A : HMat ℕ}

theorem mem_widths : A ∈ widths k t ↔ k.Valid t true A := Iff.rfl

theorem diag_mem (k : Kinds) (t) : HMat.diagId t ∈ widths k t := Kinds.Valid.diagId

theorem dominates (h : k.Valid t true A) {x : ℝ} (hx : ‖A‖ < x) :
    0 ≤ x • HMat.diagId t - A :=
  sub_nonneg.mpr (h.on.le_norm_smul_diagId.trans
    (smul_le_smul_of_nonneg_right hx.le (HMat.diagId_nonneg t)))


theorem Fills.dominates (f : Fills k s t) (h : k.Valid t true A)
    {x : ℝ} (hx : ‖A‖ < x) : Rich k s t (x • HMat.diagId t - A) := by
  obtain ⟨y,hy,hx⟩ := exists_between hx
  have z := f ((Kinds.Valid.diagId.real_smul y).sub h)
    (Post.dominates h hy) _ (sub_pos.mpr hx)
  rwa [sub_smul, add_comm, ← add_sub_assoc, sub_add_cancel] at z

end OAI.NumberTheory.BSD.RADCOM.C05.Post
