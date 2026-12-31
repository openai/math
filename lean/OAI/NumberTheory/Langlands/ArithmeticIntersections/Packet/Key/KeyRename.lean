module

public import Mathlib.Algebra.Group.Action.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Names
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Prod

/-!
# Renaming keys
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Key

variable (g h : Sym) (k : Key)

def rename : Key ≃+ Key :=
  (Finsupp.domCongr (MulAction.toPerm g)).prodCongr (.refl _)

@[simp] theorem rename_fst_apply (w : Wire) : (rename g k).1 w = k.1 (g⁻¹ • w) := rfl
@[simp] theorem rename_snd : (rename g k).2 = k.2 := rfl

theorem rename_fst_smul (w : Wire) : (rename g k).1 (g • w) = k.1 w := by
  rw [rename_fst_apply, inv_smul_smul]

@[simp] theorem rename_one : rename 1 k = k := by
  exact Prod.ext (Finsupp.ext (fun _ => rfl)) rfl

theorem rename_mul : rename (g * h) k = rename g (rename h k) := by
  refine Prod.ext ?_ rfl
  ext w
  simp only [rename_fst_apply, mul_inv_rev, mul_smul]

@[simp] theorem rename_symm : (rename g).symm = rename g⁻¹ := by
  apply AddEquiv.ext
  intro _
  apply (rename g).injective
  rw [AddEquiv.apply_symm_apply, ← rename_mul, mul_inv_cancel, rename_one]

theorem rename_of_mem (h : ∀ w ∈ k.1.support, g • w = w) : rename g k = k := by
  refine Prod.ext ?_ rfl
  ext w
  rw [rename_fst_apply]
  by_cases hw : g • w = w
  · rw [show g⁻¹ • w = w from (inv_smul_eq_iff.mpr hw.symm)]
  rw [Finsupp.notMem_support_iff.mp (mt (h w) hw)]
  apply Finsupp.notMem_support_iff.mp
  refine mt (h _) ?_
  simpa [eq_inv_smul_iff]

end Key

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
