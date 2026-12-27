module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MIso.MIsoMore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRules
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsOps

/-!
# Pure frames and Tate twists
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open BSD.Common BSD.Common.Hodge Disk
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : LocalRep p ι} {Y : LocalRep p κ}
  {B B' : MIso ι ι (Mer p)} {C : MIso κ κ (Mer p)}
  {i j : ℤ}

lemma DRWeights.isFrame_pure {k : ℤ} (h : X.DRWeights k k) (j : ℤ) :
    X.IsFrame j (MIso.scalar ι (Mer.dUnit p j ^ (-k))) := by
  obtain ⟨B,hB⟩ := h.isDR.exists_isFrame j
  apply hB.of_sameLattice
  refine MIso.Descends.of_injective (Mer.of_injective p) ?_ ?_
  · rw [MIso.val_mul, MIso.val_symm, MIso.val_scalar, Matrix.mul_smul, Matrix.mul_one]
    exact hB.lower h
  · rw [MIso.inv_mul, MIso.inv_symm, MIso.inv_scalar, Matrix.smul_mul, Matrix.one_mul,
      zpow_neg, inv_inv]
    exact hB.upper h

variable (p ι j) in
lemma IsFrame.tate :
    (MatRep.tate p ι).IsFrame j (MIso.scalar ι (Mer.dUnit p j)⁻¹) := by
  simpa only [zpow_neg, zpow_one] using (DRWeights.tate p ι).isFrame_pure j

lemma IsFrame.submatrix (h : X.IsFrame j B) (hY : Y.IsDR)
    (e : κ ≃ ι)
    (ha : ∀ g, Y.act g = (X.act g).submatrix e e) :
    Y.IsFrame j (B.submatrix e e) := by
  obtain ⟨C,hC⟩ := hY.exists_isFrame j
  have hP : X.IsEquivariant Y (MIso.perm ℤ_[p] e).val := fun g => by
    rw [MIso.val_perm_mul, ha, MIso.val_perm]
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]
  have hQ : Y.IsEquivariant X (MIso.perm ℤ_[p] e).inv := fun g => by
    rw [MIso.mul_inv_perm, ha, MIso.inv_perm]
    rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]
  apply hC.of_sameLattice
  unfold MIso.SameLattice
  rw [MIso.submatrix_eq, ← MIso.mul_assoc, ← MIso.mul_assoc]
  apply MIso.Descends.mul
  · apply MIso.Descends.of_injective (Mer.of_injective p)
    · have t := hP.descends h hC
      rw [← MIso.val_map, MIso.map_perm] at t
      exact t
    · have t := hQ.descends hC h
      rw [← MIso.inv_map, MIso.map_perm, Matrix.mul_assoc] at t
      exact t
  · exact MIso.Descends.symm ⟨_, MIso.map_perm ..⟩

lemma IsFrame.tateTwist (h : X.IsFrame j B) :
    X.tateTwist.IsFrame j (MIso.scalar ι (Mer.dUnit p j)⁻¹ * B) := by
  let e : ι ≃ ι × Unit := (Equiv.prodPUnit ι).symm
  have ha (g : Gp p) :
      X.tateTwist.act g = ((X.tensor (MatRep.tate p Unit)).act g).submatrix e e := by
    ext i k
    rw [tateTwist_act, tensor_act, tate_act]
    change _ * X.act g i k = X.act g i k * (_ * (1 : Matrix Unit Unit ℤ_[p]) () ())
    rw [Matrix.one_apply_eq, mul_one, mul_comm]
  have hb (u : (Mer p)ˣ) :
      (B.tensor (MIso.scalar Unit u)).submatrix e e = MIso.scalar ι u * B := by
    apply MIso.ext
    rw [MIso.val_submatrix, MIso.val_tensor, MIso.val_scalar, MIso.val_mul, MIso.val_scalar,
      Matrix.smul_mul, Matrix.one_mul]
    ext i k
    change B.val i k * ((u : Mer p) * (1 : Matrix Unit Unit (Mer p)) () ()) =
      (u : Mer p) * B.val i k
    rw [Matrix.one_apply_eq, mul_one, mul_comm]
  rw [← hb]
  exact (h.tensor (.tate ..)).submatrix h.isDR.tateTwist e ha

lemma IsFrame.cartier (h : X.IsFrame j B) :
    X.cartier.IsFrame j (MIso.scalar ι (Mer.dUnit p j)⁻¹ * B.dual) := h.dual.tateTwist

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
