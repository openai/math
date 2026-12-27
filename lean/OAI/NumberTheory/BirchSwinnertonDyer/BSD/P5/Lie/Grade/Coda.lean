module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Cord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Edge

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
open CategoryTheory Module Common P4
open scoped _root_.Matrix

/-! ## Chern comparison and naturality for complex homomorphisms -/

/-- The uniqueness argument also appears in the proof of `see_eq` in
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/Edge.lean`. -/
private lemma ext_root {a b : ℤ} (h : ∀ (n : ℕ) [NeZero n],
    Complex.exp (2 * Real.pi * Complex.I / n) ^ a =
    Complex.exp (2 * Real.pi * Complex.I / n) ^ b) : a = b := by
  let n := (a-b).natAbs + 1
  have hd : (n : ℤ) ∣ a-b := by
    apply ((Complex.isPrimitiveRoot_exp n (NeZero.ne n)).zpow_eq_one_iff_dvd _).mp
    rw [zpow_sub₀ (Complex.exp_ne_zero _), h, div_self (zpow_ne_zero _ (Complex.exp_ne_zero _))]
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _))

lemma chain_chern (A : AV ℚ) (x y) :
    x ⬝ᵥ (chain A).val *ᵥ y = A.poincare.betti (A.toBetti x) (A.dual.toBetti y) := by
  apply ext_root
  intro n _
  rw [chain_exp,A.poincare.exp_betti]
  rfl

private lemma end_onBetti {G H : GS ℂ} [G.IsSmooth] [H.IsSmooth] (f : G ⟶ H) (x) (n : ℕ) :
    H.bettiEnd n (f.onBetti x) = f.app (algebraMap ℂ ℂ) (G.bettiEnd n x) := by
  change H.expOver ℂ (_ • f.lieOver ℂ _) = _
  rw [← map_smul]
  exact (f.app_exp _).symm

lemma betti_dual {A B : AV ℂ} (f : A.Hom B) (x y) :
    B.poincare.betti (f.onBetti x) y = A.poincare.betti x ((AV.dualHom f).onBetti y) := by
  apply ext_root
  intro n _
  rw [B.poincare.exp_betti,A.poincare.exp_betti,end_onBetti,end_onBetti]
  exact congrArg Units.val (AV.weil_adj f (A.n_bettiEnd n x) (B.dual.n_bettiEnd n y))

variable (A : AV ℚ)

lemma chain_bc (x y) :
    x ⬝ᵥ (chain A).val *ᵥ y = (A.bc (algebraMap ℚ ℂ)).poincare.betti (A.toBetti x)
      ((A.dualBC (algebraMap ℚ ℂ)).hom.onBetti (A.dual.toBetti y)) := by
  rw [chain_chern]
  apply ext_root
  intro n _
  rw [A.poincare.exp_betti,(A.bc _).poincare.exp_betti,end_onBetti]
  exact congrArg Units.val (A.weil_bc (i := algebraMap ℚ ℂ) (j := algebraMap ℂ ℂ)
    (A.n_bettiEnd n (A.toBetti x)) (A.dual.n_bettiEnd n (A.dual.toBetti y))).symm

lemma cord_bc (i j) :
    (cord A).matrix () (i,j) = (A.bc (algebraMap ℚ ℂ)).poincare.betti
      (A.toBetti (Pi.single j 1))
      ((A.dualBC (algebraMap ℚ ℂ)).hom.onBetti (A.dual.toBetti (Pi.single i 1))) := by
  rw [cord_entry, ← chain_bc]
  simp

/-! ## Tate comparison -/
open GS
variable (p : Nat.Primes)

lemma chain_weil (x y) :
    A.weilT p (A.dual.tpCof p y) (A.tpCof p x) =
      (x ⬝ᵥ (chain A).val *ᵥ y) • (Gm ℚ).tpCof p Gm.cofGen := by
  refine Tate.ext fun n => Gm.unit.injective ?_
  have h : Gm.unit ((Gm ℚ).tpCof p Gm.cofGen n) = bettiRootUnit (p.val ^ n) :=
    Units.ext (Gm.endpoint_cofGen _)
  rw [Tate.zsmul_apply,Gm.unit_zsmul,h,chain_mod,A.unit_weilT]
  rfl

private lemma tp_single (i) :
    A.tateCofEquiv p (Pi.single i 1) = A.tpCof p (Pi.single i 1) := by
  rw [← GS.tateCofEquiv_int]
  congr 1
  ext
  simp [Pi.single_apply]

lemma cord_weil (i j) :
    A.weilT p (A.dual.tateCofEquiv p (Pi.single i 1)) (A.tateCofEquiv p (Pi.single j 1)) =
      (cord A).matrix () (i,j) • (Gm ℚ).tateCofEquiv p (fun k => Gm.cofGen k) := by
  rw [tp_single,tp_single,chain_weil,cord_entry,(Gm ℚ).tateCofEquiv_int]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
