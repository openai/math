module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Space.Blocks

/-!
# Restrict the operators to a joint generalized eigenspace
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

open scoped IsMulCommutative

namespace Space.Spec

variable {S : Space n} (a : S.Spec)

lemma stable (f : S.ring) : Set.MapsTo (f.val) (S.slot a) (S.slot a) := by
  intro x hx
  refine (Submodule.mem_iInf _).mpr fun i =>
    Module.End.mapsTo_maxGenEigenspace_of_comm ?_ _ (S.slot_le a i hx)
  exact congrArg Subtype.val (mul_comm (S.F (e i)) f)

def restrict : S.ring →ₐ[ℂ] Module.End ℂ (S.slot a) where
  toFun f := f.val.restrict (a.stable f)
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl
  map_zero' := by ext; rfl
  map_add' := by intros; ext; rfl
  commutes' := by intros; ext; rfl

def act (k : Lag n) := a.restrict (S.F k)

lemma act_val (k : Lag n) (x : S.slot a) :
    (a.act k x : S.V) = S.step k x := rfl

lemma act_zero : a.act 0 = 1 := by
  ext; rw [act_val, step_zero]; rfl

lemma act_add (k l) : a.act (k + l) = a.act k * a.act l := by
  ext; rw [act_val, step_add]; rfl

lemma act_nsmul (k) (h : ℕ) : a.act (h • k) = a.act k ^ h := by
  induction h with
  | zero => rw [zero_smul, act_zero, pow_zero]
  | succ h ih => rw [succ_nsmul, act_add, ih, pow_succ]

lemma primary (i : Fin n) :
    (a.act (e i) - algebraMap ℂ _ (a i)) ^ Module.finrank ℂ S.V = 0 := by
  unfold act
  rw [← AlgHom.commutes a.restrict, ← map_sub, ← map_pow]
  ext x
  have hx := S.slot_le a i x.property
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.genEigenspace_nat, LinearMap.mem_ker, ← Algebra.algebraMap_eq_smul_one] at hx
  exact hx

def chi (k : Lag n) : ℂ := ∏ i, a i ^ k i

lemma chi_ne (k) : a.chi k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (a.ne i)

lemma chi_zero : a.chi 0 = 1 := by simp [chi]

lemma chi_add (k l) : a.chi (k + l) = a.chi k * a.chi l := by
  simp [chi, zpow_add₀ (a.ne _), Finset.prod_mul_distrib]

lemma chi_e (i : Fin n) : a.chi (e i) = a i := by
  unfold chi e
  rw [Finset.prod_eq_single i]
  · simp
  · intros; simp [Pi.single_eq_of_ne, *]
  simp

/-- Unipotent part. -/
def U (k) := (a.chi k)⁻¹ • a.act k

lemma U_nsmul (k) (h : ℕ) :
    (a.chi k)⁻¹ ^ h • a.act (h • k) = a.U k ^ h := by
  rw [U, smul_pow, act_nsmul]

lemma step_U (k) (h : ℕ) (x : S.slot a) :
    (a.chi k)⁻¹ ^ h • S.step (h • k) x = ((a.U k ^ h) x : S.V) := by
  rw [← U_nsmul]
  rfl

end Space.Spec

def Space.Degree (S : Space n) (d : ℕ) : Prop :=
  ∀ (a : S.Spec) (k), (a.U k - 1) ^ (d+1) = 0

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
