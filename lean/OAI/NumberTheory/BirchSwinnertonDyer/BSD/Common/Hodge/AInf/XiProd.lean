module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Frequency

/-!
# Product of intervening legs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf

variable (p : Nat.Primes)

/-- Product of intervening leg equations, on a half-open interval of frequency indices. -/
def xiProd (i j : ℤ) : AInf p := ∏ k ∈ Finset.Ico i j, xi p k

@[simp] lemma xiProd_self (i : ℤ) : xiProd p i i = 1 := by simp [xiProd]

@[simp] lemma xiProd_one (i : ℤ) : xiProd p i (i + 1) = xi p i := by
  have : Finset.Ico i (i + 1) = {i} := by
    ext a; rw [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [xiProd, this, Finset.prod_singleton]

variable {i j k : ℤ}

lemma xiProd_mul (h : i ≤ j) (h' : j ≤ k) : xiProd p i j * xiProd p j k = xiProd p i k := by
  unfold xiProd
  rw [← Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive ..),
    Finset.Ico_union_Ico_eq_Ico h h']

lemma d_mul_xiProd (h : i ≤ j) : d p i * xiProd p i j = d p j := by
  induction j, h using Int.leInduction with
  | base => rw [xiProd_self, mul_one]
  | succ j h ih =>
    rw [← xiProd_mul p h (by omega), ← mul_assoc, ih, xiProd_one, d_mul_xi]

lemma d_dvd_d (h : i ≤ j) : d p i ∣ d p j :=
  ⟨_, (d_mul_xiProd p h).symm⟩

lemma xi_dvd_xiProd (h : i ≤ k) (h' : k < j) : xi p k ∣ xiProd p i j :=
  Finset.dvd_prod_of_mem _ (Finset.mem_Ico.mpr ⟨h,h'⟩)

lemma xi_dvd_d_of_lt (h : i < j) : xi p i ∣ d p j := by
  rw [← d_mul_xiProd p h.le]
  exact dvd_mul_of_dvd_right (xi_dvd_xiProd p le_rfl h) _

lemma phi_zpow_xiProd (n i j : ℤ) :
    (phi ^ n) (xiProd p i j) = xiProd p (i+n) (j+n) := by
  unfold xiProd
  rw [map_prod]
  refine Finset.prod_bij' (fun k _ => k+n) (fun k _ => k-n) ?_ ?_
    (fun _ _ => add_sub_cancel_right ..) (fun _ _ => sub_add_cancel ..)
    (fun _ _ => phi_zpow_xi ..)
  all_goals simp only [Finset.mem_Ico]; omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf
