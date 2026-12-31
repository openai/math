module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Group

/-! Basic identities in the Frobenius coset. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open Equiv

variable {E G H : Type} [Group G] [Group H]
variable (θ : Perm E) (x : E → G)

@[simp] lemma travel_zero (σ : E) : travel θ x 0 σ = 1 := by simp [travel]

@[simp] lemma travel_one (σ : E) : travel θ x 1 σ = x σ := by simp [travel, skew]

private lemma sk (σ g) : skew θ x (σ, g) = (θ σ, x σ * g) := rfl
private lemma sk_inv (σ g) :
    (skew θ x)⁻¹ (σ, g) = (θ⁻¹ σ, (x (θ⁻¹ σ))⁻¹ * g) := rfl

private lemma travel_def (k : ℤ) (σ : E) (g : G) :
    (skew θ x ^ k) (σ, g) = ((θ ^ k) σ, travel θ x k σ * g) := by
  induction k using Int.induction_on generalizing g with
  | zero => simp
  | succ k ih =>
    rw [travel]
    rw [show (k : ℤ) + 1 = 1 + k from add_comm _ _]
    simp only [zpow_add, zpow_one, Perm.mul_apply, ih, sk, mul_one, mul_assoc]
  | pred k ih =>
    rw [travel]
    rw [show -(k : ℤ) - 1 = -1 + -k by omega]
    simp only [zpow_add, zpow_neg_one, Perm.mul_apply, ih, sk_inv, mul_one, mul_assoc]

lemma travel_add (k l : ℤ) (σ : E) :
    travel θ x (k + l) σ = travel θ x k ((θ ^ l) σ) * travel θ x l σ := by
  rw [travel, zpow_add, Perm.mul_apply, travel_def, travel_def, mul_one]

lemma travel_step (k : ℤ) (σ : E) :
    travel θ x (1 + k) σ = x ((θ ^ k) σ) * travel θ x k σ := by
  rw [travel_add, travel_one]

private lemma step_induction {P : ℤ → Prop} (zero : P 0)
    (step : ∀ k, P (1 + k) ↔ P k) (k : ℤ) : P k := by
  induction k using Int.induction_on with
  | zero => exact zero
  | succ _ ih => rwa [add_comm, step]
  | pred n ih => rwa [← step, show 1 + (-(n : ℤ) - 1) = -n by omega]

lemma map_travel (f : G →* H) (k : ℤ) (σ : E) :
    f (travel θ x k σ) = travel θ (fun i => f (x i)) k σ := by
  induction k using step_induction with
  | zero => simp
  | step k =>
    rw [travel_step, travel_step, map_mul, mul_right_inj]

lemma travel_twist (g : E → G) (k : ℤ) (σ : E) :
    travel θ (twist θ g x) k σ =
      g ((θ ^ k) σ) * travel θ x k σ * (g σ)⁻¹ := by
  induction k using step_induction with
  | zero => simp
  | step k =>
    rw [travel_step, travel_step, zpow_add, zpow_one, Perm.mul_apply]
    let t := (θ ^ k) σ
    have h : twist θ g x t * g t = g (θ t) * x t :=
      inv_mul_cancel_right _ _
    rw [← mul_assoc (g (θ t)), ← h]
    simp only [t, mul_assoc, mul_right_inj]

lemma pow_period (σ : E) :
    (θ ^ Function.minimalPeriod θ σ) σ = σ := by
  exact Function.iterate_minimalPeriod

lemma zpow_period (σ : E) :
    (θ ^ (Function.minimalPeriod θ σ : ℤ)) σ = σ := by
  rw [zpow_natCast, pow_period]

lemma zpow_period_mul (σ : E) (k : ℤ) :
    (θ ^ (k * Function.minimalPeriod θ σ : ℤ)) σ = σ := by
  induction k using step_induction with
  | zero => simp
  | step k =>
    rw [add_comm, add_mul, one_mul, zpow_add, Perm.mul_apply, zpow_period]

lemma travel_period_mul (σ : E) (k : ℤ) :
    travel θ x (k * Function.minimalPeriod θ σ) σ = around θ x σ ^ k := by
  induction k using step_induction with
  | zero => simp
  | step k =>
    rw [add_mul, one_mul, travel_add, zpow_period_mul, zpow_add, zpow_one]
    exact mul_right_inj _

lemma around_twist (g : E → G) (σ : E) :
    around θ (twist θ g x) σ = g σ * around θ x σ * (g σ)⁻¹ := by
  rw [around, travel_twist, zpow_period, around]

lemma map_around (f : G →* H) (σ : E) :
    f (around θ x σ) = around θ (fun i => f (x i)) σ :=
  map_travel ..

section BaseChange

variable {n : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (f : R →+* S) (g : S →+* T)

lemma mapD_def (y : D n E R) (i : E) :
    mapD f y i = mapInvMat f (y i) := rfl

lemma mapInvMat_val (a : InvMat n R) :
    (mapInvMat f a).val = a.val.map f := rfl

lemma mapD_val (y : D n E R) (i : E) :
    (mapD f y i).val = (y i).val.map f := rfl

lemma mapD_inv_val (y : D n E R) (i : E) :
    ((mapD f y i)⁻¹).val = (((y i)⁻¹).val.map f) := rfl

lemma mapD_comp (y : D n E R) :
    mapD (g.comp f) y = mapD g (mapD f y) := rfl

lemma travel_mapD (y : D n E R) (k : ℤ) (σ : E) :
    travel θ (mapD f y) k σ = mapInvMat f (travel θ y k σ) :=
  (map_travel θ y (mapInvMat f) k σ).symm

lemma around_mapD (y : D n E R) (σ : E) :
    around θ (mapD f y) σ = mapInvMat f (around θ y σ) :=
  (map_around θ y (mapInvMat f) σ).symm

end BaseChange

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
