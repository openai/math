module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.PowX
public import OAI.NumberTheory.BSD.RADCOM.KB
public import OAI.NumberTheory.BSD.RADCOM.EC.USize

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter

abbrev Curve.world (E : Curve) := E.powX KB color

/-- A sequence of raw sections. -/
abbrev LitMult (E : Curve) := ℕ → E.world.Fn

namespace LitMult

/-- A nonnegative rational exponent times D², eventually; rounded
nonnegative to a multiple of 8. -/
def k (r : ℚ) := usize r

variable {r s : ℚ}

@[simp] lemma k_zero (D) : k 0 D = 0 := by
  exact usize_of_nonpos (by simp) D

lemma even_k (r) (D) : Even (k r D) := usize_even _ _

lemma eventually_k_real (hr : 0 ≤ r) :
    ∀ᶠ D in divFilter, (k r D : ℝ) = r * D ^ 2 :=
  eventually_usize (by exact_mod_cast hr) ⟨_,rfl⟩

lemma eventually_k (hr : 0 ≤ r) :
    ∀ᶠ D in divFilter, (k r D : ℚ) = r * D ^ 2 :=
  (eventually_k_real hr).mono fun _ h => by exact_mod_cast h

lemma eventually_k_nat (n : ℕ) :
    ∀ᶠ D in divFilter, k n D = n * D ^ 2 :=
  (eventually_k (Nat.cast_nonneg n)).mono fun _ h => by exact_mod_cast h

lemma eventually_k_one :
    ∀ᶠ D in divFilter, k 1 D = D ^ 2 := by
  simpa using eventually_k_nat 1

lemma eventually_k_pos (hr : 0 < r) :
    ∀ᶠ D in divFilter, 0 < k r D :=
  (tendsto_usize_atTop (by exact_mod_cast hr)).eventually <| eventually_gt_atTop 0

lemma eventually_k_add (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∀ᶠ D in divFilter, k (r+s) D = k r D + k s D := by
  filter_upwards [eventually_k hr, eventually_k hs,
    eventually_k (add_nonneg hr hs)] with D h1 h2 h3
  rw [add_mul, ← h1, ← h2] at h3
  exact_mod_cast h3

lemma eventually_k_mul (hr : 0 ≤ r) (n : ℕ) :
    ∀ᶠ D in divFilter, k (r*n) D = k r D * n := by
  filter_upwards [eventually_k hr, eventually_k (mul_nonneg hr (Nat.cast_nonneg n))] with D h1 h2
  rw [mul_right_comm, ← h1] at h2
  exact_mod_cast h2

lemma eventually_dvd_k (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ D in divFilter, n ∣ k r D := by
  filter_upwards [eventually_k_mul (div_nonneg hr (Nat.cast_nonneg n)) n] with D h
  rw [div_mul_cancel₀ _ (by positivity)] at h
  rw [h]
  exact dvd_mul_left ..

lemma eventually_k_smul {G : Type*} [AddCommMonoid G] [Module ℚ G] (hr : 0 ≤ r) (x : G) :
    ∀ᶠ D in divFilter, k r D • x = D^2 • r • x := by
  filter_upwards [eventually_k hr] with D h
  rw [← Nat.cast_smul_eq_nsmul ℚ, h,
    mul_comm, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

variable {E : Curve}

/-- A fixed function raised to varying high powers. -/
def bake (f : E.world.Fn) (r : ℚ) : LitMult E := fun D => f ^ k r D

lemma bake_apply (f : E.world.Fn) (r D) : bake f r D = f ^ k r D := rfl

@[simp] lemma bake_one (r) : bake (1 : E.world.Fn) r = 1 :=
  funext fun _ => one_pow _

@[simp] lemma bake_zero_exp (f : E.world.Fn) : bake f 0 = 1 :=
  funext fun D => by rw [bake_apply, k_zero, pow_zero]; rfl

lemma bake_mul (f g : E.world.Fn) (r) : bake (f * g) r = bake f r * bake g r :=
  funext fun _ => mul_pow ..

lemma bake_pow (f : E.world.Fn) (n : ℕ) (r) : bake (f ^ n) r = bake f r ^ n :=
  funext fun _ => pow_right_comm ..

lemma bake_add_exp (hr : 0 ≤ r) (hs : 0 ≤ s) (f : E.world.Fn) :
    bake f (r+s) =ᶠ[divFilter] bake f r * bake f s := by
  filter_upwards [eventually_k_add hr hs] with D h
  rw [bake_apply, h, pow_add]; rfl

lemma bake_mul_exp (hr : 0 ≤ r) (n : ℕ) (f : E.world.Fn) :
    bake f (r*n) =ᶠ[divFilter] bake f r ^ n := by
  filter_upwards [eventually_k_mul hr n] with D h
  rw [bake_apply, h, pow_mul]; rfl

end LitMult
end OAI.NumberTheory.BSD.RADCOM
