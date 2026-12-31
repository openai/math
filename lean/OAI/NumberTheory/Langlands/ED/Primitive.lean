module

public import OAI.NumberTheory.Langlands.ED.TowerLimit
public import OAI.NumberTheory.Langlands.ED.Torsion

/-!
# Primitive torsion systems

A linear map from the Gaussian rationals to a Gaussian module with kernel
the integers, constructed via compatible systems of primitive elements.
It suffices that multiplication by each prime be surjective with nonzero kernel.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Primitive
variable {R M : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M]

def Primitive (d : R) (x : M) : Prop := ∀ a : R, a • x = 0 ↔ d ∣ a

def CanLift (p : R) (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∀ d : R, d ≠ 0 → ∀ x : M, Primitive d x →
    ∃ y : M, p • y = x ∧ Primitive (d*p) y

lemma dvd_of_kill {p d : R} (hp : Prime p) {z : M}
    (hz : z ≠ 0) (hpz : p • z = 0) (hdz : d • z = 0) : p ∣ d := by
  by_contra he
  obtain ⟨a, b, h⟩ := hp.irreducible.coprime_iff_not_dvd.mpr he
  apply hz
  rw [← one_smul R z, ← h, add_smul, mul_smul, mul_smul, hpz, hdz]
  simp

lemma prime {p : R} (hp : Prime p)
    (surj : Function.Surjective (fun x : M => p • x))
    (ker : ∃ x : M, x ≠ 0 ∧ p • x = 0) : CanLift p M := by
  intro d hd x hx
  obtain ⟨y, rfl, ne⟩ : ∃ y, p • y = x ∧ d • y ≠ 0 := by
    obtain ⟨y, rfl⟩ := surj x
    by_cases hz : d • y = 0
    · obtain ⟨z, hz0, hpz⟩ := ker
      refine ⟨y+z, by simp [hpz], ?_⟩
      rw [smul_add, hz, zero_add]
      intro hdz
      obtain ⟨t, rfl⟩ := dvd_of_kill hp hz0 hpz hdz
      rw [mul_comm, mul_smul] at hz
      obtain ⟨w, hw⟩ := (hx t).mp hz
      rw [mul_comm p t, mul_assoc] at hw
      have ht : t ≠ 0 := right_ne_zero_of_mul hd
      exact hp.not_isUnit (IsUnit.of_mul_eq_one w (mul_left_cancel₀ ht (by rwa [mul_one, eq_comm])))
    · exact ⟨y, rfl, hz⟩
  have he := (hx d).mpr (dvd_refl _)
  refine ⟨y, rfl, fun a => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨t, rfl⟩ := (hx a).mp (by rw [smul_comm, h, smul_zero])
    rw [mul_dvd_mul_iff_left hd]
    apply dvd_of_kill hp ne
    · rw [smul_comm, he]
    · rwa [smul_comm, ← mul_smul]
  · rintro ⟨b, rfl⟩
    rw [mul_comm _ b, mul_smul, mul_smul, he, smul_zero]

lemma of_all (h : ∀ p : R, Prime p → CanLift p M) (a : R) :
    a ≠ 0 → CanLift a M := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ a ha =>
    intro _ d hd x hx
    obtain ⟨u, rfl⟩ := ha
    refine ⟨(u⁻¹ : Rˣ).val • x, by rw [← mul_smul, Units.mul_inv, one_smul], fun b => ?_⟩
    rw [smul_comm, u⁻¹.isUnit.smul_eq_zero, hx]
    simp
  | h₃ a p ha hp ia =>
    intro _ d hd x hx
    obtain ⟨y, rfl, hy⟩ := h p hp d hd x hx
    obtain ⟨z, rfl, hz⟩ := ia ha _ (mul_ne_zero hd hp.ne_zero) y hy
    exact ⟨z, mul_smul .., by rwa [← mul_assoc]⟩

def fac (i : ℕ) : Level := ⟨i.factorial, Nat.factorial_pos _⟩

lemma fac_mono : Monotone fac := fun _ _ h => Nat.factorial_dvd_factorial h

lemma le_fac (n : Level) : n ≤ fac n.val := Nat.dvd_factorial n.pos le_rfl

variable [CharZero R]

def cut (R : Type) [CommRing R] [Module R M] (n m : Level) (x : M) :=
  ((m.val / n.val : ℕ) : R) • x

omit [IsDomain R] [IsPrincipalIdealRing R] [CharZero R] in
lemma cut_cut {n m k : Level} (h : n ≤ m) (h' : m ≤ k) (x : M) :
    cut R n m (cut R m k x) = cut R n k x := by
  unfold cut
  rw [← mul_smul, ← Nat.cast_mul, Level.div_mul_div h h']

lemma compatible (h : ∀ p : R, Prime p → CanLift p M) :
    ∃ x : Level → M, (∀ {n m}, n ≤ m → cut R n m (x m) = x n) ∧
      ∀ n, Primitive (n.val : R) (x n) := by
  let T (i : ℕ) := {x : M // Primitive ((fac i).val : R) x}
  have step (i) (x : T i) : ∃ y : T (i+1), cut R (fac i) (fac (i+1)) y.val = x.val := by
    have hi := fac_mono (Nat.le_succ i)
    obtain ⟨y, e, hy⟩ := of_all h (((fac (i+1)).val / (fac i).val : ℕ) : R)
      (by exact_mod_cast (Level.div_pos hi).ne') _ (by simp [Level.val_ne_zero]) x.val x.property
    rw [← Nat.cast_mul, Level.mul_div hi] at hy
    exact ⟨⟨y, hy⟩, e⟩
  choose g hg using step
  have hz : Primitive ((fac 0).val : R) (0 : M) := fun a => by simp [fac]
  let y (i) : T i := Nat.rec (motive := T) ⟨0, hz⟩ g i
  have eq (i j) (h : i ≤ j) : cut R (fac i) (fac j) (y j).val = (y i).val := by
    induction j, h using Nat.le_induction with
    | base => simp [cut, Nat.div_self (fac i).pos]
    | succ j h ih =>
      rw [← cut_cut (fac_mono h) (fac_mono (Nat.le_succ j)),
        show (y (j+1)) = g j (y j) from rfl, hg, ih]
  refine ⟨fun n => cut R n (fac n.val) (y n.val).val, ?_, ?_⟩
  · intro n m h
    have he := Nat.le_of_dvd m.pos h
    rw [cut_cut h (le_fac m), ← cut_cut (le_fac n) (fac_mono he), eq _ _ he]
  · intro n a
    let b := (((fac n.val).val / n.val : ℕ) : R)
    have hb : b ≠ 0 := by unfold b; exact_mod_cast (Level.div_pos (le_fac n)).ne'
    have he : n.val * b = ((fac n.val).val : R) := by
      rw [← Nat.cast_mul, Level.mul_div (le_fac n)]
    change a • b • (y _).val = 0 ↔ _
    rw [← mul_smul, (y n.val).property, ← he, mul_dvd_mul_iff_right hb]

open Torsion

variable {N : Type} [AddCommGroup N] [Module GaussianInt N]

public theorem periods
    (surj : ∀ p : GaussianInt, Prime p → Function.Surjective (fun x : N => p • x))
    (ker : ∀ p : GaussianInt, Prime p → ∃ x : N, x ≠ 0 ∧ p • x = 0) :
    ∃ f : P →ₗ[GaussianInt] N, ∀ t, f t = 0 ↔ Period t := by
  obtain ⟨x, hx, h⟩ := compatible (fun p hp => prime hp (surj p hp) (ker p hp))
  obtain ⟨f, hf⟩ := GaussRat.exists_lift x hx
  refine ⟨f, fun t => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨m, hm, a, ha⟩ := GaussRat.clear t
    let n : Level := ⟨m, hm⟩
    have mn : (m : P) ≠ 0 := by exact_mod_cast hm.ne'
    have hg : t = a • (n.val : P)⁻¹ := by
      change t = GaussRat.ofInt a * (m:P)⁻¹
      rw [ha, mul_comm _ t, mul_assoc, mul_inv_cancel₀ mn, mul_one]
    rw [hg, map_smul, hf, h] at he
    obtain ⟨b, rfl⟩ := he
    rw [map_mul, map_natCast] at ha
    exact ⟨b, mul_left_cancel₀ mn ha⟩
  · rintro ⟨z, rfl⟩
    have : GaussRat.ofInt z = z • ((1:Level).val : P)⁻¹ := by simp [GaussRat.smul_def]
    rw [this, map_smul, hf, h]
    simp

public lemma infinite_range (f : P →ₗ[GaussianInt] N) (h : ∀ t, f t = 0 ↔ Period t) :
    (Set.range f).Infinite := by
  intro hf
  have : Finite f.range := Set.finite_coe_iff.mpr hf
  let := Fintype.ofFinite f.range
  have he (t : P) : f t = 0 := by
    let n := Fintype.card f.range
    have hn : (n : P) ≠ 0 := by unfold n; exact_mod_cast Fintype.card_pos.ne'
    have eq := card_nsmul_eq_zero (x := f.rangeRestrict (t / n))
    change n • _ = _ at eq
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn] at eq
    exact congrArg Subtype.val eq
  let q : ℚ := 1/2
  obtain ⟨z, hz⟩ := (h q).mp (he q)
  have hq : (z.re : ℚ) = q := by simpa using congrArg QuadraticAlgebra.re hz
  have hz' : z.re * 2 = 1 := by exact_mod_cast (eq_div_iff (by norm_num)).mp hq
  omega

end OAI.NumberTheory.Langlands.ED.Primitive
