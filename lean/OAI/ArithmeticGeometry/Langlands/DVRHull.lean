module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Complete DVR helpers

At a principal maximal ideal (e.g. the kernel of θ in a period ring),
we want the completed local ring, a complete DVR, and its fraction field.
We abstract this elementary algebraic situation as `DVRHull` in order not
to tie users to a concrete implementation of adic completion.

Existence: `DVRHull.DVRHullExists`; mapping: `DVRHull.DVRHullMap`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

variable {R A k : Type} [CommRing R] [CommRing A] [Field k]
variable [Algebra R A] [Algebra R k]
variable {θ : A →ₐ[R] k} {t : A}

/-- A principal maximal ideal. -/
structure PrincipalPoint (θ : A →ₐ[R] k) (t : A) : Prop where
  surjective : Function.Surjective θ
  eq_zero_iff (a) : θ a = 0 ↔ t ∣ a

/-- Algebraic characterization of a complete DVR, given a residue map
and a uniformizer. We prove the properties we need rather than going
through `IsDiscreteValuationRing`. -/
structure CompleteDVR (θ : A →ₐ[R] k) (t : A) : Prop extends PrincipalPoint θ t where
  adic : IsAdicComplete (Ideal.span {t}) A
  pow_ne_zero (n : ℕ) : t ^ n ≠ 0

/-- The hull (completion at a principal maximal ideal) and its fraction field. -/
structure DVRHull (θ : A →ₐ[R] k) (t : A) where
  O : Type
  K : Type
  [ring : CommRing O]
  [field : Field K]
  [alg : Algebra R O]
  [algK : Algebra R K]
  [inc : Algebra O K]
  [tower : IsScalarTower R O K]
  [frac : IsFractionRing O K]
  ι : A →ₐ[R] O
  res : O →ₐ[R] k
  res_ι (a) : res (ι a) = θ a
  dvr : CompleteDVR res (ι t)
  base : PrincipalPoint θ t

attribute [instance] DVRHull.ring DVRHull.field DVRHull.alg DVRHull.algK DVRHull.inc DVRHull.tower
  DVRHull.frac

namespace PrincipalPoint

variable (h : PrincipalPoint θ t)
include h

theorem vanishes : θ t = 0 := (h.eq_zero_iff _).mpr dvd_rfl

theorem ker : RingHom.ker θ = Ideal.span {t} := by
  ext a
  rw [RingHom.mem_ker, h.eq_zero_iff, Ideal.mem_span_singleton]

theorem not_isUnit : ¬ IsUnit t :=
  fun hu => (hu.map θ).ne_zero h.vanishes

end PrincipalPoint

namespace CompleteDVR

variable (h : CompleteDVR θ t)
include h

theorem sep {x : A} (hx : ∀ n : ℕ, t ^ n ∣ x) : x = 0 := by
  refine h.adic.toIsHausdorff.haus _ fun n => ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact hx _

theorem sep_sub {x y : A} (hx : ∀ n : ℕ, t ^ n ∣ x - y) : x = y :=
  sub_eq_zero.mp (h.sep hx)

theorem prec {a : ℕ → A} (ha : ∀ {m n : ℕ}, m ≤ n → t ^ m ∣ a n - a m) :
    ∃ x : A, ∀ n, t ^ n ∣ x - a n := by
  have haul : ∀ {m n : ℕ}, m ≤ n → a m ≡ a n [SMOD (Ideal.span {t}) ^ m • (⊤ : Ideal A)] := by
    intro m n hmn
    symm
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact ha hmn
  obtain ⟨x, hx⟩ := h.adic.toIsPrecomplete.prec haul
  exact ⟨x, fun n => by
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] using (hx n).symm⟩

theorem ne_zero : t ≠ 0 := pow_one t ▸ h.pow_ne_zero 1

theorem isUnit {x : A} (hx : θ x ≠ 0) : IsUnit x := by
  obtain ⟨b, hb⟩ := h.surjective (θ x)⁻¹
  have := h.adic
  have hm : x * b - 1 ∈ Ideal.span {t} := by
    rw [← h.ker, RingHom.mem_ker, map_sub, map_mul, map_one, hb, mul_inv_cancel₀ hx, sub_self]
  have hu := Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot _ hm) 1
  rw [mul_one, sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem isUnit_iff {x : A} : IsUnit x ↔ θ x ≠ 0 :=
  ⟨fun h => (h.map θ).ne_zero, h.isUnit⟩

theorem factor {x : A} (hx : x ≠ 0) : ∃ (n : ℕ) (u : Aˣ), x = t ^ n * u := by
  classical
  have : ∃ n : ℕ, ¬ t ^ n ∣ x := not_forall.mp (fun e => hx (h.sep e))
  cases hfind : Nat.find this with
  | zero => exact ((Nat.find_spec this) (by rw [hfind, pow_zero]; exact one_dvd _)).elim
  | succ n =>
    obtain ⟨u, rfl⟩ : t ^ n ∣ x := not_not.mp (Nat.find_min this (by rw [hfind]; simp))
    have : IsUnit u := by
      apply h.isUnit
      intro hu
      apply Nat.find_spec this
      rw [hfind, pow_succ]
      exact mul_dvd_mul_left _ ((h.eq_zero_iff _).mp hu)
    exact ⟨n, this.unit, rfl⟩

theorem domain : IsDomain A := by
  have : Nontrivial A := ⟨t, 0, h.ne_zero⟩
  have : NoZeroDivisors A := ⟨fun {x y} hxy => by
    by_contra! hne
    obtain ⟨n, u, rfl⟩ := h.factor hne.1
    obtain ⟨m, v, rfl⟩ := h.factor hne.2
    rw [mul_mul_mul_comm, ← pow_add, (u.isUnit.mul v.isUnit).mul_left_eq_zero] at hxy
    exact h.pow_ne_zero _ hxy⟩
  exact NoZeroDivisors.to_isDomain _

theorem injective {B : Type} [CommRing B] [IsDomain B] (f : A →+* B) (ht : f t ≠ 0) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro a ha
  by_contra hn
  obtain ⟨n, u, rfl⟩ := h.factor hn
  rw [map_mul, map_pow, (u.isUnit.map f).mul_left_eq_zero] at ha
  exact (_root_.pow_ne_zero _ ht) ha

variable {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]

theorem map_ne_zero : algebraMap A K t ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr h.ne_zero

theorem clear (x : K) : ∃ (n : ℕ) (a : A), algebraMap A K a = algebraMap A K t ^ n * x := by
  have := h.domain
  obtain ⟨⟨a, b, hb⟩, e⟩ := IsLocalization.surj (nonZeroDivisors A) x
  change x * algebraMap A K b = algebraMap A K a at e
  obtain ⟨n, u, rfl⟩ := h.factor (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  refine ⟨n, a * ↑u⁻¹, ?_⟩
  rw [map_mul, ← e, mul_assoc, ← map_mul, mul_assoc, Units.mul_inv, mul_one, map_pow, mul_comm]

theorem factorK {x : K} (hx : x ≠ 0) :
    ∃ (n : ℤ) (u : Aˣ), x = algebraMap A K t ^ n * algebraMap A K u := by
  have ht : algebraMap A K t ≠ 0 := h.map_ne_zero
  obtain ⟨m, a, ha⟩ := h.clear x
  have hn : a ≠ 0 := fun e =>
    mul_ne_zero (_root_.pow_ne_zero m ht) hx (ha.symm.trans (by rw [e, map_zero]))
  obtain ⟨n, u, rfl⟩ := h.factor hn
  refine ⟨-(m : ℤ) + n, u, ?_⟩
  rw [map_mul, map_pow] at ha
  rw [zpow_add₀ ht, zpow_neg, zpow_natCast, zpow_natCast, mul_assoc, ha,
    inv_mul_cancel_left₀ (_root_.pow_ne_zero _ ht)]

end CompleteDVR

namespace PrincipalPoint

variable {B : Type} [CommRing B] [Algebra R B] {ψ : B →ₐ[R] k}
variable (h : PrincipalPoint θ t)
variable (i : A →ₐ[R] B) (hi : ∀ a, ψ (i a) = θ a) (hb : CompleteDVR ψ (i t))
include h hi hb

/-- Divisibility by powers after mapping is equivalent, assuming
compatible residue maps and uniformizers. -/
theorem pow_dvd_map (a : A) (n : ℕ) : i t ^ n ∣ i a ↔ t ^ n ∣ a := by
  refine ⟨?_, fun h => map_pow i t n ▸ map_dvd i h⟩
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    intro hd
    have : t ∣ a := by
      rw [← h.eq_zero_iff, ← hi, hb.eq_zero_iff]
      exact dvd_of_mul_right_dvd hd
    obtain ⟨x, rfl⟩ := this
    have := hb.domain
    rw [map_mul, mul_dvd_mul_iff_left hb.ne_zero] at hd
    exact mul_dvd_mul_left _ (ih x hd)

/-- Approximation modulo all powers. -/
theorem approx (x : B) (n : ℕ) : ∃ a, i t ^ n ∣ x - i a := by
  induction n generalizing x with
  | zero => exact ⟨0, by rw [pow_zero]; exact one_dvd _⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := h.surjective (ψ x)
    obtain ⟨y, hy⟩ : i t ∣ x - i a := by
      rw [← hb.eq_zero_iff, map_sub, hi, ha, sub_self]
    obtain ⟨b, hd⟩ := ih y
    refine ⟨a + t * b, ?_⟩
    rw [pow_succ', map_add, map_mul, ← sub_sub, hy, ← mul_sub]
    exact mul_dvd_mul_left _ hd

end PrincipalPoint

namespace DVRHull

variable (H : DVRHull θ t)

attribute [simp] res_ι

instance : IsDomain H.O := H.dvr.domain

theorem injective : Function.Injective (algebraMap H.O H.K) :=
  IsFractionRing.injective _ _

theorem pow_dvd_ι (a : A) (n : ℕ) : H.ι t ^ n ∣ H.ι a ↔ t ^ n ∣ a :=
  H.base.pow_dvd_map H.ι H.res_ι H.dvr a n

theorem approx (x : H.O) (n : ℕ) : ∃ a, H.ι t ^ n ∣ x - H.ι a :=
  H.base.approx H.ι H.res_ι H.dvr x n

end DVRHull
end OAI.ArithmeticGeometry.Langlands
