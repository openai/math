module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.LocalBasic
import OAI.NumberTheory.Langlands.Ainf.Kernel
import OAI.NumberTheory.Langlands.Tilt.EpsPow
import Mathlib.FieldTheory.KummerExtension

/-!
## Kummer product and leg equations

Algebraic identities used to deduce exact image
consequences of a rank limit on the product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Finset

section Algebra

variable {R : Type*} [CommRing R]

/-- A consecutive chunk of Kummer factors. -/
def chunk (U V ζ : R) (b N : ℕ) : R :=
  ∏ j ∈ range N, (V - U * ζ ^ (b+j))

@[simp] lemma chunk_zero (U V ζ : R) (b : ℕ) : chunk U V ζ b 0 = 1 :=
  prod_range_zero _

lemma chunk_add (U V ζ : R) (b i j : ℕ) :
    chunk U V ζ b (i+j) = chunk U V ζ b i * chunk U V ζ (b+i) j := by
  simp only [chunk, prod_range_add, add_assoc]

lemma chunk_succ (U V ζ : R) (b N : ℕ) :
    chunk U V ζ b (N+1) = chunk U V ζ b N * (V - U * ζ ^ (b+N)) :=
  prod_range_succ _ _

lemma map_chunk {S : Type*} [CommRing S] (f : R →+* S) (U V ζ : R) (b N : ℕ) :
    f (chunk U V ζ b N) = chunk (f U) (f V) (f ζ) b N := by
  simp only [chunk, map_prod, map_sub, map_mul, map_pow]

private lemma stepPoly (U V : R) (f : ℕ → R) (hf : ∀ n, ∃ a b, V = U * a + f n * b)
    (k N : ℕ) :
    ∃ a b, V ^ (k+N) = U ^ k * a + (∏ j ∈ range N, f j) * b := by
  induction k generalizing N with
  | zero => exact ⟨V^N, 0, by simp⟩
  | succ k hk =>
    induction N with
    | zero => exact ⟨0, V ^ (k+1), by simp⟩
    | succ n hn =>
      obtain ⟨a,b,h⟩ := hk (n+1)
      obtain ⟨c,d,e⟩ := hn
      obtain ⟨x,y,v⟩ := hf n
      rw [prod_range_succ, ← add_assoc, Nat.add_right_comm k n 1] at h
      refine ⟨a*x + c*f n*y, b*U*x + d*y, ?_⟩
      rw [prod_range_succ, ← add_assoc, pow_succ]
      linear_combination U*x*h + f n*y*e + V^(k+1+n)*v

lemma vPow (U V ζ : R) (b k N : ℕ) :
    ∃ a c, V ^ (k+N) = U ^ k * a + chunk U V ζ b N * c :=
  stepPoly U V _ (fun n => ⟨ζ^(b+n),1,by ring⟩) k N

lemma uPow (U V ζ : R) (hζ : IsUnit ζ) (b k N : ℕ) :
    ∃ a c, U ^ (k+N) = V ^ k * a + chunk U V ζ b N * c := by
  apply stepPoly
  intro n
  obtain ⟨z,h⟩ := (hζ.pow (b+n)).exists_right_inv
  exact ⟨z,-z, by linear_combination -U*h⟩

/-- Substitution factors the product difference through the one difference
of values—even if the product has arbitrarily many factors. -/
lemma dvd_sub_chunk (U V V' ζ : R) (b N : ℕ) :
    V - V' ∣ chunk U V ζ b N - chunk U V' ζ b N := by
  let f := Ideal.Quotient.mk (Ideal.span {V-V'})
  have iff (s t : R) : f s = f t ↔ V-V' ∣ s-t := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rw [← iff, map_chunk, map_chunk, (iff V V').mpr (dvd_refl _)]

private lemma divisible (U V ζ : R) (b N : ℕ) (hN : N ≠ 0) :
    U ∣ chunk U V ζ b N - (V^N - U^N) := by
  let f := Ideal.Quotient.mk (Ideal.span {U})
  have iff (s) : f s = 0 ↔ U ∣ s := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rw [← iff, map_sub, map_chunk, map_sub, map_pow, map_pow, (iff U).mpr (dvd_refl _)]
  simp [chunk,zero_pow hN]

open Polynomial in
private lemma polynomial {S D : Type*} [CommRing S] [CommRing D] [IsDomain D]
    (f : R →+* S) (θ : R →+* D) (V : S) (U ζ X₀ : R) (N : ℕ)
    (hN : 0 < N) (hu : θ U ≠ 0)
    (hζ : IsPrimitiveRoot (θ ζ) N)
    (hk : ∀ a, θ a = 0 → X₀ ∣ a) :
    f X₀ * f U ∣ chunk (f U) V (f ζ) 0 N - (V^N - f U^N) := by
  obtain ⟨p,hp⟩ := divisible (C U) X (C ζ) 0 N hN.ne'
  have e : p.map θ = 0 := by
    replace hp := congrArg (map θ) hp
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, chunk,
      Polynomial.map_prod, Polynomial.map_mul, zero_add] at hp
    rw [← C_pow, X_pow_sub_C_eq_prod hζ hN rfl] at hp
    simp only [C_mul, C_pow, mul_comm _ (C (θ U)), sub_self] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left (C_ne_zero.mpr hu)
  have : C X₀ ∣ p := by
    rw [C_dvd_iff_dvd_coeff]
    exact fun i => hk _ (by rw [← coeff_map, e, coeff_zero])
  obtain ⟨q,hq⟩ := this
  rw [hq, ← mul_assoc, mul_comm (C U)] at hp
  replace hp := congrArg (eval₂RingHom f V) hp
  rw [_root_.map_sub, map_chunk, _root_.map_sub, _root_.map_pow, _root_.map_pow] at hp
  refine ⟨eval₂RingHom f V q, ?_⟩
  simpa using hp

end Algebra

open BKF

variable {p : ℕ} [Fact p.Prime]

local notation "O" => (unitBall (Tilt p (Cp p)))

/-- Powers on tilts. -/
def wind (p : ℕ) [Fact p.Prime] (i : ℤ) :
    unitBall (Tilt p (Cp p)) ≃+* unitBall (Tilt p (Cp p)) :=
  AG.pfrobEquiv _ p ^ i

lemma wind_add (i j : ℤ) (a : O) :
    wind p (i+j) a = wind p i (wind p j a) := by
  rw [wind, zpow_add]; rfl

lemma wind_zero (a : O) : wind p 0 a = a := by
  rw [wind, zpow_zero]; rfl

lemma wind_nat (n : ℕ) (a : O) :
    wind p n a = a ^ (p ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, wind_zero, pow_zero, pow_one]
  | succ n ih =>
    rw [Nat.cast_succ, add_comm _ 1, wind_add, ih, pow_succ, pow_mul, wind, zpow_one]; rfl

lemma wind_back (n : ℕ) (a : O) :
    wind p (-n) a ^ (p^n) = a := by
  rw [← wind_nat, ← wind_add, add_neg_cancel, wind_zero]

lemma sharp_wind (n : ℕ) (a : O) :
    (wind p (-n) a).val.sharp = a.val.val n := by
  calc
    _ = (wind p (-n) a).val.val n ^ (p^n) := by
      change (wind p (-n) a).val.val 0 = _
      simpa only [zero_add] using (Tilt.val_pow_p_pow _ n 0).symm
    _ = _ := by
      rw [← Tilt.val_pow]
      exact congrArg (fun b : O => b.val.val n) (wind_back n a)

local notation "T" => WittVector.teichmuller p

lemma phi_teich (i : ℤ) (a : O) : phi p i (T a) = T (wind p i a) :=
  Witt.frob_zpow_teichmuller a i

private lemma generate : Ainf.Generator (z p - (p : AinfC p)) := by
  apply Ainf.generator_of_norm
  · rw [z, map_sub, Ainf.theta_teichmuller, map_natCast, sub_eq_zero]
    exact Subtype.ext (by simp)
  · change ‖WittVector.constantCoeff (z p - (p : AinfC p))‖ = _
    rw [map_sub, map_natCast, CharP.cast_eq_zero, sub_zero]
    simpa [z] using Tilt.norm_pFlat p

private lemma divis {S : Type*} [CommRing S] (x : AinfC p →+* S) (n : ℕ)
    (a : O) (V : S) :
    x (z p - p) * x (T (wind p (-n) a)) ∣
    chunk (x (T (wind p (-n) a))) V (x (T (wind p (-n) (Tilt.eps p)))) 0 (p^n)
      - (V^(p^n) - x (T (wind p (-n) a)) ^ (p^n)) := by
  have hp : 0 < p := Nat.Prime.pos Fact.out
  by_cases ha : a = 0
  · simp [ha, chunk, zero_pow (pow_ne_zero n hp.ne')]
  let θ := (unitBall (Cp p)).subtype.comp (Ainf.theta p (Cp p))
  have e (b : O) : θ (T b) = b.val.sharp := by
    rw [show θ _ = _ from RingHom.comp_apply .., Ainf.theta_teichmuller]; rfl
  apply polynomial x θ _ _ _ _ _ (by positivity)
  · rw [e, ← norm_ne_zero_iff, Tilt.norm_sharp, norm_ne_zero_iff]
    rw [show (0 : Tilt p (Cp p)) = (0 : O).val from rfl, Ne, Subtype.val_inj,
      map_eq_zero_iff _ (wind p _).injective]
    exact ha
  · rw [e, sharp_wind]
    exact Tilt.val_eps_primitive p n
  · intro z hz
    exact (generate.theta_eq_zero _).mp (Subtype.ext hz)

variable {S : Type*} [CommRing S]

def low (x : AinfC p →+* S) (m : ℕ) (a : O) : S :=
  x (T (wind p (-m) a))

lemma low_pow (x : AinfC p →+* S) (a : O) (m n : ℕ) (i : ℤ) (hi : i=n-(m:ℤ)) :
    low x m a ^ (p^n) = x (phi p i (T a)) := by
  rw [low, ← map_pow, ← map_pow, ← wind_nat, ← wind_add, hi, phi_teich, sub_eq_add_neg]

lemma lowUnit (x : AinfC p →+* S) (m : ℕ) :
    IsUnit (low x m (Tilt.eps p)) := by
  have h : IsUnit (Tilt.eps p) := by
    let a := (Tilt.eps p).val
    have e : ‖a‖ = 1 := Tilt.norm_eps p
    rw [isUnit_iff_exists_inv]
    refine ⟨⟨a⁻¹, ?_⟩, ?_⟩
    · rw [mem_unitBall, norm_inv, e, inv_one]
    · exact Subtype.ext (mul_inv_cancel₀ (by rw [← norm_ne_zero_iff, e]; exact one_ne_zero))
  exact (((h.map (wind p (-m))).map T).map x)

/-- Kummer product, mesh `p⁻ᵐ`, `N` consecutive factors starting at `b`. -/
def mesh (x y : AinfC p →+* S) (a a' : O) (m b N : ℕ) :=
  chunk (low x m a') (low y m a) (low x m (Tilt.eps p)) b N

lemma mesh_leg (x y : AinfC p →+* S) (a a' : O) (m n : ℕ) (i : ℤ) (hi : i=n-(m:ℤ)) :
    x (ξ p i) * low x m a' ∣ mesh x y a a' m 0 (p^n)
      - (y (phi p i (T a)) - x (phi p i (T a'))) := by
  let x' := x.comp (phi p i).toRingHom
  have e (c : O) : x' (T (wind p (-n) c)) = low x m c := by
    change x (phi p i _) = _
    rw [phi_teich, ← wind_add, show i+(-n)=-m by omega]; rfl
  have h := divis x' n a' (low y m a)
  rw [e, e, low_pow y _ _ _ i hi, low_pow x _ _ _ i hi] at h
  have hξ : x' (z p - p) = x (ξ p i) := by
    change x (phi p i _) = _; rw [map_sub, map_natCast]; rfl
  rwa [hξ] at h

lemma mesh_pFlat (x y : AinfC p →+* S) (m n : ℕ) (i : ℤ) (hi : i=n-(m:ℤ))
    (hn : IsNilpotent (low x m (Tilt.pFlat p))) :
    ∃ u, IsUnit u ∧ mesh x y (Tilt.pFlat p) (Tilt.pFlat p) m 0 (p^n)
      = y (ξ p i) - x (ξ p i) * u := by
  obtain ⟨r,h⟩ := mesh_leg x y (Tilt.pFlat p) (Tilt.pFlat p) m n i hi
  refine ⟨1 - low x m (Tilt.pFlat p) * r, IsNilpotent.isUnit_one_sub ?_, ?_⟩
  · obtain ⟨k,hk⟩ := hn
    exact ⟨k, by rw [mul_pow,hk,zero_mul]⟩
  · rw [sub_eq_iff_eq_add.mp h, ξ, z, map_sub, map_natCast, map_sub, map_natCast]
    ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
