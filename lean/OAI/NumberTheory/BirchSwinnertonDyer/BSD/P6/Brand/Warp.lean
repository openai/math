module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Vertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Axle
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Vertical tests on auxiliary rings

The augmentation direction is nilpotent modulo p, while base
vertical-nonzero factors act faithfully there. Thus a factor
surviving mod p after projecting away auxiliaries acts injectively
even modulo p.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand

open Function

variable (p : Nat.Primes) (m : Finset Nat.Primes)

/-- In characteristic p, a sufficiently high Frobenius
erases all auxiliary variation. -/
lemma frob_trim {R : Type*} [CommRing R] [CharP R p.val]
    (f : A p m →+* R) :
    ∃ n : ℕ, ∀ a, f a ^ (p.val ^ n) =
      f (scalar p m (trim p m a)) ^ (p.val ^ n) := by
  let n := m.sup (power p)
  let G := (iterateFrobenius R p.val n).comp f
  suffices H : G = G.comp ((scalar p m).comp (trim p m)) from
    ⟨n,DFunLike.congr_fun H⟩
  apply gen_ext
  · simp
  · intro q hq
    simp only [RingHom.comp_apply,trim_gen,map_one]
    change f _ ^ (p.val ^ n) = _
    have h : gen p m q ^ (p.val ^ n) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp <|
        (orderOf_dvd_of_pow_eq_one (gen_pow p m q)).trans
          (pow_dvd_pow p.val (Finset.le_sup hq))
    rw [← map_pow, ← Units.val_pow_eq_pow_val,h,Units.val_one,map_one]

lemma vertical_power (a : A p m) :
    ∃ k : ℕ, k ≠ 0 ∧ (p.val : A p m) ∣
      a ^ k - scalar p m (trim p m a) ^ k := by
  let I := Ideal.span {(p.val : A p m)}
  cases subsingleton_or_nontrivial (A p m ⧸ I) with
  | inl h =>
    refine ⟨1,one_ne_zero,Ideal.mem_span_singleton.mp ?_⟩
    exact (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp (Subsingleton.elim ..)
  | inr h =>
    have : CharP (A p m ⧸ I) p.val := by
      rw [CharP.charP_iff_prime_eq_zero (R:=A p m ⧸ I) p.prop, ← map_natCast (Ideal.Quotient.mk I),
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    obtain ⟨n,e⟩ := frob_trim (R:=A p m ⧸ I) p m (Ideal.Quotient.mk I)
    refine ⟨_, pow_ne_zero n p.prop.ne_zero, Ideal.mem_span_singleton.mp
      ((Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp ?_)⟩
    rw [map_sub,map_pow,map_pow,e,sub_self]

lemma scalar_regular {a : Λ p} (ha : a ≠ 0) :
    IsRegular (scalar p m a) := by
  rw [Commute.isRegular_iff (fun _ => Commute.all _ _)]
  intro b c e
  change scalar p m a * b = scalar p m a * c at e
  ext x
  have : b.coeff x = c.coeff x :=
    mul_left_cancel₀ ha (by rw [← coeff_scalar_mul,← coeff_scalar_mul, e])
  rw [this]

lemma p_regular : IsRegular (p.val : A p m) := by
  rw [← map_natCast (scalar p m)]
  exact scalar_regular p m (vertical_prime p).ne_zero

lemma vertical_cancel {a b : A p m}
    (ha : ¬ (p.val : Λ p) ∣ trim p m a)
    (h : (p.val : A p m) ∣ a*b) :
    (p.val : A p m) ∣ b := by
  obtain ⟨k,kpos,d⟩ := vertical_power p m a
  have e : (p.val : A p m) ∣ a^k * b :=
    h.trans (mul_dvd_mul_right (dvd_pow_self a kpos) b)
  have u := dvd_mul_of_dvd_left d b
  rw [sub_mul,dvd_sub_right e,← map_pow,← map_natCast (scalar p m),
    scalar_dvd_iff] at u
  rw [← map_natCast (scalar p m),scalar_dvd_iff]
  intro x
  have r := u x
  rw [coeff_scalar_mul] at r
  exact ((vertical_prime p).dvd_or_dvd r).resolve_left (mt (vertical_prime p).dvd_of_dvd_pow ha)

lemma vertical_cancel_pow {a : A p m}
    (ha : ¬ (p.val : Λ p) ∣ trim p m a)
    (j : ℕ) {b} (h : (p.val : A p m)^j ∣ a*b) :
    (p.val : A p m)^j ∣ b := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    rw [pow_succ'] at h ⊢
    obtain ⟨c,rfl⟩ := vertical_cancel p m ha
      ((dvd_mul_right _ _).trans h)
    rw [mul_left_comm a, (p_regular p m).left.dvd_cancel_left] at h
    exact mul_dvd_mul_left _ (ih h)

lemma A_separated {a : A p m}
    (h : ∀ j : ℕ, (p.val : A p m)^j ∣ a) : a = 0 := by
  ext x
  have : a.coeff x = 0 := vertical_separated p (fun j => by
    specialize h j
    rw [← map_natCast (scalar p m),← map_pow,scalar_dvd_iff] at h
    exact h x)
  simp [this]

lemma vertical_regular {a : A p m}
    (ha : ¬ (p.val : Λ p) ∣ trim p m a) :
    IsRegular a := by
  rw [Commute.isRegular_iff (fun _ => Commute.all _ _)]
  intro b c e
  apply sub_eq_zero.mp
  apply A_separated
  intro j
  apply vertical_cancel_pow p m ha
  rw [mul_sub, sub_eq_zero.mpr e]
  exact dvd_zero _

lemma unit_trim (a) : IsUnit (trim p m a) ↔ IsUnit a := by
  refine ⟨fun u => ?_, fun u => u.map _⟩
  by_contra h
  obtain ⟨I,hI,le⟩ := Ideal.exists_le_maximal (Ideal.span {a})
    (mt Ideal.span_singleton_eq_top.mp h)
  have pa : (p.val : A p m) ∈ I := by
    rw [← map_natCast (algebraMap (Λ p) (A p m))]
    change (p.val : Λ p) ∈ I.under (Λ p)
    rw [IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under _ I)]
    exact (vertical_prime p).not_isUnit
  obtain ⟨k,kpos,d⟩ := vertical_power p m a
  have : scalar p m (trim p m a) ^ k ∈ I := by
    have ha := Ideal.mem_of_dvd I (dvd_pow_self a kpos) (le (Ideal.subset_span rfl))
    have sub := Ideal.mem_of_dvd I d pa
    exact (I.sub_mem_iff_right ha).mp sub
  exact hI.ne_top (I.eq_top_of_isUnit_mem this ((u.map _).pow _))

instance : IsLocalRing (A p m) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  rw [← unit_trim p m a, ← unit_trim p m (1-a),map_sub,map_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

instance : CharZero (A p m) where
  cast_injective _ _ h := Nat.cast_injective (R:=Λ p) (by
    simpa using congrArg (trim p m) h)

lemma vertical_eval {x : A p m} (hx : Rich p (trim p m x))
    {P : Polynomial ℤ_[p.val]} (h : ¬ (p.val : Polynomial ℤ_[p.val]) ∣ P) :
    ¬ (p.val : Λ p) ∣ trim p m (Polynomial.aeval x P) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂,
    show (trim p m).comp (algebraMap _ _) = PowerSeries.C from
      RingHom.ext (trim_algebraMap p m)]
  exact hx.eval₂ h

open Filter

universe u

lemma detect_A (a : A p m) :
    ∀ᶠ j : ℕ in atTop, ∀ {R : Type u} [CommRing R] [IsDomain R],
      (p.val : R) ≠ 0 → ∀ f : Λ p →+* R,
      IsPrimitiveRoot (f (1+PowerSeries.X)) (p.val^j) →
      MonoidAlgebra.mapRingHom _ f a = 0 → a = 0 := by
  filter_upwards [eventually_all.mpr (fun x => detect_zero.{u} p (a.coeff x))] with j hj
  intro R _ _ hp f hz e
  ext x
  have k : a.coeff x = 0 := hj x hp f hz (by
    have := congrArg (fun z => MonoidAlgebra.coeff z x) e
    exact this)
  simp [k]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
