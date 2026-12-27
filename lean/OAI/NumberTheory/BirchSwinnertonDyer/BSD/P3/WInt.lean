module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Frequency
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Finite precision Witt scalar rings

`WInt` is A_inf mod p^n and `WLoc` its localization at [p-flat].
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open Common.Hodge
open scoped nonZeroDivisors

variable {p : Nat.Primes} {n m k : ℕ} {R : Type*} [Ring R]

/- Hard opaquing for private kernel replay.
   Keep the implementation genuinely opaque even in non-exporting environments
   to avoid expensive failed defeq (e.g., comparing coefficient lengths) through
   the underlying Witt vector types. -/
private structure Integral (p : Nat.Primes) (n : ℕ) where
  carrier : Type
  [ring : CommRing carrier]
  [ai : Algebra (AInf p) carrier]
  [padic : Algebra ℤ_[p] carrier]
  tower : IsScalarTower ℤ_[p] (AInf p) carrier
  surj : Function.Surjective (algebraMap (AInf p) carrier)
  ker (x : AInf p) : algebraMap (AInf p) carrier x = 0 ↔ (p : AInf p)^n ∣ x

private opaque integral (p : Nat.Primes) (n : ℕ) : Integral p n := {
  carrier := AInf p ⧸ Ideal.span {(p : AInf p)^n}
  tower := inferInstance
  surj := Ideal.Quotient.mk_surjective
  ker _ := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
}

/-- Integral Witt scalars at coefficient precision p^n. -/
@[no_expose] def WInt (p : Nat.Primes) (n : ℕ) : Type := (integral p n).carrier

namespace WInt

@[no_expose] instance : CommRing (WInt p n) := (integral p n).ring
@[no_expose] instance : Algebra (AInf p) (WInt p n) := (integral p n).ai
@[no_expose] instance : Algebra ℤ_[p] (WInt p n) := (integral p n).padic
instance : IsScalarTower ℤ_[p] (AInf p) (WInt p n) := (integral p n).tower

abbrev map (p : Nat.Primes) (n : ℕ) : AInf p →+* WInt p n := algebraMap _ _

theorem map_surjective : Function.Surjective (map p n) :=
  (integral p n).surj

theorem map_eq_zero (x : AInf p) :
    map p n x = 0 ↔ (p : AInf p)^n ∣ x :=
  (integral p n).ker x

theorem p_pow_zero : (p : WInt p n)^n = 0 := by
  rw [← map_natCast (map p n), ← map_pow, map_eq_zero]

@[no_expose] def lift (f : AInf p →+* R) (h : (p : R)^n = 0) :
    WInt p n →+* R :=
  RingHom.liftOfRightInverse (map p n)
    (Function.surjInv map_surjective)
    (Function.rightInverse_surjInv map_surjective)
    ⟨f, fun x hx => by
      obtain ⟨y, rfl⟩ := (map_eq_zero x).mp hx
      change f _ = 0
      rw [map_mul, map_pow, map_natCast, h, zero_mul]⟩

@[simp] theorem lift_map (f : AInf p →+* R) (h : (p : R)^n = 0) (x : AInf p) :
    lift f h (map p n x) = f x := by
  exact RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem ringHom_ext {f g : WInt p n →+* R}
    (h : ∀ x, f (map p n x) = g (map p n x)) : f = g :=
  RingHom.ext (map_surjective.forall.mpr h)

def z (p : Nat.Primes) (n : ℕ) := map p n (AInf.z p)

/-- Reduction in precision. -/
def reduce (h : m ≤ n) : WInt p n →+* WInt p m :=
  lift (map p m) (pow_eq_zero_of_le h p_pow_zero)

@[simp] theorem reduce_map (h : m ≤ n) (x : AInf p) :
    reduce h (map p n x) = map p m x :=
  lift_map _ _ x

@[simp] theorem reduce_z (h : m ≤ n) :
    reduce h (z p n) = z p m := reduce_map _ _

@[simp] theorem reduce_refl (x : WInt p n) : reduce le_rfl x = x := by
  obtain ⟨x, rfl⟩ := map_surjective x
  exact reduce_map _ _

theorem reduce_reduce (h : k ≤ m) (h' : m ≤ n) (x : WInt p n) :
    reduce h (reduce h' x) = reduce (h.trans h') x := by
  obtain ⟨x, rfl⟩ := map_surjective x
  simp

theorem reduce_surjective (h : m ≤ n) :
    Function.Surjective (reduce (p := p) h) := by
  intro y
  obtain ⟨x, rfl⟩ := map_surjective y
  exact ⟨_, reduce_map h x⟩

theorem reduce_eq_zero (h : m ≤ n) (x : WInt p n) :
    reduce h x = 0 ↔ (p : WInt p n)^m ∣ x := by
  constructor
  · obtain ⟨x, rfl⟩ := map_surjective x
    rw [reduce_map, map_eq_zero, ← map_natCast (map p n), ← map_pow]
    exact map_dvd _
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_pow, map_natCast, p_pow_zero, zero_mul]

private theorem prime_p : Prime (p : AInf p) := by
  refine ⟨Nat.cast_ne_zero.mpr p.2.ne_zero, fun hu => ?_, fun a b => ?_⟩
  · exact (hu.map AInf.red).ne_zero ((AInf.red_eq_zero _).mpr dvd_rfl)
  · simp only [← AInf.red_eq_zero, map_mul]
    exact mul_eq_zero.mp

theorem map_mem_nonZeroDivisors {x : AInf p} (h : AInf.red x ≠ 0) :
    map p n x ∈ (WInt p n)⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro y
  obtain ⟨y, rfl⟩ := map_surjective y
  rw [← map_mul, map_eq_zero, map_eq_zero]
  exact prime_p.pow_dvd_of_dvd_mul_left n (mt (AInf.red_eq_zero _).mpr h)

private theorem pFlat_ne_zero (p : Nat.Primes) : pFlat p ≠ 0 := by
  intro h
  have := sharp_pFlat p
  rw [h, map_zero] at this
  exact (Nat.cast_ne_zero.mpr p.2.ne_zero) this.symm

theorem z_mem_nonZeroDivisors : z p n ∈ (WInt p n)⁰ :=
  map_mem_nonZeroDivisors (by rw [AInf.red_z]; exact pFlat_ne_zero p)

private theorem pow_dvd_natCast {k : ℕ} (h : (p : AInf p)^n ∣ k) : (p : ℕ)^n ∣ k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    have hp := (AInf.red_eq_zero _).mpr ((dvd_mul_right _ _).trans h)
    rw [map_natCast, CharP.cast_eq_zero_iff _ p] at hp
    obtain ⟨k, rfl⟩ := hp
    rw [Nat.cast_mul, mul_dvd_mul_iff_left prime_p.ne_zero] at h
    exact mul_dvd_mul_left _ (ih h)

instance : CharP (WInt p n) ((p : ℕ)^n) where
  cast_eq_zero_iff k := by
    rw [← map_natCast (map p n), map_eq_zero]
    refine ⟨pow_dvd_natCast, fun h => ?_⟩
    simpa using Nat.cast_dvd_cast (α := AInf p) h

instance : Algebra (ZMod ((p : ℕ)^n)) (WInt p n) := ZMod.algebra _ _

theorem pow_mul_eq_zero (h : m + k = n) (x : WInt p n) :
    (p : WInt p n)^k * x = 0 ↔ (p : WInt p n)^m ∣ x := by
  obtain ⟨x, rfl⟩ := map_surjective x
  rw [← reduce_eq_zero (m := m) (by omega), reduce_map, map_eq_zero,
      ← map_natCast (map p n), ← map_pow, ← map_mul, map_eq_zero, ← h,
      add_comm, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ prime_p.ne_zero)]

instance : Subsingleton (WInt p 0) :=
  subsingleton_of_zero_eq_one (by rw [← p_pow_zero, pow_zero])

def red (p : Nat.Primes) (n : ℕ) [NeZero n] : WInt p n →+* TiltInt p :=
  lift AInf.red (by rw [CharP.cast_eq_zero, zero_pow (NeZero.ne n)])

section red

variable [NeZero n]

@[simp] theorem red_map (x : AInf p) : red p n (map p n x) = AInf.red x :=
  lift_map _ _ _

@[simp] theorem red_z : red p n (z p n) = pFlat p := by rw [z, red_map, AInf.red_z]

@[simp] theorem red_reduce [NeZero m] (h : m ≤ n) (x : WInt p n) :
    red p m (reduce h x) = red p n x := by
  obtain ⟨x, rfl⟩ := map_surjective x
  simp

instance : Nontrivial (WInt p n) := (red p n).domain_nontrivial

instance : IsLocalHom (red p n) where
  map_nonunit x := by
    obtain ⟨x, rfl⟩ := map_surjective x
    rw [red_map]
    exact fun h => (IsUnit.of_map _ _ h).map _

instance : IsLocalRing (WInt p n) := (red p n).domain_isLocalRing

instance : IsLocalHom (map p n) where
  map_nonunit x h := IsUnit.of_map AInf.red x ((red_map (n := n) x) ▸ h.map (red p n))

theorem red_surjective : Function.Surjective (red p n) := by
  intro x
  exact ⟨map p n (AInf.teich x), by simp⟩

theorem red_eq_zero (x : WInt p n) :
    red p n x = 0 ↔ (p : WInt p n) ∣ x := by
  obtain ⟨x, rfl⟩ := map_surjective x
  rw [red_map, AInf.red_eq_zero, ← pow_one (p : WInt p n),
      ← reduce_eq_zero (NeZero.one_le), reduce_map, map_eq_zero, pow_one]

theorem mem_nonZeroDivisors_iff (x : WInt p n) :
    x ∈ (WInt p n)⁰ ↔ red p n x ≠ 0 := by
  constructor
  · intro hx e
    obtain ⟨y, rfl⟩ := (red_eq_zero _).mp e
    have hh := nonZeroDivisors.ne_zero (pow_mem hx n)
    rw [mul_pow, p_pow_zero, zero_mul] at hh
    exact hh rfl
  · obtain ⟨x, rfl⟩ := map_surjective x
    rw [red_map]
    exact map_mem_nonZeroDivisors

end red

theorem p_eq_zero : (p : WInt p 1) = 0 := by rw [← pow_one (p : WInt p 1), p_pow_zero]

def redEquiv (p : Nat.Primes) : WInt p 1 ≃+* TiltInt p :=
  RingEquiv.ofBijective (red p 1) ⟨(injective_iff_map_eq_zero _).mpr fun x => by
    rw [red_eq_zero, p_eq_zero, zero_dvd_iff]; exact id, red_surjective⟩

theorem redEquiv_apply (x : WInt p 1) : redEquiv p x = red p 1 x := rfl

end WInt

private structure Inverted (p : Nat.Primes) (n : ℕ) where
  carrier : Type
  [ring : CommRing carrier]
  [base : Algebra (WInt p n) carrier]
  away : IsLocalization.Away (WInt.z p n) carrier
  [ai : Algebra (AInf p) carrier]
  [padic : Algebra ℤ_[p] carrier]
  [residue : Algebra (ZMod ((p : ℕ)^n)) carrier]
  tower20 : IsScalarTower ℤ_[p] (WInt p n) carrier
  tower10 : IsScalarTower (AInf p) (WInt p n) carrier
  tower21 : IsScalarTower ℤ_[p] (AInf p) carrier
  tower30 : IsScalarTower (ZMod ((p : ℕ)^n)) (WInt p n) carrier

private opaque inverted (p : Nat.Primes) (n : ℕ) : Inverted p n := {
  carrier := Localization.Away (WInt.z p n)
  away := inferInstance
  tower20 := inferInstance
  tower10 := inferInstance
  tower21 := inferInstance
  tower30 := inferInstance
}

/-- Localized scalar ring, inverting [p-flat]. -/
@[no_expose] def WLoc (p : Nat.Primes) (n : ℕ) : Type := (inverted p n).carrier

namespace WLoc

@[no_expose] instance : CommRing (WLoc p n) :=
  (inverted p n).ring

@[no_expose] instance : Algebra (WInt p n) (WLoc p n) :=
  (inverted p n).base

instance : IsLocalization.Away (WInt.z p n) (WLoc p n) :=
  (inverted p n).away

@[no_expose] instance : Algebra (AInf p) (WLoc p n) :=
  (inverted p n).ai

@[no_expose] instance : Algebra ℤ_[p] (WLoc p n) :=
  (inverted p n).padic

@[no_expose] instance : Algebra (ZMod ((p : ℕ)^n)) (WLoc p n) :=
  (inverted p n).residue

instance : IsScalarTower ℤ_[p] (WInt p n) (WLoc p n) :=
  (inverted p n).tower20

instance : IsScalarTower (AInf p) (WInt p n) (WLoc p n) :=
  (inverted p n).tower10

instance : IsScalarTower ℤ_[p] (AInf p) (WLoc p n) :=
  (inverted p n).tower21

instance : IsScalarTower (ZMod ((p : ℕ)^n)) (WInt p n) (WLoc p n) :=
  (inverted p n).tower30

abbrev ι : WInt p n →+* WLoc p n := algebraMap _ _
abbrev map (p : Nat.Primes) (n : ℕ) : AInf p →+* WLoc p n := algebraMap _ _
def z (p : Nat.Primes) (n : ℕ) := map p n (AInf.z p)

theorem ι_map (x : AInf p) : ι (WInt.map p n x) = map p n x :=
  (IsScalarTower.algebraMap_apply (AInf p) (WInt p n) (WLoc p n) _).symm

theorem ι_z : ι (WInt.z p n) = z p n := ι_map _

theorem ι_injective : Function.Injective (ι (p := p) (n := n)) :=
  IsLocalization.injective _ (Submonoid.powers_le.mpr WInt.z_mem_nonZeroDivisors)

instance : CharP (WLoc p n) ((p : ℕ)^n) where
  cast_eq_zero_iff k := by
    rw [← map_natCast (ι (p := p) (n := n)), map_eq_zero_iff _ ι_injective,
        CharP.cast_eq_zero_iff _ ((p : ℕ)^n)]

instance : Subsingleton (WLoc p 0) := ι.codomain_trivial

instance [NeZero n] : Nontrivial (WLoc p n) := ι_injective.nontrivial

theorem p_pow_zero : (p : WLoc p n)^n = 0 := by rw [← Nat.cast_pow, CharP.cast_eq_zero]

theorem map_eq_zero (x : AInf p) :
    map p n x = 0 ↔ (p : AInf p)^n ∣ x := by
  rw [← ι_map, map_eq_zero_iff _ ι_injective, WInt.map_eq_zero]

theorem z_isUnit : IsUnit (z p n) := by
  rw [← ι_z]
  exact IsLocalization.Away.algebraMap_isUnit _

theorem exists_int (x : WLoc p n) : ∃ k : ℕ, ∃ y, x * z p n ^ k = ι y := by
  rw [← ι_z]
  exact IsLocalization.Away.surj _ _

theorem surj (x : WLoc p n) : ∃ k : ℕ, ∃ y, x * z p n ^ k = map p n y := by
  obtain ⟨k, y, h⟩ := exists_int x
  obtain ⟨a, rfl⟩ := WInt.map_surjective y
  exact ⟨k, a, h.trans (ι_map a)⟩

theorem ringHom_ext {f g : WLoc p n →+* R}
    (h : ∀ x, f (map p n x) = g (map p n x)) : f = g := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (WInt.z p n)) (WInt.ringHom_ext fun x => ?_)
  change f (ι (WInt.map p n x)) = g (ι (WInt.map p n x))
  rw [ι_map, h]

section lift

variable {S : Type*} [CommRing S] (f : AInf p →+* S)
  (h : (p : S)^n = 0) (hz : IsUnit (f (AInf.z p)))

def lift : WLoc p n →+* S :=
  IsLocalization.Away.lift (WInt.z p n) (g := WInt.lift f h) (by rw [WInt.z, WInt.lift_map]; exact hz)

@[simp] theorem lift_map (x : AInf p) : lift f h hz (map p n x) = f x := by
  rw [← ι_map]
  exact (IsLocalization.Away.lift_eq _ _ _).trans (WInt.lift_map _ _ _)

end lift

private theorem surjective_of_clear {f : WLoc p n →+* R}
    (h : ∀ x : R, ∃ k : ℕ, ∃ y, x * f (z p n)^k = f (ι y)) :
    Function.Surjective f := by
  intro x
  obtain ⟨k,y,e⟩ := h x
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (z_isUnit (p := p) (n := n) |>.pow k)
  exact ⟨ι y * u, by rw [map_mul, ← e, mul_assoc, ← map_pow, ← map_mul, hu, map_one, mul_one]⟩

private theorem ker_of_ι {f : WLoc p n →+* R} (h : (p : R)^m = 0)
    (h' : ∀ x, f (ι x) = 0 → (p : WInt p n)^m ∣ x) (x : WLoc p n) :
    f x = 0 ↔ (p : WLoc p n)^m ∣ x := by
  constructor
  · intro e
    obtain ⟨k,y,hy⟩ := exists_int x
    have := map_dvd ι (h' y (by rw [← hy, map_mul, e, zero_mul]))
    rw [map_pow, map_natCast, ← hy, (z_isUnit.pow _).dvd_mul_right] at this
    exact this
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_pow, map_natCast, h, zero_mul]

def reduce (h : m ≤ n) : WLoc p n →+* WLoc p m :=
  lift (map p m) (pow_eq_zero_of_le h p_pow_zero) z_isUnit

@[simp] theorem reduce_map (h : m ≤ n) (x : AInf p) :
    reduce h (map p n x) = map p m x := lift_map _ _ _ _

@[simp] theorem reduce_z (h : m ≤ n) : reduce h (z p n) = z p m := reduce_map _ _

theorem reduce_ι (h : m ≤ n) (x : WInt p n) :
    reduce h (ι x) = ι (WInt.reduce h x) := by
  obtain ⟨x, rfl⟩ := WInt.map_surjective x
  rw [ι_map, reduce_map, WInt.reduce_map, ι_map]

@[simp] theorem reduce_refl (x : WLoc p n) : reduce le_rfl x = x :=
  RingHom.congr_fun (ringHom_ext (g := RingHom.id _) (reduce_map _)) x

theorem reduce_reduce (h : k ≤ m) (h' : m ≤ n) (x : WLoc p n) :
    reduce h (reduce h' x) = reduce (h.trans h') x :=
  RingHom.congr_fun (ringHom_ext (f := (reduce h).comp (reduce h')) (by simp)) x

theorem reduce_surjective (h : m ≤ n) :
    Function.Surjective (reduce (p := p) h) := by
  refine surjective_of_clear fun x => ?_
  obtain ⟨k,y,e⟩ := exists_int x
  obtain ⟨y, rfl⟩ := WInt.reduce_surjective h y
  exact ⟨k, y, by rw [reduce_z, reduce_ι, e]⟩

theorem reduce_eq_zero (h : m ≤ n) (x : WLoc p n) :
    reduce h x = 0 ↔ (p : WLoc p n)^m ∣ x :=
  ker_of_ι p_pow_zero (fun y => by
    rw [reduce_ι, map_eq_zero_iff _ ι_injective, WInt.reduce_eq_zero]
    exact id) x

theorem pow_mul_eq_zero (h : m + k = n) (x : WLoc p n) :
    (p : WLoc p n)^k * x = 0 ↔ (p : WLoc p n)^m ∣ x := by
  obtain ⟨s,y,e⟩ := exists_int x
  have h' : m ≤ n := by omega
  have u := (z_isUnit (p := p) (n := n)).pow s
  rw [← u.mul_left_eq_zero, ← u.dvd_mul_right, mul_assoc, e, ← reduce_eq_zero h',
      reduce_ι, ← map_natCast (ι (p := p) (n := n)), ← map_pow, ← map_mul,
      map_eq_zero_iff _ ι_injective, map_eq_zero_iff _ ι_injective,
      WInt.pow_mul_eq_zero h, WInt.reduce_eq_zero]

def red (p : Nat.Primes) (n : ℕ) [NeZero n] : WLoc p n →+* Tilt p :=
  lift ((localSubring (Tilt p)).subtype.comp AInf.red)
    (by rw [CharP.cast_eq_zero, zero_pow (NeZero.ne n)])
    (by
      rw [RingHom.comp_apply, AInf.red_z]
      exact isUnit_iff_ne_zero.mpr fun h => WInt.pFlat_ne_zero p (Subtype.ext h))

section red

variable [NeZero n]

@[simp] theorem red_map (x : AInf p) : red p n (map p n x) = (AInf.red x).val :=
  lift_map _ _ _ _

theorem red_ι (x : WInt p n) :
    red p n (ι x) = (WInt.red p n x).val := by
  obtain ⟨x, rfl⟩ := WInt.map_surjective x
  rw [ι_map, red_map, WInt.red_map]

@[simp] theorem red_z : red p n (z p n) = (pFlat p).val := by rw [z, red_map, AInf.red_z]

@[simp] theorem red_reduce [NeZero m] (h : m ≤ n) (x : WLoc p n) :
    red p m (reduce h x) = red p n x :=
  RingHom.congr_fun (ringHom_ext (f := (red p m).comp (reduce h)) (by simp)) x

theorem red_eq_zero (x : WLoc p n) :
    red p n x = 0 ↔ (p : WLoc p n) ∣ x := by
  rw [← pow_one (p : WLoc p n)]
  refine ker_of_ι (by rw [pow_one, CharP.cast_eq_zero]) (fun y hy => ?_) x
  rw [red_ι] at hy
  rw [pow_one, ← WInt.red_eq_zero]
  exact Subtype.ext hy

theorem red_surjective : Function.Surjective (red p n) := by
  refine surjective_of_clear fun x => ?_
  by_cases hx : x = 0
  · exact ⟨0,0, by simp [hx]⟩
  have h : ‖(pFlat p).val‖ < 1 :=
    (valp_pos p).mp ((v_pFlat p).symm ▸ zero_lt_one)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (norm_pos_iff.mpr hx)) h
  let y : TiltInt p := ⟨x * (pFlat p).val ^ k, by
    change ‖_ * _‖ ≤ 1
    rw [norm_mul, norm_pow, mul_comm]
    exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mp hk.le⟩
  obtain ⟨a, ha⟩ := WInt.red_surjective (n := n) y
  exact ⟨k, a, by rw [red_z, red_ι, ha]⟩

instance : IsLocalHom (red p n) where
  map_nonunit x hx := by
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
    obtain ⟨y,rfl⟩ := red_surjective (n := n) y
    have hz : red p n (x*y-1) = 0 := by rw [map_sub, map_mul, hy, map_one, sub_self]
    have hn : IsNilpotent (x*y-1) := by
      obtain ⟨a,ha⟩ := (red_eq_zero _).mp hz
      exact ⟨n, by rw [ha, mul_pow, p_pow_zero, zero_mul]⟩
    have hu := hn.isUnit_one_add
    rw [add_comm, sub_add_cancel] at hu
    exact isUnit_of_mul_isUnit_left hu

instance : IsLocalRing (WLoc p n) := (red p n).domain_isLocalRing

theorem isUnit_iff (x : WLoc p n) : IsUnit x ↔ red p n x ≠ 0 := by
  rw [← isUnit_map_iff (red p n), isUnit_iff_ne_zero]

end red

theorem isUnit_ι (x : WInt p n) : IsUnit (ι x) ↔ x ∈ (WInt p n)⁰ := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [Subsingleton.elim x 1]
  have : NeZero n := ⟨h⟩
  rw [isUnit_iff, red_ι, WInt.mem_nonZeroDivisors_iff]
  exact not_congr ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

theorem isUnit_map {x : AInf p} (h : AInf.red x ≠ 0) : IsUnit (map p n x) := by
  rw [← ι_map, isUnit_ι]
  exact WInt.map_mem_nonZeroDivisors h

theorem p_eq_zero : (p : WLoc p 1) = 0 := by rw [← pow_one (p : WLoc p 1), p_pow_zero]

def redEquiv (p : Nat.Primes) : WLoc p 1 ≃+* Tilt p :=
  RingEquiv.ofBijective (red p 1) ⟨(injective_iff_map_eq_zero _).mpr fun x => by
    rw [red_eq_zero, p_eq_zero, zero_dvd_iff]; exact id, red_surjective⟩

theorem redEquiv_apply (x : WLoc p 1) : redEquiv p x = red p 1 x := rfl

end WLoc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
