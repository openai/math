module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Arithmetic of the prime-conductor extensions

The character orders, existence (including the least-nonresidue normalization
when the order is prime), comparisons, and the Galois group enumerations.
The convention is the cyclotomic action, not its inverse.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor

open IntermediateField
open Nat (Primes)

open BSD.Common

local instance (q : Primes) : Fact q.val.Prime := ⟨q.prop⟩

variable (q : Primes) {m n : ℕ}

private theorem cards : Nat.card (ZMod q.val)ˣ = q.val - 1 := by
  rw [Nat.card_units, Nat.card_zmod]

attribute [local instance_reducible] Primes

namespace Character

variable {q} (χ : Character q n)

@[ext] theorem ext {χ ψ : Character q n} (h : ∀ a, χ a = ψ a) : χ = ψ := by
  have he : χ.hom = ψ.hom := MonoidHom.ext h
  cases χ; cases ψ; congr

theorem surjective : Function.Surjective χ := χ.onto

@[simp] theorem apply_one : χ 1 = 0 := map_one χ.hom

@[simp] theorem apply_neg_one : χ (-1) = 0 := χ.even

theorem apply_mul (a b : (ZMod q.val)ˣ) : χ (a * b) = χ a + χ b := map_mul χ.hom ..

theorem apply_pow (a : (ZMod q.val)ˣ) (k : ℕ) : χ (a ^ k) = k • χ a := map_pow χ.hom ..

theorem apply_zpow (a : (ZMod q.val)ˣ) (k : ℤ) : χ (a ^ k) = k • χ a := map_zpow χ.hom ..

theorem lower_apply (h : m ∣ n) (a) : χ.lower h a = ZMod.cast (χ a) := rfl

theorem apply_eq_zero (a) : χ a = 0 ↔ ∃ b : (ZMod q.val)ˣ, b ^ n = a := by
  change a ∈ χ.hom.ker ↔ _
  rw [hom_ker]
  rfl

section
include χ

theorem dvd : n ∣ q.val - 1 := by
  have h := Subgroup.card_dvd_of_surjective χ.hom χ.onto
  change Nat.card (ZMod n) ∣ _ at h
  rwa [Nat.card_zmod, cards] at h

theorem pos : 0 < n := Nat.pos_of_dvd_of_pos χ.dvd (Nat.sub_pos_of_lt q.prop.one_lt)

theorem neZero : NeZero n := ⟨χ.pos.ne'⟩

theorem lt : n < q.val := (Nat.le_of_dvd (Nat.sub_pos_of_lt q.prop.one_lt) χ.dvd).trans_lt
  (Nat.sub_lt q.prop.pos (by decide))

theorem coprime : Nat.Coprime n q.val :=
  (q.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt χ.pos χ.lt)).symm

end

theorem even_of_dvd (hq : 2 * n ∣ q.val - 1)
    (f : (ZMod q.val)ˣ →* Multiplicative (ZMod n)) : f (-1) = 1 := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_monoid_generator (α := (ZMod q.val)ˣ)
  have ho : orderOf x = q.val - 1 := by
    refine (orderOf_eq_card_of_forall_mem_zpowers ?_).trans (cards q)
    rintro y
    obtain ⟨i, rfl⟩ := hx y
    exact ⟨(i:ℤ), zpow_natCast ..⟩
  obtain ⟨k, hk⟩ := hx (-1)
  change x ^ k = _ at hk
  have h : n ∣ k := by
    have h : orderOf x ∣ 2 * k := by
      rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, hk]
      simp
    rw [ho] at h
    exact (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hq.trans h))
  rw [← hk, map_pow]
  change k • (f x).toAdd = 0
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff ..).mpr h, zero_mul]

theorem exists_generator (hq : 2 * n ∣ q.val - 1) (x : (ZMod q.val)ˣ)
    (hx : orderOf x = q.val - 1) : ∃ χ : Character q n, χ x = 1 := by
  have h : ∀ a, a ∈ Subgroup.zpowers x := by
    rw [(Subgroup.zpowers x).eq_top_of_card_eq (by rw [Nat.card_zpowers, hx, cards])]
    exact fun _ => trivial
  have d : orderOf (Multiplicative.ofAdd (1 : ZMod n)) ∣ orderOf x := by
    rw [hx, orderOf_dvd_iff_pow_eq_one]
    change (q.val-1) • (1 : ZMod n) = 0
    rw [nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_eq_zero_iff ..).mpr ((dvd_mul_left ..).trans hq)
  let f := monoidHomOfForallMemZpowers h d
  have hf : f x = Multiplicative.ofAdd (1 : ZMod n) := monoidHomOfForallMemZpowers_apply_gen ..
  refine ⟨⟨f, fun a => ?_, even_of_dvd hq _⟩, hf⟩
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective a.toAdd
  refine ⟨x ^ k, ?_⟩
  rw [map_zpow, hf]
  change k • (1 : ZMod n) = a.toAdd
  rwa [zsmul_eq_mul, mul_one]

theorem nonempty (q) (n) (h : 2 * n ∣ q.val - 1) : Nonempty (Character q n) := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := (ZMod q.val)ˣ)
  obtain ⟨χ, -⟩ := exists_generator h x
    ((orderOf_eq_card_of_forall_mem_zpowers hx).trans (cards q))
  exact ⟨χ⟩

theorem of_pivot (ψ : Character q n) {y} (hy : ψ y = 1) (x) :
    χ x = χ y * ψ x := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (ψ x)
  have h : ψ (x / y ^ k) = 0 := by
    change (ψ.hom _).toAdd = _
    rw [map_div]
    change ψ x - ψ (y ^ k) = 0
    rw [apply_zpow, hy, zsmul_eq_mul, mul_one, hk, sub_self]
  have hc : χ (x / y ^ k) = 0 :=
    (χ.apply_eq_zero _).mpr ((ψ.apply_eq_zero _).mp h)
  rw [← div_mul_cancel x (y ^ k), χ.apply_mul, hc, zero_add, apply_zpow,
    zsmul_eq_mul, hk, div_mul_cancel, mul_comm]

theorem exists_ratio (ψ : Character q n) :
    ∃ r : (ZMod n)ˣ, ∀ x, χ x = r * ψ x := by
  obtain ⟨y, hy⟩ := ψ.surjective 1
  obtain ⟨z, hz⟩ := χ.surjective 1
  have h : χ y * ψ z = 1 := by rw [← χ.of_pivot ψ hy, hz]
  exact ⟨⟨_, _, h, mul_comm .. |>.trans h⟩, χ.of_pivot ψ hy⟩

def ratio (ψ : Character q n) : (ZMod n)ˣ := (χ.exists_ratio ψ).choose

theorem ratio_eq (ψ : Character q n) (z) : χ z = (χ.ratio ψ) * ψ z :=
  (χ.exists_ratio ψ).choose_spec _

def scale (a : (ZMod n)ˣ) : Character q n where
  hom := (AddMonoidHom.mulLeft a.val).toMultiplicative.comp χ.hom
  even := by rw [MonoidHom.comp_apply, even, map_one]
  onto := by
    intro z
    obtain ⟨x, hx⟩ := χ.surjective (↑a⁻¹ * z.toAdd)
    refine ⟨x, ?_⟩
    change a * χ x = z.toAdd
    rw [hx, Units.mul_inv_cancel_left]

theorem scale_apply (a) (x) : χ.scale a x = (a : ZMod n) * χ x := rfl

end Character

variable {q} {p : Primes}

theorem LeastNr.unique {a b} (ha : LeastNr q p a) (hb : LeastNr q p b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨x, hx⟩ := hb.2 a h
    exact (ha.1 x hx).elim
  · assumption
  · obtain ⟨x, hx⟩ := ha.2 b h
    exact (hb.1 x hx).elim

theorem LeastNr.isUnit {a} (ha : LeastNr q p a) : IsUnit (a : ZMod q.val) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact ha.1 0 (by rw [h, zero_pow p.prop.ne_zero])

namespace Character

theorem eq_zero_iff (χ : Character q n) (a) :
    χ a = 0 ↔ ∃ x : ZMod q.val, x ^ n = a := by
  rw [apply_eq_zero]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    have h : IsUnit x := by
      apply isUnit_iff_ne_zero.mpr
      rintro rfl
      exact a.ne_zero (hx.symm.trans (zero_pow χ.pos.ne'))
    exact ⟨h.unit, Units.ext hx⟩

theorem exists_least (χ : Character q p.val) : ∃ a, LeastNr q p a := by
  classical
  have h : ∃ a : ℕ, ¬ ∃ x : ZMod q.val, x ^ p.val = a := by
    obtain ⟨u, hu⟩ := χ.surjective 1
    use u.val.val
    rw [ZMod.natCast_zmod_val, ← χ.eq_zero_iff, hu]
    exact one_ne_zero
  exact ⟨Nat.find h, not_exists.mp (Nat.find_spec h),
    fun _ hi => not_not.mp (Nat.find_min h hi)⟩

theorem Oriented.unique {χ ψ : Character q p.val} (hχ : χ.Oriented) (hψ : ψ.Oriented) :
    χ = ψ := by
  obtain ⟨a, x, ha, ex, hx⟩ := hχ
  obtain ⟨b, y, hb, ey, hy⟩ := hψ
  obtain rfl := ha.unique hb
  obtain rfl : x = y := Units.ext (ex.trans ey.symm)
  exact ext fun z => (χ.of_pivot ψ hy z).trans (by rw [hx, one_mul])

theorem exists_oriented (hq : 2 * p.val ∣ q.val - 1) :
    ∃ χ : Character q p.val, χ.Oriented := by
  obtain ⟨χ⟩ := nonempty q p.val hq
  obtain ⟨a, ha⟩ := χ.exists_least
  let x := ha.isUnit.unit
  have h : IsUnit (χ x) := by
    rw [isUnit_iff_ne_zero, Ne, χ.eq_zero_iff]
    exact not_exists.mpr ha.1
  exact ⟨χ.scale h.unit⁻¹, a, x, ha, rfl, h.unit.inv_mul⟩

end Character

open IsCyclotomicExtension

theorem fullAction_apply {ζ : fullField q} (h : ζ ^ q.val = 1)
    (g : Gal(fullField q/ℚ)) : g ζ = ζ ^ (fullAction q g).val.val := by
  have hζ := zeta_spec q.val ℚ (fullField q)
  have h0 : g (zeta q.val ℚ (fullField q)) = _ := (hζ.autToPow_spec ℚ g).symm
  obtain ⟨k, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one h
  rw [map_pow, h0, pow_right_comm]
  rfl

theorem K_le_full (q) (n) : K q n ≤ fullField q := by
  rintro _ ⟨x, -, rfl⟩
  exact x.property

theorem mem_K_iff (n) (x : fullField q) :
    (x : ℂ) ∈ K q n ↔ ∀ g ∈ powers q n, g x = x := by
  rw [← mem_fixedField_iff]
  exact ⟨fun ⟨_, h, e⟩ => Subtype.ext e ▸ h, fun h => ⟨x, h, rfl⟩⟩

def fullRes (q) (n) : Gal(fullField q/ℚ) →* Gal(K q n/ℚ) :=
  (identify q n).toMonoidHom.comp (QuotientGroup.mk' _)

theorem fullRes_surjective (q) (n) : Function.Surjective (fullRes q n) :=
  show Function.Surjective (identify q n ∘ QuotientGroup.mk' _) from
    (identify q n).surjective.comp (QuotientGroup.mk'_surjective _)

theorem fullRes_comm (g) (x : K q n) :
    inclusion (K_le_full q n) (fullRes q n g x) = g (inclusion (K_le_full q n) x) := by
  have : IsGalois ℚ (fixedField (powers q n)) :=
    IsGalois.of_fixedField_normal_subgroup _
  change inclusion (K_le_full q n) ((flatten q n).autCongr
    (g.restrictNormal (fixedField (powers q n))) x) = _
  obtain ⟨y, rfl⟩ := (flatten q n).surjective x
  rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  exact g.restrictNormal_commutes (fixedField (powers q n)) y

namespace Character
variable (χ : Character q n)

theorem κ_fullRes (g) : χ.κ (fullRes q n g) = χ.hom (fullAction q g) :=
  χ.exists_κ.choose_spec g

theorem κ_lower (h : m ∣ n) (g : Gal(K q n/ℚ)) (f : Gal(K q m/ℚ))
    (hfg : ∀ x, g (inclusion (K_mono q h) x) = inclusion (K_mono q h) (f x)) :
    ((χ.lower h).κ f).toAdd = ZMod.cast (χ.κ g).toAdd := by
  obtain ⟨g, rfl⟩ := fullRes_surjective q n g
  have he : f = fullRes q m g := by
    ext1 x
    apply (show Function.Injective (inclusion (K_le_full q m)) from (inclusion _).injective)
    rw [fullRes_comm]
    change inclusion (K_le_full q n) (inclusion (K_mono q h) (f x)) = _
    rw [← hfg, fullRes_comm]
    rfl
  rw [he, κ_fullRes, κ_fullRes]
  rfl

end Character

theorem roots_full {F : Type*} [Field F] [CharZero F] (f : F →+* F)
    (u : (ZMod q.val)ˣ)
    (h : ∀ ζ : F, IsPrimitiveRoot ζ q.val → f ζ = ζ ^ u.val.val)
    (i : fullField q →ₐ[ℚ] F) (x : fullField q) :
    f (i x) = i ((fullAction q).symm u x) := by
  have he : (f.toRatAlgHom.comp i) = i.comp ((fullAction q).symm u).toAlgHom := by
    have ht := zeta_spec q.val ℚ (fullField q)
    apply (ht.powerBasis ℚ).algHom_ext
    rw [ht.powerBasis_gen ℚ]
    change f (i _) = i ((fullAction q).symm u _)
    rw [fullAction_apply ht.pow_eq_one, map_pow, MulEquiv.apply_symm_apply]
    exact h _ (ht.map_of_injective (f := i) i.injective)
  exact DFunLike.congr_fun he x

namespace Character

variable (χ : Character q n)

theorem roots_K {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] (f : F →+* F)
    (u : (ZMod q.val)ˣ)
    (h : ∀ ζ : F, IsPrimitiveRoot ζ q.val → f ζ = ζ ^ u.val.val)
    (i : K q n →ₐ[ℚ] F) (x) :
    f (i x) = i (χ.κ.symm (χ.hom u) x) := by
  let := i.toRingHom.toAlgebra
  let := (inclusion (K_le_full q n)).toRingHom.toAlgebra
  let j := (IsAlgClosed.lift : fullField q →ₐ[K q n] F)
  have hj (x) : j (inclusion (K_le_full q n) x) = i x := j.commutes x
  have he : χ.κ.symm (χ.hom u) = fullRes q n ((fullAction q).symm u) := by
    apply χ.κ.injective
    rw [MulEquiv.apply_symm_apply, κ_fullRes, MulEquiv.apply_symm_apply]
  rw [he, ← hj, ← hj, fullRes_comm]
  exact roots_full f u h (j.restrictScalars ℚ) _

theorem abs_apply (g : Gal(AlgebraicClosure ℚ/ℚ)) :
    χ.abs g = χ.hom (cycMod ℚ q.val g) := rfl

theorem κ_abs (g : Gal(AlgebraicClosure ℚ/ℚ))
    (i : K q n →ₐ[ℚ] AlgebraicClosure ℚ) (x) :
    g (i x) = i (χ.κ.symm (χ.abs g) x) :=
  χ.roots_K g.toAlgHom.toRingHom (cycMod ℚ q.val g) (fun _ h => cycMod_spec g h.pow_eq_one) i x

theorem κ_eq_abs (i : K q n →ₐ[ℚ] AlgebraicClosure ℚ)
    (g : Gal(AlgebraicClosure ℚ/ℚ)) (f : Gal(K q n/ℚ))
    (h : ∀ x, i (f x) = g (i x)) :
    χ.κ f = χ.abs g := by
  apply χ.κ.symm.injective
  rw [MulEquiv.symm_apply_apply]
  ext1 x
  exact i.injective ((h x).trans (χ.κ_abs ..))

theorem abs_surjective : Function.Surjective χ.abs := by
  intro a
  obtain ⟨f, rfl⟩ := χ.κ.surjective a
  let i : K q n →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let := i.toRingHom.toAlgebra
  exact ⟨f.liftNormal _, (χ.κ_eq_abs i _ f
    (fun x => (f.liftNormal_commutes (AlgebraicClosure ℚ) x).symm)).symm⟩

open Filter Topology

theorem abs_open_ker : IsOpen (χ.abs.ker : Set Gal(AlgebraicClosure ℚ/ℚ)) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine mem_of_superset ((cycMod_open_ker ℚ q.val).mem_nhds
    (cycMod ℚ q.val).ker.one_mem) ?_
  intro g (hg : cycMod ℚ q.val g = 1)
  change χ.abs g = 1
  rw [abs_apply, hg, map_one]

theorem abs_lc : IsLocallyConstant χ.abs := by
  intro S
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have t : Tendsto (fun x => x / g) (𝓝 g) (𝓝 1) := by
    simpa using (show Continuous fun x => x / g by fun_prop).tendsto g
  filter_upwards [t (χ.abs_open_ker.mem_nhds χ.abs.ker.one_mem)] with x hx
  change χ.abs (x / g) = 1 at hx
  rw [map_div, div_eq_one] at hx
  exact show χ.abs x ∈ S from hx.symm ▸ (show χ.abs g ∈ S from hg)

open NumberField

include χ

theorem K_finrank : Module.finrank ℚ (K q n) = n := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr χ.κ.toEquiv]
  exact Nat.card_zmod _

theorem cyclic : IsCyclic Gal(K q n/ℚ) := χ.κ.isCyclic.mpr inferInstance

theorem totalReal : IsTotallyReal (K q n) := by
  constructor
  intro w
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  ext1 x
  have h (ζ : ℂ) (hζ : IsPrimitiveRoot ζ q.val) :
      starRingEnd ℂ ζ = ζ ^ (-1 : (ZMod q.val)ˣ).val.val := by
    change _ = ζ ^ (-1 : ZMod q.val).val
    rw [← Complex.inv_eq_conj (hζ.norm'_eq_one q.prop.ne_zero),
      ZMod.neg_val, _root_.ite_eq_right one_ne_zero, ZMod.val_one,
      pow_sub₀ ζ (hζ.ne_zero q.prop.ne_zero) q.prop.one_lt.le, hζ.pow_eq_one, pow_one]
    simp
  have t := χ.roots_K (starRingEnd ℂ) (-1) h w.embedding.toRatAlgHom x
  rw [χ.even, map_one] at t
  exact t

end Character

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor
