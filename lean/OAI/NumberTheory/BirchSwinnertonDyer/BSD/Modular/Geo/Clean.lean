module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Kum
public import Mathlib.RingTheory.LaurentSeries

/-!
# Unramified power classes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open LaurentSeries

variable {K k A B : Type*} [Field K] [Field k] [CommRing A] [CommRing B]

/-- Apply to coefficients. -/
def laurMap (f : A →+* B) : A⸨X⸩ →+* B⸨X⸩ where
  toFun x := x.map f
  map_add' _ _ := HahnSeries.map_add (f : A →+ B)
  map_mul' _ _ := HahnSeries.map_mul (f : A →ₙ+* B)
  map_zero' := by ext; simp
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom

lemma laurMap_coeff (f : A →+* B) (x : A⸨X⸩) (i) :
    (laurMap f x).coeff i = f (x.coeff i) := rfl
lemma laurMap_single (f : A →+* B) (a : A) (i) :
    laurMap f (HahnSeries.single i a) = HahnSeries.single i (f a) :=
  HahnSeries.map_single (f : ZeroHom A B)
lemma laurMap_C (f : A →+* B) (a : A) :
    laurMap f (HahnSeries.C a) = HahnSeries.C (f a) :=
  laurMap_single f a 0
lemma laurMap_algebraMap (f : K →+* k) (x : K) :
    laurMap f (algebraMap _ _ x) = algebraMap _ _ (f x) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply, laurMap_C]

lemma laurMap_powerSeries (f : A →+* B) (x : PowerSeries A) :
    laurMap f x = (PowerSeries.map f x : B⸨X⸩) := by
  ext i
  rw [laurMap_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs <;> simp

lemma laurMap_order (f : K →+* k) (x : K⸨X⸩) : (laurMap f x).order = x.order := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [laurMap_coeff]
    rwa [map_ne_zero, Ne, HahnSeries.coeff_order_eq_zero]
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rwa [← map_ne_zero f, ← laurMap_coeff, Ne, HahnSeries.coeff_order_eq_zero, map_eq_zero]

namespace Kum
variable {m n : ℕ}

@[no_expose]
private def windUnit : K⸨X⸩ˣ →* Multiplicative (ZMod m) where
  toFun u := .ofAdd u.val.order
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _),
      Int.cast_add]; rfl

/-- Order character. -/
@[no_expose]
def wind : Kum m K⸨X⸩ →+ ZMod m :=
  lift m windUnit (fun a => by
    rw [map_pow]
    change Multiplicative.ofAdd (m • (windUnit (m := m) a).toAdd) = _
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl)

lemma Rep.wind {x : Kum m K⸨X⸩} {a} (h : x.Rep a) : wind x = ↑a.order := by
  rw [← h.eq, Kum.wind, lift_unit]; rfl

lemma Rep.wind_zero {x : Kum m K⸨X⸩} {a} (h : x.Rep a) :
    Kum.wind x = 0 ↔ (m : ℤ) ∣ a.order := by
  rw [h.wind, ZMod.intCast_zmod_eq_zero_iff_dvd]

variable (K)

/-- Unramified classes, by orders under all Laurent probes. -/
def Clean [Algebra K A] (x : Kum m A) : Prop :=
  ∀ f : A →ₐ[K] K⸨X⸩, wind (map f x) = 0

variable [Algebra K A]

lemma Rep.clean_iff {x : Kum m A} {a} (h : x.Rep a) :
    Clean K x ↔ ∀ f : A →ₐ[K] K⸨X⸩, (m : ℤ) ∣ (f a).order :=
  forall_congr' fun f => (h.map f).wind_zero

lemma clean_unit (u : Aˣ) :
    Clean K (unit m u) ↔ ∀ f : A →ₐ[K] K⸨X⸩, (m : ℤ) ∣ (f u).order :=
  (rep_unit _ _).clean_iff K

variable {K} {x y : Kum m A}

lemma Clean.order (h : Clean K x) {a} (ha : x.Rep a)
    (f : A →ₐ[K] K⸨X⸩) : (m : ℤ) ∣ (f a).order := (ha.clean_iff K).mp h f

lemma Clean.zero : Clean K (0 : Kum m A) := fun _ => by rw [map_zero,map_zero]

lemma Clean.add (h : Clean K x) (g : Clean K y) : Clean K (x+y) :=
  fun _ => by rw [map_add,map_add,h,g,add_zero]

lemma Clean.neg (h : Clean K x) : Clean K (-x) :=
  fun _ => by rw [map_neg,map_neg,h,neg_zero]

lemma Clean.sub (h : Clean K x) (g : Clean K y) : Clean K (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma Clean.nsmul (h : Clean K x) (n : ℕ) : Clean K (n • x) :=
  fun _ => by rw [map_nsmul,map_nsmul,h,smul_zero]

lemma Clean.zsmul (h : Clean K x) (n : ℤ) : Clean K (n • x) :=
  fun _ => by rw [map_zsmul,map_zsmul,h,smul_zero]

lemma Clean.sum {ι : Type*} (s : Finset ι) (x : ι → Kum m A)
    (h : ∀ i ∈ s, Clean K (x i)) : Clean K (∑ i ∈ s, x i) := by
  intro f
  rw [map_sum,map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi f

variable (K m A) in
def cleanSub : AddSubgroup (Kum m A) where
  carrier := {x | Clean K x}
  zero_mem' := Clean.zero
  add_mem' := Clean.add
  neg_mem' := Clean.neg

variable {F : Type*} [FunLike F A B] [RingHomClass F A B]

lemma Clean.semilinear [Algebra k B] (h : Clean K x) (f : F) (σ : K ≃+* k)
    (he : ∀ a, f (algebraMap K A a) = algebraMap _ _ (σ a)) : Clean k (map f x) := by
  obtain ⟨a,ha⟩ := x.rep_exists
  rw [(ha.map f).clean_iff k]
  intro g
  let φ : A →ₐ[K] K⸨X⸩ :=
    { (laurMap σ.symm.toRingHom).comp (g.toRingHom.comp (f : A →+* B)) with
      commutes' a := by
        change laurMap σ.symm.toRingHom (g (f _)) = _
        rw [he, g.commutes, laurMap_algebraMap,
          show σ.symm.toRingHom (σ a) = a from σ.symm_apply_apply a] }
  rw [← laurMap_order σ.symm.toRingHom]
  exact h.order ha φ

lemma Clean.linear [Algebra K B] (h : Clean K x) (f : F)
    (he : ∀ a, f (algebraMap K A a) = algebraMap K B a) : Clean K (map f x) :=
  h.semilinear f (RingEquiv.refl K) he

lemma Clean.map [Algebra K B] (h : Clean K x) (f : A →ₐ[K] B) : Clean K (map f x) :=
  h.linear f f.commutes

lemma Clean.down {x : Kum n A} (h : Clean K x) (d : m ∣ n) : Clean K (down d x) := by
  obtain ⟨a,ha⟩ := x.rep_exists
  rw [(ha.down d).clean_iff K]
  exact fun f => dvd_trans (Int.natCast_dvd_natCast.mpr d) (h.order ha f)

lemma Clean.up (h : Clean K x) (d : m ∣ n) : Clean K (up d x) := by
  obtain ⟨a,ha⟩ := x.rep_exists
  rw [(ha.up d).clean_iff K]
  intro f
  rw [map_pow, HahnSeries.order_pow,nsmul_eq_mul]
  have he : (n : ℤ) = ↑(n/m) * (m : ℤ) := by exact_mod_cast (Nat.div_mul_cancel d).symm
  exact dvd_trans (dvd_of_eq he) (mul_dvd_mul_left _ (h.order ha f))

end Kum
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
