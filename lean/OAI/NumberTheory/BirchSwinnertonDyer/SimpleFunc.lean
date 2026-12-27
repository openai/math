module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WInt
public import Mathlib.MeasureTheory.Function.SimpleFunc

/-!
# Simple functions and localization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace MeasureTheory.SimpleFunc
open _root_.MeasureTheory _root_.MeasureTheory.SimpleFunc

variable {X Y A B C : Type*} [MeasurableSpace X] [MeasurableSpace Y]

section ring

variable [Semiring A] [Semiring B]

@[simps] def evalRingHom (x : X) : SimpleFunc X A →+* A where
  toFun f := f x
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simps] def constRingHom (X : Type*) [MeasurableSpace X] : A →+* SimpleFunc X A where
  toFun := const X
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simps] def mapRingHom (g : A →+* B) : SimpleFunc X A →+* SimpleFunc X B where
  toFun := map g
  map_one' := ext fun _ => map_one g
  map_zero' := ext fun _ => map_zero g
  map_mul' _ _ := ext fun _ => _root_.map_mul g _ _
  map_add' _ _ := ext fun _ => _root_.map_add g _ _

@[simps] def compRingHom (g : X → Y) (hg : Measurable g) : SimpleFunc Y A →+* SimpleFunc X A where
  toFun f := f.comp g hg
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end ring

theorem pointwise_choice [Nonempty B] (P : A → B → Prop) (f : SimpleFunc X A)
    (h : ∀ x, ∃ b, P (f x) b) : ∃ g : SimpleFunc X B, ∀ x, P (f x) (g x) :=
  ⟨f.map (fun a => Classical.epsilon (P a)), fun x => Classical.epsilon_spec (h x)⟩

theorem pointwise_choice₂ [Nonempty C] (P : A → B → C → Prop) (f : SimpleFunc X A)
    (g : SimpleFunc X B) (h : ∀ x, ∃ c, P (f x) (g x) c) :
    ∃ k : SimpleFunc X C, ∀ x, P (f x) (g x) (k x) :=
  pointwise_choice (fun ab => P ab.1 ab.2) (f.pair g) h

theorem dvd_iff [Monoid A] (f g : SimpleFunc X A) :
    f ∣ g ↔ ∀ x, f x ∣ g x := by
  constructor
  · rintro ⟨k,rfl⟩ x
    exact dvd_mul_right _ (k x)
  · intro h
    obtain ⟨k,hk⟩ := pointwise_choice₂ (fun a b c => b = a * c) f g h
    exact ⟨k, ext hk⟩

theorem isUnit_iff [CommMonoid A] (f : SimpleFunc X A) : IsUnit f ↔ ∀ x, IsUnit (f x) := by
  simp only [isUnit_iff_dvd_one]
  exact dvd_iff _ _

theorem mem_range_map [Nonempty A] (g : A → B) (f : SimpleFunc X B) :
    f ∈ Set.range (map g) ↔ ∀ x, f x ∈ Set.range g := by
  constructor
  · rintro ⟨k,rfl⟩ x
    exact ⟨k x,rfl⟩
  · intro h
    obtain ⟨k,hk⟩ := pointwise_choice (fun b a => g a = b) f h
    exact ⟨k, ext hk⟩

theorem map_surjective_of_surjective {g : A → B} (hg : Function.Surjective g) :
    Function.Surjective (map g : SimpleFunc X A → _) := by
  choose i hi using hg
  exact fun f => ⟨f.map i, ext fun x => hi (f x)⟩

open Filter

theorem eventually_pointwise (f : SimpleFunc X A) {l : Filter B} (P : A → B → Prop)
    (h : ∀ x, ∀ᶠ b in l, P (f x) b) : ∀ᶠ b in l, ∀ x, P (f x) b := by
  simpa only [Set.forall_mem_range] using
    (eventually_all_finite f.finite_range (p := P)).mpr (Set.forall_mem_range.mpr h)

theorem eventually_pointwise₂ (f : SimpleFunc X A) (g : SimpleFunc X B)
    {l : Filter C} (P : A → B → C → Prop) (h : ∀ x, ∀ᶠ c in l, P (f x) (g x) c) :
    ∀ᶠ c in l, ∀ x, P (f x) (g x) c :=
  eventually_pointwise (f.pair g) (fun ab => P ab.1 ab.2) h

section loc

variable [CommSemiring A] [CommSemiring B] [Algebra A B]

/-- Pointwise algebra structure. Not a global instance to avoid diamonds
for nested simple functions. -/
abbrev pointwiseAlgebra : Algebra (SimpleFunc X A) (SimpleFunc X B) :=
  (mapRingHom (algebraMap A B)).toAlgebra

attribute [local instance] pointwiseAlgebra

theorem pointwise_algebraMap_apply (f : SimpleFunc X A) (x : X) :
    algebraMap _ (SimpleFunc X B) f x = algebraMap A B (f x) := rfl

variable (B) (z : A) [IsLocalization.Away z B]

private theorem eventually_surj (b : B) :
    ∀ᶠ n : ℕ in atTop, ∃ a, b * algebraMap A B z ^ n = algebraMap A B a := by
  obtain ⟨n,a,e⟩ := IsLocalization.Away.surj z b
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨a * z^k, by rw [pow_add, ← mul_assoc, e, _root_.map_mul, _root_.map_pow]⟩

private theorem eventually_eq (a b : A) (h : algebraMap A B a = algebraMap A B b) :
    ∀ᶠ n : ℕ in atTop, z^n * a = z^n * b := by
  obtain ⟨n,e⟩ := IsLocalization.Away.exists_of_eq z h
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add, mul_assoc, mul_assoc, e]

theorem pointwise_isLocalization_away :
    IsLocalization.Away (const X z) (SimpleFunc X B) := by
  apply IsLocalization.Away.mk
  · exact (isUnit_iff _).mpr fun _ => IsLocalization.Away.algebraMap_isUnit (S := B) z
  · intro f
    let P (n : ℕ) (b : B) (a : A) := b * algebraMap A B z ^ n = algebraMap A B a
    obtain ⟨n,hn⟩ := (eventually_pointwise f (fun b n => ∃ a, P n b a)
      (l := atTop) (fun _ => eventually_surj B z _)).exists
    obtain ⟨g,hg⟩ := pointwise_choice (P n) f hn
    exact ⟨n,g, ext hg⟩
  · intro f g h
    obtain ⟨n,hn⟩ := (eventually_pointwise₂ f g (l := (atTop : Filter ℕ))
      (fun a b n => z^n * a = z^n * b)
      (fun x => eventually_eq B z _ _ (DFunLike.congr_fun h x))).exists
    exact ⟨n, ext hn⟩

end loc

end MeasureTheory.SimpleFunc

namespace BSD.P3.WLoc

open _root_.MeasureTheory MeasureTheory Common.Hodge

variable {X : Type*} [MeasurableSpace X] {p : Nat.Primes} {n : ℕ}

instance : Algebra (SimpleFunc X (WInt p n)) (SimpleFunc X (WLoc p n)) :=
  SimpleFunc.pointwiseAlgebra

instance : IsLocalization.Away (SimpleFunc.const X (WInt.z p n)) (SimpleFunc X (WLoc p n)) :=
  SimpleFunc.pointwise_isLocalization_away _ _

theorem simple_smul_apply (f : SimpleFunc X (WInt p n)) (g : SimpleFunc X (WLoc p n)) (x : X) :
    (f • g) x = f x • g x := by
  rw [Algebra.smul_def, Algebra.smul_def]
  rfl

instance {R : Type*} [SMul R (WInt p n)] [SMul R (WLoc p n)]
    [IsScalarTower R (WInt p n) (WLoc p n)] :
    IsScalarTower R (SimpleFunc X (WInt p n)) (SimpleFunc X (WLoc p n)) where
  smul_assoc r f g := SimpleFunc.ext fun x => by
    rw [simple_smul_apply, SimpleFunc.smul_apply, SimpleFunc.smul_apply,
      simple_smul_apply, smul_assoc]

theorem simple_algebraMap_apply (f : SimpleFunc X (WInt p n)) (x : X) :
    algebraMap _ (SimpleFunc X (WLoc p n)) f x = ι (f x) := rfl

theorem simple_algebraMap_injective :
    Function.Injective
      (algebraMap (SimpleFunc X (WInt p n)) (SimpleFunc X (WLoc p n))) :=
  fun _ _ h => SimpleFunc.ext fun x => ι_injective (DFunLike.congr_fun h x)

end BSD.P3.WLoc

end OAI.NumberTheory.BirchSwinnertonDyer
