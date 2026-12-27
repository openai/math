module

public import Mathlib.Algebra.Module.ZMod

/-!
# Power classes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

universe u

namespace MakeKum

structure Package (m : ℕ) (A : Type u) [CommMonoid A] where
  G : Type u
  [grp : AddCommGroup G]
  mkClass : Aˣ →* Multiplicative G
  surj : Function.Surjective mkClass
  ker (a : Aˣ) : mkClass a = 1 ↔ ∃ b, b^m = a

/-- Seal the implementation for performance. -/
opaque pkg (m : ℕ) (A : Type u) [CommMonoid A] : Package m A :=
  let H := (powMonoidHom m : Aˣ →* Aˣ).range
  { G := Additive (Aˣ ⧸ H)
    mkClass := QuotientGroup.mk' H
    surj := QuotientGroup.mk'_surjective _
    ker := fun a => QuotientGroup.eq_one_iff a }

end MakeKum

/-- Units modulo mth powers, additive notation. -/
def Kum (m : ℕ) (A : Type u) [CommMonoid A] : Type u := (MakeKum.pkg m A).G

namespace Kum

variable {m n : ℕ} {A B C : Type*} [CommMonoid A] [CommMonoid B] [CommMonoid C]

instance : AddCommGroup (Kum m A) := (MakeKum.pkg m A).grp

variable (m)

def unitHom : Aˣ →* Multiplicative (Kum m A) := (MakeKum.pkg m A).mkClass

/-- Unit representative. -/
def unit (a : Aˣ) : Kum m A := (unitHom m a).toAdd

lemma surjective : Function.Surjective (unit m (A := A)) :=
  (MakeKum.pkg m A).surj

@[simp] lemma unit_one : unit m (1 : Aˣ) = 0 := map_one (unitHom m)
@[simp] lemma unit_mul (a b : Aˣ) : unit m (a*b) = unit m a + unit m b := map_mul (unitHom m) a b
@[simp] lemma unit_inv (a : Aˣ) : unit m a⁻¹ = -unit m a := map_inv (unitHom m) a
@[simp] lemma unit_div (a b : Aˣ) : unit m (a/b) = unit m a - unit m b := map_div (unitHom m) a b
@[simp] lemma unit_pow (a : Aˣ) (i : ℕ) : unit m (a^i) = i • unit m a := map_pow (unitHom m) a i
@[simp] lemma unit_zpow (a : Aˣ) (i : ℤ) : unit m (a^i) = i • unit m a := map_zpow (unitHom m) a i

@[simp] lemma unit_prod {ι : Type*} (s : Finset ι) (f : ι → Aˣ) :
    unit m (∏ i ∈ s, f i) = ∑ i ∈ s, unit m (f i) := by
  simp [unit, map_prod]

variable {m}

lemma unit_zero {a : Aˣ} : unit m a = 0 ↔ ∃ b, b^m = a :=
  (MakeKum.pkg m A).ker a

lemma unit_eq {a b : Aˣ} : unit m a = unit m b ↔ ∃ c, c^m*b = a := by
  rw [← sub_eq_zero, ← unit_div, unit_zero]
  simp only [eq_div_iff_mul_eq']

@[elab_as_elim] lemma induction {P : Kum m A → Prop} (unit : ∀ a, P (unit m a)) (x) : P x := by
  obtain ⟨x,rfl⟩ := surjective _ x
  exact unit x

lemma kill (x : Kum m A) : m • x = 0 := by
  obtain ⟨x,rfl⟩ := surjective _ x
  rw [← unit_pow, unit_zero]
  exact ⟨_, rfl⟩

instance : Module (ZMod m) (Kum m A) := AddCommGroup.zmodModule kill

section Lift

variable (m) {G : Type*} [AddGroup G]
  (f : Aˣ →* Multiplicative G) (h : ∀ a, f (a^m) = 1)

@[no_expose]
def lift (h : ∀ a, f (a^m) = 1) : Kum m A →+ G :=
  MonoidHom.toAdditive ((unitHom m).liftOfSurjective (surjective _) ⟨f,by
    intro a ha
    obtain ⟨b,rfl⟩ := unit_zero.mp ha
    exact h b⟩)

@[simp] lemma lift_unit (a : Aˣ) : lift m f h (unit m a) = (f a).toAdd := by
  let hk : (unitHom m).ker ≤ f.ker := by
    intro b hb
    obtain ⟨c,rfl⟩ := unit_zero.mp hb
    exact h c
  exact (unitHom m).liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv (surjective _)) ⟨f,hk⟩ a

end Lift

section Representative

/-- `x.Rep a` means x is represented by a (in particular a must be a unit). -/
def Rep (x : Kum m A) (a : A) : Prop := ∃ ha : IsUnit a, unit m ha.unit = x

variable {x y : Kum m A} {a b : A}

lemma Rep.isUnit (h : x.Rep a) : IsUnit a := h.choose
lemma Rep.eq (h : x.Rep a) : unit m h.isUnit.unit = x := h.choose_spec

lemma rep_iff (u : Aˣ) : x.Rep u ↔ unit m u = x := by
  exact ⟨fun h => by simpa using h.eq, fun e => ⟨u.isUnit,by simpa⟩⟩
lemma rep_unit (m : ℕ) (u : Aˣ) : (unit m u).Rep u := (rep_iff _).mpr rfl

lemma rep_exists (x : Kum m A) : ∃ a, x.Rep a := by
  obtain ⟨u,rfl⟩ := surjective _ x
  exact ⟨_, rep_unit _ _⟩

lemma Rep.unique (h : x.Rep a) (g : y.Rep b) (e : a = b) : x = y := by
  subst b
  exact h.eq.symm.trans g.eq

lemma Rep.zero : (0 : Kum m A).Rep 1 := by simpa using rep_unit m (1 : Aˣ)

lemma Rep.add (h : x.Rep a) (g : y.Rep b) : (x+y).Rep (a*b) :=
  (rep_iff (h.isUnit.unit * g.isUnit.unit)).mpr (by rw [unit_mul, h.eq, g.eq])

lemma Rep.pow (h : x.Rep a) (i : ℕ) : (i • x).Rep (a^i) :=
  (rep_iff (h.isUnit.unit ^ i)).mpr (by rw [unit_pow, h.eq])

lemma Rep.sum {ι : Type*} {x : ι → Kum m A} {a : ι → A} {s : Finset ι}
    (h : ∀ i ∈ s, (x i).Rep (a i)) : (∑ i ∈ s, x i).Rep (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact Rep.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact Rep.add (h i (by simp)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Rep.eq_iff (h : x.Rep a) (g : y.Rep b) : x = y ↔ ∃ c : A, c^m*b = a := by
  have : x = y ↔ unit m h.isUnit.unit = unit m g.isUnit.unit := by rw [h.eq,g.eq]
  rw [this, unit_eq]
  refine ⟨?_,?_⟩
  · rintro ⟨c,e⟩
    exact ⟨c, congrArg Units.val e⟩
  · rintro ⟨c,e⟩
    by_cases hm : m = 0
    · subst m
      exact ⟨1, Units.ext (by simpa using e)⟩
    have hu : IsUnit (c^m*b) := e ▸ h.isUnit
    have hc := (isUnit_pow_iff hm).mp (isUnit_of_mul_isUnit_left hu)
    exact ⟨hc.unit, Units.ext e⟩

lemma Rep.zero_iff (h : x.Rep a) : x = 0 ↔ ∃ c : A, c^m = a := by
  rw [h.eq_iff Rep.zero]
  simp only [mul_one]

lemma unit_zero' {a : Aˣ} : unit m a = 0 ↔ ∃ b : A, b^m = a := (rep_unit _ _).zero_iff

end Representative

section Field
variable {F : Type*} [CommGroupWithZero F] {x y : Kum m F} {a b : F}

lemma Rep.ne (h : x.Rep a) : a ≠ 0 := h.isUnit.ne_zero

lemma Rep.neg (h : x.Rep a) : (-x).Rep a⁻¹ := by
  simpa using (rep_iff (h.isUnit.unit⁻¹)).mpr (show unit m _ = -x by rw [unit_inv,h.eq])

lemma Rep.sub (h : x.Rep a) (g : y.Rep b) : (x-y).Rep (a/b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact h.add g.neg

lemma Rep.zpow (h : x.Rep a) (i : ℤ) : (i • x).Rep (a^i) := by
  simpa using (rep_iff (h.isUnit.unit^i)).mpr (show unit m _ = i • x by rw [unit_zpow,h.eq])

end Field

section Map
variable {H : Type*} [FunLike H A B] [MonoidHomClass H A B]

/-- Induced map. Accepts e.g. algebra and ring homs too. -/
def map (f : H) : Kum m A →+ Kum m B :=
  lift m ((unitHom m).comp (Units.map (f : A →* B))) (fun a =>
    unit_zero.mpr ⟨_, (map_pow _ a m).symm⟩)

@[simp] lemma map_unit (f : H) (a : Aˣ) :
    map f (unit m a) = unit m (Units.map (f : A →* B) a) :=
  lift_unit _ _ _ _

lemma Rep.map {x : Kum m A} {a} (h : x.Rep a) (f : H) : (map f x).Rep (f a) :=
  (rep_iff (Units.map (f : A →* B) h.isUnit.unit)).mpr (by rw [← map_unit, h.eq])

variable {H' : Type*} [FunLike H' B C] [MonoidHomClass H' B C]
  {H'' : Type*} [FunLike H'' A C] [MonoidHomClass H'' A C]

lemma map_map (f : H) (g : H') (h : H'') (e : ∀ a, g (f a) = h a)
    (x : Kum m A) : map g (map f x) = map h x := by
  obtain ⟨a,ha⟩ := x.rep_exists
  exact ((ha.map f).map g).unique (ha.map h) (e a)

lemma map_congr (f : H) {G : Type*} [FunLike G A B] [MonoidHomClass G A B]
    (g : G) (e : ∀ a, f a = g a) (x : Kum m A) : map f x = map g x := by
  obtain ⟨a,ha⟩ := x.rep_exists
  exact (ha.map f).unique (ha.map g) (e a)

lemma map_comm {D : Type*} [CommMonoid D]
    {G₁ : Type*} [FunLike G₁ A D] [MonoidHomClass G₁ A D]
    {G₂ : Type*} [FunLike G₂ D C] [MonoidHomClass G₂ D C]
    (f : H) (g : H') (h : G₁) (j : G₂)
    (e : ∀ a, g (f a) = j (h a)) (x : Kum m A) :
    map g (map f x) = map j (map h x) := by
  obtain ⟨a,ha⟩ := x.rep_exists
  exact ((ha.map f).map g).unique ((ha.map h).map j) (e a)

lemma map_inverse (f : H) {G : Type*} [FunLike G B A] [MonoidHomClass G B A]
    (g : G) (e : ∀ a, g (f a) = a) (x : Kum m A) : map g (map f x) = x := by
  obtain ⟨a,ha⟩ := x.rep_exists
  exact ((ha.map f).map g).unique ha (e a)

end Map

lemma map_id {G : Type*} [FunLike G A A] [MonoidHomClass G A A]
    (f : G) (e : ∀ a, f a = a) (x : Kum m A) : map f x = x := by
  obtain ⟨a,ha⟩ := x.rep_exists
  exact (ha.map f).unique ha (e a)

lemma map_bijective {H : Type*} [FunLike H A B] [MonoidHomClass H A B]
    {f : H} (hf : Function.Bijective f) : Function.Bijective (map (m := m) f) := by
  let e := MulEquiv.ofBijective (f : A →* B) hf
  have h : Function.LeftInverse (map (m := m) e.symm) (map f) := map_inverse f _ e.symm_apply_apply
  have h' : Function.RightInverse (map (m := m) e.symm) (map f) := map_inverse _ f e.apply_symm_apply
  exact ⟨h.injective,h'.surjective⟩

section Transition

/-- Change exponent, project. -/
def down (h : m ∣ n) : Kum n A →+ Kum m A :=
  lift n (unitHom m) (fun a =>
    unit_zero.mpr ⟨a^(n/m), by rw [← pow_mul,Nat.div_mul_cancel h]⟩)

@[simp] lemma down_unit (h : m ∣ n) (u : Aˣ) : down h (unit n u) = unit m u :=
  lift_unit _ _ _ _

lemma Rep.down {x : Kum n A} {a} (h : x.Rep a) (d : m ∣ n) : (down d x).Rep a :=
  (rep_iff h.isUnit.unit).mpr (by rw [← down_unit d,h.eq])

/-- Change exponent, raise by n/m. Both exponents zero gives trivial map. -/
def up (h : m ∣ n) : Kum m A →+ Kum n A :=
  lift m ((unitHom n).comp (powMonoidHom (n/m))) (fun a =>
    unit_zero.mpr ⟨a, (by show a^n = (a^m)^(n/m); rw [← pow_mul, Nat.mul_div_cancel' h])⟩)

lemma up_unit (h : m ∣ n) (u : Aˣ) : up h (unit m u) = unit n (u^(n/m)) :=
  lift_unit _ _ _ _

lemma Rep.up {x : Kum m A} {a} (h : x.Rep a) (d : m ∣ n) : (up d x).Rep (a^(n/m)) :=
  (rep_iff (h.isUnit.unit ^ _)).mpr (by rw [← up_unit d, h.eq])

variable {H : Type*} [FunLike H A B] [MonoidHomClass H A B]

lemma map_down (f : H) (h : m ∣ n) (x : Kum n A) : map f (down h x) = down h (map f x) := by
  obtain ⟨u,rfl⟩ := surjective _ x
  simp

lemma map_up (f : H) (h : m ∣ n) (x : Kum m A) : map f (up h x) = up h (map f x) := by
  obtain ⟨u,rfl⟩ := surjective _ x
  rw [map_unit, up_unit, map_unit, up_unit, map_pow]

end Transition

section Pi
variable {ι : Type*} {R : ι → Type*} [∀ i, CommMonoid (R i)]

lemma pi_bijective :
    Function.Bijective (fun x : Kum m (∀ i, R i) => fun i => map (Pi.evalMonoidHom R i) x) := by
  constructor
  · intro x y e
    obtain ⟨a,ha⟩ := x.rep_exists
    obtain ⟨b,hb⟩ := y.rep_exists
    have h (i) : ∃ c, c ^ m * b i = a i :=
      ((ha.map _).eq_iff (hb.map _)).mp (congrFun e i)
    choose c hc using h
    exact (ha.eq_iff hb).mpr ⟨c, funext hc⟩
  · intro x
    choose u hu using fun i => surjective _ (x i)
    let a : (∀ i, R i)ˣ := ⟨fun i => u i, fun i => ↑(u i)⁻¹,
      funext fun i => (u i).mul_inv, funext fun i => (u i).inv_mul⟩
    refine ⟨unit m a, funext fun i => ?_⟩
    exact (map_unit _ _).trans (hu i)

lemma family_bijective {H : ι → Type*} [∀ i, FunLike (H i) A (R i)]
    [∀ i, MonoidHomClass (H i) A (R i)] (f : ∀ i, H i)
    (hf : Function.Bijective (fun a => fun i => f i a)) :
    Function.Bijective (fun x : Kum m A => fun i => map (f i) x) := by
  let g := MonoidHom.pi fun i => (f i : A →* R i)
  have : Function.Bijective g := hf
  have e : (fun x i => map (Pi.evalMonoidHom R i) x) ∘ (map (m := m) g) =
      (fun x i => map (f i) x) := funext fun x =>
    funext fun i => map_map g _ _ (fun _ => rfl) x
  rw [← e]
  exact pi_bijective.comp (map_bijective this)

end Pi

section Action
variable (G : Type*) [Monoid G] [MulDistribMulAction G A]

/-- Use with `letI : DistribMulAction G (Kum m A) := Kum.action G`. -/
@[instance_reducible]
def action : DistribMulAction G (Kum m A) where
  smul g := map (MulDistribMulAction.toMonoidHom A g)
  one_smul := map_id _ (one_smul G)
  mul_smul g h x := (map_map _ _ _ (fun a => (mul_smul g h a).symm) x).symm
  smul_zero _ := map_zero _
  smul_add _ := map_add _

variable {G}
attribute [local instance] action

lemma smul_def (g : G) (x : Kum m A) : g • x = map (MulDistribMulAction.toMonoidHom A g) x :=
  rfl

lemma Rep.smul {x : Kum m A} {a} (h : x.Rep a) (g : G) : (g • x).Rep (g • a) :=
  h.map (MulDistribMulAction.toMonoidHom A g)

end Action

end Kum
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
