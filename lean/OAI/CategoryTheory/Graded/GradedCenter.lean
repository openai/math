import Mathlib.Algebra.Algebra.Subalgebra.Pi
import OAI.CategoryTheory.Graded.GradedGeneration

/-!
Degree-zero endomorphisms and central families act on graded morphisms and transport along
isomorphisms.
-/

/-! ## Central elements, isomorphisms -/

namespace OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
set_option genInjectivity false

variable {S T U : GradedCategory}
variable {x y z w : S}

lemma mul_add (a : S.h y z) (b c : S.h x y) :
    a ▪ (b+c) = a ▪ b + a ▪ c := map_add ..

lemma add_mul (a b : S.h y z) (c : S.h x y) :
    (a+b) ▪ c = a ▪ c + b ▪ c := map_add (S.mul.flip c) ..

lemma sub_mul (a b : S.h y z) (c : S.h x y) :
    (a-b) ▪ c = a ▪ c - b ▪ c := map_sub (S.mul.flip c) ..

lemma mul_smul (a : S.h y z) (t : ℂ) (b : S.h x y) :
    a ▪ (t • b) = t • (a ▪ b) := map_smul ..

lemma smul_mul (t : ℂ) (a : S.h y z) (b : S.h x y) :
    (t • a) ▪ b = t • (a ▪ b) := map_smul (S.mul.flip b) ..

/-- Degree-zero endomorphisms. -/
def EndZero (S : GradedCategory) (x : S) : Type := (S.homogeneousPart x x 0)

namespace EndZero

def cls (a : S.EndZero x) : S.h x x := a.1

theorem ext {a b : S.EndZero x} (h : a.cls = b.cls) : a = b := Subtype.ext h

lemma grade (a : S.EndZero x) : S.IsHomogeneous 0 a.cls := a.2

def mk (a : S.h x x) (h : S.IsHomogeneous 0 a) : S.EndZero x := ⟨a, h⟩

instance : Ring (S.EndZero x) where
  toAddCommGroup := inferInstanceAs (AddCommGroup (S.homogeneousPart x x 0))
  mul a b := mk (a.cls ▪ b.cls) (a.grade.mulL b.grade)
  one := mk (S.one _) (S.one_g _)
  mul_assoc _ _ _ := ext (S.assoc ..)
  mul_one _ := ext (S.mul_one ..)
  one_mul _ := ext (S.one_mul ..)
  left_distrib a b c := ext (mul_add a.cls b.cls c.cls)
  right_distrib a b c := ext (add_mul a.cls b.cls c.cls)
  zero_mul _ := ext (GradedCategory.zero_mul _)
  mul_zero _ := ext (GradedCategory.mul_zero _)

instance : Module ℂ (S.EndZero x) :=
  inferInstanceAs (Module ℂ (S.homogeneousPart x x 0))

instance : Algebra ℂ (S.EndZero x) :=
  Algebra.ofModule (fun _ _ _ => ext (smul_mul ..)) (fun _ _ _ => ext (mul_smul ..))

lemma one_cls : (1 : S.EndZero x).cls = S.one x := rfl

lemma add_cls (a b : S.EndZero x) : (a+b).cls = a.cls + b.cls := rfl

lemma sub_cls (a b : S.EndZero x) : (a-b).cls = a.cls - b.cls := rfl

lemma smul_cls (z : ℂ) (a : S.EndZero x) : (z • a).cls = z • a.cls := rfl

lemma mul_cls (a b : S.EndZero x) : (a*b).cls = a.cls ▪ b.cls := rfl

lemma cancel_left {z : S.EndZero y} (u : IsUnit z) {a b : S.h x y}
    (h : z.cls ▪ a = z.cls ▪ b) : a = b := by
  obtain ⟨w, e⟩ := u.exists_left_inv
  have h' := congrArg (S.mul w.cls) h
  simpa only [← S.assoc, ← mul_cls, e, one_cls, S.one_mul] using h'

end EndZero

def centerAlg (S : GradedCategory) : Subalgebra ℂ (∀ x, S.EndZero x) where
  carrier := {z | ∀ {x y} (a : S.h x y), (z y).cls ▪ a = a ▪ (z x).cls}
  add_mem' {z w} g h {x y} a := by
    change ((z y).cls + (w y).cls) ▪ a = a ▪ ((z x).cls + (w x).cls)
    rw [add_mul, mul_add, g a, h a]
  mul_mem' {z w} g h {x y} a := by
    change ((z y).cls ▪ (w y).cls) ▪ a = a ▪ (z x).cls ▪ (w x).cls
    rw [S.assoc, h a, ← S.assoc, g a, S.assoc]
  algebraMap_mem' t {x y} a := by
    rw [Pi.algebraMap_apply, Pi.algebraMap_apply,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rw [EndZero.smul_cls, EndZero.smul_cls, smul_mul, mul_smul, EndZero.one_cls, EndZero.one_cls,
      S.one_mul, S.mul_one]

/-- Degree-zero natural endomorphisms of identity. -/
def Center (S : GradedCategory) := ↥(centerAlg S)

instance : CommRing S.Center where
  toRing := inferInstanceAs (Ring S.centerAlg)
  mul_comm a b := Subtype.ext (funext fun x => EndZero.ext (a.2 (b.1 x).cls))

instance : Algebra ℂ S.Center := inferInstanceAs (_root_.Algebra ℂ S.centerAlg)

def component (x : S) : S.Center →ₐ[ℂ] S.EndZero x :=
  (Pi.evalAlgHom ℂ (fun y => S.EndZero y) x).comp (S.centerAlg.val)

namespace Center

def mk (z : ∀ x, S.EndZero x)
    (nat : ∀ {x y} (a : S.h x y), (z y).cls ▪ a = a ▪ (z x).cls) :
    S.Center := ⟨z, nat⟩

lemma ext {z w : S.Center} (h : ∀ x, component x z = component x w) : z = w :=
  Subtype.ext (funext h)

def lift {A : Type} [Ring A] [_root_.Algebra ℂ A] (z : ∀ x, A →ₐ[ℂ] S.EndZero x)
    (nat : ∀ t {x y} (a : S.h x y), (z y t).cls ▪ a = a ▪ (z x t).cls) :
    A →ₐ[ℂ] S.Center where
  toFun t := mk (fun x => z x t) (nat t)
  map_zero' := ext fun x => map_zero (z x)
  map_one' := ext fun x => map_one (z x)
  map_add' t u := ext fun x => map_add (z x) t u
  map_mul' t u := ext fun x => map_mul (z x) t u
  commutes' t := ext fun x => (z x).commutes t

lemma nat (z : S.Center) (a : S.h x y) :
    (component y z).cls ▪ a = a ▪ (component x z).cls := z.2 a

/-- Central action on Hom. -/
def act (z : S.Center) : S.h x y →ₗ[ℂ] S.h x y :=
  S.mul (component y z).cls

lemma act_left (z : S.Center) (a : S.h x y) :
    z.act a = (component y z).cls ▪ a := rfl

lemma act_right (z : S.Center) (a : S.h x y) :
    z.act a = a ▪ (component x z).cls := z.nat a

lemma act_id (z : S.Center) (x : S) :
    z.act (S.one x) = (component x z).cls := S.mul_one _

lemma act_grade (z : S.Center) {a : S.h x y} {d} (h : S.IsHomogeneous d a) :
    S.IsHomogeneous d (z.act a) := (component y z).grade.mulL h

lemma act_outer (z : S.Center) (a : S.h y w) (b : S.h x y) :
    z.act a ▪ b = z.act (a ▪ b) := S.assoc ..

lemma act_inner (z : S.Center) (a : S.h y w) (b : S.h x y) :
    a ▪ z.act b = z.act (a ▪ b) := by rw [act_right,act_right,S.assoc]

lemma one_act (a : S.h x y) : (1 : S.Center).act a = a := S.one_mul a

lemma mul_act (z w : S.Center) (a : S.h x y) :
    (z*w).act a = z.act (w.act a) := S.assoc ..

lemma orthogonal (t : S.Center) {z w} (sep : IsUnit (z-w))
    (a : component x t = component x z) (b : component y t = component y w) :
    S.Orthogonal x y := by
  constructor
  · have h (f : S.h x y) : f = 0 := by
      apply EndZero.cancel_left (sep.map (component y))
      rw [mul_zero, map_sub, EndZero.sub_cls, sub_mul, sub_eq_zero, z.nat, ← a, ← b, t.nat]
    exact ⟨fun f g => (h f).trans (h g).symm⟩
  · have h (f : S.h y x) : f = 0 := by
      apply EndZero.cancel_left (sep.map (component x))
      rw [mul_zero, map_sub, EndZero.sub_cls, sub_mul, sub_eq_zero, w.nat, ← a, ← b, t.nat]
    exact ⟨fun f g => (h f).trans (h g).symm⟩

end Center

section
variable {z w : S.Center}

lemma GeneratedBy.component {P} (h : S.GeneratedBy x P)
    (f : ∀ y d, P y d → component y z = component y w) :
    component x z = component x w := by
  apply EndZero.ext
  apply h.detects_out
  intro y d p m _
  rw [z.nat, w.nat, f y d m]

lemma GeneratedByOne.component {d} (h : S.GeneratedByOne x y d)
    (e : component y z = component y w) : component x z = component x w :=
  h.map_generation.component (by rintro _ _ ⟨rfl, _⟩; exact e)

lemma TotalZeroSpan.component (h : S.TotalZeroSpan x y)
    (e : component y z = component y w) : component x z = component x w :=
  h.map_generation.component (by rintro _ _ ⟨rfl, _⟩; exact e)

end

namespace GradedFunctor

def after (G : T.GradedFunctor U) (F : S.GradedFunctor T) : S.GradedFunctor U where
  obj x := G.obj (F.obj x)
  h := G.h.comp F.h
  grade g := G.grade (F.grade g)
  comp a b := by simp only [LinearMap.comp_apply,F.comp,G.comp]
  iden x := by simp only [LinearMap.comp_apply,F.iden,G.iden]

variable (F : S.GradedFunctor T)

def endZero (x : S) : S.EndZero x →ₐ[ℂ] T.EndZero (F.obj x) where
  toFun a := EndZero.mk (F.h a.cls) (F.grade a.grade)
  map_zero' := EndZero.ext (map_zero _)
  map_one' := EndZero.ext (F.iden x)
  map_add' a b := EndZero.ext (map_add _ a.cls b.cls)
  map_mul' a b := EndZero.ext (F.comp a.cls b.cls)
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    apply EndZero.ext
    change F.h (z • S.one x) = z • T.one _
    rw [map_smul, F.iden]

lemma endZero_cls (a : S.EndZero x) :
    (F.endZero x a).cls = F.h a.cls := rfl

def Sends (z : S.Center) (w : T.Center) : Prop :=
  ∀ x, F.endZero x (component x z) = component (F.obj x) w

namespace Sends
variable {F} {z z' : S.Center} {w w' : T.Center}

lemma cls (h : F.Sends z w) (x) :
    F.h (component x z).cls = (component (F.obj x) w).cls :=
  congrArg EndZero.cls (h x)

lemma of_cls (h : ∀ x, F.h (component x z).cls = (component (F.obj x) w).cls) :
    F.Sends z w := fun x => EndZero.ext (h x)

lemma act (h : F.Sends z w) (a : S.h x y) :
    F.h (z.act a) = w.act (F.h a) := by
  rw [Center.act_left, Center.act_left, F.comp, h.cls]

lemma trans {u : U.Center} {G : T.GradedFunctor U} (h : F.Sends z w) (k : G.Sends w u) :
    (G.after F).Sends z u := by
  intro x
  change G.endZero (F.obj x) (F.endZero x (component x z)) = _
  rw [h x]
  exact k _

lemma one : F.Sends 1 1 := by intro x; rw [map_one, map_one, map_one]

lemma num (n : ℕ) [n.AtLeastTwo] : F.Sends (OfNat.ofNat n) (OfNat.ofNat n) := by
  intro x; rw [map_ofNat, map_ofNat, map_ofNat]

lemma add (h : F.Sends z w) (k : F.Sends z' w') : F.Sends (z+z') (w+w') := by
  intro x; rw [map_add, map_add, map_add, h x, k x]

lemma sub (h : F.Sends z w) (k : F.Sends z' w') : F.Sends (z-z') (w-w') := by
  intro x; rw [map_sub, map_sub, map_sub, h x, k x]

lemma mul (h : F.Sends z w) (k : F.Sends z' w') : F.Sends (z*z') (w*w') := by
  intro x; rw [map_mul, map_mul, map_mul, h x, k x]

lemma smul (h : F.Sends z w) (c : ℂ) : F.Sends (c • z) (c • w) := by
  intro x; rw [map_smul, map_smul, map_smul, h x]

lemma pow (h : F.Sends z w) (n : ℕ) : F.Sends (z ^ n) (w ^ n) := by
  intro x; rw [map_pow, map_pow, map_pow, h x]

lemma prod {ι : Type*} (s : Finset ι) {a : ι → S.Center} {b : ι → T.Center}
    (g : ∀ i ∈ s, F.Sends (a i) (b i)) :
    F.Sends (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty]; exact one
  | @insert i s n ih =>
    rw [Finset.prod_insert n, Finset.prod_insert n]
    exact (g i (by simp)).mul (ih fun j m => g j (by simp [m]))

lemma inv {u : S.Centerˣ} {v : T.Centerˣ} (h : F.Sends u v) :
    F.Sends ↑(u⁻¹) ↑(v⁻¹) := by
  intro x
  have l : F.endZero x (component x ↑(u⁻¹)) * component (F.obj x) ↑v = 1 := by
    rw [← h x, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
  have r : component (F.obj x) ↑v * component (F.obj x) ↑(v⁻¹) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  exact left_inv_eq_right_inv l r

lemma zpow {u : S.Centerˣ} {v : T.Centerˣ} (h : F.Sends u v) (n : ℤ) :
    F.Sends ↑(u ^ n) ↑(v ^ n) := by
  cases n with
  | ofNat n => exact h.pow _
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    exact inv (h.pow _)

lemma component_eq (h : F.Sends z w) (k : F.Sends z' w')
    (e : component x z = component x z') :
    component (F.obj x) w = component (F.obj x) w' := by
  rw [← h x, e, k x]

end Sends
end GradedFunctor

structure Iso (S : GradedCategory) (x y : S) where
  hom : S.h x y
  inv : S.h y x
  hom_degree : S.IsHomogeneous 0 hom
  inv_degree : S.IsHomogeneous 0 inv
  inv_hom : inv ▪ hom = S.one x
  hom_inv : hom ▪ inv = S.one y

namespace Iso

lemma equivalentShift (p : S.Iso x y) : S.EquivalentShift x y 0 :=
  .of_iso (by simpa using p.hom_degree) p.inv_degree p.inv_hom p.hom_inv

def refl (x : S) : S.Iso x x :=
  ⟨_, _, S.one_g x, S.one_g x, S.one_mul _, S.one_mul _⟩

def map (p : S.Iso x y) (F : S.GradedFunctor T) : T.Iso (F.obj x) (F.obj y) where
  hom := F.h p.hom
  inv := F.h p.inv
  hom_degree := F.grade p.hom_degree
  inv_degree := F.grade p.inv_degree
  inv_hom := by rw [← F.comp,p.inv_hom,F.iden]
  hom_inv := by rw [← F.comp,p.hom_inv,F.iden]

def Square (p : S.Iso w x) (q : S.Iso y z) (a : S.h w y) (b : S.h x z) :=
  q.hom ▪ a = b ▪ p.hom

namespace Square
variable {p : S.Iso w x} {q : S.Iso y z} {a : S.h w y} {b : S.h x z}

lemma inv (h : p.Square q a b) : q.inv ▪ b = a ▪ p.inv := by
  rw [← S.mul_one b, ← p.hom_inv, ← S.assoc b, ← h, ← S.assoc, ← S.assoc,
    q.inv_hom, S.one_mul]

lemma zero_iff (h : p.Square q a b) : a = 0 ↔ b = 0 := by
  constructor
  · rintro rfl
    rw [← S.mul_one b, ← p.hom_inv, ← S.assoc, ← h, mul_zero, zero_mul]
  · rintro rfl
    rw [← S.one_mul a, ← q.inv_hom, S.assoc, h, zero_mul, mul_zero]

lemma map (h : p.Square q a b) (F : S.GradedFunctor T) :
    (p.map F).Square (q.map F) (F.h a) (F.h b) := by
  change F.h q.hom ▪ F.h a = F.h b ▪ F.h p.hom
  rw [← F.comp, ← F.comp, h]

lemma add {a' : S.h w y} {b' : S.h x z} (h : p.Square q a b) (k : p.Square q a' b') :
    p.Square q (a+a') (b+b') := by
  rw [Square, mul_add, add_mul, h, k]

lemma act (h : p.Square q a b) (s : S.Center) :
    p.Square q (s.act a) (s.act b) := by
  rw [Square, s.act_inner, s.act_outer, h]

end Square
end Iso

end

end OAI.CategoryTheory.Graded.ScalarExtension.GradedCategory
