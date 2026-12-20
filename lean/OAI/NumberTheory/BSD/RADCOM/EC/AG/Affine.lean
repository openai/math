module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Spec
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.Algebra.Shrink

/-! # Regular functions on affine spectra

If a scalar vanishes on all local-ring tests where a given submonoid is
invertible, it is killed by one denominator. Testing grids yields the
same conclusion with a uniform denominator for functions on spaces.

Apply to show the ideal of denominators clearing a regular function on
an affine spectrum is not contained in any maximal ideal. -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {D : Type} [Monoid D]

namespace Spec

variable [Algebra A B]

abbrev stalk (A : Type) [CommRing A] [Algebra A B]
    (p : Ideal B) [p.IsPrime] : LR A :=
  LR.of A (Localization.AtPrime p)

def germ (A : Type) [CommRing A] [Algebra A B] (p : Ideal B) [p.IsPrime] :
    Spec A B (stalk A p) :=
  IsScalarTower.toAlgHom A B (Localization.AtPrime p)

lemma exists_mul_eq_zero (s : D →* B) (z : B)
    (h : ∀ {R} (x : Spec A B R), (∀ d, IsUnit (x (s d))) → x z = 0) :
    ∃ d, s d * z = 0 := by
  by_contra! hn
  let I : Ideal B := LinearMap.ker (LinearMap.mulRight B z)
  obtain ⟨p,hp,hle,hdis⟩ := I.exists_le_prime_disjoint (MonoidHom.mrange s)
    (Set.disjoint_left.mpr (by rintro _ hx ⟨d,rfl⟩; exact hn d hx))
  have eval := h (germ A p) fun d =>
    IsLocalization.map_units (Localization.AtPrime p)
      (⟨s d, fun hd => Set.disjoint_left.mp hdis hd ⟨d,rfl⟩⟩ : p.primeCompl)
  obtain ⟨w,hw⟩ :=
    (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) z).mp eval
  exact w.property (hle hw)

lemma coord_injective (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    Function.Injective (coord A B) := by
  rw [injective_iff_map_eq_zero]
  intro b h
  obtain ⟨_,e⟩ := exists_mul_eq_zero (A := A) (1 : Unit →* B) b (fun x _ =>
    congrArg (Fn.eval x) h |>.trans (map_zero _))
  simpa using e

end Spec

namespace Space

/-- Uniform annihilation: if every grid sending all denominators to units
sends a raw function to zero, one denominator annihilates it globally. -/
lemma Fn.exists_mul_eq_zero (s : D →* X.Fn) (f : X.Fn)
    (h : ∀ {S} (t : X.Test S), (∀ d, IsUnit (t.src (s d))) → t.src f = 0) :
    ∃ d, s d * f = 0 := by
  by_contra! hn
  have : ∀ d, ∃ R, ∃ x : X R, s d x * f x ≠ 0 := by
    intro d
    by_contra! k
    exact hn d (Fn.ext _ _ fun _ => k _ _)
  choose R x hx using this
  let ev := AlgHom.pi fun d => Fn.eval (x d)
  obtain ⟨d,hd⟩ := Spec.exists_mul_eq_zero (A := A) (ev.toMonoidHom.comp s) (ev f)
    (fun g => h ⟨g,x⟩)
  exact hx d (congrFun hd d)

end Space

namespace Spec

variable [Algebra A B]
variable {f : (Spec A B).Fn}

/-- Factorization through the stalk point. -/
lemma exists_germ (p : Ideal B) [p.IsPrime] {S} (x : Spec A B S)
    (h : ∀ d : p.primeCompl, IsUnit (x d)) :
    ∃ g : stalk A p →ₐ[A] S, (Spec A B).mapOne g (germ A p) = x := by
  let g : Localization.AtPrime p →ₐ[A] S := IsLocalization.liftAlgHom h
  refine ⟨g, AlgHom.ext fun b => ?_⟩
  change g (algebraMap B (Localization.AtPrime p) b) = x b
  exact IsLocalization.lift_eq (g := x.toRingHom) h b

lemma exists_mul_eq_zero_of_germ (hf : f ∈ (Spec A B).Reg)
    (p : Ideal B) [p.IsPrime] (h : f (germ A p) = 0) :
    ∃ d : p.primeCompl, coord A B d * f = 0 := by
  refine Fn.exists_mul_eq_zero ((coord A B).toMonoidHom.comp p.primeCompl.subtype) f ?_
  rintro S ⟨g,x⟩ u
  rw [← hf]
  obtain ⟨k,e⟩ := exists_germ p ((Spec A B).map g x) u
  change f ((Spec A B).map g x) = 0
  rw [← e]
  exact (hf ⟨.one k,fun _ => germ A p⟩).trans
    (show k (f (germ A p)) = 0 from (congrArg k h).trans (map_zero k))

end Spec

/-- Ideal-of-denominators argument. -/
lemma clear_to_one {R : Type*} [CommRing R] (P : R → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ a b, P b → P (a*b))
    (loc : ∀ (p : Ideal R) [p.IsMaximal], ∃ d : p.primeCompl, P d) : P 1 := by
  let I : Ideal R := {
    carrier := {r | P r}
    zero_mem' := zero
    add_mem' := add _ _
    smul_mem' := mul
  }
  by_contra h
  have hI : I ≠ ⊤ := fun e => h (show 1 ∈ I by rw [e]; trivial)
  obtain ⟨p,hp,hle⟩ := I.exists_le_maximal hI
  obtain ⟨d,hd⟩ := loc p
  exact d.property (hle hd)

namespace Spec

variable [Algebra A B] {f : (Spec A B).Fn}

lemma exists_coord (hf : f ∈ (Spec A B).Reg) : ∃ b, coord A B b = f := by
  let P := fun d => ∃ b, coord A B b = coord A B d * f
  suffices P 1 by simpa [P]
  apply clear_to_one
  · exact ⟨0, by rw [map_zero, zero_mul]⟩
  · rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y, by rw [map_add, hx, hy, map_add, add_mul]⟩
  · rintro a b ⟨x,hx⟩
    exact ⟨a*x, by rw [map_mul, hx, map_mul, mul_assoc]⟩
  · intro p hp
    obtain ⟨⟨b,d⟩,hd⟩ := IsLocalization.surj p.primeCompl
      (S := Localization.AtPrime p) (f (germ A p))
    obtain ⟨e,he⟩ := exists_mul_eq_zero_of_germ
      ((Spec A B).Reg.sub_mem ((Spec A B).Reg.mul_mem (coord_mem A (d : B)) hf)
        (coord_mem A b))
      p (sub_eq_zero.mpr ((mul_comm _ _).trans hd))
    exact ⟨e*d, e*b, by
      rw [mul_sub, sub_eq_zero] at he
      rw [map_mul, Submonoid.coe_mul, map_mul, mul_assoc, he]⟩

lemma reg_bijective (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    Function.Bijective (reg A B) := by
  refine ⟨fun _ _ h => coord_injective A B (congrArg Subtype.val h), fun f => ?_⟩
  obtain ⟨b,h⟩ := exists_coord f.property
  exact ⟨b, Subtype.ext h⟩

def regEquiv (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    B ≃ₐ[A] (Spec A B).Reg :=
  AlgEquiv.ofBijective _ (reg_bijective A B)

@[simp] lemma regEquiv_apply (b : B) : regEquiv A B b = reg A B b := rfl

end Spec

namespace Space

def regIso (e : X ≅ Y) : Y.Reg ≃ₐ[A] X.Reg where
  __ := e.hom.reg
  invFun := e.inv.reg
  left_inv _ := Subtype.ext (Fn.ext _ _ fun y =>
    congrArg _ (hom_inv_apply e y))
  right_inv _ := Subtype.ext (Fn.ext _ _ fun x =>
    congrArg _ (inv_hom_apply e x))

/-- Affine coordinates along an isomorphism. -/
def coordinates [Algebra A B] (e : X ≅ Spec A B) : B ≃ₐ[A] X.Reg :=
  (Spec.regEquiv A B).trans (regIso e)

@[simp] lemma coordinates_apply [Algebra A B] (e : X ≅ Spec A B) (b : B)
    {R} (x : X R) : (coordinates e b).val x = e.hom x b := rfl

lemma IsAffine.small (h : X.IsAffine) : Small.{0} X.Reg := by
  obtain ⟨B, _, _, ⟨e⟩⟩ := h
  exact small_of_surjective (coordinates e).surjective

open Function

lemma IsAffine.bijective (h : X.IsAffine) (R : LR A) :
    Bijective (evalReg (X := X) (R := R)) := by
  obtain ⟨B, _, _, ⟨e⟩⟩ := h
  rw [← ((coordinates e).symm.arrowCongr (AlgEquiv.refl (A₁ := R))).bijective.of_comp_iff']
  exact bijective_hom e R

def isoOfEval [Algebra A B] (e : B ≃ₐ[A] X.Reg)
    (h : ∀ R, Bijective (evalReg (X := X) (R := R))) :
    X ≅ Spec A B :=
  (Spec.lift e.toAlgHom).isoOfBijective fun R =>
    (e.symm.arrowCongr (AlgEquiv.refl (A₁ := R))).bijective.comp (h R)

lemma isAffine_iff :
    X.IsAffine ↔ Small.{0} X.Reg ∧ ∀ R, Bijective (evalReg (X := X) (R := R)) := by
  refine ⟨fun h => ⟨h.small,h.bijective⟩, ?_⟩
  rintro ⟨_,h⟩
  exact ⟨_, _, _, ⟨isoOfEval (Shrink.algEquiv A X.Reg) h⟩⟩

lemma pt_reg_bijective (A : Type) [CommRing A] :
    Bijective (algebraMap A (pt A).Reg) :=
  (coordinates (Spec.ptIso A)).bijective

lemma IsAffine.reg_injective (h : X.IsAffine) :
    Injective (fun f : Y ⟶ X => f.reg) := by
  intro f g e
  apply Hom.ext
  intro R y
  apply (h.bijective R).1
  exact congrArg (fun u => (evalReg y).comp u) e

lemma IsAffine.exists_hom (h : X.IsAffine) (u : X.Reg →ₐ[A] Y.Reg) :
    ∃ f : Y ⟶ X, f.reg = u := by
  obtain ⟨B, _, _, ⟨e⟩⟩ := h
  let g := Spec.lift (u.comp (coordinates e).toAlgHom)
  refine ⟨g ≫ e.inv, AlgHom.ext ?_⟩
  intro s
  obtain ⟨b,rfl⟩ := (coordinates e).surjective s
  refine Subtype.ext (Fn.ext _ _ fun y => ?_)
  exact congrArg (fun x => x b) (hom_inv_apply e (g y))

def IsAffine.isoOfReg (h : X.IsAffine) (k : Y.IsAffine)
    (f : Y ⟶ X) (hf : Bijective f.reg) : Y ≅ X :=
  f.isoOfBijective (by
    intro R
    rw [← (h.bijective R).of_comp_iff']
    exact ((AlgEquiv.ofBijective f.reg hf).symm.arrowCongr (AlgEquiv.refl (A₁ := R))).bijective.comp
      (k.bijective R))

end Space

namespace Space

/-- Generated by a tuple. -/
def Bounded (X : Space A) : Prop :=
  ∃ (ι : Type) (R : ι → LR A) (x : ∀ i, X (R i)),
    ∀ ⦃S⦄ (y : X S), ∃ g : Grid R S, X.map g x = y

lemma Bounded.of_surjective (h : X.Bounded) (u : X ⟶ Y)
    (hu : ∀ S, Function.Surjective (u (R := S))) : Y.Bounded := by
  obtain ⟨ι,R,x,hx⟩ := h
  refine ⟨ι,R,fun i => u (x i), ?_⟩
  intro S y
  obtain ⟨z,rfl⟩ := hu S y
  obtain ⟨g,rfl⟩ := hx z
  exact ⟨g, (u.natural g x).symm⟩

lemma Bounded.spec (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    (Spec A B).Bounded := by
  let I := {p : Ideal B // p.IsPrime}
  let R := fun p : I => @Spec.stalk B _ A _ _ p.val p.property
  let x := fun p : I => @Spec.germ B _ A _ _ p.val p.property
  refine ⟨I,R,x,?_⟩
  intro S y
  let p := (IsLocalRing.maximalIdeal S).comap y
  let i : I := ⟨p,inferInstance⟩
  obtain ⟨g,hg⟩ := Spec.exists_germ p y
    (fun d => IsLocalRing.notMem_maximalIdeal.mp d.property)
  exact ⟨g.comp (Grid.proj R i),hg⟩

lemma IsAffine.bounded (h : X.IsAffine) : X.Bounded := by
  obtain ⟨B,_,_,⟨e⟩⟩ := h
  exact (Bounded.spec A B).of_surjective e.inv fun S => (bijective_hom e.symm S).2

lemma Bounded.exists_affine (h : X.Bounded) :
    ∃ (Y : Space A) (u : Y ⟶ X), Y.IsAffine ∧ ∀ S, Function.Surjective (u (R := S)) := by
  obtain ⟨ι,R,x,hx⟩ := h
  exact ⟨_, Spec.chart x, IsAffine.spec .., @hx⟩

lemma Bounded.of_cover {J : Type} (U : J → X.Sub)
    (cov : ∀ ⦃S⦄ (x : X S), ∃ j, U j x)
    (h : ∀ j, (U j).space.Bounded) : X.Bounded := by
  choose ι R x hx using h
  let T : (Σ j, ι j) → LR A := fun p => R p.1 p.2
  let y : ∀ p, X (T p) := fun p => (x p.1 p.2).1
  refine ⟨_, T,y,?_⟩
  intro S z
  obtain ⟨j,hj⟩ := cov z
  obtain ⟨g,hg⟩ := hx j ⟨z,hj⟩
  refine ⟨Grid.thenMap (fun i => Grid.proj T ⟨j,i⟩) g, ?_⟩
  simp only [map_thenMap,map_proj]
  exact congrArg Subtype.val hg

lemma Bounded.small (h : X.Bounded) : Small.{0} X.Reg := by
  obtain ⟨Y,u,hY,h⟩ := h.exists_affine
  have := hY.small
  apply small_of_injective (f := u.reg)
  intro s t e
  refine Subtype.ext (Fn.ext _ _ ?_)
  intro R x
  obtain ⟨y,rfl⟩ := h R x
  exact congrArg (evalReg y) e

end Space

end OAI.NumberTheory.BSD.RADCOM.AG
