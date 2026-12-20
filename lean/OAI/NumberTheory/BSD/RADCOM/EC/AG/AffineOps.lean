module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Affine
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Shrink

/-! # Operations on affine spaces -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

namespace Space
open Function
open scoped TensorProduct

/-- Obtain affineness and compute regular functions by expressing points
as algebra maps (large coordinate algebra version). -/
lemma affine_of_rep {R : Type*} [CommRing R] [Algebra A R] [Small.{0} R]
    (u : R →ₐ[A] X.Reg)
    (h : ∀ S, Bijective (fun x : X S => (evalReg x).comp u)) :
    X.IsAffine ∧ Bijective u := by
  let e := Shrink.algEquiv.{0} A R
  let iso := (Spec.lift (u.comp e.toAlgHom)).isoOfBijective (fun S =>
    (e.symm.arrowCongr (AlgEquiv.refl (A₁ := S))).bijective.comp (h S))
  exact ⟨⟨_, _, _, ⟨iso⟩⟩, (e.bijective.of_comp_iff u).mp (coordinates iso).bijective⟩

def prodReg (X Y : Space A) : X.Reg ⊗[A] Y.Reg →ₐ[A] (X.prod Y).Reg :=
  Algebra.TensorProduct.lift (fst X Y).reg (snd X Y).reg (fun _ _ => Commute.all ..)

lemma prodReg_tmul (x : X.Reg) (y : Y.Reg) :
    prodReg X Y (x ⊗ₜ y) = (fst X Y).reg x * (snd X Y).reg y := by
  apply Algebra.TensorProduct.lift_tmul

open Algebra.TensorProduct in
private lemma prod_aux (hX : X.IsAffine) (hY : Y.IsAffine) :
    (X.prod Y).IsAffine ∧ Bijective (prodReg X Y) := by
  have := hX.small
  have := hY.small
  apply affine_of_rep
  intro S
  let f := fun x : X.prod Y S => (evalReg x).comp (prodReg X Y)
  have left (x) : (f x).comp includeLeft = evalReg x.1 := by
    apply AlgHom.ext
    intro a
    simp only [f, AlgHom.comp_apply, includeLeft_apply, prodReg_tmul, map_one, mul_one]
    rfl
  have right (x) : (f x).comp includeRight = evalReg x.2 := by
    apply AlgHom.ext
    intro a
    simp only [f, AlgHom.comp_apply, includeRight_apply, prodReg_tmul, map_one, one_mul]
    rfl
  change Bijective f
  constructor
  · intro x y e
    exact Prod.ext ((hX.bijective S).1 (by rw [← left, ← left, e]))
      ((hY.bijective S).1 (by rw [← right, ← right, e]))
  · intro g
    obtain ⟨x,hx⟩ := (hX.bijective S).2 (g.comp includeLeft)
    obtain ⟨y,hy⟩ := (hY.bijective S).2 (g.comp includeRight)
    exact ⟨(x,y), Algebra.TensorProduct.ext ((left _).trans hx) ((right _).trans hy)⟩

lemma IsAffine.prod (hX : X.IsAffine) (hY : Y.IsAffine) : (X.prod Y).IsAffine :=
  (prod_aux hX hY).1

lemma IsAffine.prodReg_bijective (hX : X.IsAffine) (hY : Y.IsAffine) :
    Bijective (prodReg X Y) :=
  (prod_aux hX hY).2

section

def baseReg (X : Space A) (B : Type) [CommRing B] [Algebra A B] :
    B ⊗[A] X.Reg →ₐ[B] (X.base (algebraMap A B)).Reg :=
  let φ := algebraMap A B
  let : Algebra A (X.base φ).Reg := ((algebraMap B _).comp φ).toAlgebra
  have : IsScalarTower A B (X.base φ).Reg := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  AlgHom.liftEquiv A B X.Reg (X.base φ).Reg ⟨X.extendReg φ, fun _ => rfl⟩

variable [Algebra A B]

lemma baseReg_tmul (b : B) (x : X.Reg) :
    X.baseReg B (b ⊗ₜ x) = b • X.extendReg (algebraMap A B) x := rfl

private lemma base_aux (h : X.IsAffine) :
    (X.base (algebraMap A B)).IsAffine ∧ Bijective (X.baseReg B) := by
  have := h.small
  apply affine_of_rep
  intro S
  let : Algebra A S := (S.restrict (algebraMap A B)).alg
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← (AlgHom.liftEquiv A B X.Reg S).symm.bijective.of_comp_iff']
  refine (congrArg Bijective (funext ?_)).mp (h.bijective (S.restrict (algebraMap A B)))
  intro x
  apply AlgHom.ext
  intro a
  exact congrArg (evalReg x) (show X.extendReg (algebraMap A B) a = X.baseReg B (1 ⊗ₜ a) by
    rw [baseReg_tmul, one_smul])

lemma IsAffine.baseReg_bijective (h : X.IsAffine)
    (B : Type) [CommRing B] [Algebra A B] : Bijective (X.baseReg B) :=
  (base_aux h).2

end

lemma IsAffine.base (h : X.IsAffine) (φ : A →+* B) : (X.base φ).IsAffine :=
  let := φ.toAlgebra
  (base_aux (B := B) h).1

lemma Bounded.prod (hX : X.Bounded) (hY : Y.Bounded) : (X.prod Y).Bounded := by
  obtain ⟨_,u,H,h⟩ := hX.exists_affine
  obtain ⟨_,v,K,k⟩ := hY.exists_affine
  refine (H.prod K).bounded.of_surjective (u.prod v) ?_
  rintro S ⟨x,y⟩
  obtain ⟨x,rfl⟩ := h S x
  obtain ⟨y,rfl⟩ := k S y
  exact ⟨(x,y),rfl⟩

lemma Bounded.base (h : X.Bounded) (φ : A →+* B) : (X.base φ).Bounded := by
  obtain ⟨_,u,H,k⟩ := h.exists_affine
  exact (H.base φ).bounded.of_surjective (u.base φ) (fun S => k (S.restrict φ))

section pi

variable {I J : Type}

def piEmptyIso (F : I → Space A) [IsEmpty I] : pi F ≅ pt A :=
  (toPt _).isoOfBijective (fun _ =>
    ⟨fun _ _ _ => funext isEmptyElim, fun _ => ⟨fun i => isEmptyElim i, rfl⟩⟩)

def piOptionIso (F : Option I → Space A) :
    pi F ≅ (F none).prod (pi fun i => F (some i)) :=
  ((proj F none).pair (Hom.pi (fun i => proj F (some i)))).isoOfBijective
    (fun S => (Equiv.piOptionEquivProd (β := fun i => F i S)).bijective)

def piIndexIso (e : I ≃ J) (F : J → Space A) :
    pi F ≅ pi (fun i => F (e i)) :=
  (Hom.pi (fun i => proj F (e i))).isoOfBijective
    (fun S => (Equiv.piCongrLeft (fun j => F j S) e).symm.bijective)

lemma IsAffine.pi [Finite I] (F : I → Space A) (h : ∀ i, (F i).IsAffine) :
    (pi F).IsAffine := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    exact (ih _ (fun i => h (e i))).of_iso (piIndexIso e F).symm
  | h_empty =>
    exact (IsAffine.pt A).of_iso (piEmptyIso F).symm
  | h_option ih =>
    exact ((h none).prod (ih _ (fun i => h (some i)))).of_iso (piOptionIso F).symm

end pi

section closed

/-- Common zero locus. -/
def closed (s : Set X.Reg) : X.Sub where
  mem x := ∀ f ∈ s, evalReg x f = 0
  map_mem g x h f hf := by
    exact (f.property ⟨g,x⟩).trans (show g (fun i => evalReg (x i) f) = 0 by
      rw [show (fun i => evalReg (x i) f) = 0 from funext fun i => h i f hf, map_zero])

lemma closed_apply (s : Set X.Reg) {S} (x : X S) :
    closed s x ↔ ∀ f ∈ s, evalReg x f = 0 := Iff.rfl

lemma closed_span_le (s : Set X.Reg) :
    Ideal.span s ≤ RingHom.ker (closed s).ι.reg :=
  Ideal.span_le.mpr (fun _ hf =>
    show (closed s).ι.reg _ = 0 from Subtype.ext (Fn.ext _ _ fun x => x.2 _ hf))

private lemma closed_aux (h : X.IsAffine) (s : Set X.Reg) :
    (closed s).space.IsAffine ∧ Surjective (closed s).ι.reg ∧
      RingHom.ker (closed s).ι.reg = Ideal.span s := by
  have := h.small
  have : Small.{0} (X.Reg ⧸ Ideal.span s) :=
    small_of_surjective (Ideal.Quotient.mkₐ_surjective A _)
  let π := Ideal.Quotient.mkₐ A (Ideal.span s)
  let u := Ideal.Quotient.liftₐ _ (closed s).ι.reg (fun _ hf => closed_span_le s hf)
  have hz (f) : π f = 0 ↔ f ∈ Ideal.span s := Ideal.Quotient.eq_zero_iff_mem
  have hh : (closed s).space.IsAffine ∧ Bijective u := by
    apply affine_of_rep
    intro S
    constructor
    · intro x y e
      exact Subtype.ext ((h.bijective S).1 (congrArg (AlgHom.comp · π) e))
    · intro g
      obtain ⟨x,e⟩ := (h.bijective S).2 (g.comp π)
      have hx : closed s x := by
        intro f hf
        rw [e, AlgHom.comp_apply, (hz f).mpr (Ideal.subset_span hf), map_zero]
      exact ⟨⟨x,hx⟩, Ideal.Quotient.algHom_ext A e⟩
  refine ⟨hh.1, hh.2.2.comp (Ideal.Quotient.mkₐ_surjective A _),
    le_antisymm ?_ (closed_span_le s)⟩
  intro f hf
  apply (hz f).mp
  exact hh.2.1 (hf.trans (map_zero u).symm)

lemma IsAffine.closed (h : X.IsAffine) (s : Set X.Reg) :
    (closed s).space.IsAffine :=
  (closed_aux h s).1

lemma IsAffine.closed_surjective (h : X.IsAffine) (s : Set X.Reg) :
    Surjective (Space.closed s).ι.reg :=
  (closed_aux h s).2.1

lemma IsAffine.closed_ker (h : X.IsAffine) (s : Set X.Reg) :
    RingHom.ker (Space.closed s).ι.reg = Ideal.span s :=
  (closed_aux h s).2.2

end closed

section invert

/-- Locus inverting a submonoid. -/
def invert (M : Submonoid X.Reg) : X.Sub where
  mem x := ∀ f ∈ M, IsUnit (evalReg x f)
  map_mem g x h f hf := by
    have e : evalReg (X.map g x) f = g (fun i => evalReg (x i) f) :=
      f.property ⟨g,x⟩
    rw [e]
    apply IsUnit.map
    exact ⟨⟨_,fun i => ↑((h i f hf).unit⁻¹), funext (fun i => Units.mul_inv (h i f hf).unit),
      funext (fun i => Units.inv_mul (h i f hf).unit)⟩,rfl⟩

lemma invert_apply (M : Submonoid X.Reg) {S} (x : X S) :
    invert M x ↔ ∀ f ∈ M, IsUnit (evalReg x f) := Iff.rfl

lemma reg_unit_iff (f : X.Reg) :
    IsUnit f ↔ ∀ ⦃S⦄ (x : X S), IsUnit (evalReg x f) := by
  refine ⟨fun h _ x => h.map (evalReg x), fun h => ?_⟩
  have u : IsUnit f.val := (Fn.isUnit_iff _).mpr (@h)
  let g := (u.unit⁻¹).val
  have e : f.val * g = 1 := Units.mul_inv u.unit
  have hg : g ∈ X.Reg := by
    intro S t
    apply (u.map t.tgt).mul_left_cancel
    rw [← map_mul, e, map_one, f.property t, ← map_mul, e, map_one]
  have eg : f * (⟨g,hg⟩ : X.Reg) = 1 := Subtype.ext e
  exact ⟨⟨f, _, eg, (mul_comm _ _).trans eg⟩,rfl⟩

private lemma invert_aux (h : X.IsAffine) (M : Submonoid X.Reg) :
    (invert M).space.IsAffine ∧
      (let := (invert M).ι.reg.toRingHom.toAlgebra; IsLocalization M (invert M).space.Reg) := by
  have := h.small
  have : Small.{0} (Localization M) := small_of_surjective Localization.mkHom_surjective
  let π := Algebra.algHom A X.Reg (Localization M)
  have um (f : M) : IsUnit ((invert M).ι.reg f) :=
    (reg_unit_iff _).mpr (fun _ x => x.2 _ f.property)
  let u : Localization M →ₐ[A] (invert M).space.Reg := IsLocalization.liftAlgHom um
  have eu (f : X.Reg) : u (π f) = (invert M).ι.reg f :=
    IsLocalization.lift_eq (g := (invert M).ι.reg.toRingHom) um f
  have hh : (invert M).space.IsAffine ∧ Bijective u := by
    apply affine_of_rep
    intro S
    have e (x : (invert M).space S) :
        ((evalReg x).comp u).comp π = evalReg x.1 :=
      AlgHom.ext fun f => congrArg (evalReg x) (eu f)
    constructor
    · intro x y k
      exact Subtype.ext ((h.bijective S).1
        ((e x).symm.trans ((congrArg (AlgHom.comp · π) k).trans (e y))))
    · intro g
      obtain ⟨x,hx⟩ := (h.bijective S).2 (g.comp π)
      have k : invert M x := by
        intro f hf
        rw [hx, AlgHom.comp_apply]
        exact (IsLocalization.map_units (Localization M) (⟨f,hf⟩ : M)).map g
      exact ⟨⟨x,k⟩, IsLocalization.algHom_ext M ((e _).trans hx)⟩
  let := (invert M).ι.reg.toRingHom.toAlgebra
  let g : Localization M →ₐ[X.Reg] (invert M).space.Reg := ⟨u.toRingHom, eu⟩
  exact ⟨hh.1, IsLocalization.isLocalization_of_algEquiv M (AlgEquiv.ofBijective g hh.2)⟩

lemma IsAffine.invert (h : X.IsAffine) (M : Submonoid X.Reg) :
    (invert M).space.IsAffine := (invert_aux h M).1

lemma IsAffine.isLocalization (h : X.IsAffine) (M : Submonoid X.Reg) :
    letI := (Space.invert M).ι.reg.toRingHom.toAlgebra
    IsLocalization M (Space.invert M).space.Reg := (invert_aux h M).2

end invert

end Space

end OAI.NumberTheory.BSD.RADCOM.AG
