module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.J
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Smooth.Flat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread

/-!
# Graphs of transition maps

For a pair of probes, one may have a rational coordinate change, and want control over
all possible specializations of it. We construct the graph representing equality on
torsion-free points. It is the schematic closure of the graph in the generic fibre.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open scoped TensorProduct

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C]

section Joint

variable {ι : Sort*} {D : ι → Type} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]

/-- Joint injectivity. -/
def Joint (f : ∀ i, A →ₐ[R] D i) : Prop :=
  ∀ x y, (∀ i, f i x = f i y) → x = y

lemma exists_joint_factorization (f : ∀ i, A →ₐ[R] D i) :
    ∃ (Q : Type) (_ : CommRing Q) (_ : Algebra R Q)
      (p : A →ₐ[R] Q) (g : ∀ i, Q →ₐ[R] D i),
      Function.Surjective p ∧ Joint g ∧ ∀ i, (g i).comp p = f i := by
  let I : Ideal A := ⨅ i, RingHom.ker (f i)
  let g i := Ideal.Quotient.liftₐ I (f i) (fun a ha => (Ideal.mem_iInf.mp ha i))
  refine ⟨A ⧸ I, inferInstance, inferInstance, Ideal.Quotient.mkₐ R I, g,
    Ideal.Quotient.mkₐ_surjective _ _, ?_, fun _ => rfl⟩
  intro x y h
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact Ideal.Quotient.eq.mpr (Ideal.mem_iInf.mpr fun i =>
    RingHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr (h i)))

lemma Joint.isTorsionFree {f : ∀ i, A →ₐ[R] D i} (h : Joint f)
    [∀ i, Module.IsTorsionFree R (D i)] : Module.IsTorsionFree R A := by
  constructor
  intro r hr a b hab
  refine h _ _ (fun i => Module.IsTorsionFree.isSMulRegular hr ?_)
  dsimp only
  rw [← map_smul, ← map_smul]
  exact congrArg _ hab

end Joint

open Algebra.TensorProduct


variable {T : Type} [CommRing T] [Algebra R T]

/-- Short notation for the map in a tower. -/
abbrev alg (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] : A →ₐ[R] B :=
  IsScalarTower.toAlgHom _ _ _

/-- Inclusion of left tensor factor. -/
abbrev fst (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] :
    A →ₐ[R] A ⊗[R] B :=
  includeLeft

/-- Inclusion of right tensor factor. -/
abbrev snd (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] :
    B →ₐ[R] A ⊗[R] B :=
  includeRight

abbrev pair (a : A →ₐ[R] C) (b : B →ₐ[R] C) : A ⊗[R] B →ₐ[R] C :=
  lift a b (fun _ _ => Commute.all ..)

lemma pair_fst (a : A →ₐ[R] C) (b : B →ₐ[R] C) : (pair a b).comp (fst R A B) = a :=
  lift_comp_includeLeft ..

lemma pair_snd (a : A →ₐ[R] C) (b : B →ₐ[R] C) : (pair a b).comp (snd R A B) = b :=
  lift_comp_includeRight a b (fun _ _ => Commute.all ..)

lemma tensor_ext {f g : A ⊗[R] B →ₐ[R] C}
    (ha : f.comp (fst R A B) = g.comp (fst R A B))
    (hb : f.comp (snd R A B) = g.comp (snd R A B)) : f = g :=
  Algebra.TensorProduct.ext ha hb

lemma comp_pair (f : C →ₐ[R] T) (a : A →ₐ[R] C) (b : B →ₐ[R] C) :
    f.comp (pair a b) = pair (f.comp a) (f.comp b) := by
  apply tensor_ext
  · rw [AlgHom.comp_assoc, pair_fst, pair_fst]
  · rw [AlgHom.comp_assoc, pair_snd, pair_snd]


section Scalar

variable [Algebra A B] [Algebra A C] [IsScalarTower R A B] [IsScalarTower R A C]

/-- Change of base in a commutative triangle. -/
abbrev overAlg (f : B →ₐ[R] C) (h : f.comp (alg R A B) = alg R A C) : B →ₐ[A] C :=
  { f with commutes' := DFunLike.congr_fun h }

/-- Restriction of scalars is over the intermediate algebra. -/
lemma over_res (R : Type) [CommRing R] [Algebra R A] [Algebra R B] [Algebra R C]
    [IsScalarTower R A B] [IsScalarTower R A C]
    (f : B →ₐ[A] C) : (f.restrictScalars R).comp (alg R A B) = alg R A C :=
  AlgHom.ext f.commutes

end Scalar

namespace J

variable {K : Type} [Field K] [Algebra R K] {G : GS K}
    {x : J R G A} {y : J R G B}

/-- A testing pair for the graph. -/
structure Test (x : J R G A) (y : J R G B) where
  ring : Type
  [inst : CommRing ring]
  [alg : Algebra R ring]
  [tf : Module.IsTorsionFree R ring]
  a : A →ₐ[R] ring
  b : B →ₐ[R] ring
  agree : map a x = map b y

attribute [instance] Test.inst Test.alg Test.tf

/-- A pair that factors through a testing pair. -/
def Related (x : J R G A) (y : J R G B) (a : A →ₐ[R] C) (b : B →ₐ[R] C) : Prop :=
  ∃ (t : Test x y) (f : t.ring →ₐ[R] C), f.comp t.a = a ∧ f.comp t.b = b

lemma related_of_agree [Module.IsTorsionFree R C] {a : A →ₐ[R] C} {b : B →ₐ[R] C}
    (h : map a x = map b y) : x.Related y a b :=
  ⟨{ring := C, a := a, b := b, agree := h}, .id _ _, rfl, rfl⟩

lemma Related.agree {a : A →ₐ[R] C} {b : B →ₐ[R] C} (h : x.Related y a b) :
    J.map a x = J.map b y := by
  obtain ⟨t,f,rfl,rfl⟩ := h
  exact congrArg (J.map f) t.agree

lemma Related.refl [Module.IsTorsionFree R A] (x : J R G A) (a : A →ₐ[R] C) :
    x.Related x a a :=
  ⟨{ring := A, a := .id _ _, b := .id _ _, agree := rfl}, a, rfl, rfl⟩

lemma Related.symm {a : A →ₐ[R] C} {b : B →ₐ[R] C} (h : x.Related y a b) :
    y.Related x b a := by
  obtain ⟨t,f,rfl,rfl⟩ := h
  exact ⟨{ring := t.ring, a := t.b, b := t.a, agree := t.agree.symm}, f, rfl, rfl⟩

lemma Related.map {a : A →ₐ[R] C} {b : B →ₐ[R] C} (h : x.Related y a b)
    (f : C →ₐ[R] T) : x.Related y (f.comp a) (f.comp b) := by
  obtain ⟨t,g,rfl,rfl⟩ := h
  exact ⟨t,f.comp g,rfl,rfl⟩

lemma Related.eq {a b : A →ₐ[R] C} (h : x.Related x a b) (hx : x.Thin) : a = b := by
  obtain ⟨t,f,rfl,rfl⟩ := h
  rw [hx t.agree]

/-- A representing object, with specified projection to the first probe. -/
structure Graph (x : J R G A) (y : J R G B) where
  P : Type
  [ring : CommRing P]
  [algR : Algebra R P]
  [algA : Algebra A P]
  [tower : IsScalarTower R A P]
  [tf : Module.IsTorsionFree R P]
  b : B →ₐ[R] P
  agree : x.extend P = map b y
  surj : Function.Surjective (pair (alg R A P) b)
  univ (t : Test x y) : ∃ f : P →ₐ[R] t.ring, f.comp (alg R A P) = t.a ∧ f.comp b = t.b

attribute [instance] Graph.ring Graph.algR Graph.algA Graph.tower Graph.tf

instance [IsFractionRing R K] [G.Separated] : Nonempty (Graph x y) := by
  obtain ⟨P,_,_,p,g,hp,hg,h⟩ :=
    exists_joint_factorization (fun t : Test x y => pair t.a t.b)
  let a := p.comp (fst R A B)
  let b := p.comp (snd R A B)
  let := a.toRingHom.toAlgebra
  let : IsScalarTower R A P :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext a.commutes).symm
  have ha (t : Test x y) : (g t).comp a = t.a := by
    dsimp only [a]
    rw [← AlgHom.comp_assoc, h, pair_fst]
  have hb (t : Test x y) : (g t).comp b = t.b := by
    dsimp only [b]
    rw [← AlgHom.comp_assoc, h, pair_snd]
  refine ⟨{
    P := P
    tf := hg.isTorsionFree
    b := b
    agree := ?_
    surj := ?_
    univ t := ⟨g t, ha t, hb t⟩
  }⟩
  · change map a x = _
    refine J.eq_of_joint g hg (fun t => ?_)
    rw [← map_comp, ← map_comp, ha, hb]
    exact t.agree
  · have : pair a b = p := tensor_ext (pair_fst ..) (pair_snd ..)
    rwa [show alg R A P = a from rfl, this]

/-- Choose a graph. -/
def graph [IsFractionRing R K] [G.Separated] (x : J R G A) (y : J R G B) : Graph x y :=
  Classical.ofNonempty

namespace Graph

variable (H : Graph x y)

abbrev a : A →ₐ[R] H.P := alg R A H.P

lemma related : x.Related y H.a H.b := related_of_agree H.agree

lemma related_iff {u : A →ₐ[R] C} {v : B →ₐ[R] C} :
    x.Related y u v ↔ ∃ f : H.P →ₐ[R] C, f.comp H.a = u ∧ f.comp H.b = v := by
  constructor
  · rintro ⟨t,g,rfl,rfl⟩
    obtain ⟨f,h₁,h₂⟩ := H.univ t
    exact ⟨g.comp f, congrArg g.comp h₁, congrArg g.comp h₂⟩
  · rintro ⟨f,rfl,rfl⟩
    exact H.related.map f

lemma related_iff_ker {u : A →ₐ[R] C} {v : B →ₐ[R] C} :
    x.Related y u v ↔ RingHom.ker (pair H.a H.b) ≤ RingHom.ker (pair u v) := by
  rw [H.related_iff]
  constructor
  · rintro ⟨f,rfl,rfl⟩
    rw [← comp_pair]
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    rw [AlgHom.comp_apply, hx, map_zero]
  · intro h
    refine ⟨(pair H.a H.b).liftOfSurjective H.surj (pair u v) h, ?_, ?_⟩
    · conv => lhs; rhs; rw [← pair_fst H.a H.b]
      rw [← AlgHom.comp_assoc, AlgHom.liftOfSurjective_comp, pair_fst]
    · conv => lhs; rhs; rw [← pair_snd H.a H.b]
      rw [← AlgHom.comp_assoc, AlgHom.liftOfSurjective_comp, pair_snd]

lemma hom_ext {f g : H.P →ₐ[R] C}
    (ha : f.comp H.a = g.comp H.a) (hb : f.comp H.b = g.comp H.b) : f = g := by
  refine (AlgHom.cancel_right (f := pair H.a H.b) H.surj).mp ?_
  rw [comp_pair, comp_pair, ha, hb]

instance [Algebra.FiniteType R B] : Algebra.FiniteType A H.P :=
  Algebra.FiniteType.of_surjective
    (overAlg _ (show (pair H.a H.b).comp (alg R A (A ⊗[R] B)) = H.a from pair_fst ..))
    H.surj

instance [Algebra.FiniteType R B] [IsNoetherianRing A] : Algebra.FinitePresentation A H.P :=
  Algebra.FinitePresentation.of_finiteType.mp inferInstance

lemma fits_map : (map H.a x).Fits y := ⟨H.b,H.agree.symm⟩

lemma fits_map_of_comp {u : A →ₐ[R] C} (f : H.P →ₐ[R] C) (h : f.comp H.a = u) :
    (map u x).Fits y :=
  h ▸ H.fits_map.map f

variable [Algebra A C] [IsScalarTower R A C]

lemma agree_section (f : H.P →ₐ[A] C) :
    map ((f.restrictScalars R).comp H.b) y = x.extend C := by
  rw [map_comp, ← H.agree]
  exact congrArg (fun a => map a x) (over_res R f)

lemma fits (f : H.P →ₐ[A] C) : (x.extend C).Fits y := ⟨_,H.agree_section f⟩

variable [Module.IsTorsionFree R C]

lemma ext_of_thin (hy : y.Thin) (f g : H.P →ₐ[A] C) : f = g := by
  have : f.restrictScalars R = g.restrictScalars R :=
    H.hom_ext ((over_res R f).trans (over_res R g).symm)
      (hy ((H.agree_section f).trans (H.agree_section g).symm))
  exact AlgHom.ext (fun x => (DFunLike.congr_fun this x : f.restrictScalars R x = _))

lemma section_of_fits (h : (x.extend C).Fits y) : Nonempty (H.P →ₐ[A] C) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨f,hf,_⟩ := H.related_iff.mp (related_of_agree (a := alg R A C) hv.symm)
  exact ⟨overAlg f hf⟩

end Graph

lemma Related.of_map [IsFractionRing R K] [G.Separated]
    {a : A →ₐ[R] C} {b : B →ₐ[R] C}
    (f : C →ₐ[R] T) (hf : Function.Injective f)
    (h : x.Related y (f.comp a) (f.comp b)) : x.Related y a b := by
  let H := x.graph y
  rw [H.related_iff_ker] at h ⊢
  rw [← comp_pair] at h
  intro z hz
  rw [RingHom.mem_ker]
  apply hf
  rw [map_zero]
  exact h hz

end J

/-- Spectrum abbreviated. -/
abbrev sp (R A : Type) [CommRing R] [CommRing A] [Algebra R A] := Sch.spec (algebraMap R A)

/-- Points as algebra homs. -/
def spPt : (A →ₐ[R] B) ≃ (sp R A).pt (algebraMap R B) where
  toFun f := ⟨f.toRingHom, RingHom.ext f.commutes⟩
  invFun x := { x.val with commutes' := RingHom.congr_fun x.property }
  left_inv _ := rfl
  right_inv _ := rfl

open CategoryTheory

abbrev spHom (f : A →ₐ[R] B) : sp R B ⟶ sp R A := (sp R A).ofPt (spPt f)

lemma spPt_comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) :
    (spHom f).app _ (spPt g) = spPt (g.comp f) := rfl

section Spread

open AlgebraicGeometry

lemma exists_spread (M : Submonoid R) [IsLocalization M B] [Algebra.FinitePresentation R A]
    (f : A →ₐ[R] B) :
    ∃ r ∈ M, ∃ (g : A →ₐ[R] Localization.Away r) (i : Localization.Away r →ₐ[R] B),
      i.comp g = f := by
  have : LocallyOfFinitePresentation (sp R A).scheme.hom := by
    refine (Sch.prop_model_iff @LocallyOfFinitePresentation
      (sp R A).model (Sch.specModel _)).mpr ?_
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)
      (φ := CommRingCat.ofHom (algebraMap R A))).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  obtain ⟨i,x,h⟩ := (RingNet.locBase B M).exists_pt (spPt f)
  let w : Localization.Away i.val →ₐ[R] B :=
    { RingNet.locι B M i.val i.mem with commutes' := RingNet.locι_eq B M i.val i.mem }
  refine ⟨i.val,i.mem,spPt.symm x,w,spPt.injective ?_⟩
  exact h

/-- A map from a basic localization. -/
def awayLift {r : R} (h : IsUnit (algebraMap R A r)) : Localization.Away r →ₐ[R] A :=
  { IsLocalization.Away.lift r h with commutes' := IsLocalization.Away.lift_eq r h }

end Spread

lemma tf_localization [Module.IsTorsionFree R A] (S : Submonoid A) :
    Module.IsTorsionFree R (Localization S) :=
  Module.IsTorsionFree.trans A

lemma tf_at [Module.IsTorsionFree R A] (p : Ideal A) [p.IsPrime] :
    Module.IsTorsionFree R (Localization.AtPrime p) :=
  tf_localization _

namespace J

variable {K : Type} [Field K] [Algebra R K] {G : GS K}
    [IsFractionRing R K] [G.Separated] [Algebra.FiniteType R B]
    [IsNoetherianRing A] [Module.IsTorsionFree R A]

lemma isOpen_fits (x : J R G A) (y : J R G B) :
    IsOpen {p : PrimeSpectrum A | (x.extend (Localization.AtPrime p.asIdeal)).Fits y} := by
  let H := x.graph y
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  let := tf_at (R := R) p.asIdeal
  obtain ⟨f⟩ := H.section_of_fits (C := Localization.AtPrime p.asIdeal) hp
  obtain ⟨r,hr,g,_⟩ := exists_spread p.asIdeal.primeCompl f
  refine ⟨(PrimeSpectrum.basicOpen r : Set _), fun q hq => ?_, (PrimeSpectrum.basicOpen r).2, hr⟩
  exact H.fits ((awayLift (IsLocalization.map_units (Localization.AtPrime q.asIdeal)
    (⟨r,hq⟩ : q.asIdeal.primeCompl))).comp g)

end J
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
