module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ev
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiTheory

/-!
# Betti realization of diagrams

Basic abbreviations, coefficient change.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

namespace Dia

variable {S T V : Dia TopCat.{0}} {k l : ℤ}
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

/-- Betti cohomology. -/
abbrev B (S : Dia TopCat.{0}) (M : Type) [AddCommGroup M] : DG :=
  S.ev (Sing M)

/-- Pullback on Betti cohomology. -/
abbrev Hom.B (f : S.Hom T k) (M : Type) [AddCommGroup M] :
    (T.B M).Hom (S.B M) k :=
  f.ev (Sing M)

lemma Hom.B_linear (f : S.Hom T k) (M R : Type)
    [AddCommGroup M] [CommRing R] [Module R M] :
    (f.B M).Linear R :=
  f.ev_linear _ _

open Sing

/-- Coefficient homomorphism. -/
@[instance_reducible] def coeff (S : Dia TopCat.{0}) (u : M →+ N) : (S.B M).Hom (S.B N) :=
  (tCoeff u).ev S

/-- Shorthand for the case of ring coefficients. -/
abbrev extB (S : Dia TopCat.{0}) (σ : R →+* R') : (S.B R).Hom (S.B R') :=
  S.coeff σ.toAddMonoidHom

lemma coeff_B (f : S.Hom T k) (u : M →+ N) (x) :
    S.coeff u (f.B M x) = f.B N (T.coeff u x) :=
  (tCoeff u).ev_natural f x

lemma extB_B (f : S.Hom T k) (σ : R →+* R') (x) :
    S.extB σ (f.B R x) = f.B R' (T.extB σ x) :=
  coeff_B ..

variable (S)

@[simp] lemma coeff_id (M : Type) [AddCommGroup M] : S.coeff (.id M) = (S.B M).id := by
  simp [coeff]

lemma coeff_comp (u : N →+ L) (v : M →+ N) :
    S.coeff (u.comp v) = (S.coeff u).comp (S.coeff v) := by
  simp [coeff, tCoeff_comp]

lemma coeff_coeff (u : N →+ L) (v : M →+ N) (x) :
    S.coeff u (S.coeff v x) = S.coeff (u.comp v) x := by rw [coeff_comp]; rfl

@[simp] lemma extB_id (R : Type) [CommRing R] : S.extB (.id R) = (S.B R).id :=
  S.coeff_id R

lemma extB_comp (τ : R' →+* R'') (σ : R →+* R') :
    S.extB (τ.comp σ) = (S.extB τ).comp (S.extB σ) :=
  S.coeff_comp τ.toAddMonoidHom σ.toAddMonoidHom

lemma extB_extB (τ : R' →+* R'') (σ : R →+* R') (x) :
    S.extB τ (S.extB σ x) = S.extB (τ.comp σ) x :=
  S.coeff_coeff τ.toAddMonoidHom σ.toAddMonoidHom x

lemma coeff_semilinear [Module R M] [Module R' N] (u : M →+ N) (σ : R →+* R')
    (h : ∀ r x, u (r • x) = σ r • u x) :
    (S.coeff u).Semilinear σ :=
  (tCoeff_semilinear u σ h).ev S

lemma coeff_linear (u : M →+ N) (R : Type) [CommRing R] [Module R M] [Module R N]
    (h : ∀ (r:R) x, u (r • x) = r • u x) :
    (S.coeff u).Linear R :=
  S.coeff_semilinear u (.id R) h

lemma extB_semilinear (σ : R →+* R') :
    (S.extB σ).Semilinear σ :=
  (tCoeff_ring σ).ev S

@[simp] lemma extB_smul (σ : R →+* R') (r : R) (x) :
    S.extB σ (r • x) = σ r • S.extB σ x :=
  S.extB_semilinear σ r x

lemma coeff_cl (u : M →+ N) (x) (h : (S.eval (Sing M)).Cycle x) :
    S.coeff u ((S.eval (Sing M)).cl x h) =
      (S.eval (Sing N)).cl ((tCoeff u).eval S x) (((tCoeff u).eval S).cycle h) :=
  (tCoeff u).ev_cl ..

@[simp] lemma coeff_add (u v : M →+ N) :
    S.coeff (u+v) = S.coeff u + S.coeff v := by
  unfold coeff Theory.Hom.ev
  rw [← DG.Hom.H_add]
  apply congrArg DG.Hom.H
  refine DG.Hom.ext fun _ => eval_ext fun _ => ?_
  simp [tCoeff_app, Sing.coeff_add]
  exact DG.Hom.add_apply _ _ _

def coeffAddHom : (M →+ N) →+ (S.B M).Hom (S.B N) :=
  AddMonoidHom.mk' S.coeff S.coeff_add

@[simp] lemma coeff_zero : S.coeff (0 : M →+ N) = 0 :=
  S.coeffAddHom.map_zero

@[simp] lemma coeff_neg (u : M →+ N) :
    S.coeff (-u) = -S.coeff u :=
  S.coeffAddHom.map_neg u

@[simp] lemma coeff_sub (u v : M →+ N) :
    S.coeff (u-v) = S.coeff u - S.coeff v :=
  S.coeffAddHom.map_sub u v

lemma coeff_sum {I : Type*} (s : Finset I) (u : I → M →+ N) :
    S.coeff (∑ i ∈ s, u i) = ∑ i ∈ s, S.coeff (u i) :=
  map_sum S.coeffAddHom u s

lemma coeff_scale [Module R M] (r : R) (x : S.B M) :
    S.coeff (AddMonoidHom.smul r) x = r • x := by
  induction x using DG.H_induction
  rw [coeff_cl, ← DG.cl_smul]
  apply DG.cl_congr
  refine eval_ext fun _ => ?_
  simp [tCoeff_app]
  exact Sing.coeff_scale r _

lemma coeff_smul [Module R N] (r : R) (u : M →+ N) (x) :
    S.coeff (r • u) x = r • S.coeff u x := by
  have h : r • u = (AddMonoidHom.smul r).comp u := AddMonoidHom.ext fun _ => rfl
  rw [h, ← coeff_coeff, coeff_scale]

lemma coeff_leftInverse (u : M →+ N) (v : N →+ M)
    (h : Function.LeftInverse v u) : Function.LeftInverse (S.coeff v) (S.coeff u) := by
  have e : v.comp u = .id M := AddMonoidHom.ext h
  intro x
  rw [coeff_coeff, e, coeff_id]
  rfl

lemma coeff_bijective (u : M →+ N) (h : Function.Bijective u) :
    Function.Bijective (S.coeff u) :=
  let e := AddEquiv.ofBijective u h
  ⟨(S.coeff_leftInverse u e.symm.toAddMonoidHom e.symm_apply_apply).injective,
    Function.RightInverse.surjective
      (S.coeff_leftInverse e.symm.toAddMonoidHom u e.apply_symm_apply)⟩

lemma extB_bijective (σ : R →+* R') (h : Function.Bijective σ) :
    Function.Bijective (S.extB σ) :=
  S.coeff_bijective σ.toAddMonoidHom h

section Vertex

variable {X Y : TopCat.{0}}

lemma B_of (X : TopCat.{0}) (M : Type) [AddCommGroup M] :
    (of X).B M = Betti X M := rfl

lemma B_ofHom (f : X ⟶ Y) (M : Type) [AddCommGroup M] :
    (ofHom f).B M = bPull f.hom.continuous M := rfl

lemma coeff_of (X : TopCat.{0}) (u : M →+ N) :
    (of X).coeff u = bCoeff X u := rfl

/-- Each vertex is of finite type in the sense of Betti. -/
def FiniteType (S : Dia TopCat.{0}) : Prop := ∀ i, Sing.FiniteType (S.X i)

lemma finiteType_of_iff (X : TopCat.{0}) : (of X).FiniteType ↔ Sing.FiniteType X :=
  ⟨fun h => h (), fun h _ => h⟩

end Vertex
end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
