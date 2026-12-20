module
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.AG.Metric.PointDefs
public import OAI.NumberTheory.BSD.AG.Unary.Monomial

/-!
# Unary comparison: curve over a base

Take sections of the n-th theta power (AG, with the normalized curve
frames) to `OAI.NumberTheory.ShaFiniteness.Sects`. Here we evaluate on all complex points, specializing
the base to ℂ.

The comparison is elementary using Weierstrass monomials. In particular,
over a subfield F of ℂ, the AG sections are identified with the F-covariant
subspace in `OAI.NumberTheory.ShaFiniteness.Sects`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits RankCircuits.EC ShaFiniteness

variable (E : Geo) (A : Type) [CommRing A] [Algebra A ℂ]

/-- From AG curve sections to SF sections, by evaluation at complex
points in canonical frames. -/
def toSF : Val (Curve.over E (Spec A)) →ₐ[A] (Pt → ℂ) where
  toFun s p := s (R := .of ℂ) (algebraMap A ℂ, ofPt E p)
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  commutes' _ := rfl

theorem toSF_apply (s : Val (Curve.over E (Spec A))) (p) :
    toSF E A s p = s (R := .of ℂ) (algebraMap A ℂ, ofPt E p) := rfl

class ToSFAPI : Prop where
  toSF_Z (E : Geo) (A : Type) [CommRing A] [Algebra A ℂ] :
    toSF E A ((Hom.snd _ _).val (Z E)) = sigmaS
  toSF_X (E : Geo) (A : Type) [CommRing A] [Algebra A ℂ] :
    toSF E A ((Hom.snd _ _).val (X E)) = xS E
  toSF_Y (E : Geo) (A : Type) [CommRing A] [Algebra A ℂ] :
    toSF E A ((Hom.snd _ _).val (Y E)) = yS E
  sect_spec {E : Geo} {A : Type} [CommRing A] [Algebra A ℂ] [Smooth E A]
    {n : ℕ} {s} (hs : (n • θOver E (Spec A)).Section s) :
    toSF E A s ∈ Sects E 1 n
  inj {E : Geo} {A : Type} [CommRing A] [Algebra A ℂ] [Smooth E A]
    (ha : Function.Injective (algebraMap A ℂ)) {n : ℕ} {s t}
    (hs : (n • θOver E (Spec A)).Section s)
    (ht : (n • θOver E (Spec A)).Section t) :
    toSF E A s = toSF E A t → s = t
  complex {E : Geo} {n : ℕ} {f} (hf : f ∈ Sects E 1 n) :
    ∃ s, (n • θOver E (Spec ℂ)).Section s ∧ toSF E ℂ s = f
  cov {E : Geo} (F : Amb) {n : ℕ} {f} (hf : f ∈ Sects E 1 n) :
    Covariant (fun g => E.auto g) F f ↔
    ∃ s, (n • θOver E (Spec F)).Section s ∧ toSF E F s = f

export ToSFAPI (toSF_Z toSF_X toSF_Y)

end OAI.NumberTheory.BSD.AG.Curve
