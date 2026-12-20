module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.CurveZero
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm

/-!
# Transport along a curve, with singular fiber

Interface for the deformation step. Relative cohomology of a projective
surface descends to a singular image under a finite map, assuming vanishing
on curves and good behavior of the boundary. Relative classes on a marked
fiber in a family can be extended after base change controlled over the
smooth locus.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

open Et OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

variable {k : Type} [Field k] {S : Scheme.{0}}

/-- Curve cover with mark. -/
structure Cover (s : S ⟶ Sp k) (U : S.Opens) (φ : Sp k ⟶ S) where
  B : Scheme.{0}
  f : B ⟶ S
  integral : IsIntegral B
  smooth : SmoothOfRelativeDimension 1 (f ≫ s)
  dim : Order.krullDim B = 1
  projective : IsProjective (f ≫ s)
  finite : IsFinite f
  surjective : Surjective f
  flat : Flat f
  etale : Etale (f ∣_ U)
  W : B.Opens
  mark : Sp k ⟶ W.toScheme
  mark_f : mark ≫ W.ι ≫ f = φ
  val_W : (W : Set B) = f ⁻¹' U ∪ Set.range (mark ≫ W.ι)

variable {P : SchPair} {s : S ⟶ Sp k} {U : S.Opens} {φ : Sp k ⟶ S}

/-- For the pair pulled to W, every fiber class at mark lifts. -/
def Cover.Extends (c : Cover s U φ) (p : P.X ⟶ S) (n : ℕ) : Prop :=
  ∀ {Q : SchPair} (q : Q.X ⟶ c.W.toScheme) (g : Q.X ⟶ P.X),
    IsPullback g q p (c.W.ι ≫ c.f) →
    g ⁻¹' P.boundary = Q.boundary →
    ∀ {R : SchPair} (r : R.X ⟶ Sp k) (h : R.Hom Q),
      IsPullback h.map r q c.mark → h.map ⁻¹' Q.boundary = R.boundary →
      Function.Surjective (h.pull (ZMod n) 2)

/-- Some fiber in U has smooth affine surface interior. -/
def OneAffine (s : S ⟶ Sp k) (U : S.Opens) (p : P.X ⟶ S) : Prop :=
  ∃ (σ : Sp k ⟶ U.toScheme), σ ≫ U.ι ≫ s = 𝟙 _ ∧
  ∃ (X : Scheme.{0}) (g : X ⟶ P.X) (b : X ⟶ Sp k), IsPullback g b p (σ ≫ U.ι) ∧
  ∃ V : X.Opens, (V : Set X) = g ⁻¹' P.interior ∧
    IsAffine V.toScheme ∧ SmoothOfRelativeDimension 2 (V.ι ≫ b)

class Transport : Prop where
  descend {k : Type} [Field k] [IsAlgClosed k] [FFAlg k]
    {P Q : SchPair} (p : P.X ⟶ Sp k) (q : Q.X ⟶ Sp k)
    [IsProjective p] [IsIntegral P.X] (dim : Order.krullDim P.X = 2)
    [IsSFT q] {D : Scheme.{0}} (j : D ⟶ P.X) [IsClosedImmersion j]
    (range : Set.range j = P.boundary) [IsIntegral D] (curve : Order.krullDim D = 1)
    (f : P.Hom Q) (w : f.map ≫ q = p) [IsFinite f.map]
    (pre : f.map ⁻¹' Q.boundary = P.boundary)
    (iso : ∃ V : Q.X.Opens, IsIso (f.map ∣_ V) ∧ ∃ x ∈ P.boundary, f.map x ∈ V)
    {n : ℕ} (hn : (n : k) ≠ 0) (v : P.H (ZMod n) 2) (zero : CurveZero p v) :
    ∃ u, f.pull (ZMod n) 2 u = v
  lift {k : Type} [Field k] [IsAlgClosed k] [FFAlg k]
    {S : Scheme.{0}} (s : S ⟶ Sp k)
    [IsProjective s] [SmoothOfRelativeDimension 1 s] [IsIntegral S]
    (U : S.Opens) (φ : Sp k ⟶ S) (mark : φ ≫ s = 𝟙 _)
    (bad : Set.range φ ⊆ (U : Set S)ᶜ)
    {P : SchPair} (p : P.X ⟶ S) [IsProper p] [Smooth (p ∣_ U)]
    {D : Scheme.{0}} (j : D ⟶ P.X) [IsClosedImmersion j] [Smooth ((j ≫ p) ∣_ U)]
    (range : Set.range j = P.boundary) (aff : OneAffine s U p)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (t : ℕ) :
    ∃ c : Cover s U φ, c.Extends p (ℓ^t)

end OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate
