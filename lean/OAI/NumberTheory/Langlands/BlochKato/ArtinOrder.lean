module

public import OAI.NumberTheory.Langlands.BlochKato.EquivariantProof

import OAI.NumberTheory.Langlands.FRep.GlobalDescent

/-!
# Paper 9 equivariant order headlines

* `ArtinBasics` admissibility, finiteness of spaces computing the
  multiplicities, geometricity for L-functions in the formulas.
  Also use scalar well-definedness (P9 scalar headlines).
* `ArtinOrder` simultaneous formula for the towers and for finite
  Galois levels (using all ℓ-adic τ).
* `ArtinInteger` finite version at integers.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Langlands

open Langlands.FinPlace Langlands.FRep

variable [PeriodRings]

structure ArtinWellDefined
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)) : Prop where
  smooth (T) : (X.selmerTower p T).Smooth
  admissible (T) : (X.selmerTower p T).Admissible
  smooth_zero : X.towerZero.Smooth
  admissible_zero : X.towerZero.Admissible
  restriction {K : Type} [Field K] [NumberField K] (i : ClosureHom F K) : (X.galRes i).Geometric
  twist {K : Type} [Field K] [NumberField K] (i : ClosureHom F K)
      {τ : FRep (QpBar p) (AbsGal K)} (hτ : τ.OpenKer) :
    ((X.galRes i).tensor τ).Geometric ∧
    ((X.dagger.galRes i).tensor τ).Geometric ∧
    ((X.galRes i).tensor τ.dual).Geometric
  dual_tate (a) : (X.dual.tate a).Geometric
  tower_multiplicity {K : Type} [Field K] [NumberField K] (i : ClosureHom F K) (T)
      {τ : FRep (QpBar p) (AbsGal K)} (hτ : τ.OpenKer) :
    FiniteDimensional (QpBar p)
      (τ.ρ.IntertwiningMap ((X.selmerTower p T).along i.galMap.toMonoidHom)) ∧
    FiniteDimensional (QpBar p)
      (τ.ρ.IntertwiningMap (X.towerZero.along i.galMap.toMonoidHom))
  finite_multiplicity {D : Type} [Field D] [NumberField D]
      (j : ClosureHom F D) (h : j.base.IsGalois) (T)
      (τ : FRep (QpBar p) j.base.Gal) :
    FiniteDimensional (QpBar p) (τ.ρ.IntertwiningMap (X.selmerGal p T j h)) ∧
    FiniteDimensional (QpBar p) (τ.ρ.IntertwiningMap (X.invariantsGal j h))

def ArtinBasics : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}, X.Geometric → ArtinWellDefined X

variable [LocalWDData]

structure ArtinOrder : Prop where
  tower_virtual : Virtual
  tower_genuine : Genuine
  finite {F K D : Type} [Field F] [NumberField F]
      [Field K] [NumberField K] [Field D] [NumberField D]
      {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}
      (hX : X.Geometric) (ι : QpBar p ≃+* ℂ) (T : Finset (FinPlace F))
      (i : ClosureHom F K) (j : ClosureHom K D) (h : j.base.IsGalois)
      (τ : FRep (QpBar p) j.base.Gal) :
    ((τ.multIn ((X.galRes i).selmerGal p (above i.base T) j h) : ℤ) -
        τ.multIn ((X.galRes i).invariantsGal j h) =
      ((X.dagger.galRes i).tensor (τ.inflateGal j h)).ordL ι (above i.base T)) ∧
    (X.HasWeight ι (-1) →
      (τ.multIn ((X.galRes i).selmerGal p ∅ j h) : ℤ) =
        ((X.galRes i).tensor (τ.inflateGal j h).dual).ordL ι ∅)

def ArtinInteger : Prop :=
  ∀ {F K D : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Field D] [NumberField D]
    {p : ℕ} [Fact p.Prime] {Y : FRep (QpBar p) (AbsGal F)},
    Y.Geometric → ∀ (ι : QpBar p ≃+* ℂ) (T : Finset (FinPlace F))
      (i : ClosureHom F K) (a : ℤ) (j : ClosureHom K D) (h : j.base.IsGalois)
      (τ : FRep (QpBar p) j.base.Gal),
      let B := Y.dual.tate (1-a)
      (((Y.galRes i).tensor (τ.inflateGal j h)).L ι (above i.base T)).ord a =
        (τ.multIn ((B.galRes i).selmerGal p (above i.base T) j h) : ℤ) -
        τ.multIn ((B.galRes i).invariantsGal j h)

theorem ArtinOrder.mk' (v : Virtual) (g : Genuine) : ArtinOrder where
  tower_virtual := v
  tower_genuine := g
  finite hX _ _ _ _ _ _ :=
    ⟨v.finite hX .., fun hw => g.finite hX hw ..⟩


omit [LocalWDData] in
theorem ArtinBasics.proof [GeoAPI] [FiniteSelmer] : ArtinBasics := by
  intro F _ _ p _ X hX
  refine ⟨X.smooth_selmerTower p, admissibleSelmer hX, X.smooth_towerZero, X.admissible_towerZero,
    fun i => hX.galRes i, fun i _ hτ =>
      ⟨(hX.galRes i).tensor hτ.geometric, ((hX.dual.tate 1).galRes i).tensor hτ.geometric,
        (hX.galRes i).tensor hτ.geometric.dual⟩,
    fun a => hX.dual.tate a, ?_, ?_⟩
  · intro K _ _ i T τ hτ
    have hi := (i.isOpenEmbedding_galMap i.finite).isOpenMap
    exact ⟨hτ.intertwining_finite ((admissibleSelmer hX T).along _ hi),
      hτ.intertwining_finite (X.admissible_towerZero.along _ hi)⟩
  · intro D _ _ j h T τ
    have := (hX.galRes j).finite_selmer (above j.base T)
    exact ⟨τ.ρ.intertwining_finite _, τ.ρ.intertwining_finite _⟩

theorem ArtinInteger.of_virtual [GeoAPI] [AnalyticOrders] (v : Virtual) : ArtinInteger := by
  intro F K D _ _ _ _ _ _ p _ Y hY ι T i a j h τ
  exact (v.integer_finite hY ι T i a j h τ).symm

end OAI.NumberTheory.Langlands.BlochKato
