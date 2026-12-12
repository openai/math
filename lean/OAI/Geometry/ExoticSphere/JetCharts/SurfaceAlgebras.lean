import OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra
import OAI.Geometry.ExoticSphere.JetBounds.Annulus
import OAI.Geometry.ExoticSphere.JetCharts.GaugeSpaces
import OAI.Geometry.ExoticSphere.JetCharts.ParameterAlgebra

/-!
The algebras of surface holonomies carry leg, inversion, and scaling maps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds _root_.CategoryTheory

abbrev jets (s : Surface) := parameterAlgebra (Legs s)

abbrev annularParameter := parameterAlgebra.jetCoordinate (0 : Legs .annulus)

abbrev toArrow {A B : Morita.DGAlgebra} (f : A ⟶ B) : Morita.AlgebraMorphism A B :=
  Morita.toQuasiFunctor f

structure SurfaceAlgebras where
  algebra : Surface → Morita.DGAlgebra
  parameterHom (s) : jets s ⟶ algebra s
  legHom (s) : Legs s → (algebra .annulus ⟶ algebra s)
  revHom : algebra .annulus ⟶ algebra .annulus
  scalingHom : ℂˣ → (algebra .annulus ⟶ algebra .annulus)
  mixedTrace : Morita.AlgebraCohomology (algebra .pants)

namespace SurfaceAlgebras
variable (c : SurfaceAlgebras)

abbrev parameterArrow (s) := toArrow (c.parameterHom s)

abbrev leg (s i) := toArrow (c.legHom s i)

abbrev rev := toArrow c.revHom

abbrev scaling (z) := toArrow (c.scalingHom z)

abbrev legSeries (s) (i : Legs s) := (parameterAlgebra.jetCoordinate i).map (c.parameterArrow s)

abbrev degreeZeroDenominatorsC (s) (D) (dia) :=
  (c.parameterArrow s).ring '' degreeZeroDenominators D dia

abbrev algebraDenominators (s) (dia) :=
  (c.parameterArrow s).ring '' allowedDenominators (Legs s) dia

structure Compatible : Prop where
  depth (s) : Morita.VanishesBelow (c.algebra s).complex 0
  central (s x y) : Commute ((c.parameterArrow s).ring x) y
  leg (s i n) : (c.leg s i).ring ((c.legSeries .annulus 0).coefficient n) = (c.legSeries s i).coefficient n
  rev (x) : c.rev.ring ((c.parameterArrow .annulus).ring x) = (c.parameterArrow .annulus).ring x
  scaling (z n) : (c.scaling z).ring ((c.legSeries .annulus 0).coefficient n) =
    ((z : ℂ)^n) • (c.legSeries .annulus 0).coefficient n
  scaling_one : c.scalingHom 1 = 𝟙 _
  b_gr : Morita.Homogeneous 0 c.mixedTrace.val
  b_square : c.mixedTrace^2 = (c.parameterArrow .pants).ring (parameterAlgebra.base (∏ i, MvPolynomial.X i))

structure LocalizationSquare (s : Surface) where
  denominators : Set (Morita.AlgebraCohomology (jets s))
  contains : allowedDenominators (Legs s) false ⊆ denominators
  parameters : Morita.DGAlgebra
  algebra : Morita.DGAlgebra
  parametersMap : Morita.AlgebraMorphism (jets s) parameters
  algebraMap : Morita.AlgebraMorphism (c.algebra s) algebra
  localizedMap : Morita.AlgebraMorphism parameters algebra
  localizes_parameters : Morita.IsLocalization (Morita.generatedFamilies denominators) parametersMap
  localizes_algebra : Morita.IsLocalization (Morita.generatedFamilies ((c.parameterArrow s).ring '' denominators)) algebraMap
  commutes (x) : localizedMap.ring (parametersMap.ring x) = algebraMap.ring ((c.parameterArrow s).ring x)

lemma LocalizationSquare.evenDiagonal {c : SurfaceAlgebras} {s} (q : c.LocalizationSquare s) :
    Morita.CommutativeAntidiagonal q.parameters :=
  (parameterAlgebra.evenDiagonal _).localize q.localizes_parameters

structure LocalizedCalculations where
  exteriorBasis (q : c.LocalizationSquare .annulus) : JetBounds.ExteriorBasis q.localizedMap
  exteriorBasis_change (q r : c.LocalizationSquare .annulus) (f : Morita.AlgebraCohomology q.algebra →ₐ[ℂ] Morita.AlgebraCohomology r.algebra)
      (h : ∀ x, f (q.algebraMap.ring x) = r.algebraMap.ring x) (s) :
    f ((exteriorBasis q).basis s) = (exteriorBasis r).basis s
  exteriorBasis_rev (q : c.LocalizationSquare .annulus) {R : Type} [Ring R] [_root_.Algebra ℂ R] (f g : Morita.AlgebraCohomology q.algebra →ₐ[ℂ] R)
      (h : ∀ x, f (q.algebraMap.ring x) = g (q.algebraMap.ring (c.rev.ring x))) (i) :
    f ((exteriorBasis q).basis {i}) = -(g ((exteriorBasis q).basis {i}))
  evenDiagonal {s} (q : c.LocalizationSquare s) : s ≠ .annulus → Morita.CommutativeAntidiagonal q.algebra
  pants (q : c.LocalizationSquare .pants) :
    Morita.ExtensionBasis q.localizedMap (fun _ => 0) (fun bit : Bool => if bit then q.algebraMap.ring c.mixedTrace else 1)
  handle (q : c.LocalizationSquare .handle) :
    ∃ e : Bool × Bool → Morita.AlgebraCohomology q.algebra, e (false, false) = 1 ∧ Morita.ExtensionBasis q.localizedMap (fun _ => 0) e

end SurfaceAlgebras
end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions
  OAI.CategoryTheory.BigradedDG.Morita.TensorFractions Function

variable {A B C : Morita.DGAlgebra} {D : Set (Morita.AlgebraCohomology A)} {I : Type}

lemma raiseArr (L : Morita.FractionCalculus) {a : Morita.AlgebraMorphism A B}
    (ha : Morita.IsLocalization (Morita.generatedFamilies D) a)
    (f : Morita.AlgebraMorphism A C) (h : ∀ x ∈ D, IsUnit (f.ring x)) :
    ∃ g : Morita.AlgebraMorphism B C, ∀ x, g.ring (a.ring x) = f.ring x := by
  let l := L.extendAlong ha f (inverts_generatedFamilies h)
  exact ⟨l.lift, fun _ => (Morita.comp_algebraMap ..).symm.trans
      (Morita.algebraMap_eq_of_equivalent l.commutes _)⟩

lemma compareArr (L : Morita.FractionCalculus) {a : Morita.AlgebraMorphism A B}
    {b : Morita.AlgebraMorphism A C}
    (ha : Morita.IsLocalization (Morita.generatedFamilies D) a) {D'} (sub : D ⊆ D')
    (hb : Morita.IsLocalization (Morita.generatedFamilies D') b) :
    ∃ g : Morita.AlgebraMorphism B C, Localizes (a.ring '' D') g.ring ∧ ∀ x, g.ring (a.ring x) =
      b.ring x := by
  obtain ⟨g, h⟩ := raiseArr L ha b (fun _ hx => (localizes hb).inv _ (sub hx))
  exact ⟨g, (localizes ha).after_comp sub ((show b.ring = g.ring.comp a.ring from
    (DFunLike.ext _ _ h).symm) ▸ localizes hb), h⟩

lemma lift_localization_square (L : Morita.FractionCalculus) {B₁ C₁ C₂ : Morita.DGAlgebra} {D'}
    {f : Morita.AlgebraMorphism A B₁} {g : Morita.AlgebraMorphism B C₁}
      {k : Morita.AlgebraMorphism C C₂}
    {a : Morita.AlgebraMorphism A B} {b : Morita.AlgebraMorphism A C}
      {c : Morita.AlgebraMorphism B₁ C₁} {t : Morita.AlgebraMorphism B₁ C₂}
    (sub : D ⊆ D')
    (ha : Morita.IsLocalization (Morita.generatedFamilies D) a) (hb : Morita.IsLocalization
        (Morita.generatedFamilies D') b)
    (hc : Morita.IsLocalization (Morita.generatedFamilies (f.ring '' D)) c)
      (ht : Morita.IsLocalization (Morita.generatedFamilies (f.ring '' D')) t)
    (g₁ : ∀ x, g.ring (a.ring x) = c.ring (f.ring x))
    (k₁ : ∀ x, k.ring (b.ring x) = t.ring (f.ring x))
    (n : Morita.AlgebraMorphism C₁ C₂) (vn : ∀ x, n.ring (c.ring x) = t.ring x)
    {deg : I → Degree} {e} (h : Morita.ExtensionBasis g deg e) :
    Morita.ExtensionBasis k deg (fun i => n.ring (e i)) := by
  obtain ⟨m, M, vm⟩ := compareArr L ha sub hb
  refine basisExpansion (RelativeBasis.localize (relativeBasis h) M ?_ ?_)
    (fun _ => Morita.JetEvaluation.map_degree _ _ (h.degree _))
  · rw [show g.ring '' (a.ring '' D') = c.ring '' (f.ring '' D') by
      simp only [Set.image_image, g₁]]
    apply (localizes hc).after_comp (Set.image_mono sub)
    rw [show n.ring.comp c.ring = t.ring from DFunLike.ext _ _ vn]
    exact localizes ht

  · suffices n.ring.comp g.ring = k.ring.comp m.ring from DFunLike.congr_fun this
    apply (localizes ha).ext
    apply DFunLike.ext; intro x
    simp only [AlgHom.comp_apply, g₁, vn, vm, k₁]

namespace SurfaceAlgebras

variable {s : Surface} {c : SurfaceAlgebras}

lemma exists_square (L : Morita.FractionCalculus) (p : c.Compatible) (dia : Bool) :
    ∃ q : c.LocalizationSquare s, q.denominators = allowedDenominators (Legs s) dia := by
  let S := allowedDenominators (Legs s) dia
  have hS := centralAntidiagonal_ore (S := S) degreeZeroDenominators_dew
  have hT : Morita.OreSystem (Morita.generatedFamilies (c.algebraDenominators s dia)) :=
    centralAntidiagonal_ore (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, g⟩ := (degreeZeroDenominators_dew _ hx).degree
    exact ⟨⟨n, Morita.JetEvaluation.map_degree _ _ g⟩, p.central s x⟩)

  let a := L.localize _ hS
  let b := L.localize _ hT
  obtain ⟨g, h⟩ := raiseArr L a.isLocalization ((c.parameterArrow s).compose b.map) (by
    intro x hx; rw [Morita.comp_algebraMap]
    exact (localizes b.isLocalization).inv _ ⟨_, hx, rfl⟩)
  exact ⟨⟨S, degreeZeroDenominators_mono le_rfl (by simp), _, _, _, _, g,
    a.isLocalization, b.isLocalization, fun x => (h x).trans (Morita.comp_algebraMap ..)⟩, rfl⟩

attribute [local irreducible] Morita.tensorFamily Morita.tensorMapFamily Morita.includeFactor

lemma tensor_square_commutes (q : c.LocalizationSquare s) (K : Type) [Fintype K] (x) :
    (Morita.tensorPowerMap K q.localizedMap).ring ((Morita.tensorPowerMap K q.parametersMap).ring
        x) =
    (Morita.tensorPowerMap K q.algebraMap).ring ((Morita.tensorPowerMap K (c.parameterArrow s)).ring
        x) := by
  suffices (Morita.tensorPowerMap K q.localizedMap).ring.comp
      (Morita.tensorPowerMap K q.parametersMap).ring =
      (Morita.tensorPowerMap K q.algebraMap).ring.comp (Morita.tensorPowerMap K (c.parameterArrow s)).ring from DFunLike.congr_fun this x
  apply tensorProduct_hom_ext
  intro i; apply DFunLike.ext; intro y
  rw [show Morita.includeFactor (fun _ => jets s) i = Morita.includePowerFactor _ _ from rfl]
  simp only [AlgHom.comp_apply, Morita.tensorPowerMap_include, q.commutes]

lemma spigots_image (K : Type) [Fintype K] (f : Morita.AlgebraMorphism A B)
    (W : Set (Morita.AlgebraCohomology A)) :
    powerDenominators K (f.ring '' W) = (Morita.tensorPowerMap K f).ring '' powerDenominators K
      W := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, x, hx, rfl⟩, Morita.tensorPowerMap_include ..⟩

  · rintro _ ⟨_, ⟨i, x, hx, rfl⟩, rfl⟩
    exact ⟨i, _, ⟨x, hx, rfl⟩, (Morita.tensorPowerMap_include ..).symm⟩

lemma exists_localized_handle_basis (L : Morita.FractionCalculus) (p : c.Compatible)
    (t : c.LocalizedCalculations)
    {K : Type} [Fintype K]
    {a : Morita.AlgebraMorphism (Morita.tensorPower (jets .handle) K) A}
      {b : Morita.AlgebraMorphism (Morita.tensorPower (c.algebra .handle) K) B}
    {S} (sub : powerDenominators K (allowedDenominators (Legs .handle) false) ⊆ S)
    (ha : Morita.IsLocalization (Morita.generatedFamilies S) a)
    (hb : Morita.IsLocalization (Morita.generatedFamilies
          ((Morita.tensorPowerMap K (c.parameterArrow .handle)).ring '' S)) b)
    (g : Morita.AlgebraMorphism A B)
    (m : ∀ x, g.ring (a.ring x) = b.ring ((Morita.tensorPowerMap K (c.parameterArrow .handle)).ring
          x)) :
    ∃ e : (K → Bool × Bool) → Morita.AlgebraCohomology B, e (fun _ => (false, false)) = 1 ∧
      Morita.ExtensionBasis g (fun _ => 0) e := by
  obtain ⟨q, qd⟩ := exists_square (s := .handle) L p false
  rw [← qd] at sub
  obtain ⟨e, unit, h⟩ := t.handle q
  have r :=
    TensorBases.tensorProduct_basis (fun _ : K => e) _ (fun _ => q.evenDiagonal) (fun _ => h)
  simp only [Finset.sum_const_zero] at r
  have k := q.localizes_algebra.tensorPower K
  rw [spigots_image] at k
  obtain ⟨n, -, vn⟩ := compareArr L k (Set.image_mono sub) hb

  refine ⟨_, ?_, lift_localization_square L sub (q.localizes_parameters.tensorPower K) ha k hb
      (tensor_square_commutes q K) m n vn r⟩
  rw [TensorBases.tensorBasis_unit, map_one]
  exact fun _ => unit

end SurfaceAlgebras
end JetCharts

end

end OAI.Geometry.ExoticSphere
