import OAI.Geometry.ExoticSphere.JetCharts.GaugeDescent
import OAI.Geometry.ExoticSphere.JetCharts.Saturation

/-!
Localization of the parameter and holonomy algebras intertwines the leg map with its localized
counterpart.
-/

/-! The square of wall localizations. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG

open OAI.RepresentationTheory.Graded.GL2Jet Function

namespace GaugeSpace

/-- Plain dg algebra of functions. -/
def dgAlgebra (X : GaugeSpace) := ofDGAlgebra X.rove.coordinateDGA

abbrev ceAlgebra (X : GaugeSpace) := JetCharts.ceAlgebra GL2Jet.split X.rove

def coefficientMap (X : GaugeSpace) : X.O →ₐ[ℂ] Morita.AlgebraCohomology X.dgAlgebra :=
  (ofGraded (underlyingGrading X.rove.coordinateDGA)).comp X.castStone.toAlgHom

lemma coefficientMap_bij (X : GaugeSpace) : Bijective X.coefficientMap :=
  (ofGraded_bijective (underlyingGrading X.rove.coordinateDGA)).comp X.castStone.bijective

lemma dgAlgebraEvenDiagonal (X : GaugeSpace) : Morita.CommutativeAntidiagonal X.dgAlgebra where
  comm x y := by
    obtain ⟨x, rfl⟩ := X.coefficientMap_bij.2 x
    obtain ⟨y, rfl⟩ := X.coefficientMap_bij.2 y
    rw [←map_mul, ←map_mul, mul_comm]
  supported := by
    rintro i x hx nz
    obtain ⟨y, g, dy, rfl⟩ := X.dgAlgebra.complex.surj_G hx
    have ne : y ≠ 0 := by rintro rfl; exact nz (Cochain.cl_zero ..)
    obtain ⟨n, rfl⟩ := X.rove.within_coordinateRing g ne
    exact ⟨n, by simp [loopDegree, ofDiagonal]⟩

def TrivialAction (X : GaugeSpace) := ∀ g x, X.act g x = x

namespace Map

variable {X Y : GaugeSpace} (f : Y.Map X)

abbrev ceAlgebra : Morita.AlgebraMorphism X.ceAlgebra Y.ceAlgebra :=
  cePullback (.id GL2Jet.split) f.actionMap

def pullInvariant (u : X.TrivialAction) : X.O →ₐ[ℂ] invariantAlgebra Y.rove :=
  (invariantAlgebraMap f.actionMap).comp (X.invariantMap u)

lemma pullInvariant_val (u : X.TrivialAction) (x) :
    (f.pullInvariant u x).val = Y.castStone (f.pull x) := rfl

def mapClass (u : X.TrivialAction) : X.O →ₐ[ℂ] Morita.AlgebraCohomology Y.ceAlgebra :=
  (invariantClass GL2Jet.split Y.rove).comp (f.pullInvariant u)

lemma mapClass_gr (u : X.TrivialAction) {i x} (h : X.InvariantHomogeneous x i) :
    Morita.Homogeneous (loopDegree i) (f.mapClass u x).val :=
  invariantClass_gr (x := f.pullInvariant u x) ((h.pull f).grade)

private def pullCoefficients (u : X.TrivialAction) :
    X.rove.CoordinateRing →ₐ[ℂ] CESections GL2Jet.split Y.rove :=
  ((JetCharts.invariantMap GL2Jet.split Y.rove).comp (f.pullInvariant u)).comp
    X.castStone.symm.toAlgHom

private lemma dmap_pullCoefficients (u : X.TrivialAction) :
    IsDGMap X.rove.coordinateDGA (ceDifferential GL2Jet.split Y.rove) (f.pullCoefficients u) where
  graded _ _ hx := invariantMap_grade (f.actionMap.dmap_take.graded hx)
  d x := by rw [X.rove.d_coordinateRing,map_zero]; exact (invariantMap_cycle _).symm

def coefficientDGHom (u : X.TrivialAction) : Morita.AlgebraMorphism X.dgAlgebra Y.ceAlgebra :=
  ofDGAlgebraArr (f.dmap_pullCoefficients u)

lemma coefficientDGHom_low (u : X.TrivialAction) (a : X.O) :
    (f.coefficientDGHom u).ring (X.coefficientMap a) = f.mapClass u a :=
  ofDGAlgebraArr_cycleClass (f.dmap_pullCoefficients u) (x := X.castStone a) rfl

end Map

lemma rise_natural {X Y X' Y' : GaugeSpace} (f : Y.Map X) (g : Y'.Map X')
    (a : X'.Map X) (b : Y'.Map Y) (u : X.TrivialAction) (v : X'.TrivialAction)
    (comm : ∀ y, f (b y) = a (g y)) (x : X.O) :
    b.ceAlgebra.ring (f.mapClass u x) = g.mapClass v (a.pull x) := by
  have e : invariantAlgebraMap b.actionMap (f.pullInvariant u x) = g.pullInvariant v (a.pull x) :=
    Subtype.ext (Y'.rove.eval_ext fun y => congrArg x.val (comm y))
  exact (cePullback_invariantClass (.id GL2Jet.split) b.actionMap (f.pullInvariant u x)).trans
    (congrArg _ e)

end GaugeSpace

lemma localizes_post {U V W : Type} [Ring U] [Ring V] [Ring W]
    [_root_.Algebra ℂ U] [_root_.Algebra ℂ V] [_root_.Algebra ℂ W] {D : Set U}
    {f : U →ₐ[ℂ] V} (h : Localizes D f) {g : V →ₐ[ℂ] W} (k : Bijective g) :
    Localizes D (g.comp f) where
  inv _ hd := (h.inv _ hd).map g
  ker x hx := h.ker x (k.1 ((show g (f x) = 0 from hx).trans (map_zero _).symm))

  sur y := by
    obtain ⟨y, rfl⟩ := k.2 y
    obtain ⟨d, hd, x, e⟩ := h.sur y
    exact ⟨d, hd, x, (map_mul ..).symm.trans (congrArg g e)⟩

lemma GaugeSpace.LocalizationMap.localizes {X Y : GaugeSpace} {f : Y.Map X} {D}
    (h : LocalizationMap f D) : Localizes D f.pull := ⟨h.inv, h.ker, h.sur⟩

namespace ParameterDenominators

variable {I : Type}

abbrev denominators (I : Type) (d : Bool) := degreeZeroDenominators (resonancePolynomials I) d

lemma denominators_subset (I : Type) (d : Bool) : denominators I d ⊆ allowedDenominators I d :=
  degreeZeroDenominators_mono (fun _ hx => resonancePolynomials_ne _
      (resonancePolynomials_rename _ hx)) le_rfl

open parameterAlgebra

def parameterEquiv (I : Type) : Morita.AlgebraCohomology (parameterAlgebra I) ≃ₐ[ℂ] (params I).O :=
  (AlgEquiv.ofBijective _ gradedInclusion_bijective).symm.trans
    (AlgEquiv.ofBijective _ (evaluatePolynomial_free I))

lemma parameterEquiv_pools (p : JetPolynomials.P I) :
    parameterEquiv I (gradedInclusion p) = evaluatePolynomial I p := by
  let e := AlgEquiv.ofBijective _ (gradedInclusion_bijective (I := I))
  exact congrArg (evaluatePolynomial I) (e.symm_apply_apply p)

lemma parameterEquiv_base (p : Morita.PolynomialRing I) :
    parameterEquiv I (parameterAlgebra.base p) = evaluateConstantCoeffs I p := by
  suffices
      (parameterEquiv
        I).toAlgHom.comp parameterAlgebra.base = evaluateConstantCoeffs I from DFunLike.congr_fun this p
  apply MvPolynomial.algHom_ext
  intro i
  change parameterEquiv I (parameterAlgebra.base _) = _
  rw [base_X, Morita.JetEvaluation.constantTerm, jetCoordinate_x, parameterEquiv_pools,
      evaluatePolynomial_x, evaluateConstantCoeffs_coefficient]

lemma parameterEquiv_first (i : I) :
    parameterEquiv I (jetCoordinate i).linearTerm = coefficient i 1 := by
  rw [Morita.JetEvaluation.linearTerm, jetCoordinate_x, parameterEquiv_pools, evaluatePolynomial_x]

lemma parameterEquiv_denominators (I : Type) (d : Bool) :
    parameterEquiv I '' denominators I d = parameterDenominators I d := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,(⟨p,hp,rfl⟩|⟨e,i,rfl⟩),rfl⟩
    · rw [parameterEquiv_base]; exact .inl ⟨_, hp, rfl⟩
    · rw [parameterEquiv_first]; exact .inr ⟨e, i, rfl⟩
  · rintro _ (⟨p,hp,rfl⟩|⟨e,i,rfl⟩)
    · exact ⟨_, .inl ⟨_, hp, rfl⟩, parameterEquiv_base p⟩
    · exact ⟨_, .inr ⟨e, i, rfl⟩, parameterEquiv_first i⟩

variable (s : Surface) (d : Bool)

private def includeParameters :
    JetPolynomials.P (Legs s) →ₐ[ℂ] (localParameters s d).rove.CoordinateRing :=
  (localParameters s d).castStone.toAlgHom.comp ((stripParameters s d).pull.comp
      (evaluatePolynomial _))

private lemma dmap_includeParameters :
    IsDGMap (JetPolynomials.grade _).zeroDifferential (localParameters s d).rove.coordinateDGA
      (includeParameters s d) := by
  refine JetPolynomials.dMap _ ?_ (fun _ => rfl)
  rintro ⟨i, n⟩
  change (localParameters s d).castStone ((stripParameters s d).pull (evaluatePolynomial _ _)) ∈ _
  rw [evaluatePolynomial_x]
  exact ((invariantHomogeneous_coefficient i n).pull (stripParameters s d)).grade

def localizedDGHom : Morita.AlgebraMorphism (jets s) (localParameters s d).dgAlgebra :=
  ofDGAlgebraArr (dmap_includeParameters s d)

lemma localizedDGHom_formula (x) :
    (localizedDGHom s d).ring x =
      (localParameters s d).coefficientMap ((stripParameters s d).pull (parameterEquiv _ x)) := by
  obtain ⟨p, rfl⟩ := gradedInclusion_bijective.2 x
  rw [parameterEquiv_pools]
  exact ofDGAlgebraArr_cycleClass (dmap_includeParameters s d) (x := p) rfl

lemma loc_localizedDGHom :
    Morita.IsLocalization (Morita.generatedFamilies (denominators _ d)) (localizedDGHom s d) := by
  refine Localizes.loc ?_ (Morita.CentralFractions.centralAntidiagonal_ore
      degreeZeroDenominators_dew)
  rw [show (localizedDGHom s d).ring = (localParameters s d).coefficientMap.comp
      ((stripParameters s d).pull.comp (parameterEquiv _).toAlgHom) from
    DFunLike.ext _ _ (localizedDGHom_formula s d)]
  refine localizes_post ?_ (GaugeSpace.coefficientMap_bij _)
  apply (Localizes.of_bijective (f := (parameterEquiv (Legs s)).toAlgHom)
    (parameterEquiv _).bijective).comp (Set.empty_subset _)
  erw [parameterEquiv_denominators]
  exact (parameters_localizationMap s d).localizes

lemma parameters_trivial (I : Type) : (params I).TrivialAction := fun _ _ => rfl

lemma calm : (localParameters s d).TrivialAction := fun _ _ => rfl

def holonomyDenominators : Set (invariantAlgebra (gaugeAction s)) :=
  (legParameters s).pullInvariant (parameters_trivial _) '' parameterDenominators _ d

lemma holonomyDenominators_val :
    (invariantAlgebra (gaugeAction s)).val '' ParameterDenominators.holonomyDenominators s d =
      (holonomies s).castStone '' JetCharts.holonomyDenominators s d := by
  unfold ParameterDenominators.holonomyDenominators JetCharts.holonomyDenominators
  rw [Set.image_image, Set.image_image]
  rfl

lemma holonomyDenominators_localizesInvariants :
    LocalizesInvariants (stripHolonomies s d).actionMap (ParameterDenominators.holonomyDenominators
        s d) where
  loop := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨i, k⟩ := parameterDenominators_homogeneous d _ ha
    exact ⟨i, (k.pull (legParameters s)).grade⟩
  localizes := by
    erw [holonomyDenominators_val]
    change Localizes (id '' JetCharts.holonomyDenominators s d) (stripHolonomies s d).pull
    rw [Set.image_id]
    exact (holonomies_localizationMap s d).localizes

lemma write_stage (x) :
    (surfaceAlgebras.parameterArrow s).ring x = (legParameters s).mapClass (parameters_trivial _)
      (parameterEquiv _ x) := by
  obtain ⟨p, rfl⟩ := gradedInclusion_bijective.2 x
  rw [parameterEquiv_pools]
  exact surfaceAlgebras_write ..

abbrev imageDenominators := (surfaceAlgebras.parameterArrow s).ring '' denominators _ d

lemma imageDenominators_subset : imageDenominators s d ⊆ surfaceAlgebras.algebraDenominators s d :=
  Set.image_mono (denominators_subset _ d)

lemma imageDenominators_holonomyDenominators :
    imageDenominators s d = invariantClass GL2Jet.split (gaugeAction s) ''
      ParameterDenominators.holonomyDenominators s d := by
  unfold ParameterDenominators.holonomyDenominators imageDenominators
  rw [←parameterEquiv_denominators, Set.image_image, Set.image_image]
  exact congrArg (· '' denominators _ d) (funext (write_stage s))

abbrev localizedCE :
    Morita.AlgebraMorphism (surfaceAlgebras.algebra s) (localHolonomies s d).ceAlgebra :=
  (stripHolonomies s d).ceAlgebra

lemma loc_localizedCE :
    Morita.IsLocalization (Morita.generatedFamilies (imageDenominators s d)) (localizedCE s d) := by
  rw [imageDenominators_holonomyDenominators]
  exact (holonomyDenominators_localizesInvariants s d).loc _

def localizedLegMap :
    Morita.AlgebraMorphism (localParameters s d).dgAlgebra (localHolonomies s d).ceAlgebra :=
  (localLegParameters s d).coefficientDGHom (calm s d)

lemma localizedLegMap_formula (x) :
    (localizedLegMap s d).ring ((localParameters s d).coefficientMap x) =
      (localLegParameters s d).mapClass (calm s d) x :=
  (localLegParameters s d).coefficientDGHom_low ..

lemma localizedLegMap_over (x) :
    (localizedLegMap s d).ring ((localizedDGHom s d).ring x) =
      (localizedCE s d).ring ((surfaceAlgebras.parameterArrow s).ring x) := by
  rw [localizedDGHom_formula, localizedLegMap_formula, write_stage]
  exact (GaugeSpace.rise_natural (legParameters s) (localLegParameters s d) (stripParameters s d)
    (stripHolonomies s d) _ _ (fun _ => rfl) _).symm

end ParameterDenominators

lemma toArrow_formula {A B : Morita.DGAlgebra} (f : A ⟶ B) (x : Morita.AlgebraCohomology A) :
    ((toArrow f).ring x).val = mapH (Morita.DGAlgebra.chainMap f) x.val :=
  Morita.toQuasiFunctor_cohomology ..

lemma toArrow_mapMatrix {A B C : Morita.DGAlgebra} (f : A ⟶ B) (g : B ⟶ C) (x) :
    (toArrow g).ring ((toArrow f).ring x) = (toArrow (f ≫ g)).ring x := by
  change ((toArrow g).ring ((toArrow f).ring x)).val = ((toArrow (f ≫ g)).ring x).val
  rw [toArrow_formula, toArrow_formula, toArrow_formula]
  obtain ⟨_, _, rfl⟩ := A.complex.surj x.val
  rfl

lemma toArrow_square {A B C D : Morita.DGAlgebra} {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C} {k : C ⟶ D}
    (eq : f ≫ g = h ≫ k) (x) :
    (toArrow g).ring ((toArrow f).ring x) = (toArrow k).ring ((toArrow h).ring x) := by
  rw [toArrow_mapMatrix, toArrow_mapMatrix, eq]

namespace GaugeSpace
variable {W X Y Z : GaugeSpace}

lemma ceAlgebra_mapMatrix (f : X.Map Y) (g : Y.Map Z) (x) :
    f.ceAlgebra.ring (g.ceAlgebra.ring x) = (g.comp f).ceAlgebra.ring x := by
  erw [toArrow_mapMatrix, ←ceAlgebraHom_comp]
  rfl

lemma Map.determined (f g : X.Map Y) (e : ∀ x, f x = g x) : f = g := by
  have : f.toFun = g.toFun := funext e
  cases f; cases g; congr

lemma ceAlgebra_square (f : W.Map X) (g : X.Map Z) (h : W.Map Y) (k : Y.Map Z)
    (eq : ∀ w, g (f w) = k (h w)) (z) :
    f.ceAlgebra.ring (g.ceAlgebra.ring z) = h.ceAlgebra.ring (k.ceAlgebra.ring z) := by
  rw [ceAlgebra_mapMatrix, ceAlgebra_mapMatrix, (g.comp f).determined (k.comp h) eq]

end GaugeSpace

lemma ParameterDenominators.reverse_localizedCE (d : Bool) (x) :
    (reverseW d).ceAlgebra.ring ((localizedCE .annulus d).ring x) =
      (localizedCE .annulus d).ring (surfaceAlgebras.rev.ring x) :=
  GaugeSpace.ceAlgebra_square _ (stripHolonomies .annulus d) _ JetCharts.reverse (fun _ => rfl) x

end JetCharts

end

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG

open OAI.RepresentationTheory.Graded.GL2Jet Function

section

variable {R S R' S' : Type} [Ring R] [Ring S] [Ring R'] [Ring S']
  [_root_.Algebra ℂ R] [_root_.Algebra ℂ S] [_root_.Algebra ℂ R'] [_root_.Algebra ℂ S']

structure FixedSubalgebra (a : R →ₐ[ℂ] R') (σ : R' →ₐ[ℂ] R') : Prop where
  inj : Injective a
  invariantHomogeneous (x) : σ (a x) = a x
  desc (y) : σ y = y → ∃ x, a x = y

lemma FixedSubalgebra.by_pair {a : R →ₐ[ℂ] R'} {σ : R' →ₐ[ℂ] R'}
    (z : R') (p : RelativeBasis a (fun i : Bool => if i then z else 1))
    (flip : σ z = -z) (fix : ∀ x, σ (a x) = a x) :
    FixedSubalgebra a σ where
  inj := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine p.independent (fun _ => x) {false} ?_ false (by simp)
    rw [Finset.sum_singleton]
    exact show a x * 1 = 0 by rw [mul_one,hx]
  invariantHomogeneous := fix
  desc y hy := by
    obtain ⟨x, rfl⟩ := (DirectSumBasis.finite_iff.mp p).2 y
    simp only [Fintype.sum_bool] at hy ⊢
    change σ (a (x true) * z + a (x false) * 1) = _ at hy
    have e : -(a (x true) * z) = a (x true) * z := by
      change σ (a (x true) * z + a (x false) * 1) =
        a (x true) * z + a (x false) * 1 at hy
      rw [mul_one, map_add, fix, map_mul, fix, flip, mul_neg] at hy
      exact add_right_cancel hy
    have k : a (x true) * z = 0 := by
      apply smul_right_injective _ (two_ne_zero' ℂ)
      dsimp only
      rw [two_smul, smul_zero, ←neg_eq_iff_add_eq_zero]
      exact e
    exact ⟨x false, show a (x false) = a (x true) * z + a (x false) * 1 by
      rw [k, zero_add, mul_one]⟩

structure InvariantSquare (f : R →ₐ[ℂ] S) (g : R' →ₐ[ℂ] S') (a : R →ₐ[ℂ] R') (b : S →ₐ[ℂ] S')
    (σ : R' →ₐ[ℂ] R') (τ : S' →ₐ[ℂ] S') : Prop where
  left : FixedSubalgebra a σ
  right : FixedSubalgebra b τ
  square (x) : b (f x) = g (a x)
  intertwines (x) : τ (g x) = g (σ x)

namespace InvariantSquare

variable {f : R →ₐ[ℂ] S} {g : R' →ₐ[ℂ] S'} {a : R →ₐ[ℂ] R'} {b : S →ₐ[ℂ] S'}
    {σ : R' →ₐ[ℂ] R'} {τ : S' →ₐ[ℂ] S'}

lemma bij (h : InvariantSquare f g a b σ τ) (k : Bijective g) : Bijective f := by
  constructor
  · intro x y e
    exact h.left.inj (k.1 (by rw [←h.square, ←h.square, e]))
  · intro y
    obtain ⟨x, m⟩ := k.2 (b y)
    obtain ⟨x, rfl⟩ := h.left.desc x (k.1 (by rw [←h.intertwines, m, h.right.invariantHomogeneous]))
    exact ⟨x, h.right.inj ((h.square x).trans m)⟩

lemma descend (h : InvariantSquare f g a b σ τ)
    {I : Type} {e : I → S} {e' : I → S'}
    (p : RelativeBasis g e') (up : ∀ i, b (e i) = e' i) : RelativeBasis f e := by

  apply DirectSumBasis.of_directSumBasis
  · intro x s H i hi
    change ∑ j ∈ s, f (x j) * e j = 0 at H
    have t := congrArg b H
    simp only [map_sum, map_mul, h.square, up, map_zero] at t
    exact h.left.inj ((p.independent (fun j => a (x j)) s t i hi).trans (map_zero _).symm)
  · intro y
    have k (i) : σ (p.proj i (b y)) = p.proj i (b y) := by
      calc
        _ = p.proj i (τ (b y)) := p.comm σ.toLinearMap τ.toLinearMap (by
          intro j x
          change τ (g x * e' j) = g (σ x) * e' j
          rw [map_mul, h.intertwines, ←up, h.right.invariantHomogeneous]) i (b y)
        _ = _ := by rw [h.right.invariantHomogeneous]
    choose x hx using fun i => h.left.desc _ (k i)
    obtain ⟨s, m⟩ := p.reconstruct (b y)
    refine ⟨x, s, h.right.inj ?_⟩
    change b (∑ j ∈ s, f (x j) * e j) = b y
    simp only [map_sum, map_mul, h.square, hx, up]
    exact m

end InvariantSquare
end

lemma degreeZeroBasis_of_relativeBasis {P : Type} [Group P] {S : DilationGroup P}
    {X Y : ParameterSpace S}
    {I : Type} {f : Y.Map X (.id P)} {z : I → invariantAlgebra Y}
    (p : RelativeBasis f.take (fun i => (z i).val))
    (g : ∀ i, (z i).val ∈ Y.levelsOfFunctions.component 0) :
    DegreeZeroBasis f z where
  degree := g
  directSumBasis := by
    convert p using 1
    funext i
    exact LinearMap.ext fun x => mul_comm _ (f.take x)

namespace GaugeSpace

lemma Map.FiniteBasis.relativeBasis {X Y : GaugeSpace} {f : Y.Map X} {I : Type} [Fintype I]
    {z : I → Y.O}
    (h : f.FiniteBasis z) : RelativeBasis f.pull z :=
  DirectSumBasis.finite_iff.mpr h.expand

namespace SquareRootCover
variable {X : GaugeSpace} (t : SquareRootCover X)

lemma fixedSubalgebra : FixedSubalgebra t.projection.pull t.swap.pull :=
  FixedSubalgebra.by_pair _ (t.finiteBasis.relativeBasis) t.swap_rootFunction t.swap_pull

def invariantRoot : invariantAlgebra t.cover.rove :=
  ⟨_, t.rootFunction_invariantHomogeneous.invariant⟩

lemma invariantRoot_grade : t.invariantRoot.val ∈ t.cover.rove.levelsOfFunctions.component 0 :=
  t.rootFunction_invariantHomogeneous.grade

def basisTerm (i : Bool) : invariantAlgebra t.cover.rove :=
  if i then t.invariantRoot else 1

lemma degreeZeroBasis : DegreeZeroBasis t.projection.actionMap t.basisTerm := by
  apply degreeZeroBasis_of_relativeBasis
  · have k : (fun i => (t.basisTerm i).val) =
        (fun i : Bool => if i then t.cover.castStone t.rootFunction else 1) := by
      funext i; cases i <;> rfl
    rw [k]
    exact t.finiteBasis.relativeBasis
  · rintro (_|_)
    · exact t.cover.rove.coordinateDGA.one_mem
    · exact t.invariantRoot_grade

lemma ceAlgebra_fixedSubalgebra :
    FixedSubalgebra t.projection.ceAlgebra.ring t.swap.ceAlgebra.ring := by
  refine FixedSubalgebra.by_pair (invariantClass GL2Jet.split _ t.invariantRoot) ?_ ?_ ?_
  · rw [show (fun i : Bool => if i then invariantClass GL2Jet.split _ t.invariantRoot else 1) =
        (fun i => invariantClass GL2Jet.split _ (t.basisTerm i)) from
      funext (by
        rintro (_|_)
        · exact (map_one (invariantClass GL2Jet.split t.cover.rove)).symm
        · rfl)]
    exact t.degreeZeroBasis.multiplication_basis GL2Jet.split
  · exact (cePullback_invariantClass (.id GL2Jet.split) t.swap.actionMap t.invariantRoot).trans
      (map_neg (invariantClass GL2Jet.split t.cover.rove) t.invariantRoot)
  · intro x
    rw [ceAlgebra_mapMatrix, (t.projection.comp t.swap).determined t.projection t.projection_swap]

end SquareRootCover
end GaugeSpace
end JetCharts

end

end OAI.Geometry.ExoticSphere
