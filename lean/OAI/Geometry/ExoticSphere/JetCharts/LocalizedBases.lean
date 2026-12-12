import OAI.Geometry.ExoticSphere.JetCharts.AbelianGauge
import OAI.Geometry.ExoticSphere.JetCharts.CotangentBasis
import OAI.Geometry.ExoticSphere.JetCharts.ExteriorBasis
import OAI.Geometry.ExoticSphere.JetCharts.LocalizationSquare
import OAI.Geometry.ExoticSphere.JetCharts.TrivialGauge

/-!
Exterior monomials in the torus forms give the annular basis over localized parameter functions. The
pair calculation uses the parameter functions themselves.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts.TorusForms
open OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Graded.GL2Jet
  OAI.RepresentationTheory.Algebraic OAI.RepresentationTheory.Algebraic.GL2
  OAI.Algebra.BigradedComplex
open PowerSeries hiding X

lemma head (t : TorN) : coeff 0 t.val.val = 1 := by
  rw [coeff_zero_eq_constantCoeff, ←torBase_val, torBase_n, Units.val_one]

def positiveCoeff (i : ℕ) : torBasedJets.O :=
  ⟨fun t => _root_.PowerSeries.coeff (i+1) t.val.val,
    IsPolynomial.scalar.mp ((tor_val (i+1)).comp torSplit.arrow.reg)⟩

lemma positiveCoeff_hits (w : ℕ → ℂ) : ∃ t : TorN, ∀ i, ev t (positiveCoeff i) = w i := by
  let f : ℕ → ℂ := fun n => Nat.casesOn n 1 w
  have e : constantCoeff (mk f) = 1 := by rw [←coeff_zero_eq_constantCoeff,coeff_mk]; rfl
  have u : IsUnit (mk f) := by rw [_root_.PowerSeries.isUnit_iff_constantCoeff,e]; exact isUnit_one
  have m : torBase u.unit = 1 := Units.ext e
  exact ⟨⟨u.unit, m⟩, fun i => coeff_mk (i+1) f⟩

lemma positiveCoeff_loop (i) :
    positiveCoeff i ∈ torBasedJets.levels.component (loopDegree (i+1 : ℕ)) := by
  refine (torBasedJets.mem_loop ..).mpr fun z t => ?_
  rw [zpow_natCast]
  exact coeff_rescale ..

lemma positiveCoeff_gen {Q : CoordinateRing TorN} (h : ∀ i, (positiveCoeff i).val ∈ Q) :
    torBasedJets.O ≤ Q := by
  have s : RegularSeries Q (fun t => t.val.val) := by
    intro i
    cases i with
    | zero => simp only [head]; exact IsPolynomial.const 1
    | succ i => exact IsPolynomial.scalar.mpr (h i)
  change IsRegular Q torBasedJets.O id
  exact reg_torBasedJets.mpr (reg_tor.mpr ⟨s, s.inv (by simp only [torBase_n]; exact IsPolynomial.const _)⟩)

lemma positiveCoeff_free :
    Function.Bijective (MvPolynomial.aeval (R := ℂ) positiveCoeff) := by
  constructor
  · intro p q h
    apply MvPolynomial.funext
    intro w
    obtain ⟨t, ht⟩ := positiveCoeff_hits w
    have e : (ev t).comp (MvPolynomial.aeval positiveCoeff) = MvPolynomial.aeval w :=
      MvPolynomial.algHom_ext fun i => by simp [ht]
    rw [←MvPolynomial.aeval_eq_eval, ←e, AlgHom.comp_apply, AlgHom.comp_apply, h]
  · intro a
    let g := torBasedJets.O.val.comp (MvPolynomial.aeval positiveCoeff)
    have le : torBasedJets.O ≤ g.range :=
      positiveCoeff_gen fun i => ⟨MvPolynomial.X i, by simp [g]⟩
    obtain ⟨p, h⟩ := le a.property
    exact ⟨p, Subtype.ext h⟩

def polynomialEquiv : MvPolynomial ℕ ℂ ≃ₐ[ℂ] torBasedJets.O :=
  AlgEquiv.ofBijective _ positiveCoeff_free

lemma polynomialEquiv_x (i) : polynomialEquiv (MvPolynomial.X i) = positiveCoeff i :=
  MvPolynomial.aeval_X ..

abbrev Forms := torBasedJets.Form True

def cotangentCoord (i : ℕ) : Forms := torBasedJets.tau True (positiveCoeff i)

def wedgeBasis : Module.Basis (Finset ℕ) ℂ Forms :=
  ExteriorWords.wedges (torBasedJets.freeFormAlgebra True) (CotangentBasis.basis polynomialEquiv)

lemma wedgeBasis_empty : wedgeBasis ∅ = 1 := ExteriorWords.wedges_empty ..

lemma wedgeBasis_insert {i : ℕ} {s : Finset ℕ} (h : ∀ j ∈ s, i < j) :
    wedgeBasis (insert i s) = cotangentCoord i * wedgeBasis s := by
  rw [wedgeBasis, ExteriorWords.wedges_insert _ _ h, CotangentBasis.basis_at, polynomialEquiv_x]; rfl

lemma wedgeBasis_singleton (i) : wedgeBasis {i} = cotangentCoord i :=
  (wedgeBasis_insert (s:=∅) (by simp)).trans (by rw [wedgeBasis_empty, mul_one])

lemma cotangentCoord_grade (i) :
    cotangentCoord i ∈ (torBasedJets.formGrading True).component (JetBounds.jetDegree i) := by
  rw [show JetBounds.jetDegree i = loopDegree (i+1 : ℕ) + step by
    ext <;> simp [JetBounds.jetDegree, loopDegree, ofDiagonal, step]; ring]
  exact torBasedJets.tau_shift True (positiveCoeff_loop i)

lemma wedgeBasis_grade (s) :
    wedgeBasis s ∈ (torBasedJets.formGrading True).component (JetBounds.exteriorDegree s) := by
  induction s using Finset.induction_on_min with
  | empty =>
    rw [wedgeBasis_empty, JetBounds.exteriorDegree, Finset.sum_empty]
    exact (torBasedJets.algebraGrading True).unit
  | insert i s h ih =>
    rw [wedgeBasis_insert h, JetBounds.exteriorDegree, Finset.sum_insert
        (fun hi => lt_irrefl i (h i hi))]
    exact (torBasedJets.algebraGrading True).mul (cotangentCoord_grade i) ih

end JetCharts.TorusForms

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG

open OAI.RepresentationTheory.Graded.GL2Jet TorusForms
namespace TorusComplex
open Function

variable (X : GaugeSpace)

abbrev torusAction := X.actionSpace torDilationGroup

abbrev ceAlgebra := JetCharts.ceAlgebra torSplit (torusAction X)

def includeFunctions : X.O →ₐ[ℂ] invariantAlgebra (torusAction X) :=
  (torusAction X).toCoordinateRing.toAlgHom.codRestrict _ fun _ _ => rfl

def functionClass : X.O →ₐ[ℂ] Morita.AlgebraCohomology (TorusComplex.ceAlgebra X) :=
  (invariantClass torSplit (torusAction X)).comp (includeFunctions X)

lemma functionClass_comm (f : X.O) (z) : Commute (functionClass X f) z :=
  invariantClass_comm (includeFunctions X f) z

lemma functionClass_grade {f : X.O} {i : ℤ} (h : X.InvariantHomogeneous f i) :
    Morita.Homogeneous (loopDegree i) (functionClass X f).val :=
  invariantClass_gr (x := includeFunctions X f) ((ParameterSpace.mem_loop_coordinateRing ..).mpr
      h.scale)

lemma d_zero (t) : (ceDifferential torSplit (torusAction X)).d t = 0 :=
  AbelianGauge.ce_d torSplit (torusAction X).compatibleAction_coordinateRing.compatibleAction
    (fun _ _ => rfl) (fun _ => rfl) t

def invariantForms :
    Forms ⊗[ℂ] (torusAction X).CoordinateRing →ₗ[ℂ] CESections torSplit (torusAction X) :=
  LinearMap.id.codRestrict (torSplit.sections (torusAction X).inducedAction)
    (AbelianGauge.invariantHomogeneous torSplit (fun _ _ => rfl))

lemma inclusion_invariantForms (t) :
    inclusion torSplit (torusAction X) (invariantForms X t) = t := rfl

def tensorClasses :
    Forms ⊗[ℂ] (torusAction X).CoordinateRing →ₗ[ℂ] Morita.AlgebraCohomology
      (TorusComplex.ceAlgebra X) where
  toFun t := ceClass (invariantForms X t) (d_zero _ _)
  map_add' _ _ := (ceClass_congr (map_add ..)).trans (ceClass_add _ _).symm
  map_smul' _ _ := (ceClass_congr (map_smul ..)).trans (ceClass_smul _ _).symm

lemma tensorClasses_eq (t) : tensorClasses X t = ceClass (invariantForms X t) (d_zero _ _) := rfl

lemma tensorClasses_bij : Bijective (tensorClasses X) := by
  constructor
  · intro t u e
    obtain ⟨a, h⟩ :=
      ((TorusComplex.ceAlgebra X).complex.cl_eq (d_zero X (invariantForms X t))
          (d_zero X (invariantForms X u))).mp e
    exact congrArg (inclusion torSplit (torusAction X)) (sub_eq_zero.mp (h.symm.trans (d_zero X a)))
  · intro z
    obtain ⟨a, h, rfl⟩ := ceClass_surj z
    exact ⟨inclusion torSplit (torusAction X) a, rfl⟩

lemma tensorClasses_grade {i} {t}
    (h : t ∈ (tensorL (torBasedJets.formGrading True) (torusAction X).levelsOfFunctions).component
        i) :
    Morita.Homogeneous i (tensorClasses X t).val :=
  ceClass_gr _ ((torSplit.mem_ce
        (torusAction X).compatibleAction_coordinateRing.compatibleAction).mpr h)

lemma tensorClasses_functionClass (f : X.O) :
    tensorClasses X (1 ⊗ₜ[ℂ] ((torusAction X).toCoordinateRing f)) = functionClass X f := rfl

lemma tensorClasses_one : tensorClasses X (1 ⊗ₜ[ℂ] 1) = 1 :=
  map_one (functionClass X)

lemma tensorClasses_mul (a b : Forms) (f g : (torusAction X).CoordinateRing) :
    tensorClasses X (a ⊗ₜ[ℂ] f) * tensorClasses X (b ⊗ₜ[ℂ] g) =
      tensorClasses X ((a*b) ⊗ₜ[ℂ] (f*g)) := by
  rw [tensorClasses_eq, tensorClasses_eq, ceClass_mul, tensorClasses_eq]
  refine ceClass_congr (inclusion_injective ?_)
  rw [inclusion_mul, inclusion_invariantForms, inclusion_invariantForms, inclusion_invariantForms, cup_tmul]; rfl

def exteriorClass (s : Finset ℕ) := tensorClasses X (wedgeBasis s ⊗ₜ[ℂ] 1)

lemma exteriorClass_grade (s) :
    Morita.Homogeneous (JetBounds.exteriorDegree s) (exteriorClass X s).val := by
  apply tensorClasses_grade
  rw [←add_zero (JetBounds.exteriorDegree s)]
  exact degree_tmul (wedgeBasis_grade s) (torusAction X).coordinateDGA.one_mem

lemma exteriorClass_empty : exteriorClass X ∅ = 1 := by
  rw [exteriorClass, wedgeBasis_empty, tensorClasses_one]

lemma exteriorClass_insert {i : ℕ} {s : Finset ℕ} (h : ∀ j ∈ s, i < j) :
    exteriorClass X (insert i s) = exteriorClass X {i} * exteriorClass X s := by
  unfold exteriorClass
  rw [tensorClasses_mul, wedgeBasis_insert h, wedgeBasis_singleton, mul_one]

lemma exteriorClass_relativeBasis : RelativeBasis (functionClass X) (exteriorClass X) := by
  refine (DirectSumBasis.basisLeft wedgeBasis).via (.refl _)
    (torusAction X).toCoordinateRing.symm.toLinearEquiv
    (LinearEquiv.ofBijective _ (tensorClasses_bij X)) ?_
  intro s f
  change tensorClasses X _ = functionClass X ((torusAction X).toCoordinateRing.symm f) *
    exteriorClass X s
  erw [exteriorClass, ←tensorClasses_functionClass, tensorClasses_mul, one_mul, mul_one,
      AlgEquiv.apply_symm_apply]
  rfl

def scaledClass (r : X.O) (s : Finset ℕ) : Morita.AlgebraCohomology (TorusComplex.ceAlgebra X) :=
  functionClass X (r^s.card) * exteriorClass X s

lemma scaledClass_relativeBasis {r : X.O} (hr : IsUnit r) :
    RelativeBasis (functionClass X) (scaledClass X r) := by
  refine DirectSumBasis.vary (exteriorClass_relativeBasis X) (fun s f => f * r ^ s.card)
    (fun s => ?_) ?_
  · exact ⟨fun _ _ h => (hr.pow _).mul_left_inj.mp h, fun a => by
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.mp (hr.pow s.card)
      exact ⟨a*u, by dsimp only; rw [mul_assoc,hu,mul_one]⟩⟩
  · intro s f
    change functionClass X f * scaledClass X r s = functionClass X _ * exteriorClass X s
    rw [scaledClass, map_mul, mul_assoc]

lemma scaledClass_empty (r : X.O) : scaledClass X r ∅ = 1 := by rw [scaledClass,Finset.card_empty,pow_zero,map_one,
  one_mul, exteriorClass_empty]

lemma scaledClass_singleton (r : X.O) (i : ℕ) :
    scaledClass X r {i} = functionClass X r * exteriorClass X {i} := by rw [scaledClass,Finset.card_singleton,pow_one]

lemma scaledClass_insert (r : X.O) {i : ℕ} {s : Finset ℕ} (h : ∀ j ∈ s, i < j) :
    scaledClass X r (insert i s) = scaledClass X r {i} * scaledClass X r s := by
  rw [scaledClass, scaledClass_singleton, scaledClass, exteriorClass_insert X h,
    Finset.card_insert_of_notMem (fun hi => lt_irrefl i (h i hi)), pow_succ', map_mul,
    mul_assoc, mul_assoc, (functionClass_comm X (r^s.card) (exteriorClass X {i})).left_comm]

lemma scaledClass_grade {r : X.O} (hr : X.InvariantHomogeneous r 0) (s) :
    Morita.Homogeneous (JetBounds.exteriorDegree s) (scaledClass X r s).val := by
  have p : Morita.Homogeneous 0 (functionClass X r).val := by simpa using functionClass_grade X hr
  have g (n : ℕ) : Morita.Homogeneous 0 (functionClass X (r^n)).val := by
    induction n with
    | zero =>
      rw [pow_zero, map_one]
      exact (TorusComplex.ceAlgebra X).one_degree ()
    | succ n ih =>
      rw [pow_succ, map_mul]
      exact (zero_add (0 : Degree)) ▸ ih.mul p
  exact (zero_add (JetBounds.exteriorDegree s)) ▸ (g s.card).mul (exteriorClass_grade X s)

variable {X Y : GaugeSpace}

abbrev inversionMap (f : X.Map Y) :
    Morita.AlgebraMorphism (TorusComplex.ceAlgebra Y) (TorusComplex.ceAlgebra X) :=
  cePullback invertTorus (f.actionSpace torDilationGroup torDilationGroup invertTorus.p)

lemma functionClass_inversionMap (f : X.Map Y) (a : Y.O) :
    (inversionMap f).ring (functionClass Y a) = functionClass X (f.pull a) :=
  cePullback_invariantClass invertTorus (f.actionSpace torDilationGroup torDilationGroup
      invertTorus.p) (includeFunctions Y a)

lemma tensorBound_turn (i) : invertTorus.forms (cotangentCoord i) = -cotangentCoord i := by
  rw [cotangentCoord, invertTorus.forms_tau]
  exact AbelianGauge.tau_inv _ _

lemma exteriorClass_inversionMap (f : X.Map Y) (i : ℕ) :
    (inversionMap f).ring (exteriorClass Y {i}) = -exteriorClass X {i} := by
  rw [exteriorClass, exteriorClass, wedgeBasis_singleton, ←map_neg, ←TensorProduct.neg_tmul,
    tensorClasses_eq, inversionMap, cePullback_ceClass, tensorClasses_eq]
  refine ceClass_congr (inclusion_injective ?_)
  rw [inclusion_pullCESections, inclusion_invariantForms, inclusion_invariantForms,
      SemidirectProduct.Map.raw_tmul, tensorBound_turn,
    AlgHom.toLinearMap_apply, map_one]

lemma scaledClass_inversionMap_neg (f : X.Map Y) {r : Y.O} {r' : X.O} (e : f.pull r = r') (i : ℕ) :
    (inversionMap f).ring (scaledClass Y r {i}) = -scaledClass X r' {i} := by
  rw [scaledClass_singleton, scaledClass_singleton, map_mul, functionClass_inversionMap, e,
      exteriorClass_inversionMap, mul_neg]

lemma scaledClass_inversionMap (f : X.Map Y) {r : Y.O} {r' : X.O} (e : f.pull r = -r') (s) :
    (inversionMap f).ring (scaledClass Y r s) = scaledClass X r' s := by
  have g (i : ℕ) : (inversionMap f).ring (scaledClass Y r {i}) = scaledClass X r' {i} := by
    rw [scaledClass_inversionMap_neg f e, scaledClass_singleton, scaledClass_singleton, map_neg,
        neg_mul, neg_neg]
  induction s using Finset.induction_on_min with
  | empty => rw [scaledClass_empty,scaledClass_empty,map_one]
  | insert i s h ih =>
    rw [scaledClass_insert Y r h, scaledClass_insert X r' h, map_mul, g, ih]

end TorusComplex
end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG

open OAI.RepresentationTheory.Graded.GL2Jet Function

lemma toArrow_bij {A B : Morita.DGAlgebra} {f : A ⟶ B}
    (h : (Morita.DGAlgebra.chainMap f).QuasiIso) :
    Bijective (toArrow f).ring := by
  change Bijective ((toArrow f).mapCohomology (i := ()) (i' := ()))
  erw [funext (Morita.toQuasiFunctor_cohomology f () ())]
  exact mapH_bijective _ h

lemma evenDiagonal_image {A B : Morita.DGAlgebra} (f : Morita.AlgebraMorphism A B)
    (b : Bijective f.ring)
    (a : Morita.CommutativeAntidiagonal A) : Morita.CommutativeAntidiagonal B where
  comm x y := by
    obtain ⟨x, rfl⟩ := b.2 x
    obtain ⟨y, rfl⟩ := b.2 y
    rw [←map_mul, ←map_mul, a.comm]
  supported := by
    change Bijective (f.mapCohomology (i := ()) (i' := ())) at b
    intro i y g nz
    obtain ⟨x, rfl⟩ := b.2 y
    exact a.supported (f.mapCohomology.reflects_degree b.1 g) (by rintro rfl; exact nz (map_zero _))

namespace AnnularBasis

open ParameterDenominators

variable (s : Surface) (d : Bool)

def pullParameterClass :
    (orbitParameters s d).parameterSpace.O →ₐ[ℂ] Morita.AlgebraCohomology
      (localHolonomies s d).ceAlgebra :=
  (orbitParameters s d).quotientMap.mapClass (orbitParameters s d).trivial

def pullOrbitClass :
    (parameterCover s d).O →ₐ[ℂ] Morita.AlgebraCohomology (holonomyCover s d).ceAlgebra :=
  (orbitMap s d).mapClass (parameterCover_trivial s d)

abbrev projectBase := (holonomyRoot s d).projection.ceAlgebra

abbrev deckAction :
    Morita.AlgebraMorphism (holonomyCover s d).ceAlgebra (holonomyCover s d).ceAlgebra :=
  (holonomyRoot s d).swap.ceAlgebra

lemma invariantSquare :
    InvariantSquare (pullParameterClass s d) (pullOrbitClass s d)
      (parameterRoot s d).projection.pull (projectBase s d).ring
      (parameterRoot s d).swap.pull (deckAction s d).ring where
  left := (parameterRoot s d).fixedSubalgebra
  right := (holonomyRoot s d).ceAlgebra_fixedSubalgebra
  square := GaugeSpace.rise_natural _ _ _ _ _ _ (fun p => (orbitMap_projection s d p).symm)
  intertwines := GaugeSpace.rise_natural _ _ _ _ _ _ (orbitMap_swap s d)

lemma pullParameterClass_over (x) :
    (localizedLegMap s d).ring ((localParameters s d).coefficientMap x) =
      pullParameterClass s d ((orbitParameters s d).legMap.pull x) := by
  rw [localizedLegMap_formula]
  have e : (localLegParameters s d).pullInvariant (calm s d) x =
      (orbitParameters s d).quotientMap.pullInvariant (orbitParameters s d).trivial ((orbitParameters s d).legMap.pull x) :=
    Subtype.ext ((localHolonomies s d).rove.eval_ext fun p =>
      congrArg x.val ((orbitParameters s d).commutes p).symm)
  exact congrArg (invariantClass GL2Jet.split _) e

abbrev restrictPair := cePullback trivialToJet (pairSection s d)

lemma restrictPair_bij (hs : s ≠ .annulus) : Bijective (AnnularBasis.restrictPair s d).ring :=
  toArrow_bij (polynomialDescentPair s d hs).quasi_algebra

lemma restrictPair_pullOrbitClass (x) :
    (AnnularBasis.restrictPair s d).ring (pullOrbitClass s d x) = TrivialGauge.low
      (parameterAction s d) x := by
  erw [cePullback_invariantClass trivialToJet (pairSection s d)
    ((orbitMap s d).pullInvariant (parameterCover_trivial s d) x)]
  apply congrArg (invariantClass SemidirectProduct.unit _)
  exact Subtype.ext ((parameterAction s d).eval_ext fun z =>
    congrArg x.val (orbitMap_orbitRepresentative s d z))

lemma pullParameterClass_bij (hs : s ≠ .annulus) : Bijective (pullParameterClass s d) := by
  apply (invariantSquare s d).bij
  apply (Bijective.of_comp_iff' (restrictPair_bij s d hs) _).mp
  rw [Function.comp_def, funext (restrictPair_pullOrbitClass s d)]
  exact TrivialGauge.bij _

lemma pair_evenDiagonal (hs : s ≠ .annulus) :
    Morita.CommutativeAntidiagonal (localHolonomies s d).ceAlgebra := by
  apply evenDiagonal_image ((orbitParameters s d).quotientMap.coefficientDGHom
      (orbitParameters s d).trivial) _ (GaugeSpace.dgAlgebraEvenDiagonal _)
  apply (Bijective.of_comp_iff _ (orbitParameters s d).parameterSpace.coefficientMap_bij).mp
  erw [Function.comp_def, funext ((orbitParameters s d).quotientMap.coefficientDGHom_low _)]
  exact pullParameterClass_bij s d hs

lemma pair_basisExpansion (hs : s ≠ .annulus) {I : Type} [Fintype I]
    {z : I → (orbitParameters s d).parameterSpace.O} (hz : (orbitParameters s d).legMap.FiniteBasis
        z) :
    Morita.ExtensionBasis (localizedLegMap s d) (fun _ => 0) (fun i => pullParameterClass s d
        (z i)) := by
  apply basisExpansion
  · refine hz.relativeBasis.via (.refl _)
      (LinearEquiv.ofBijective _ (show Bijective (localParameters s d).coefficientMap.toLinearMap from
        (localParameters s d).coefficientMap_bij))
      (LinearEquiv.ofBijective (pullParameterClass s d).toLinearMap (pullParameterClass_bij s d hs)) ?_
    intro i x
    change pullParameterClass s d (_ * _) =
      (localizedLegMap s d).ring ((localParameters s d).coefficientMap x) * pullParameterClass s d (z i)
    rw [map_mul, pullParameterClass_over]
    rfl
  · intro i
    have p :=
      (orbitParameters s d).quotientMap.mapClass_gr (orbitParameters s d).trivial
        (hz.invariantHomogeneous i)
    rw [loop_zero] at p
    exact p

lemma handle_basisExpansion :
    ∃ e : Bool × Bool → Morita.AlgebraCohomology (localHolonomies .handle d).ceAlgebra,
      e (false, false) = 1 ∧
      Morita.ExtensionBasis (localizedLegMap .handle d) (fun _ => 0) e := by
  obtain ⟨z, one, hz⟩ := orbitParameters_handle d
  refine ⟨fun i => pullParameterClass _ d
      (z i), by simp [one], pair_basisExpansion _ d (by decide) hz⟩

lemma pullParameterClass_mixedTraceInvariant (hs : s ≠ .annulus) :
    pullParameterClass s d ((orbitParameters s d).parameterSpace.constantCoeff
        (orbitParameters s d).mixedTrace) =
      (localizedCE s d).ring (invariantClass GL2Jet.split (gaugeAction s)
          (mixedTraceInvariant s)) := by
  erw [cePullback_invariantClass (.id GL2Jet.split) (stripHolonomies s d).actionMap]

  have e : (orbitParameters s d).quotientMap.pullInvariant (orbitParameters s d).trivial
      ((orbitParameters s d).parameterSpace.constantCoeff (orbitParameters s d).mixedTrace) =
      invariantAlgebraMap (stripHolonomies s d).actionMap (mixedTraceInvariant s) := by
    apply Subtype.ext
    erw [GaugeSpace.Map.pullInvariant_val, ←GaugeSpace.Map.pullSeries_constantCoeff,
        (orbitParameters s d).mixedTrace_eq hs, mixedTrace_constantCoeff]
    rfl
  exact congrArg (invariantClass GL2Jet.split _) e

lemma pants_basisExpansion :
    Morita.ExtensionBasis (localizedLegMap .pants d) (fun _ => 0)
      (fun i : Bool => if i then (localizedCE .pants d).ring surfaceAlgebras.mixedTrace else
          1) := by
  rw [show (localizedCE .pants d).ring surfaceAlgebras.mixedTrace =
      _ from (pullParameterClass_mixedTraceInvariant _ d (by decide)).symm]
  convert pair_basisExpansion _ d (by decide) (orbitParameters_pants d) using 1
  funext i
  cases i
  · exact (map_one (pullParameterClass .pants d)).symm
  · rfl

open JetBounds

abbrev restrictAnnulus :
    Morita.AlgebraMorphism (holonomyCover .annulus d).ceAlgebra (TorusComplex.ceAlgebra
        (parameterCover .annulus d)) :=
  cePullback torPinch (scopeAnnulus d)

lemma restrictAnnulus_bij : Bijective (restrictAnnulus d).ring :=
  toArrow_bij (polynomialDescentAnnulus d).quasi_algebra

lemma restrictAnnulus_pullOrbitClass (x) :
    (restrictAnnulus d).ring (pullOrbitClass .annulus d x) = TorusComplex.functionClass
      (parameterCover .annulus d) x := by
  erw [cePullback_invariantClass torPinch (scopeAnnulus d)
    ((orbitMap .annulus d).pullInvariant (parameterCover_trivial .annulus d) x)]
  apply congrArg (invariantClass torSplit _)
  exact Subtype.ext ((viewAnnulus d).eval_ext fun z =>
    congrArg x.val (orbitMap_orbitRepresentative .annulus d z))

private lemma match_square {A B C D : Morita.DGAlgebra} {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C}
    {k : C ⟶ D}
    (F : Morita.AlgebraMorphism A B) (G : Morita.AlgebraMorphism B D)
      (H : Morita.AlgebraMorphism A C) (K : Morita.AlgebraMorphism C D)
    (eq : f ≫ g = h ≫ k) (e : F = toArrow f) (u : G = toArrow g) (v : H = toArrow h)
      (w : K = toArrow k)
    (x) :
    G.ring (F.ring x) = K.ring (H.ring x) := by
  subst F; subst G; subst H; subst K
  exact toArrow_square eq x

lemma restrictAnnulus_swap (x) :
    (restrictAnnulus d).ring ((deckAction .annulus d).ring x) =
      (TorusComplex.inversionMap (X := parameterCover .annulus d) (Y := parameterCover .annulus d)
          (parameterRoot .annulus d).swap).ring ((restrictAnnulus d).ring x) :=
  match_square (deckAction .annulus d) (restrictAnnulus d) (restrictAnnulus d)
    (TorusComplex.inversionMap (X := parameterCover .annulus d) (Y := parameterCover .annulus d)
      (parameterRoot .annulus d).swap)
    (invertTorus_swap d) rfl rfl rfl rfl x

lemma restrictAnnulus_back (x) :
    (restrictAnnulus d).ring ((invertWithRoot d).ceAlgebra.ring x) =
      (TorusComplex.inversionMap (GaugeSpace.Map.id (parameterCover .annulus d))).ring
        ((restrictAnnulus d).ring x) :=
  match_square (invertWithRoot d).ceAlgebra (restrictAnnulus d) (restrictAnnulus d)
    (TorusComplex.inversionMap (GaugeSpace.Map.id (parameterCover .annulus d)))
    (invertTorus_invertWithRoot d) rfl rfl rfl rfl x

private lemma basisLift_exists (r) :
    ∃ x, (restrictAnnulus d).ring ((projectBase .annulus d).ring x) =
      TorusComplex.scaledClass (parameterCover .annulus d) (parameterRoot .annulus d).rootFunction
        r := by
  obtain ⟨y, hy⟩ :=
    (restrictAnnulus_bij d).2 (TorusComplex.scaledClass (parameterCover .annulus d)
        (parameterRoot .annulus d).rootFunction r)
  have fix : (deckAction .annulus d).ring y = y := by
    apply (restrictAnnulus_bij d).1
    rw [restrictAnnulus_swap, hy]
    exact TorusComplex.scaledClass_inversionMap _ (parameterRoot .annulus d).swap_rootFunction r
  obtain ⟨x, rfl⟩ := (invariantSquare .annulus d).right.desc y fix
  exact ⟨x, hy⟩

def basisLift (r : Finset ℕ) : Morita.AlgebraCohomology (localHolonomies .annulus d).ceAlgebra :=
  (basisLift_exists d r).choose

lemma basisLift_eq (r) :
    (restrictAnnulus d).ring ((projectBase .annulus d).ring (basisLift d r)) =
      TorusComplex.scaledClass (parameterCover .annulus d) (parameterRoot .annulus d).rootFunction
        r :=
  (basisLift_exists d r).choose_spec

lemma basisLift_gr (r) : Morita.Homogeneous (exteriorDegree r) (basisLift d r).val := by
  apply (projectBase .annulus d).mapCohomology.reflects_degree
    (invariantSquare .annulus d).right.inj
  apply (restrictAnnulus d).mapCohomology.reflects_degree (restrictAnnulus_bij d).1
  change Morita.Homogeneous _ ((restrictAnnulus d).ring ((projectBase .annulus d).ring _)).val
  rw [basisLift_eq]
  exact TorusComplex.scaledClass_grade _ (parameterRoot .annulus
      d).rootFunction_invariantHomogeneous _

lemma basisLift_empty : basisLift d ∅ = 1 := by
  apply (invariantSquare .annulus d).right.inj
  apply (restrictAnnulus_bij d).1
  rw [basisLift_eq, TorusComplex.scaledClass_empty, map_one, map_one]

lemma basisLift_insert {i : ℕ} {r : Finset ℕ} (h : ∀ j ∈ r, i < j) :
    basisLift d (insert i r) = basisLift d {i} * basisLift d r := by
  apply (invariantSquare .annulus d).right.inj
  apply (restrictAnnulus_bij d).1
  rw [map_mul, map_mul, basisLift_eq, basisLift_eq, basisLift_eq]
  exact TorusComplex.scaledClass_insert _ _ h

lemma basisLift_relativeBasis_pullOrbitClass :
    RelativeBasis (pullOrbitClass .annulus d) (fun r => (projectBase .annulus d).ring
        (basisLift d r)) := by
  refine (TorusComplex.scaledClass_relativeBasis _
      (parameterRoot .annulus d).rootFunction_unit).of_congr
    (restrictAnnulus d).ring.toLinearMap (restrictAnnulus_bij d) ?_
  intro r x
  change TorusComplex.functionClass _ x * TorusComplex.scaledClass _
    (parameterRoot .annulus d).rootFunction r =
      (restrictAnnulus d).ring (pullOrbitClass .annulus d x * (projectBase .annulus d).ring (basisLift d r))
  rw [map_mul, restrictAnnulus_pullOrbitClass, basisLift_eq]

lemma basisLift_relativeBasis :
    RelativeBasis (pullParameterClass .annulus d) (basisLift d) :=
  (invariantSquare .annulus d).descend (basisLift_relativeBasis_pullOrbitClass d) (fun _ => rfl)

lemma annulus_basisExpansion :
    Morita.ExtensionBasis (localizedLegMap .annulus d) exteriorDegree (basisLift d) := by
  refine basisExpansion ((basisLift_relativeBasis d).via (.refl _)
    (LinearEquiv.ofBijective (localParameters .annulus d).coefficientMap.toLinearMap (localParameters .annulus d).coefficientMap_bij)
    (.refl _ _) ?_) (basisLift_gr d)
  intro r x
  change pullParameterClass .annulus d x * basisLift d r =
    (localizedLegMap .annulus d).ring ((localParameters .annulus d).coefficientMap x) * basisLift d r
  erw [localizedLegMap_formula]
  rfl

lemma back_sq (x) : (projectBase .annulus d).ring ((reverseW d).ceAlgebra.ring x) =
    (invertWithRoot d).ceAlgebra.ring ((projectBase .annulus d).ring x) :=
  GaugeSpace.ceAlgebra_square (holonomyRoot .annulus d).projection (reverseW d) (invertWithRoot d)
    (holonomyRoot .annulus d).projection
    (fun _ => rfl) x

lemma basisLift_rev (i : ℕ) :
    (reverseW d).ceAlgebra.ring (basisLift d {i}) = -(basisLift d {i}) := by
  apply (invariantSquare .annulus d).right.inj
  apply (restrictAnnulus_bij d).1
  rw [back_sq, map_neg, map_neg, restrictAnnulus_back, basisLift_eq]
  exact TorusComplex.scaledClass_inversionMap_neg (GaugeSpace.Map.id (parameterCover .annulus d))
    (r := (parameterRoot .annulus d).rootFunction) (r' := (parameterRoot .annulus d).rootFunction)
    rfl i

end AnnularBasis
end JetCharts

end

/-! Wall bases imply `LocalizedCalculations`. -/

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG

open ParameterDenominators AnnularBasis

namespace LocalizedBases

variable {s : Surface}

lemma sub (q : surfaceAlgebras.LocalizationSquare s) :
    denominators (Legs s) false ⊆ q.denominators :=
  Set.Subset.trans (denominators_subset ..) q.contains

variable (L : Morita.FractionCalculus)

include L in
private lemma transition_exists (q : surfaceAlgebras.LocalizationSquare s) :
    ∃ g : Morita.AlgebraMorphism (localHolonomies s false).ceAlgebra q.algebra,
      ∀ x, g.ring ((localizedCE s false).ring x) = q.algebraMap.ring x := by
  obtain ⟨g, _, e⟩ := compareArr L (loc_localizedCE s false)
    (Set.image_mono (sub q)) q.localizes_algebra
  exact ⟨g, e⟩

def basisChange (q : surfaceAlgebras.LocalizationSquare s) := (transition_exists L q).choose

lemma «over» (q : surfaceAlgebras.LocalizationSquare s) (x) :
    (basisChange L q).ring ((localizedCE s false).ring x) = q.algebraMap.ring x :=
  (transition_exists L q).choose_spec x

lemma change_basisExpansion (q : surfaceAlgebras.LocalizationSquare s) {I : Type} {deg : I → Degree}
    {e}
    (r : Morita.ExtensionBasis (localizedLegMap s false) deg e) :
    Morita.ExtensionBasis q.localizedMap deg (fun i => (basisChange L q).ring (e i)) :=
  lift_localization_square L (f := surfaceAlgebras.parameterArrow s) (sub q)
    (loc_localizedDGHom s false) q.localizes_parameters
    (loc_localizedCE s false) q.localizes_algebra (localizedLegMap_over s false) q.commutes
    (basisChange L q) («over» L q) r

include L in
lemma change_evenDiagonal (q : surfaceAlgebras.LocalizationSquare s) (hs : s ≠ .annulus) :
    Morita.CommutativeAntidiagonal q.algebra := by
  obtain ⟨g, w, -⟩ := compareArr L (loc_localizedCE s false)
    (Set.image_mono (sub q)) q.localizes_algebra
  have m := pair_evenDiagonal s false hs
  apply m.localize
  apply Localizes.loc (f := g) w
  apply Morita.CentralFractions.centralAntidiagonal_ore
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, k⟩ := q.localizes_algebra.ore.degree (s := fun _ => x) (Submonoid.subset_closure hx)
  exact m.centralAntidiagonal ((localizedCE s false).mapCohomology.map_degree (k ()))

include L in
lemma change_pants (q : surfaceAlgebras.LocalizationSquare .pants) :
    Morita.ExtensionBasis q.localizedMap (fun _ => 0) (fun bit :
        Bool => if bit then q.algebraMap.ring surfaceAlgebras.mixedTrace else 1) := by
  convert change_basisExpansion L q (pants_basisExpansion false) using 1
  funext bit
  cases bit
  · exact (map_one _).symm
  · exact («over» L q surfaceAlgebras.mixedTrace).symm

include L in
lemma change_handle (q : surfaceAlgebras.LocalizationSquare .handle) :
    ∃ e : Bool × Bool → Morita.AlgebraCohomology q.algebra, e (false, false) = 1 ∧
      Morita.ExtensionBasis q.localizedMap (fun _ => 0) e := by
  obtain ⟨e, one, r⟩ := handle_basisExpansion false
  exact ⟨_, (congrArg (basisChange L q).ring one).trans (map_one _), change_basisExpansion L q r⟩

open JetBounds

def exteriorBasis (q : surfaceAlgebras.LocalizationSquare .annulus) :
    JetBounds.ExteriorBasis q.localizedMap where
  basis r := (basisChange L q).ring (basisLift false r)
  unit := by rw [basisLift_empty,map_one]
  freeBasis := change_basisExpansion L q (annulus_basisExpansion false)
  mul_generator i r h := by rw [←map_mul,←basisLift_insert false h]

lemma exteriorBasis_change (q r : surfaceAlgebras.LocalizationSquare .annulus)
    (f : Morita.AlgebraCohomology q.algebra →ₐ[ℂ] Morita.AlgebraCohomology r.algebra)
    (h : ∀ x, f (q.algebraMap.ring x) = r.algebraMap.ring x) (s) :
    f ((exteriorBasis L q).basis s) = (exteriorBasis L r).basis s := by
  have : f.comp (basisChange L q).ring = (basisChange L r).ring := by
    apply (localizes (loc_localizedCE .annulus false)).ext
    apply DFunLike.ext; intro x
    simp only [AlgHom.comp_apply, «over», h]
  exact DFunLike.congr_fun this (basisLift false s)

lemma exteriorBasis_rev (q : surfaceAlgebras.LocalizationSquare .annulus) {T : Type} [Ring T]
    [_root_.Algebra ℂ T]
    (f g : Morita.AlgebraCohomology q.algebra →ₐ[ℂ] T)
    (h : ∀ x, f (q.algebraMap.ring x) = g (q.algebraMap.ring (surfaceAlgebras.rev.ring x)))
      (i : ℕ) :
    f ((exteriorBasis L q).basis {i}) = -(g ((exteriorBasis L q).basis {i})) := by
  have e : f.comp (basisChange L q).ring =
      (g.comp (basisChange L q).ring).comp (reverseW false).ceAlgebra.ring := by
    apply (localizes (loc_localizedCE .annulus false)).ext
    apply DFunLike.ext; intro x
    simp only [AlgHom.comp_apply, «over», h, reverse_localizedCE]
  change (f.comp (basisChange L q).ring) (basisLift false {i}) = _
  rw [e, AlgHom.comp_apply, basisLift_rev, map_neg]
  rfl

end LocalizedBases

def surfaceAlgebras_localizedCalculations (L : Morita.FractionCalculus) :
    surfaceAlgebras.LocalizedCalculations where
  exteriorBasis := LocalizedBases.exteriorBasis L
  exteriorBasis_change := LocalizedBases.exteriorBasis_change L
  exteriorBasis_rev := LocalizedBases.exteriorBasis_rev L
  evenDiagonal := LocalizedBases.change_evenDiagonal L
  pants := LocalizedBases.change_pants L
  handle := LocalizedBases.change_handle L

end JetCharts

end

end OAI.Geometry.ExoticSphere
