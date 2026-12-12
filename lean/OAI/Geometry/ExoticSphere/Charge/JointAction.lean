import OAI.Geometry.ExoticSphere.Charge.MatchingNaturality
import OAI.Geometry.ExoticSphere.Charge.ModuleLocalization

/-!
The actions of the handle and cable on their coefficients admit compatible descriptions by
fractions.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
namespace Charge.Handle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence Collar ExteriorAction
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass Diagonal
  OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
open MvPolynomial (X rename)

abbrev handleMatch := matchCap ∘ Incidence.handleMatch

abbrev denominators := Morita.NonvanishingPolynomials Handle.handleMatch

variable {A S E : Morita.DGAlgebra}

def insertSide (i : Fin 9) (x : Morita.AlgebraCohomology A) :
    Morita.AlgebraCohomology (Morita.envelopingAlgebra A) :=
  if i.val % 3 = 1 then (lastFactor A).ring (oppositeElem A x)
  else (firstFactor A).ring x

def localizeFactors (m : ParameterLocalization S E) :
    Morita.AlgebraMorphismClass (Morita.tensorPower S (Fin 9)) (Morita.tensorPower E (Fin 9)) :=
  (Morita.tensorPowerMap _ m.w).algebraClass

/-- Raw match placement through both sides of handle pages. -/
structure JointAction (m : ParameterLocalization S E) (A : Morita.DGAlgebra) where
  raw : Morita.AlgebraMorphismClass (Morita.tensorPower S (Fin 9)) (Morita.envelopingAlgebra A)
  traceMap : Morita.PolynomialRing (Fin 9) →ₐ[ℂ] Morita.AlgebraCohomology A
  grade (p) : Morita.Homogeneous 0 (traceMap p).val
  near (p) : A.LocallyNilpotentCommutator (traceMap p).val (traceMap p).val
  trace_compat (i) : raw.algebraMap ((Morita.includePowerFactor _ i).ring m.t₀) =
    insertSide i (traceMap (X i))

namespace JointAction
variable {m : ParameterLocalization S E} (g : JointAction m A)

lemma ore :
    Morita.OreSystem ((fun p _ => g.traceMap p) '' Handle.denominators) where
  one_mem := ⟨1, Morita.NonvanishingPolynomials.one _, funext fun _ => map_one _⟩
  mul_mem := by
    rintro _ _ ⟨p, h, rfl⟩ ⟨q, k, rfl⟩
    exact ⟨_, Morita.NonvanishingPolynomials.mul h k, funext fun _ => map_mul ..⟩
  comm := by
    rintro _ _ ⟨p, _, rfl⟩ ⟨q, _, rfl⟩
    exact funext fun _ => ((Commute.all p q).map g.traceMap).eq
  degree := by
    rintro _ ⟨p, _, rfl⟩
    exact ⟨0, fun _ => g.grade p⟩
  locallyNilpotent := by
    rintro _ ⟨p, _, rfl⟩
    exact fun _ _ => g.near p

variable (b : Morita.FractionCalculus)

def localization : Morita.PolynomialLocalization A Handle.denominators where
  eval _ := g.traceMap
  degree p _ := g.grade p
  target := (b.localize _ g.ore).target
  map := (b.localize _ g.ore).map
  isLocalization := (b.localize _ g.ore).isLocalization

abbrev localizedAlgebra := (g.localization b).endAlgebra ()

abbrev localizationMap : Morita.AlgebraMorphism A (g.localizedAlgebra b) :=
  (g.localization b).endMap ()

lemma loc :
    Morita.IsLocalization (Morita.constantFamilies (g.traceMap '' Handle.denominators))
      (g.localizationMap b) :=
  (g.localization b).endMap_isLocalization _

def envelopingMap := Diagonal.envelopingMap (g.localizationMap b).algebraClass

lemma envelopingMap_insert i x :
    (g.envelopingMap b).algebraMap (insertSide i x) =
      insertSide i ((g.localizationMap b).ring x) := by
  unfold insertSide JointAction.envelopingMap
  split
  · exact envelopingMap_lastFactor _ _
  · exact envelopingMap_firstFactor _ _

abbrev localizedTrace := (g.localization b).localizedEndEval ()

attribute [local irreducible] Morita.tensorFamily Morita.includeFactor JointAction.envelopingMap
  insertSide

lemma localized_trace_compat (i) :
    (g.raw ≫ₜ g.envelopingMap b).algebraMap ((Morita.includePowerFactor _ i).ring m.t₀) =
      insertSide i (g.localizedTrace b (X i)) := by
  rw [comp_algebraMap, g.trace_compat, g.envelopingMap_insert]
  rfl

private lemma insert_inverts {i} {k : Morita.AlgebraMorphismClass S (Morita.envelopingAlgebra A)}
    (f : Morita.PolynomialRing Unit →ₐ[ℂ] Morita.AlgebraCohomology A)
    (eq : k.algebraMap m.t₀ = insertSide i (f (X ())))
    (gr : ∀ p, Morita.Homogeneous 0 (f p).val)
    (units : ∀ p ∈ monoDenominators, IsUnit (f p)) :
    ∀ x ∈ m.evaluations, IsUnit (k.algebraMap x) := by
  unfold insertSide at eq
  split at eq
  · exact inverts_parameters ((lastFactor _).ring.comp (oppositeElem_poly f gr)) eq
      (fun p hp => (oppositeElem_unit (gr p) (units p hp)).map (lastFactor _).ring)
  · exact inverts_parameters ((firstFactor _).ring.comp f) eq
      (fun p hp => (units p hp).map (firstFactor _).ring)

private lemma ring_grade {C : Morita.DGAlgebra} (f : Morita.AlgebraMorphism A C)
    {x : Morita.AlgebraCohomology A}
    (h : Morita.Homogeneous 0 x.val) : Morita.Homogeneous 0 (f.ring x).val :=
  f.mapCohomology.map_degree h

private lemma tap_grade (T : Morita.PolynomialLocalization A Handle.denominators) p :
    Morita.Homogeneous 0 (T.localizedEndEval () p).val := by
  rw [Morita.PolynomialLocalization.localizedEndEval, AlgHom.comp_apply]
  exact ring_grade (T.endMap ()) (x := T.endEval () p) (T.degree p ())

private lemma image_inverts {k : Morita.AlgebraMorphismClass S (Morita.envelopingAlgebra A)}
    (z : Morita.PolynomialRing (Fin 9) →ₐ[ℂ] Morita.AlgebraCohomology A)
    (gr : ∀ p, Morita.Homogeneous 0 (z p).val)
    (units : ∀ p ∈ Handle.denominators, IsUnit (z p)) (i)
    (h : k.algebraMap m.t₀ = insertSide i (z (X i))) :
    ∀ x ∈ m.evaluations, IsUnit (k.algebraMap x) := by
  apply insert_inverts (i := i) (z.comp (rename (fun _ : Unit => i)))
  · rw [AlgHom.comp_apply, MvPolynomial.rename_X, h]
  · intro p; rw [AlgHom.comp_apply]; exact gr _
  · intro p hp; rw [AlgHom.comp_apply]; exact units _ (Morita.NonvanishingPolynomials.slot Handle.handleMatch i hp)

private lemma invert_leg i :
    ∀ x ∈ m.evaluations,
      IsUnit (((Morita.includePowerFactor S i).algebraClass ≫ₜ g.raw ≫ₜ g.envelopingMap
            b).algebraMap x) := by
  exact image_inverts ((g.localization b).localizedEndEval ()) (tap_grade _)
    (fun _ => (g.localization b).eval_localizedEndEval ()) i (by rw [comp_algebraMap, ofMorphism_algebraMap]; exact g.localized_trace_compat b i)

private lemma exists_extension :
    ∃ k, localizeFactors m ≫ₜ k = g.raw ≫ₜ g.envelopingMap b := by
  refine extend b (m.localization.of_generated.tensorPower _) _ ?_
  rintro _ ⟨i, x, h, rfl⟩
  rw [← ofMorphism_algebraMap, ← comp_algebraMap]
  exact g.invert_leg b i x h

def joint := (g.exists_extension b).choose.representative

lemma square :
    localizeFactors m ≫ₜ (g.joint b).algebraClass = g.raw ≫ₜ g.envelopingMap b := by
  rw [joint, ofMorphism_representative]
  exact (g.exists_extension b).choose_spec

def leg (i : Fin 9) : Morita.AlgebraMorphism E (Morita.envelopingAlgebra (g.localizedAlgebra b)) :=
  (Morita.includePowerFactor _ i).compose (g.joint b)

lemma leg_comp (i) (x) :
    (g.leg b i).ring (m.w.ring x) =
    (g.envelopingMap b).algebraMap (g.raw.algebraMap ((Morita.includePowerFactor S i).ring x)) := by
  rw [← comp_algebraMap, ← g.square, comp_algebraMap, ofMorphism_algebraMap, localizeFactors,
      ofMorphism_algebraMap,
    Morita.tensorPowerMap_include, leg, Morita.comp_algebraMap]

lemma leg_trace (i) :
    (g.leg b i).ring m.t = insertSide i (g.localizedTrace b (X i)) := by
  rw [ParameterLocalization.t, g.leg_comp, g.trace_compat, g.envelopingMap_insert]
  rfl

def localizedCoefficient : HandleCoefficient m.t A where
  joint := g.localization b
  leg := g.leg b
  top i h := by
    have e := g.leg_trace b i
    rw [insertSide, ite_eq_right h] at e
    exact e
  bottom i h := by
    have e := g.leg_trace b i
    rw [insertSide, ite_eq_left h] at e
    exact e
  jointAction := g.joint b
  restrict_eq _ := ofMorphism_eq.mp rfl
  reg := diagonal (g.localizedAlgebra b)

def envelopingTrace :
    Morita.PolynomialRing (Fin 9) →ₐ[ℂ] Morita.AlgebraCohomology (Morita.envelopingAlgebra A) :=
  g.raw.algebraMap.comp (evalFactors _ m.central)

lemma envelopingTrace_X i :
    g.envelopingTrace (X i) = insertSide i (g.traceMap (X i)) := by
  rw [envelopingTrace, AlgHom.comp_apply, evalFactors_X, g.trace_compat]

def rawDiagonal := g.raw.pointedClass ⋈ₘ diagonalClass A

def localizedDiagonal := (g.envelopingMap b).pointedClass ⋈ₘ diagonalClass (g.localizedAlgebra b)

def restrictedDiagonal := g.raw.pointedClass ⋈ₘ g.localizedDiagonal b

lemma mixed_fractions :
    Inverts (g.envelopingTrace '' Handle.denominators) (diagonalClass A)
      (g.localizedDiagonal b) := by
  rw [localizedDiagonal, JointAction.envelopingMap]
  refine inverts_mixed ?_ g.traceMap g.envelopingTrace (fun _ => g.grade _) (fun _ => g.near _) ?_
    (g.loc b)
  · intro p hp n
    exact (Morita.NonvanishingPolynomials.asSubmonoid Handle.handleMatch).pow_mem hp _
  · intro i
    rw [envelopingTrace_X, insertSide]
    split
    · exact .inr rfl
    · exact .inl rfl

lemma restricted_eq :
    (localizeFactors m).pointedClass ⋈ₘ (g.localizedCoefficient b).coeff.toPointedAlgebraHom =
      g.restrictedDiagonal b := by
  have e : (g.localizedCoefficient b).coeff.toPointedAlgebraHom =
      (g.joint b).algebraClass.pointedClass ⋈ₘ diagonalClass (g.localizedAlgebra b) := by
    rw [pointedClass_ofMorphism]
    exact MarkedClass.comp_eq (g.joint b).pointedBimodule (marked _)
  rw [e, ← MarkedClass.assoc, ← pointedClass_comp, g.square, pointedClass_comp, MarkedClass.assoc]
  rfl

lemma diagonal_fractions :
    Inverts (evalFactors _ m.central '' Handle.denominators) g.rawDiagonal
      (g.restrictedDiagonal b) := by
  apply inverts_seq (g.mixed_fractions b)
  rw [Set.image_image]; rfl

def postDenominators := (firstFactor A).ring '' (g.traceMap '' Handle.denominators)

include b in
lemma post_ore : Morita.OreSystem (Morita.constantFamilies g.postDenominators) :=
  oreSystem_includeLeft b A.op (g.loc b).ore

/-- Equality criterion used to recognize adjusted barrel via ordinary (post) fractions, still
acting by both sides. -/
lemma diagonal_eq {C : Morita.DGAlgebra} (y : MarkedClass C Morita.scalarAlgebra)
    (z : MarkedClass (Morita.envelopingAlgebra A ▪ C) Morita.scalarAlgebra)
    (h : Inverts ((Morita.includeLeft _ C).ring '' g.postDenominators)
        (externalProduct (diagonalClass A) y) z) :
    z = externalProduct (g.localizedDiagonal b) y := by
  apply unique b (oreSystem_includeLeft b C (g.post_ore b)) h
  apply inverts_externalProduct_left b (g.post_ore b)
  rw [localizedDiagonal, JointAction.envelopingMap]
  exact inverts_firstAction (g.loc b)

end JointAction
end Charge.Handle

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.JointFractions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence Collar ExteriorAction
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass Diagonal
  OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
open MvPolynomial (X rename)

variable {S E : Morita.DGAlgebra} (m : ParameterLocalization S E)

abbrev cablePolynomials := Morita.NonvanishingPolynomials (matchCap ∘ cableMatch)

def handleDenominators := evalFactors _ m.central '' Handle.denominators

def cableDenominators := evalFactors _ m.central '' cablePolynomials

lemma handle_ore :
    Morita.OreSystem (Morita.constantFamilies (JointFractions.handleDenominators m)) :=
  ParameterLocalization.poly_ore _ (fun i => by rw [evalFactors_X]; exact m.central.includePowerFactor _)
    (Morita.NonvanishingPolynomials.asSubmonoid _)

lemma cable_ore : Morita.OreSystem (Morita.constantFamilies (JointFractions.cableDenominators m)) :=
  ParameterLocalization.poly_ore _ (fun i => by rw [evalFactors_X]; exact m.central.includePowerFactor _)
    (Morita.NonvanishingPolynomials.asSubmonoid _)

private lemma image_sq {A B C D : Type} [Semiring A] [Semiring B] [Semiring C] [Semiring D]
    [_root_.Algebra ℂ A] [_root_.Algebra ℂ B] [_root_.Algebra ℂ C] [_root_.Algebra ℂ D]
    {f : A →ₐ[ℂ] B} {g : A →ₐ[ℂ] C} {h : B →ₐ[ℂ] D} {k : C →ₐ[ℂ] D}
    (e : h.comp f = k.comp g) (s : Set A) : h '' (f '' s) = k '' (g '' s) := by
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun p _ => DFunLike.congr_fun e p

lemma handleDenominators_subset :
    m.sourceEvaluation '' ExteriorAction.handleDenominators =
      (Morita.includeLeft _ (Morita.tensorPower S (Fin 2))).ring ''
        JointFractions.handleDenominators m := by
  rw [ExteriorAction.handleDenominators, JointFractions.handleDenominators]
  have e : m.sourceEvaluation.comp (rename Sum.inl) =
      (Morita.includeLeft _ _).ring.comp (evalFactors _ m.central) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, ParameterLocalization.evaluate_X,
      AlgHom.comp_apply, evalFactors_X, factorInclusion, Morita.comp_algebraMap]
  exact image_sq e _

lemma cableDenominators_subset :
    m.sourceEvaluation '' ExteriorAction.cableDenominators =
      (Morita.includeRight (Morita.tensorPower S (Fin 9)) _).ring ''
        JointFractions.cableDenominators m := by
  rw [ExteriorAction.cableDenominators, JointFractions.cableDenominators]
  have e : m.sourceEvaluation.comp (rename Sum.inr) =
      (Morita.includeRight _ _).ring.comp (evalFactors _ m.central) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, ParameterLocalization.evaluate_X,
      AlgHom.comp_apply, evalFactors_X, factorInclusion, Morita.comp_algebraMap]
  exact image_sq e _

lemma product_denominators :
    Morita.generatedFamilies (Morita.TensorFractions.factors (JointFractions.handleDenominators m)
        (JointFractions.cableDenominators m)) = Morita.constantFamilies
      (m.sourceEvaluation '' denominators) := by
  rw [Morita.TensorFractions.factors, ← handleDenominators_subset, ← cableDenominators_subset]
  apply Set.Subset.antisymm
  · apply generatedFamilies_le m.joint_ore
    rintro _ (⟨p,h,rfl⟩ | ⟨p,h,rfl⟩)
    · exact ⟨_, denominators_handleD h, rfl⟩
    · exact ⟨_, denominators_cableD h, rfl⟩
  · rintro t ⟨_, ⟨p, h, q, k, rfl⟩, e⟩
    change t () ∈ Submonoid.closure _
    rw [← e, map_mul]
    exact Submonoid.mul_mem _
      (Submonoid.subset_closure (Or.inl ⟨p, h, rfl⟩))
      (Submonoid.subset_closure (Or.inr ⟨q, k, rfl⟩))

abbrev handleTensor (S) := Morita.tensorPower S (Fin 9)

abbrev cableTensor (S) := Morita.tensorPower S (Fin 2)

lemma tensor_fractions (b : Morita.FractionCalculus)
    {p p' : MarkedClass (handleTensor S) Morita.scalarAlgebra} {q q' :
        MarkedClass (cableTensor S) Morita.scalarAlgebra}
    (h : Inverts (JointFractions.handleDenominators m) p p')
    (k : Inverts (JointFractions.cableDenominators m) q q') :
    Inverts (m.sourceEvaluation '' denominators) (externalProduct p q) (externalProduct p' q') := by
  unfold Diagonal.Inverts
  rw [← product_denominators]
  apply localizationRelation_externalProduct b
  · rw [← constantFamilies_eq (handle_ore m)]; exact handle_ore m
  · rw [← constantFamilies_eq (cable_ore m)]; exact cable_ore m
  · rw [← constantFamilies_eq (handle_ore m)]; exact h
  · rw [← constantFamilies_eq (cable_ore m)]; exact k

private lemma coefficient_fractions {X : Morita.DGAlgebra}
    (q : Morita.PointedLeftModule (matchingAlgebra E) ()) (μ : Morita.AlgebraMorphism
        (matchingAlgebra S) X) (H : Morita.PointedLeftModule X ())
    (a : MarkedClass (matchingAlgebra S) Morita.scalarAlgebra)
    (h : Inverts (m.sourceEvaluation '' ExteriorAction.handleDenominators) a
        (μ.algebraClass.pointedClass ⋈ₘ H.toPointedAlgebraHom))
    (k : Inverts (m.sourceEvaluation '' denominators) a ((matchMap m.w).algebraClass.pointedClass ⋈ₘ
          q.toPointedAlgebraHom)) :
    Nonempty (CommonLocalization m.w m.t₀ q μ H) := by
  induction a using MarkedClass.ind
  rw [pointedClass_ofMorphism, ← MarkedClass.comp_eq, inverts_iff] at h k
  obtain ⟨p, h⟩ := h
  obtain ⟨r, k⟩ := k
  exact ⟨⟨m.sourceEvaluation, m.evaluate_X, _, p, r, h, k⟩⟩

variable {m} (b : Morita.FractionCalculus) {A : Morita.DGAlgebra} (g : Handle.JointAction m A)

abbrev localizeCable (m : ParameterLocalization S E) :=
  (Morita.tensorPowerMap (Fin 2) m.w).algebraClass

lemma left_pair_fractions {X : Morita.DGAlgebra}
    (μ : Morita.AlgebraMorphism (matchingAlgebra S) X) (H : Morita.PointedLeftModule X ())
    (p : MarkedClass (cableTensor S) Morita.scalarAlgebra)
    (q : Morita.PointedLeftModule (cableTensor E) ())
    (h : μ.algebraClass.pointedClass ⋈ₘ H.toPointedAlgebraHom = externalProduct
        (g.restrictedDiagonal b) p)
    (k : Inverts (JointFractions.cableDenominators m) p
        ((localizeCable m).pointedClass ⋈ₘ q.toPointedAlgebraHom)) :
    Nonempty (CommonLocalization m.w m.t₀ (Morita.tensorLeftModules (g.localizedCoefficient b).coeff
          q) μ H) := by
  apply coefficient_fractions _ _ _ _ (externalProduct g.rawDiagonal p)
  · rw [h, handleDenominators_subset]
    exact inverts_externalProduct_left b (handle_ore m) (g.diagonal_fractions b) _
  · have e : (matchMap m.w).algebraClass = (Handle.localizeFactors m).tensor (localizeCable m) :=
      ofMorphism_tensor ..
    rw [← externalProduct_toPointedAlgebraHom, e, externalProduct_seq, g.restricted_eq]
    exact tensor_fractions _ b (g.diagonal_fractions b) k

attribute [local irreducible] Morita.tensorFamily comp Morita.AlgebraMorphismClass.tensor
  MarkedClass.compose Morita.DGAlgebra.tensor

lemma identify {C X : Morita.DGAlgebra}
    (μ : Morita.AlgebraMorphismClass (matchingAlgebra S) X) (H G :
        MarkedClass X Morita.scalarAlgebra)
    (stage : Morita.AlgebraMorphismClass (Morita.envelopingAlgebra A ▪ C) X)
    (tack : Morita.AlgebraMorphismClass (cableTensor S) C)
    (sq : μ = g.raw.tensor tack ≫ₜ stage)
    (old : stage.pointedClass ⋈ₘ G = externalProduct (diagonalClass A) (regularClass C))
    (wash : Inverts (stage.algebraMap '' ((Morita.includeLeft _ _).ring '' g.postDenominators)) G
        H) :
    μ.pointedClass ⋈ₘ H = externalProduct (g.restrictedDiagonal b)
      (tack.pointedClass ⋈ₘ regularClass C) := by
  have w := inverts_seq wash stage rfl
  rw [old] at w
  rw [sq, pointedClass_comp, MarkedClass.assoc, g.diagonal_eq b _ _ w, externalProduct_seq]
  rfl

end Charge.MatchProjection.JointFractions

end

end OAI.Geometry.ExoticSphere
