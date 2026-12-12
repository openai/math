import OAI.Geometry.ExoticSphere.JetBounds.Handle
import OAI.Geometry.ExoticSphere.JetCharts.SurfaceAlgebras

/-!
The nine boundary parameters of the three handles determine the annular and joint localization
rings.
-/

/-! We work over a single raw jet parameter ring `P` on all nine legs. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Jet.Handles.FilteredEstimate
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds
  OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions JetCharts JetCharts.parameterAlgebra

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.tensorFamily Morita.tensorMapFamily
  Morita.includeFactor Morita.includeLeft Morita.includeRight

abbrev annularJets := parameterAlgebra (Fin 9)

abbrev jointDenominators := parameterAlgebra.base '' handleIndices

abbrev localizedJets {E : Morita.DGAlgebra} (b : SlotEstimate E) :=
  Morita.tensorPower b.parameters (Fin 9)

lemma denominators_subset : admissibleUnit (Fin 9) ⊆ handleIndices := admissibleUnit_subset _

variable {E : Morita.DGAlgebra} {b : SlotEstimate E} {c : SurfaceAlgebras}

/-- Annulus data from individual charts, already including any reparametrizations -- they need
only preserve the order-zero variable. -/
structure LegLocalizations (b : SlotEstimate E) where
  leg : Fin 9 → Morita.AlgebraMorphism (jets .annulus) b.parameters
  loc (i) : Morita.IsLocalization (Morita.generatedFamilies annularParameter.constantDenominators) (leg i)
  initial (i) : (leg i).ring annularParameter.constantTerm = b.generators.constantTerm

structure ProductLocalization (r : LegLocalizations b) where
  parameterMap : Morita.AlgebraMorphism annularJets (localizedJets b)
  sends i n : parameterMap.ring ((jetCoordinate i).coefficient n) =
    (Morita.includePowerFactor _ i).ring ((r.leg i).ring (annularParameter.coefficient n))
  loc : ∃ S ⊆ jointDenominators, Morita.IsLocalization (Morita.generatedFamilies S) parameterMap

lemma ore_Λ : ∀ S ⊆ jointDenominators, Morita.OreSystem (Morita.generatedFamilies S) :=
  fun _ sub => centralAntidiagonal_ore fun _ hx => degreeZeroDenominators_dew (dia := false) _
    (.inl (sub hx))

lemma mapsTo_denominators {I : Type} (f : I → Fin 9) :
    Set.MapsTo (renameVariables f).ring (allowedDenominators I false) jointDenominators := by
  intro x hx
  rw [show jointDenominators = _ from (degreeZeroDenominators_false handleIndices).symm]
  exact degreeZeroDenominators_mono denominators_subset le_rfl (allowedDenominators_map f hx)

/-- A raw partition of jet parameters lifts to an enhanced arrow. -/
lemma exists_substitution (evenSource : Morita.AntidiagonalMorphismClassification) {K : Type}
    [Fintype K] {I : K → Type}
    (e : Sigma I ≃ Fin 9) :
    ∃ F : Morita.AlgebraMorphism annularJets (tensorAlgebra I), F.ring = tensorMap e :=
  (evenSource (evenDiagonal _) (Morita.commutativeAntidiagonal_tensor
        (fun _ => evenDiagonal _)).vanishesBelow).2 _
    (fun _ _ => tensorMap_gr e)

lemma LegLocalizations.exists_product_localization (evenSource :
      Morita.AntidiagonalMorphismClassification) (r : LegLocalizations b) :
    Nonempty (ProductLocalization r) := by
  let : Subsingleton (Legs .annulus) := inferInstanceAs (Subsingleton (Fin 1))
  let e := flat (0 : Legs .annulus) (Fin 9)
  let S := JetCharts.factorDenominators e (fun _ => annularParameter.constantDenominators)
  have sub : S ⊆ jointDenominators := Set.iUnion_subset fun i => by
    rw [← allowedDenominators_generic]
    exact (mapsTo_denominators (sectionMap e i)).image_subset
  obtain ⟨F, hF⟩ := exists_substitution evenSource e
  let f : Morita.AlgebraMorphism annularJets (localizedJets b) :=
    F.compose (Morita.tensorMapFamily r.leg)
  have eqn : f.ring = parameterTensorMap e r.leg := by
    unfold f parameterTensorMap; rw [← hF]
    exact DFunLike.ext _ _ (Morita.comp_algebraMap _ _)
  refine ⟨⟨f, ?_, S, sub, ?_⟩⟩
  · intro i n
    rw [eqn]
    exact parameterTensorMap_x e r.leg i 0 n
  · apply Localizes.loc _ (ore_Λ S sub)
    rw [eqn]
    exact localizes_parameterTensorMap e r.leg r.loc

namespace ProductLocalization

variable {r : LegLocalizations b} (g : ProductLocalization r)
  (u : Morita.JetLocalization b.generators handleIndices)

lemma image_denominators : g.parameterMap.ring '' jointDenominators = u.eval '' handleIndices := by
  have : g.parameterMap.ring.comp base = u.eval := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, base_X, Morita.JetEvaluation.constantTerm, g.sends, u.at_var]
    exact congrArg _ (r.initial i)
  rw [← this, jointDenominators, Set.image_image]
  rfl

lemma joint :
    Morita.IsLocalization (Morita.generatedFamilies jointDenominators)
      (g.parameterMap.compose u.map) := by
  obtain ⟨S, hS, loc⟩ := g.loc
  apply loc.comp_generated hS (ore_Λ _ Set.Subset.rfl)
  rw [g.image_denominators u]
  exact u.localization.isLocalization

end ProductLocalization

lemma loc_then_ff {A B C : Morita.DGAlgebra} {S : Set (Morita.AlgebraCohomology A)}
    {f : Morita.AlgebraMorphism A B} (h : Morita.IsLocalization (Morita.generatedFamilies S) f)
    {s : Morita.AlgebraMorphism B C} (hs : s.FullyFaithful) : Morita.IsLocalization
      (Morita.generatedFamilies S) (f.compose s) := by
  apply Localizes.loc _ h.ore
  rw [show _ = s.ring.comp f.ring from DFunLike.ext _ _ (Morita.comp_algebraMap f s)]
  apply (localizes h).comp Set.Subset.rfl
  apply (Localizes.of_bijective (f := s.ring) (hs () ())).widen (Set.empty_subset _)
  rintro _ ⟨x, hx, rfl⟩
  exact ((localizes h).inv x hx).map _

lemma LegLocalizations.shift (f : Morita.AlgebraMorphism (jets .annulus) b.parameters)
    (h : Morita.IsLocalization (Morita.generatedFamilies annularParameter.constantDenominators) f)
    (vars : ∀ n, f.ring (annularParameter.coefficient n) = b.generators.coefficient n)
    (s : Fin 9 → Morita.AlgebraMorphism b.parameters b.parameters) (ff : ∀ i, (s i).FullyFaithful)
      (keep : ∀ i, (s i).ring b.generators.constantTerm = b.generators.constantTerm) :
    ∃ r : LegLocalizations b, ∀ i n, (r.leg i).ring (annularParameter.coefficient n) =
      (s i).ring (b.generators.coefficient n) := by
  have eqn (i n) :
      (f.compose (s i)).ring (annularParameter.coefficient n) = (s i).ring
        (b.generators.coefficient n) := by
    rw [Morita.comp_algebraMap, vars]
  exact ⟨⟨_, (fun i => loc_then_ff h (ff i)), fun i => (eqn i 0).trans (keep i)⟩, eqn⟩

abbrev handleTensor (c : SurfaceAlgebras) := Morita.tensorPower (c.algebra .handle) (Fin 3)

abbrev handleDenominators (c : SurfaceAlgebras) :=
  powerDenominators (Fin 3) (c.algebraDenominators .handle false)

abbrev LegOrdering := (Σ _ : Fin 3, Legs .handle) ≃ Fin 9

/-- Individual leg jets of the classical calculation. -/
abbrev legJet (c : SurfaceAlgebras) (k : Fin 3) (l : Legs .handle) (n : ℕ) :
    Morita.AlgebraCohomology (handleTensor c) :=
  (Morita.includePowerFactor _ k).ring ((c.legSeries .handle l).coefficient n)

lemma gr_legJet (c : SurfaceAlgebras) (k l n) :
    Morita.Homogeneous (Morita.jetDegree n) (legJet c k l n).val :=
  Morita.JetEvaluation.map_degree _ _ ((c.legSeries .handle l).degree n)

lemma centralEven_legJet (hs : c.Compatible) (k l n) : CentralAntidiagonal (legJet c k l n) := by
  suffices CentralAntidiagonal ((c.legSeries .handle l).coefficient n) from this.includeFactor
      (g := fun _ => c.algebra .handle)
  exact ⟨⟨n, (c.legSeries .handle l).degree n⟩, hs.central .handle
      ((jetCoordinate l).coefficient n)⟩

def Legwise (o : LegOrdering) (f : Morita.AlgebraMorphism annularJets (handleTensor c)) : Prop :=
  ∀ k l n, f.ring ((jetCoordinate (o ⟨k, l⟩)).coefficient n) = legJet c k l n

namespace Legwise

variable {o : LegOrdering} {f : Morita.AlgebraMorphism annularJets (handleTensor c)}
variable {G : Morita.DGAlgebra} {j : Morita.AlgebraMorphism annularJets G}

lemma ore (hs : c.Compatible) (h : Legwise o f) :
    Morita.OreSystem (Morita.generatedFamilies (f.ring '' jointDenominators)) := by
  rw [jointDenominators, Set.image_image]
  apply polynomial_ore (f.ring.comp base)
  intro i
  obtain ⟨⟨k, l⟩, rfl⟩ := o.surjective i
  rw [AlgHom.comp_apply, base_X, Morita.JetEvaluation.constantTerm, h k l 0]
  exact ⟨gr_legJet c k l 0, (centralEven_legJet hs k l 0).comm⟩

abbrev Blocks := Morita.tensorPower (jets .handle) (Fin 3)

abbrev jointHandleMap (c : SurfaceAlgebras) :=
  Morita.tensorPowerMap (Fin 3) (c.parameterArrow .handle)

abbrev substitutedDenominators (o : LegOrdering) := tensorMap o '' jointDenominators

lemma via (h : Legwise o f) :
    f.ring = (jointHandleMap c).ring.comp (tensorMap o) := by
  apply hom_ext
  intro i n
  obtain ⟨⟨k, l⟩, rfl⟩ := o.surjective i
  rw [h k l n, AlgHom.comp_apply, tensorMap_x]
  exact (Morita.tensorPowerMap_include (c.parameterArrow .handle) k
      ((jetCoordinate l).coefficient n)).symm

lemma image_substitutedDenominators (h : Legwise o f) :
    (jointHandleMap c).ring '' (substitutedDenominators o) = f.ring '' jointDenominators := by
  rw [substitutedDenominators, Set.image_image, h.via]
  rfl

lemma factorDenominators_sub (o : LegOrdering) :
    powerDenominators (Fin 3) (allowedDenominators (Legs .handle) false) ⊆
      substitutedDenominators o := by
  rintro _ ⟨k, x, hx, rfl⟩
  exact ⟨_, mapsTo_denominators (sectionMap o k) hx, DFunLike.congr_fun
      (tensorMap_renameVariables o k) x⟩

lemma handleDenominators_sub (h : Legwise o f) :
    handleDenominators c ⊆ f.ring '' jointDenominators := by
  rw [← h.image_substitutedDenominators, handleDenominators, SurfaceAlgebras.algebraDenominators,
      SurfaceAlgebras.spigots_image]
  exact Set.image_mono (factorDenominators_sub o)

lemma ore_substitutedDenominators (o : LegOrdering) :
    Morita.OreSystem (Morita.generatedFamilies (substitutedDenominators o)) := by
  apply centralAntidiagonal_ore
  rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
  exact (Morita.commutativeAntidiagonal_tensor (fun _ => evenDiagonal _)).centralAntidiagonal
    (tensorMap_gr o (gr_base p))

lemma loc_blocks (localization : Morita.FractionCalculus)
    (evenSource : Morita.AntidiagonalMorphismClassification)
    (hj : Morita.IsLocalization (Morita.generatedFamilies jointDenominators) j) (o : LegOrdering) :
    ∃ a : Morita.AlgebraMorphism Blocks G,
      Morita.IsLocalization (Morita.generatedFamilies (substitutedDenominators o)) a ∧ ∀ x,
        a.ring (tensorMap o x) = j.ring x := by
  obtain ⟨e, he⟩ := exists_substitution evenSource o
  have hl : Morita.IsLocalization (Morita.generatedFamilies ∅) e := by
    apply Localizes.loc _ (ore_Λ ∅ (Set.empty_subset _))
    rw [he]
    exact Localizes.of_bijective (tensorMap_bijective o)
  obtain ⟨a, hw, eq⟩ := compareArr localization hl (Set.empty_subset _) hj
  rw [he] at hw eq
  exact ⟨a, hw.loc (ore_substitutedDenominators o), eq⟩

lemma basis (localization : Morita.FractionCalculus)
    (evenSource : Morita.AntidiagonalMorphismClassification) (hs : c.Compatible)
    (framedIsotopy_chain : c.LocalizedCalculations)
    (h : Legwise o f) (hj : Morita.IsLocalization (Morita.generatedFamilies jointDenominators) j)
    {K' : Morita.DGAlgebra} {l : Morita.AlgebraMorphism (handleTensor c) K'}
    (hl : Morita.IsLocalization (Morita.generatedFamilies (f.ring '' jointDenominators)) l)
    (g : Morita.AlgebraMorphism G K') (comm : ∀ x, g.ring (j.ring x) = l.ring (f.ring x)) :
    ∃ e : HandleLabels → Morita.AlgebraCohomology K', e (fun _ => (false, false)) = 1 ∧
      Morita.ExtensionBasis g (fun _ => 0) e := by
  rw [← h.image_substitutedDenominators] at hl
  obtain ⟨a, ha, ha'⟩ := loc_blocks localization evenSource hj o
  apply SurfaceAlgebras.exists_localized_handle_basis localization hs framedIsotopy_chain
    (factorDenominators_sub o) ha hl
  intro x
  obtain ⟨x, rfl⟩ := (tensorMap_bijective o).2 x
  rw [ha', comm, h.via]
  rfl

end Legwise

structure FreeBaseChange {A B G : Morita.DGAlgebra} (S : Set (Morita.AlgebraCohomology B))
    (f : Morita.AlgebraMorphism A B) (j : Morita.AlgebraMorphism A G) where
  target : Morita.DGAlgebra
  localization : Morita.AlgebraMorphism B target
  units (x) : x ∈ S → IsUnit (localization.ring x)
  extension : Morita.AlgebraMorphism G target
  beck_chevalley : Morita.BaseChangeSquare f j localization extension
  basis : HandleLabels → Morita.AlgebraCohomology target
  unit_eq_basis : basis (fun _ => (false, false)) = 1
  free : Morita.ExtensionBasis extension (fun _ => 0) basis

lemma Legwise.exists_free_base_change (localization : Morita.FractionCalculus)
    (evenSource : Morita.AntidiagonalMorphismClassification)
    (baseChange : Morita.LocalizationBaseChange)
    (hs : c.Compatible) (framedIsotopy_chain : c.LocalizedCalculations)
    {o : LegOrdering} {f : Morita.AlgebraMorphism annularJets (handleTensor c)} (h : Legwise o f)
    {G : Morita.DGAlgebra} {j : Morita.AlgebraMorphism annularJets G}
      (hj : Morita.IsLocalization (Morita.generatedFamilies jointDenominators) j) :
    Nonempty (FreeBaseChange (handleDenominators c) f j) := by
  let l := localization.localize _ (h.ore hs)
  have inv : Morita.InvertsAll (Morita.generatedFamilies jointDenominators) (f.compose l.map) :=
    inverts_generatedFamilies (by
    intro x hx
    rw [Morita.comp_algebraMap]
    exact (localizes l.isLocalization).inv _ ⟨x, hx, rfl⟩)
  let n := localization.extendAlong hj _ inv
  have bc := baseChange f jointDenominators j l.map n.lift hj l.isLocalization ⟨n.commutes.symm⟩
  obtain ⟨e, here, roll⟩ := h.basis localization evenSource hs framedIsotopy_chain hj l.isLocalization n.lift (by
    intro x
    rw [← Morita.comp_algebraMap, Morita.algebraMap_eq_of_equivalent n.commutes, Morita.comp_algebraMap])
  exact ⟨⟨_, l.map, (fun _ hx => (localizes l.isLocalization).inv _ (h.handleDenominators_sub hx)),
        n.lift, bc, e, here, roll⟩⟩

/-! ## Building the mixed map -/

lemma from_vars (evenSource : Morita.AntidiagonalMorphismClassification) {A : Morita.DGAlgebra}
    (dep : Morita.VanishesBelow (A.homComplex () ()) 0)
    (y : Fin 9 → ℕ → Morita.AlgebraCohomology A) (deg : ∀ i n, Morita.Homogeneous
        (Morita.jetDegree n) (y i n).val)
    (dew : ∀ i n, CentralAntidiagonal (y i n)) :
    ∃ f : Morita.AlgebraMorphism annularJets A, ∀ i n, f.ring ((jetCoordinate i).coefficient n) =
      y i n := by
  obtain ⟨p, hp⟩ := eval_exists
    (fun i : Fin 9 × ℕ => y i.1 i.2) (fun i _ => (dew i.1 i.2).comm _)
  let e := AlgEquiv.ofBijective (gradedInclusion (I := Fin 9)) gradedInclusion_bijective
  let f := p.comp e.symm.toAlgHom
  have vars (i n) : f ((jetCoordinate i).coefficient n) = y i n := by
    rw [jetCoordinate_x]
    change p (e.symm (e _)) = _
    rw [AlgEquiv.symm_apply_apply, hp]
  have gr (d x) (hx : Morita.Homogeneous d x.val) : Morita.Homogeneous d (f x).val := by
    obtain ⟨x, rfl⟩ := gradedInclusion_bijective.2 x
    change Morita.Homogeneous d (p (e.symm (e x))).val
    rw [AlgEquiv.symm_apply_apply]
    refine JetPolynomials.gr_ind (R := fun d z => Morita.Homogeneous d (p z).val) ?_ ?_ ?_ ?_
      (gradedInclusion_gr.mp hx)
    · intro d; rw [map_zero]; exact Morita.Homogeneous.zero
    · intro d z w h k; rw [map_add]; exact h.add k
    · intro c
      rw [show MvPolynomial.C c = algebraMap ℂ _ c from rfl,
        AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact (A.one_degree ()).smul _
    · rintro d z ⟨i, n⟩ h
      rw [map_mul, hp]
      change Morita.Homogeneous (d + RepresentationTheory.Graded.loopDegree n) _
      rw [show RepresentationTheory.Graded.loopDegree n =
          Morita.jetDegree
          n by simp [RepresentationTheory.Graded.loopDegree, RepresentationTheory.Graded.ofDiagonal, Morita.jetDegree]]
      exact h.mul (deg i n)
  obtain ⟨r, hr⟩ := (evenSource (evenDiagonal _) dep).2 _ gr
  exact ⟨r, hr.symm ▸ vars⟩

end Jet.Handles.FilteredEstimate

end

end OAI.Geometry.ExoticSphere
