import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import OAI.Geometry.ExoticSphere.Detection.PolygonVacuum
import OAI.Geometry.ExoticSphere.JetBounds.Handle
import OAI.Geometry.ExoticSphere.JetCharts.ParameterAlgebra

/-!
Nonvanishing after localization and a first-jet reparametrization test detect generic annular
parameters.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function parameterAlgebra
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions MvPolynomial Submonoid

variable {I : Type}

/-- Raw jet cohomology is a domain (local assumption). -/
lemma domain_raw (I : Type) : IsDomain (Morita.AlgebraCohomology (parameterAlgebra I)) := by
  let e := (AlgEquiv.ofBijective gradedInclusion (gradedInclusion_bijective (I := I))).symm
  exact Function.Injective.isDomain e e.injective

lemma admissibleUnit_ne {p : Morita.PolynomialRing I} (hp : p ∈ admissibleUnit I) : p ≠ 0 :=
  fun e => hp (e ▸ map_zero _)

lemma allowedDenominators_ne {dia : Bool} {x} (hx : x ∈ allowedDenominators I dia) : x ≠ 0 := by
  rcases hx with ⟨p,hp,rfl⟩ | ⟨-,i,rfl⟩
  · exact (map_ne_zero_iff _ base_injective).mpr (admissibleUnit_ne hp)
  exact (map_ne_zero_iff _ (jetCoordinate_injective i)).mpr (X_ne_zero _)

variable {A : Morita.DGAlgebra} {f : Morita.AlgebraCohomology (parameterAlgebra I) →ₐ[ℂ]
    Morita.AlgebraCohomology A} {S : Set (Morita.AlgebraCohomology (parameterAlgebra I))}

lemma Localizes.parameterAlgebra_injective (h : Localizes S f) (hne : 0 ∉ S) : Injective f := by
  have := domain_raw I
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨d, hd, e⟩ := h.ker _ hx
  apply (mul_eq_zero.mp e).resolve_left
  exact Submonoid.closure_induction
    (by rintro _ hd rfl; exact hne hd) one_ne_zero (fun _ _ _ _ => mul_ne_zero) hd

lemma Localizes.parameterAlgebra_domain (h : Localizes S f) (hne : 0 ∉ S)
    (a : Morita.CommutativeAntidiagonal A) :
    IsDomain (Morita.AlgebraCohomology A) := by
  have := domain_raw I
  have i := h.parameterAlgebra_injective hne
  have := i.nontrivial
  have : NoZeroDivisors (Morita.AlgebraCohomology A) := by
    constructor
    intro x y e
    obtain ⟨d, hd, u, ex⟩ := h.sur x
    obtain ⟨c, hc, v, ey⟩ := h.sur y
    have z : u*v = 0 := i (by
      rw [map_mul, ←ex, ←ey, map_zero, mul_assoc, ←mul_assoc x, a.comm x,
        mul_assoc _ x, e, mul_zero, mul_zero])
    rcases mul_eq_zero.mp z with rfl|rfl
    · exact .inl ((h.unit hd).mul_left_cancel (by rw [ex, map_zero, mul_zero]))
    exact .inr ((h.unit hc).mul_left_cancel (by rw [ey, map_zero, mul_zero]))
  exact NoZeroDivisors.to_isDomain _

open JetBounds

variable {E : Morita.DGAlgebra}

lemma gr_after_unit_zero (x : Morita.AlgebraCohomology A) (gx : Morita.Homogeneous 0 x.val)
    (u : IsUnit x)
    {d} {y} (gy : Morita.Homogeneous d (x*y).val) : Morita.Homogeneous d y.val := by
  let l := Morita.CohomologyMap.atLeft (A.compPair () () ()) gx
  obtain ⟨z, gz, e⟩ := numerator l (x := y.val) gy
  have eq : Morita.toEnd z = y := u.mul_left_cancel e
  exact eq ▸ (show Morita.Homogeneous d (Morita.toEnd z).val from gz)

lemma gMul {d} {x y : Morita.AlgebraCohomology A} (gx : Morita.Homogeneous 0 x.val)
    (gy : Morita.Homogeneous d y.val) :
    Morita.Homogeneous d (x*y).val :=
  (zero_add d) ▸ gx.mul gy
/-- The parameter data for a `SlotEstimate` at the generic locus. -/
structure GenericParameters (o : I) (r : SlotEstimate E) where
  parameterMap : Morita.AlgebraMorphism (parameterAlgebra I) r.parameters
  loc : Morita.IsLocalization (Morita.generatedFamilies (allowedDenominators I false)) parameterMap
  coordinates (n) : parameterMap.ring ((jetCoordinate o).coefficient n) = r.generators.coefficient n

namespace GenericParameters

variable {o : I} {r : SlotEstimate E} (c : GenericParameters o r)
include c

lemma first_ne : r.first ≠ 0 := by
  intro hx
  have e : r.generators.linearTerm = 0 := r.control.inj (by decide) (r.generators.degree 1) hx
  have h := (localizes c.loc).parameterAlgebra_injective (fun hu => allowedDenominators_ne hu rfl)
  apply X_ne_zero (R := ℂ) (1 : ℕ)
  apply jetCoordinate_injective o
  apply h
  rw [map_zero, map_zero]
  exact (c.coordinates 1).trans e

variable [Subsingleton I]

/-- The degree-one line on J stays generated in any basis since nonzero coefficients are units. -/
lemma weight_one (x : Morita.AlgebraCohomology r.parameters)
    (gx : Morita.Homogeneous (Morita.jetDegree 1) x.val) (ne : x ≠ 0) :
    ∃ u : Morita.AlgebraCohomology r.parameters, Morita.Homogeneous 0 u.val ∧ IsUnit u ∧ x = u *
      r.generators.linearTerm := by
  obtain ⟨d, hd, y, e⟩ := (localizes c.loc).sur x
  have gd : Morita.Homogeneous 0 d.val := by
    clear e
    rw [allowedDenominators, degreeZeroDenominators_false] at hd
    induction hd using Submonoid.closure_induction with
    | mem _ h => obtain ⟨_,_,rfl⟩ := h; exact gr_base _
    | one => exact (parameterAlgebra I).one_degree _
    | mul _ _ _ _ a b => exact gMul a b
  have gdx : Morita.Homogeneous (Morita.jetDegree 1) (c.parameterMap.ring y).val :=
    e ▸ gMul (Morita.JetEvaluation.map_degree c.parameterMap _ gd) gx
  obtain ⟨z, gz, h⟩ := numerator c.parameterMap.mapCohomology (x := y.val) gdx
  obtain ⟨p, ep⟩ := parameterAlgebra.low (x := Morita.toEnd z) o gz
  have eq : c.parameterMap.ring d * x = c.parameterMap.ring (base p) * r.generators.linearTerm := by
    rw [Morita.JetEvaluation.linearTerm, ←c.coordinates, ←map_mul, ep, e]
    exact h.symm
  have ud := (localizes c.loc).unit hd
  have np : p ≠ 0 := by
    rintro rfl
    apply ne
    exact ud.mul_left_cancel (by rw [eq, map_zero, map_zero, zero_mul, mul_zero])

  have up := (localizes c.loc).inv (base p) (by
    rw [allowedDenominators_generic o, generic]; exact ⟨p, np, rfl⟩)
  let u := (↑ud.unit⁻¹ : Morita.AlgebraCohomology r.parameters) * c.parameterMap.ring (base p)
  have ue : c.parameterMap.ring d * u = c.parameterMap.ring (base p) :=
    ud.unit.mul_inv_cancel_left _
  refine ⟨u, gr_after_unit_zero _ (Morita.JetEvaluation.map_degree c.parameterMap _ gd) ud ?_,
    (ud.unit⁻¹).isUnit.mul up, ?_⟩
  · rw [ue]; exact Morita.JetEvaluation.map_degree c.parameterMap _ (gr_base p)
  · exact ud.mul_left_cancel (by rw [eq, ←mul_assoc _ u, ue])

lemma low (x : Morita.AlgebraCohomology E) (gx : Morita.Homogeneous (Morita.jetDegree 1) x.val)
    (ne : x ≠ 0) :
    ∃ u : Morita.AlgebraCohomology E, Morita.Homogeneous 0 u.val ∧ IsUnit u ∧ x = u * r.first := by
  obtain ⟨y, gy, e⟩ := r.control.surj (by decide) gx
  change r.slotMap.ring (Morita.toEnd y) = x at e
  obtain ⟨u, g, h, k⟩ := c.weight_one (Morita.toEnd y) gy (by
    intro z; rw [z, map_zero] at e; exact ne e.symm)
  exact ⟨_, Morita.JetEvaluation.map_degree r.slotMap _ g, h.map r.slotMap.ring, by rw [←e, k, map_mul]; rfl⟩

lemma associated_up_to_unit (g : Morita.AlgebraMorphism E E) (ff : g.FullyFaithful) :
    ∃ u : Morita.AlgebraCohomology E, Morita.Homogeneous 0 u.val ∧ IsUnit u ∧ g.ring r.first = u * r.first :=
  c.low _ (Morita.JetEvaluation.map_degree g _ (r.localizedSlots.degree 1))
    ((map_ne_zero_iff g.ring (ff () ()).1).mpr c.first_ne)

end GenericParameters
end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Detection.PolygonVacuum Charge.Collar
  Incidence JetBounds Function parameterAlgebra
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions
open scoped Classical

attribute [local irreducible] Morita.tensorFamily Morita.includeFactor Morita.tensorMapFamily
  Morita.QuasiFunctor.compose

variable {Λ : Type} [Subsingleton Λ] {o : Λ}
variable {E : Morita.DGAlgebra} {r : SlotEstimate E}

lemma spout_inj {A : Morita.DGAlgebra} (a : Morita.CommutativeAntidiagonal A) {K : Type} [Fintype K]
    (i : K) :
    Injective (Morita.includePowerFactor A i).ring := by
  obtain ⟨p, h⟩ := exists_tensorProduct_lift (fun _ : K => a) a (fun _ => AlgHom.id _ _)
  exact (show LeftInverse p (Morita.includePowerFactor A i).ring from DFunLike.congr_fun
      (h i)).injective

namespace GenericParameters

variable (c : GenericParameters o r) (K : Type) [Fintype K]
include c

lemma parameterInclusion_localizes :
    ∃ S, (0 : Morita.AlgebraCohomology (parameterAlgebra K)) ∉ S ∧ Localizes S
      (JetCharts.factorInclusion o c.parameterMap K) := by
  refine ⟨_, ?_, localizes_parameterTensorMap (flat o K) (fun _ => c.parameterMap) (fun _ => c.loc)⟩
  intro h
  obtain ⟨i, x, hx, e⟩ := Set.mem_iUnion.mp h
  exact allowedDenominators_ne (allowedDenominators_map _ hx) e

lemma parameterInclusion_injective : Injective (JetCharts.factorInclusion o c.parameterMap K) := by
  obtain ⟨_, n, h⟩ := c.parameterInclusion_localizes K
  exact h.parameterAlgebra_injective n

lemma tensorPower_isDomain :
    IsDomain (Morita.AlgebraCohomology (Morita.tensorPower r.parameters K)) := by
  obtain ⟨_, n, h⟩ := c.parameterInclusion_localizes K
  exact h.parameterAlgebra_domain n (r.mild.tensorPower K)

def denominators : Submonoid (Morita.AlgebraCohomology (Morita.tensorPower r.parameters K)) where
  carrier := {x | x ≠ 0 ∧ ∃ n, Morita.Homogeneous (antidiagonal n) x.val}
  one_mem' := by
    have := c.tensorPower_isDomain K
    exact ⟨one_ne_zero, 0, (Morita.tensorPower r.parameters K).one_degree ()⟩
  mul_mem' := by
    have := c.tensorPower_isDomain K
    rintro x y ⟨a, m, gx⟩ ⟨b, n, gy⟩
    exact ⟨mul_ne_zero a b, m+n, by rw [antidiagonal_add]; exact gx.mul gy⟩

def imageDenominators : Submonoid (Morita.AlgebraCohomology (Morita.tensorPower E K)) :=
  (c.denominators K).map (Morita.tensorPowerMap K r.slotMap).ring.toMonoidHom

lemma low_imageDenominators {y} (hy : y ∈ c.imageDenominators K) :
    ∃ d, totalDegree d ≤ 0 ∧ Morita.Homogeneous d y.val := by
  obtain ⟨x, ⟨-, n, g⟩, rfl⟩ := hy

  exact ⟨_, by unfold totalDegree antidiagonal; dsimp; omega, Morita.JetEvaluation.map_degree (Morita.tensorPowerMap K r.slotMap) x g⟩

lemma zero_dead (markup : Morita.TensorCofiberBound) :
    (0 : Morita.AlgebraCohomology (Morita.tensorPower E K)) ∉ c.imageDenominators K := by
  rintro ⟨x, ⟨nx, n, g⟩, e⟩
  apply nx
  exact ((r.comparison_strict.tensorPower markup).action_bound
      (r.mild.tensorPower K).vanishesBelow).inj
    (by unfold totalDegree antidiagonal; dsimp; omega) g e

lemma first_imageDenominators (b : Morita.ClassAutomorphism r.mark) (i : K) :
    (Morita.includePowerFactor E i).ring (b.map.ring r.first) ∈ c.imageDenominators K := by
  have g : Morita.Homogeneous (Morita.jetDegree 1) (b.map.ring r.first).val :=
    Morita.JetEvaluation.map_degree _ _ (r.localizedSlots.degree 1)
  obtain ⟨x, gx, e⟩ := r.control.surj (by decide) g
  change r.slotMap.ring (Morita.toEnd x) = _ at e
  have nx : Morita.toEnd x ≠ 0 := by
    intro z
    rw [z, map_zero] at e
    exact ((map_ne_zero_iff b.map.ring (b.fullyFaithful () ()).1).mpr c.first_ne) e.symm
  exact ⟨(Morita.includePowerFactor _ i).ring (Morita.toEnd x),
      ⟨(map_ne_zero_iff _ (spout_inj r.mild i)).mpr nx,
      1, Morita.JetEvaluation.map_degree _ _ gx⟩,
    (Morita.tensorPowerMap_include _ _ _).trans (congrArg _ e)⟩

def parameterInclusion :
    Morita.PolynomialRing K →ₐ[ℂ] Morita.AlgebraCohomology (Morita.tensorPower E K) :=
  (Morita.tensorPowerMap K r.slotMap).ring.comp ((JetCharts.factorInclusion o c.parameterMap K).comp
      base)

lemma parameterInclusion_var (i) :
    c.parameterInclusion K (MvPolynomial.X i) = (Morita.includePowerFactor E i).ring r.mark := by
  rw [parameterInclusion, AlgHom.comp_apply, AlgHom.comp_apply, base_X,
      Morita.JetEvaluation.constantTerm, factorInclusion_x, c.coordinates,
      Morita.tensorPowerMap_include]
  rfl

lemma parameterInclusion_imageDenominators (p : Morita.PolynomialRing K) (hp : p ≠ 0) :
    c.parameterInclusion K p ∈ c.imageDenominators K := by
  refine ⟨((JetCharts.factorInclusion o c.parameterMap K).comp base) p, ⟨?_, 0, ?_⟩, rfl⟩
  · exact (map_ne_zero_iff _ (c.parameterInclusion_injective K)).mpr
      ((map_ne_zero_iff _ base_injective).mpr hp)
  exact polynomial_degree _ (fun i => by
    rw [AlgHom.comp_apply, base_X, Morita.JetEvaluation.constantTerm, factorInclusion_x,
        c.coordinates]
    exact Morita.JetEvaluation.map_degree _ _ (r.generators.degree 0)) _

def genericLocalization (markup : Morita.TensorCofiberBound) : CapDenominators r.mark r.first where
  vanishesBelow := (r.comparison_strict.tensorPower markup).vanishesBelow (r.mild.tensorPower _).vanishesBelow
  denominators := c.imageDenominators _
  zero_not_mem := c.zero_dead _ markup
  nonpositive_degree _ := c.low_imageDenominators _
  jet_mem := c.first_imageDenominators _
  polynomialMap := c.parameterInclusion _
  var_eq := c.parameterInclusion_var _
  polynomial_mem := c.parameterInclusion_imageDenominators _

end GenericParameters
end JetCharts

end

end OAI.Geometry.ExoticSphere
