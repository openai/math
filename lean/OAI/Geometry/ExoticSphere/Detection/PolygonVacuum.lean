import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction
import OAI.Geometry.ExoticSphere.Charge.MatchingAction

/-!
The handle and cable estimates give a common torsion bound. The eastern vacuum therefore survives
inversion of the jet denominators.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Detection.PolygonVacuum
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Charge.Collar Incidence MvPolynomial

variable {A E : Morita.DGAlgebra}
set_option genInjectivity false
attribute [local irreducible] Morita.tensorFamily Morita.includeFactor

abbrev capAlgebra (E : Morita.DGAlgebra) := Morita.tensorPower E Cap

structure CapDenominators (t f : Morita.AlgebraCohomology E) where
  vanishesBelow : Morita.VanishesBelow ((capAlgebra E).homComplex () ()) 0
  denominators : Submonoid (Morita.AlgebraCohomology (capAlgebra E))
  zero_not_mem : 0 ∉ denominators
  nonpositive_degree (d) : d ∈ denominators → ∃ g, totalDegree g ≤ 0 ∧ Morita.Homogeneous g d.val
  jet_mem (b : Morita.ClassAutomorphism t) (i) : (Morita.includePowerFactor E i).ring (b.map.ring f) ∈ denominators
  polynomialMap : Morita.PolynomialRing Cap →ₐ[ℂ] Morita.AlgebraCohomology (capAlgebra E)
  var_eq (i) : polynomialMap (X i) = (Morita.includePowerFactor E i).ring t
  polynomial_mem (p) : p ≠ 0 → polynomialMap p ∈ denominators

variable {t f : Morita.AlgebraCohomology E}

theorem CapDenominators.polynomial_rename_mem (s : CapDenominators t f) {I : Type}
    (π : I → Cap) (u : Morita.PolynomialRing I →ₐ[ℂ] Morita.AlgebraCohomology (capAlgebra E))
    (v : ∀ i, u (X i) = (Morita.includePowerFactor E (π i)).ring t) {p} (h : p ∈
        Morita.NonvanishingPolynomials π) :
    u p ∈ s.denominators := by
  have : u = s.polynomialMap.comp (rename π) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply, rename_X, s.var_eq, v]
  rw [this, AlgHom.comp_apply]
  exact s.polynomial_mem _ h

def HasTorsionBound (p : MatchingAction t) (s : CapDenominators t f)
    (q : Morita.PointedLeftModule (matchingAlgebra E) ()) :=
  Morita.TorsionBound q (p.pairMap.ring ⁻¹' (s.denominators : Set _))

variable {slot : Slot → Morita.AlgebraMorphism E A} {p : MatchingAction t}
  {q : Morita.PointedLeftModule (matchingAlgebra E) ()} {n : Morita.PointedRightModule A ()}
variable {s : CapDenominators t f}

def DetectsDenominators (slot : Slot → Morita.AlgebraMorphism E A) (p : MatchingAction t)
    (s : CapDenominators t f) (n : Morita.PointedRightModule A ()) :
    Prop :=
  ∃ v : Morita.AlgebraCohomology (capAlgebra E) →ₗ[ℂ] n.bimodule.cohomology () (),
    v 1 = n.point ∧ (∀ x ∈ s.denominators, v x ≠ 0) ∧
    ∀ i u x, v (x * (p.capMap i).ring u) = v x ◁ ((slot i).ring u).val

theorem HasTorsionBound.detects_denominators (h : HasTorsionBound p s q)
    (hp : p.MatchedCapDecomposition slot q n) :
    n.bimodule.VanishesBelow 0 ∧ DetectsDenominators slot p s n := by
  unfold HasTorsionBound at h
  let e : Morita.CohomologyMap ((capAlgebra E).homComplex () ()) (p.coeff.bimodule.c () ()) :=
    p.rightAdjoint.evaluate.inv p.rightAdjoint.evaluate_bijective
  have out (x) : p.rightAdjoint.evaluate (e x) = x := p.rightAdjoint.evaluate.apply_inv ..
  have l : p.coeff.bimodule.VanishesBelow 0 :=
    fun _ _ => s.vanishesBelow.of_inj p.rightAdjoint.evaluate_bijective.injective
  obtain ⟨m, act⟩ := hp
  let v := m.map.cohomMap.comp ((q.pairRight p.coeff.bimodule).comp e)
  refine ⟨fun _ _ => (h.relativeBound.apply_zero l).equiv m.map () (), v.toLinearMap, m.map_point,
      ?_, ?_⟩

  · intro x hx z
    have w : e x.val ⋈ q.point = 0 := (m.map.bijective () ()).injective (z.trans (map_zero _).symm)
    obtain ⟨g, hg, gx⟩ := s.nonpositive_degree _ hx
    obtain ⟨d, hd, _, dead⟩ := h.kernel_torsion l hg (e.map_degree gx) w
    have vanish : x * p.pairMap.ring d = 0 := by
      change p.rightAdjoint.bimodule.rightAction (e x.val) d.val = 0 at dead
      have eq := congrArg (fun a => p.rightAdjoint.evaluate a) dead
      erw [p.rightAdjoint.basePoint, out, map_zero] at eq
      exact eq
    exact s.zero_not_mem (vanish ▸ s.denominators.mul_mem hx hd)
  · intro i u x
    refine act i u (e x.val) (e (x * (p.capMap i).ring u).val) ?_
    rw [out, out]; rfl

/-- For joint ordinary and slot first jets, generator set. -/
def jetDenominators (poly : Morita.PolynomialRing Slot →ₐ[ℂ] Morita.AlgebraCohomology A)
    (jet : Slot → Morita.AlgebraCohomology A) :
    Set (Morita.AlgebraCohomology A) :=
  poly '' Morita.NonvanishingPolynomials slotCap ∪ Set.range jet

private def rightAction (x : n.bimodule.cohomology () ()) (u : Morita.AlgebraCohomology A) :=
    x ◁ u.val

private lemma rightAction_mul (x : n.bimodule.cohomology () ()) (u v : Morita.AlgebraCohomology A) :
    rightAction x (u * v) = rightAction (rightAction x u) v :=
  (Morita.rightAction_assoc x u.val v.val).symm

private lemma rightAction_one (x : n.bimodule.cohomology () ()) : rightAction x 1 = x :=
  Morita.rightAction_one x

private lemma rightAction_add (x : n.bimodule.cohomology () ()) (u v) :
    rightAction x (u+v) = rightAction x u + rightAction x v :=
      map_add (n.bimodule.rightAction x) u.val v.val

private lemma rightAction_smul (x : n.bimodule.cohomology () ()) (z : ℂ) (u) :
    rightAction x (z • u) = z • rightAction x u := map_smul (n.bimodule.rightAction x) _ u.val

def SurvivesDenominators (n : Morita.PointedRightModule A ())
    (D : Set (Morita.AlgebraCohomology A)) :=
  n.bimodule.VanishesBelow 0 ∧ ∀ d ∈ Submonoid.closure D, n.point ◁ d.val ≠ 0

theorem SurvivesDenominators.survives_localization (b : Morita.FractionCalculus) {D}
    (h : SurvivesDenominators n D)
    {B : Morita.DGAlgebra} {F : Morita.AlgebraMorphism A B} (l : Morita.IsLocalization
        (Morita.generatedFamilies D) F) : Survives (n.comp F.pointedBimodule) := by
  refine ⟨(l.relativeBound b).apply_zero h.1, fun z => ?_⟩
  obtain ⟨d, hd, r⟩ := ((b.bimoduleFractions l).right n.bimodule () ()).kernel_torsion n.point z
  exact h.2 (d ()) hd r

theorem HasTorsionBound.survives_jetDenominators (h : HasTorsionBound p s q)
    (hp : p.MatchedCapDecomposition slot q n)
    (u : Morita.PolynomialRing Slot →ₐ[ℂ] Morita.AlgebraCohomology A) (hu : ∀ i, (slot i).ring t =
        u (X i)) :
    SurvivesDenominators n (jetDenominators u (fun i => (slot i).ring f)) := by
  obtain ⟨low, v, one, vv, act⟩ := h.detects_denominators hp
  change ∀ i u x, _ = rightAction (v x) ((slot i).ring u) at act
  refine ⟨low, ?_⟩

  have word (x : Morita.AlgebraCohomology (capAlgebra E)) (q : Morita.PolynomialRing Slot) :
      v (x * s.polynomialMap (rename slotCap q)) = rightAction (v x) (u q) := by
    induction q using MvPolynomial.induction_on with
    | C z =>
      rw [show C z = z • (1 : Morita.PolynomialRing Slot) by simp [Algebra.smul_def]]
      simp only [map_smul, map_one, mul_smul_comm, mul_one, rightAction_smul, rightAction_one]
    | add q r ih k =>
      rw [map_add, map_add, mul_add, map_add, ih, k, map_add, rightAction_add]
    | mul_X q i ih =>
      have tick : s.polynomialMap (X (slotCap i)) = (p.capMap i).ring t := by
        rw [s.var_eq, MatchingAction.capMap, Morita.comp_algebraMap, show (p.slots i).map.ring t =
            t from (p.slots i).fixed]
      rw [map_mul (rename _), map_mul s.polynomialMap, rename_X, tick, ← mul_assoc, act, hu, ih,
          map_mul u, rightAction_mul]
  intro d hd
  suffices ∀ x ∈ s.denominators, ∃ y ∈ s.denominators, rightAction (v x) d = v y by
    obtain ⟨y, hy, e⟩ := this 1 s.denominators.one_mem
    rw [one] at e
    exact fun z => vv y hy (e.symm.trans z)
  induction hd using Submonoid.closure_induction with
  | one => exact fun x hx => ⟨_,hx,rightAction_one _⟩
  | mul _ _ _ _ ih k =>
    intro x hx; obtain ⟨y, hy, e⟩ := ih x hx
    simp only [rightAction_mul, e]
    exact k y hy
  | mem _ h =>
    intro x hx
    rcases h with ⟨q,hq,rfl⟩|⟨i,rfl⟩
    · exact ⟨_, s.denominators.mul_mem hx (s.polynomial_mem _ hq), (word _ _).symm⟩
    · refine ⟨_, s.denominators.mul_mem hx ?_, (act i f _).symm⟩
      rw [MatchingAction.capMap, Morita.comp_algebraMap]
      exact s.jet_mem _ _

end Detection.PolygonVacuum

end

end OAI.Geometry.ExoticSphere

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

lemma CategoryTheory.BigradedDG.Morita.TorsionBound.mono {A : Morita.DGAlgebra}
    {P : Morita.PointedLeftModule A ()} {S T} (h : Morita.TorsionBound P S)
    (l : S ⊆ T) : Morita.TorsionBound P T where
  relativeBound := h.relativeBound
  kernel_torsion t _ g _ x z := by
    obtain ⟨d, hd, k⟩ := h.kernel_torsion t g x z
    exact ⟨d, l hd, k⟩

namespace Geometry.ExoticSphere.Detection.PolygonVacuum
open Charge.Collar Incidence MvPolynomial

variable {E J : Morita.DGAlgebra} {t f : Morita.AlgebraCohomology E}
variable (s : CapDenominators t f) (p : MatchingAction t)
variable {h : Morita.PointedLeftModule (Morita.tensorPower E (Fin 9)) ()}
variable {c : Morita.PointedLeftModule (Morita.tensorPower E (Fin 2)) ()}
attribute [local irreducible] Morita.tensorFamily Morita.includeFactor Morita.includeLeft
  Morita.includeRight Morita.QuasiFunctor.compose Morita.tensorMapFamily

private lemma factorization (m) :
    p.pairMap.ring ((factorInclusion E m).ring t) = (Morita.includePowerFactor E (capIndex m)).ring
      t := by
  rw [← Morita.comp_algebraMap, Morita.algebraMap_eq_of_equivalent (p.commutesWithFactor m).some,
      Morita.comp_algebraMap]
  rw [show (p.factors m).map.ring t = t from (p.factors m).fixed]

private def cableMap := p.pairMap.ring.comp (Morita.includeRight _ _).ring

private def handleMap := p.pairMap.ring.comp (Morita.includeLeft _ _).ring

private def cableDenominators := s.denominators.comap (cableMap p)

private def handleDenominators := s.denominators.comap (handleMap p)

private lemma cable_bound (b : Morita.FractionCalculus) (q : Morita.LocalizedCofiberBound t
      (Morita.NonvanishingPolynomials (matchCap ∘ cableMatch)) c) :
    Morita.TorsionBound c (cableDenominators s p) := by
  refine ((q.localization.localization.isLocalization.torsionBound b q.bound).equiv
      q.lift.restrict_eq.some).mono ?_
  apply Submonoid.closure_le.mpr
  rintro _ ⟨r, hr, rfl⟩
  refine s.polynomial_rename_mem _ ((cableMap p).comp q.localization.eval) ?_ hr
  intro i
  rw [cableMap, AlgHom.comp_apply, q.localization.eval_X, AlgHom.comp_apply,
      ← Morita.comp_algebraMap (Morita.includePowerFactor E i)]
  exact factorization p (.inr i)

variable {x : Morita.JetEvaluation J} {F : Morita.AlgebraMorphism J E}
  {u : Morita.JetLocalization x (Morita.NonvanishingPolynomials (matchCap ∘ handleMatch))}

private lemma handle_bound (b : Morita.FractionCalculus) (d : Morita.HasModuleCounits)
    (m : Morita.TensorCofiberBound)
    (v : u.ModuleLift F h) (a : Morita.LeftStrict F) (e : F.ring x.constantTerm = t)
      (j : v.lifted.CofiberBound 0) :
    Morita.TorsionBound h (handleDenominators s p) := by
  refine ((a.tensorPower m).reflect_denominatorBound d
      ((u.localization.isLocalization.torsionBound b j).equiv v.restrict_eq.some.symm)).mono ?_
  rw [Set.image_subset_iff]
  let g := (Morita.tensorPowerMap (Fin 9) F).ring
  apply (Submonoid.closure_le (S := (handleDenominators s p).comap g)).mpr
  rintro _ ⟨r, hr, rfl⟩
  refine s.polynomial_rename_mem _ (((handleMap p).comp (Morita.tensorPowerMap _ F).ring).comp
      u.eval) ?_ hr
  intro i
  rw [handleMap, AlgHom.comp_apply, u.at_var, AlgHom.comp_apply, AlgHom.comp_apply,
    Morita.tensorPowerMap_include, e, ← Morita.comp_algebraMap (Morita.includePowerFactor E i)]
  exact factorization p (.inl i)

theorem torsionBound_of_handle_and_cable (b : Morita.FractionCalculus) (d : Morita.HasModuleCounits)
    (m : Morita.TensorCofiberBound) (l : Morita.TensorTorsionBound)
    (v : u.ModuleLift F h) (a : Morita.LeftStrict F) (e : F.ring x.constantTerm = t)
      (j : v.lifted.CofiberBound 0)
    (q : Morita.LocalizedCofiberBound t (Morita.NonvanishingPolynomials (matchCap ∘ cableMatch))
        c) :
    HasTorsionBound p s (Morita.tensorLeftModules h c) := by
  refine (l (handle_bound s p b d m v a e j) (cable_bound s p b q)).mono ?_
  rintro _ ⟨_, ha, _, hc, rfl⟩
  rw [Set.mem_preimage, map_mul]
  exact s.denominators.mul_mem ha hc

end Geometry.ExoticSphere.Detection.PolygonVacuum

end

end OAI
