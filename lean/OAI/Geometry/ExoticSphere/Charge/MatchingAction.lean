import OAI.CategoryTheory.BigradedDG.Morita.TensorPowerLocalization

/-!
The handle and cable factors of a matching determine the cap map and its coefficient. We transport
their denominators to a common localization.
-/

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

variable {E : Morita.DGAlgebra}

structure CategoryTheory.BigradedDG.Morita.ClassAutomorphism (t : Morita.CohomologyEnd E ()) where
  map : Morita.AlgebraMorphism E E
  fixed : map.onEnd () t = t
  fullyFaithful : map.FullyFaithful

namespace Geometry.ExoticSphere.Charge.Collar
open Incidence
set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.includeFactor Morita.includeLeft
  Morita.includeRight Morita.tensorFamily

/-- Handle match data, before any polygon paste. -/
structure HandleCoefficient (t : Morita.CohomologyEnd E ()) (A : Morita.DGAlgebra) where
  joint : Morita.PolynomialLocalization A (Morita.NonvanishingPolynomials (matchCap ∘ handleMatch))
  leg (i : Fin 9) : Morita.AlgebraMorphism E (Morita.envelopingAlgebra (joint.endAlgebra ()))
  top (i : Fin 9) (h : i.val % 3 ≠ 1) :
    (leg i).onEnd () t = (Morita.includeLeft _ _).onEnd () (joint.localizedEndEval () (MvPolynomial.X i))
  bottom (i : Fin 9) (h : i.val % 3 = 1) :
    (leg i).onEnd () t =
      (Morita.includeRight _ (joint.endAlgebra ()).op).onEnd () (Morita.toEnd (joint.localizedEndEval () (MvPolynomial.X i)).val)
  jointAction : Morita.AlgebraMorphism (Morita.tensorPower E (Fin 9)) (Morita.envelopingAlgebra (joint.endAlgebra ()))
  restrict_eq (i) : Nonempty (((Morita.includePowerFactor E i).compose jointAction).MarkedIso (leg i))
  reg : Morita.Diagonal (joint.endAlgebra ())

def HandleCoefficient.coeff {t : Morita.CohomologyEnd E ()} {A} (h : HandleCoefficient t A) :
    Morita.PointedLeftModule (Morita.tensorPower E (Fin 9)) () :=
  h.jointAction.pointedBimodule.comp h.reg.module

abbrev matchingAlgebra (E : Morita.DGAlgebra) :=
  Morita.tensorPower E (Fin 9) ▪ Morita.tensorPower E (Fin 2)

abbrev factors := Fin 9 ⊕ Fin 2

abbrev matchIndex : factors → Match := Sum.elim handleMatch cableMatch

abbrev capIndex : factors → Cap := matchCap ∘ matchIndex

def factorInclusion (E : Morita.DGAlgebra) : factors → Morita.AlgebraMorphism E (matchingAlgebra E)
  | .inl i => (Morita.includePowerFactor E i).compose (Morita.includeLeft _ _)
  | .inr i => (Morita.includePowerFactor E i).compose (Morita.includeRight _ _)

structure MatchingAction (t : Morita.CohomologyEnd E ()) where
  pairMap : Morita.AlgebraMorphism (matchingAlgebra E) (Morita.tensorPower E Cap)
  factors : factors → Morita.ClassAutomorphism t
  slots : Slot → Morita.ClassAutomorphism t
  commutesWithFactor (m) : Nonempty (((factorInclusion E m).compose pairMap).MarkedIso
    ((factors m).map.compose (Morita.includePowerFactor E (capIndex m))))
  rightAdjoint : Morita.RightAdjoint pairMap

namespace MatchingAction

variable {t : Morita.CohomologyEnd E ()} (r : MatchingAction t)

abbrev coeff : Morita.PointedRightModule (matchingAlgebra E) () :=
  r.rightAdjoint.pointedBimodule.right

def capMap (s : Slot) : Morita.AlgebraMorphism E (Morita.tensorPower E Cap) :=
  (r.slots s).map.compose (Morita.includePowerFactor E (slotCap s))

variable {A : Morita.DGAlgebra}

def MatchedCapDecomposition (slot : Slot → Morita.AlgebraMorphism E A)
    (q : Morita.PointedLeftModule (matchingAlgebra E) ()) (n : Morita.PointedRightModule A ()) :
    Prop :=
  ∃ path : Morita.PointedEquivalence (r.coeff.comp q) n.left,
    ∀ s (u : E.cohomHom () ()) (x y : r.coeff.bimodule.cohomology () ())
    (_ : r.rightAdjoint.evaluate y =
       r.rightAdjoint.evaluate x ⋄ (r.capMap s).mapCohomology (i := ()) (i' := ()) u),
    path.map.cohomMap (y ⋈ q.point) =
      (show n.bimodule.cohomology () () from path.map.cohomMap (x ⋈ q.point)) ◁
        (slot s).mapCohomology (i := ()) (i' := ()) u

end MatchingAction
end Geometry.ExoticSphere.Charge.Collar

end

end OAI

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false

namespace Charge.ExteriorAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Collar Incidence

variable {S E : Morita.DGAlgebra}

def matchMap (w : Morita.AlgebraMorphism S E) :
    Morita.AlgebraMorphism (matchingAlgebra S) (matchingAlgebra E) :=
  Morita.AlgebraMorphism.prod (Morita.tensorMapFamily (fun _ => w))
    (Morita.tensorMapFamily (fun _ => w))

def caps (w : Morita.AlgebraMorphism S E) :
    Morita.AlgebraMorphism (Morita.tensorPower S Cap) (Morita.tensorPower E Cap) :=
  Morita.tensorMapFamily fun _ => w

def handleDenominators : Set (Morita.PolynomialRing factors) :=
  MvPolynomial.rename Sum.inl '' Morita.NonvanishingPolynomials (matchCap ∘ handleMatch)

def cableDenominators : Set (Morita.PolynomialRing factors) :=
  MvPolynomial.rename Sum.inr '' Morita.NonvanishingPolynomials (matchCap ∘ cableMatch)

def denominators : Set (Morita.PolynomialRing factors) :=
  {r | ∃ p ∈ handleDenominators, ∃ q ∈ cableDenominators, r = p*q}

variable {A B : Morita.DGAlgebra}

def toTarget {F : Morita.AlgebraMorphism A B} (r : Morita.RightAdjoint F) :
    Morita.CohomologyMap (r.pointedBimodule.op.left.bimodule.c () ()) (B.homComplex () ()) :=
  r.evaluate

attribute [local irreducible] Morita.QuasiFunctor.compose matchMap caps Morita.PointedBimodule.op
  Morita.tensorFamily MatchingAction.capMap

/-- Polygon coefficient, match placement `μ` and slot classes `τ` on G. -/
def DiagonalCompatibility
    (w : Morita.AlgebraMorphism S E) (t₀ : Morita.CohomologyEnd S ())
    {t : Morita.CohomologyEnd E ()} (p : MatchingAction t)
    (μ : Morita.AlgebraMorphism (matchingAlgebra S).op A)
    (τ : Slot → S.cohomHom () () → A.cohomHom () ())
    (G : Morita.PointedLeftModule A ())  : Prop :=
  ∃ (raw : Morita.AlgebraMorphism (matchingAlgebra S) (Morita.tensorPower S Cap))
    (r : Morita.RightAdjoint raw)
    (showP : Morita.PointedEquivalence (μ.pointedBimodule.comp G) r.pointedBimodule.op.left),
    Nonempty ((raw.compose (caps w)).MarkedIso ((matchMap w).compose p.pairMap)) ∧
    (∀ i,
      raw.onEnd () ((factorInclusion _ i).onEnd () t₀) =
        (Morita.includePowerFactor _ (capIndex i)).onEnd () t₀) ∧
    ∀ (s : Slot) (a : S.cohomHom () ()) (x : G.bimodule.cohomology () ()),
    let look (y : G.bimodule.cohomology () ()) : (Morita.tensorPower E Cap).op.cohomHom () () :=
      Morita.opposite _ ((caps w).mapCohomology (toTarget r (showP.map.cohomMap (μ.mark () ⋈ y))))
    look (τ s a ▷ x) =
      Morita.opposite _ ((p.capMap s).mapCohomology (w.mapCohomology a)) ⋄ look x

/-- Left-marked module fraction. -/
def LocalizesLeft (D : Set (Morita.CohomologyEnd A ())) {P Q : Morita.PointedLeftModule A ()}
    (p : Morita.PointedMap P Q) :
    Prop :=
  Morita.FractionCriterion D (fun s x => s.val ▷ x) (fun s x => s.val ▷ x)
    (fun x : P.bimodule.cohomology () () => p.map.cohomMap x)

/-- Page coefficient, match placement `μ` on H. -/
structure CommonLocalization
    (w : Morita.AlgebraMorphism S E)
    (t₀ : Morita.CohomologyEnd S ())
    (q : Morita.PointedLeftModule (matchingAlgebra E) ())
    (μ : Morita.AlgebraMorphism (matchingAlgebra S) A)
    (H : Morita.PointedLeftModule A ()) where
  evaluate : Morita.PolynomialRing factors →ₐ[ℂ] Morita.CohomologyEnd (matchingAlgebra S) ()
  pins (i) : evaluate (MvPolynomial.X i) = (factorInclusion _ i).onEnd () t₀
  a : Morita.PointedLeftModule (matchingAlgebra S) ()
  toH : Morita.PointedMap a (μ.pointedBimodule.comp H)
  toQ : Morita.PointedMap a ((matchMap w).pointedBimodule.comp q)
  toH_localizesLeft : LocalizesLeft (evaluate '' handleDenominators) toH
  toQ_localizesLeft : LocalizesLeft (evaluate '' denominators) toQ

end Charge.ExteriorAction

end

end OAI.Geometry.ExoticSphere

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.Geometry.ExoticSphere.Incidence
  OAI.Geometry.ExoticSphere.Charge.Collar
open MvPolynomial

variable {I J K : Type}

namespace CategoryTheory.BigradedDG.Morita.NonvanishingPolynomials

lemma rename_iff (π : J → K) (f : I → J) (p : PolynomialRing I) :
    rename f p ∈ NonvanishingPolynomials π ↔ p ∈ NonvanishingPolynomials (π ∘ f) := by
  change rename π _ ≠ 0 ↔ _
  rw [rename_rename]
  rfl

lemma slot (π : I → J) (i : I) {p : PolynomialRing Unit} (hp : p ≠ 0) :
    rename (fun _ => i) p ∈ NonvanishingPolynomials π :=
  (rename_iff ..).mpr
    ((map_ne_zero_iff _ (rename_injective _ (Function.injective_of_subsingleton _))).mpr hp)

lemma one (π : I → J) : 1 ∈ NonvanishingPolynomials π := by
  simp [NonvanishingPolynomials]

lemma mul {π : I → J} {p q : PolynomialRing I}
    (hp : p ∈ NonvanishingPolynomials π) (hq : q ∈ NonvanishingPolynomials π) : p * q ∈
      NonvanishingPolynomials π := by
  change rename π _ ≠ 0
  rw [map_mul]
  exact mul_ne_zero hp hq

def asSubmonoid (π : I → J) : Submonoid (PolynomialRing I) where
  carrier := NonvanishingPolynomials π
  one_mem' := one π
  mul_mem' := mul

end CategoryTheory.BigradedDG.Morita.NonvanishingPolynomials

namespace Geometry.ExoticSphere.Charge.ExteriorAction

def handleMonoid : Submonoid (Morita.PolynomialRing factors) :=
  (Morita.NonvanishingPolynomials.asSubmonoid (matchCap ∘ handleMatch)).map (rename Sum.inl)

def cableMonoid : Submonoid (Morita.PolynomialRing factors) :=
  (Morita.NonvanishingPolynomials.asSubmonoid (matchCap ∘ cableMatch)).map (rename Sum.inr)

lemma one_handleD : 1 ∈ handleDenominators := handleMonoid.one_mem

lemma one_cableD : 1 ∈ cableDenominators := cableMonoid.one_mem

lemma denominators_handleD : handleDenominators ⊆ denominators :=
  fun x hx => ⟨x, hx, 1, one_cableD, (mul_one x).symm⟩

lemma denominators_cableD : cableDenominators ⊆ denominators :=
  fun x hx => ⟨1, one_handleD, x, hx, (one_mul x).symm⟩

lemma one_denominators : 1 ∈ denominators := denominators_handleD one_handleD

lemma mul_denominators {p q : Morita.PolynomialRing factors}
    (hp : p ∈ denominators) (hq : q ∈ denominators) : p * q ∈ denominators := by
  obtain ⟨p, hp, x, hx, rfl⟩ := hp
  obtain ⟨q, hq, y, hy, rfl⟩ := hq
  exact ⟨_, handleMonoid.mul_mem hp hq, _, cableMonoid.mul_mem hx hy, mul_mul_mul_comm ..⟩

def denominatorMonoid : Submonoid (Morita.PolynomialRing factors) where
  carrier := denominators
  one_mem' := one_denominators
  mul_mem' := mul_denominators

lemma denominators_tie (m : factors) {p : Morita.PolynomialRing Unit} (hp : p ≠ 0) :
    rename (fun _ => m) p ∈ denominators := by
  cases m with
  | inl i =>
    exact denominators_handleD ⟨_, Morita.NonvanishingPolynomials.slot _ i hp, by rw [rename_rename]; rfl⟩
  | inr i =>
    exact denominators_cableD ⟨_, Morita.NonvanishingPolynomials.slot _ i hp, by rw [rename_rename]; rfl⟩

def chooseHandle : Cap → Fin 9
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 4

lemma at_chooseHandle : ∀ i, matchCap (handleMatch (chooseHandle i)) = i := by decide

def handleIndex : Cap → factors := Sum.inl ∘ chooseHandle

lemma handleIndex_eq (i : Cap) : capIndex (handleIndex i) = i := at_chooseHandle i

lemma handleIndexCap_surj : Function.Surjective capIndex := fun i => ⟨_, handleIndex_eq i⟩

lemma denominators_at (π : I → Cap) {p : Morita.PolynomialRing I}
    (hp : p ∈ Morita.NonvanishingPolynomials π) :
    rename (handleIndex ∘ π) p ∈ denominators := by
  refine denominators_handleD ⟨rename (chooseHandle ∘ π) p,
      (Morita.NonvanishingPolynomials.rename_iff ..).mpr ?_, ?_⟩
  · rwa [show (matchCap ∘ handleMatch) ∘ (chooseHandle ∘ π) = π from
      funext fun _ => at_chooseHandle _]
  · rw [rename_rename]; rfl

open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.AlgebraMorphism.prod
  Morita.includeLeft Morita.includeRight

variable {S E : Morita.DGAlgebra}

/-! ## Individual denominators -/

def singles (D : Set (Morita.AlgebraCohomology S)) :
    Set (Morita.AlgebraCohomology (matchingAlgebra S)) :=
  {y | ∃ m : Collar.factors, ∃ x ∈ D, (factorInclusion S m).ring x = y}

lemma singles_eq (D : Set (Morita.AlgebraCohomology S)) :
    singles D = Morita.TensorFractions.factors (powerDenominators (Fin 9) D)
      (powerDenominators (Fin 2) D) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i|i,x,hx,rfl⟩
    · exact .inl ⟨_, ⟨i, x, hx, rfl⟩, (Morita.comp_algebraMap _ _ x).symm⟩
    · exact .inr ⟨_, ⟨i, x, hx, rfl⟩, (Morita.comp_algebraMap _ _ x).symm⟩
  · rintro _ (⟨_,⟨i,x,hx,rfl⟩,rfl⟩ | ⟨_,⟨i,x,hx,rfl⟩,rfl⟩)
    · exact ⟨.inl i, x, hx, Morita.comp_algebraMap ..⟩
    · exact ⟨.inr i, x, hx, Morita.comp_algebraMap ..⟩

lemma loc_matchMap {D : Set (Morita.AlgebraCohomology S)} {w : Morita.AlgebraMorphism S E}
    (h : Morita.IsLocalization (Morita.generatedFamilies D) w) :
    Morita.IsLocalization (Morita.generatedFamilies (singles D)) (matchMap w) := by
  rw [singles_eq]
  exact (h.tensorPower _).tensor (h.tensorPower _)

lemma matchMap_tie (w : Morita.AlgebraMorphism S E) (m : Collar.factors) (x) :
    (matchMap w).ring ((factorInclusion _ m).ring x) = (factorInclusion _ m).ring (w.ring x) := by
  have e :
      matchMap w = Morita.AlgebraMorphism.prod (Morita.tensorPowerMap (Fin 9) w)
        (Morita.tensorPowerMap (Fin 2) w) := rfl
  rw [e]
  cases m with
  | inl i =>
    rw [factorInclusion, factorInclusion, Morita.comp_algebraMap, Morita.comp_algebraMap,
        Morita.includeLeft_tensor, Morita.tensorPowerMap_include]
  | inr i =>
    rw [factorInclusion, factorInclusion, Morita.comp_algebraMap, Morita.comp_algebraMap,
        Morita.includeRight_tensor, Morita.tensorPowerMap_include]

lemma central_factorInclusion {x : Morita.AlgebraCohomology S} (h : CentralDegreeZero x)
    (m : Collar.factors) :
    CentralDegreeZero ((factorInclusion S m).ring x) where
  degree := (factorInclusion S m).mapCohomology.map_degree h.degree
  comm := by
    cases m with
    | inl i =>
      rw [factorInclusion, Morita.comp_algebraMap]
      exact ((h.includePowerFactor i).centralAntidiagonal.includeLeft _).comm
    | inr i =>
      rw [factorInclusion, Morita.comp_algebraMap]
      exact ((h.includePowerFactor i).centralAntidiagonal.includeRight _).comm

lemma caps_eq (w : Morita.AlgebraMorphism S E) : caps w = Morita.tensorPowerMap Cap w := rfl

attribute [local irreducible] matchMap caps factorInclusion Morita.tensorFamily Morita.includeFactor

abbrev monoDenominators : Set (Morita.PolynomialRing Unit) := {p | p ≠ 0}

set_option genInjectivity false

structure ParameterLocalization (S E : Morita.DGAlgebra) where
  evaluate : Morita.PolynomialRing Unit →ₐ[ℂ] Morita.AlgebraCohomology S
  w : Morita.AlgebraMorphism S E
  central : CentralDegreeZero (evaluate (X ()))
  localization : Morita.IsLocalization (Morita.constantFamilies (evaluate '' monoDenominators)) w

namespace ParameterLocalization

variable (f : ParameterLocalization S E)

abbrev t₀ := f.evaluate (X ())

abbrev t := f.w.ring f.t₀

abbrev evaluations := f.evaluate '' monoDenominators

lemma central_parameter : CentralDegreeZero f.t := f.central.localize f.localization

def factorDenominators := Morita.generatedFamilies (singles f.evaluations)

def capDenominators := Morita.generatedFamilies (powerDenominators Cap f.evaluations)

lemma loc_restrictionProjector : Morita.IsLocalization f.factorDenominators (matchMap f.w) :=
  loc_matchMap f.localization.of_generated

lemma loc_caps : Morita.IsLocalization f.capDenominators (caps f.w) := by
  rw [caps_eq]; exact f.localization.of_generated.tensorPower Cap

def sourceEvaluation :
    Morita.PolynomialRing Collar.factors →ₐ[ℂ] Morita.AlgebraCohomology (matchingAlgebra S) :=
  Morita.CentralFractions.eval _ (fun m _ => (central_factorInclusion f.central m).comm _)

lemma evaluate_X (m) : f.sourceEvaluation (X m) = (factorInclusion _ m).ring f.t₀ :=
  Morita.CentralFractions.eval_X ..

lemma central_variable (m) : CentralDegreeZero (f.sourceEvaluation (X m)) := by
  rw [evaluate_X]; exact central_factorInclusion f.central m

lemma central_sourceEvaluation (p) : CentralDegreeZero (f.sourceEvaluation p) :=
  polynomial_centralDegreeZero _ f.central_variable _

lemma evaluate_dry (m) (p) :
    f.sourceEvaluation (rename (fun _ => m) p) = (factorInclusion _ m).ring (f.evaluate p) := by
  have h :
      f.sourceEvaluation.comp (rename (fun _ => m)) = (factorInclusion _ m).ring.comp
        f.evaluate := by
    apply MvPolynomial.algHom_ext
    rintro ⟨⟩
    rw [AlgHom.comp_apply, rename_X, evaluate_X]; rfl
  exact DFunLike.congr_fun h p

def targetEvaluation := (matchMap f.w).ring.comp f.sourceEvaluation

lemma fresh_X (m) : f.targetEvaluation (X m) = (factorInclusion _ m).ring f.t := by
  rw [targetEvaluation, AlgHom.comp_apply, evaluate_X, matchMap_tie]

lemma central_targetEvaluation (p) : CentralDegreeZero (f.targetEvaluation p) :=
  (f.central_sourceEvaluation p).localize f.loc_restrictionProjector

lemma poly_ore {A : Morita.DGAlgebra} (w : Morita.PolynomialRing I →ₐ[ℂ] Morita.AlgebraCohomology A)
    (h : ∀ i, CentralDegreeZero (w (X i))) (D : Submonoid (Morita.PolynomialRing I)) :
    Morita.OreSystem (Morita.constantFamilies (w '' (D : Set (Morita.PolynomialRing I)))) := by
  have c : Submonoid.closure (w '' (D : Set (Morita.PolynomialRing I))) = D.map w :=
    Submonoid.closure_eq (D.map w)
  have e := polynomial_ore w h (D : Set (Morita.PolynomialRing I))
  unfold Morita.generatedFamilies at e
  rw [c] at e
  exact e

def sourceDenominators := Morita.constantFamilies (f.sourceEvaluation '' denominators)

def targetDenominators := Morita.constantFamilies (f.targetEvaluation '' denominators)

lemma joint_ore : Morita.OreSystem f.sourceDenominators :=
  poly_ore _ f.central_variable denominatorMonoid

lemma last_ore : Morita.OreSystem f.targetDenominators :=
  poly_ore _ (fun _ => f.central_targetEvaluation _) denominatorMonoid

lemma factorDenominators_subset_source : f.factorDenominators ⊆ f.sourceDenominators := by
  apply generatedFamilies_le f.joint_ore
  rintro _ ⟨m, _, ⟨p, hp, rfl⟩, rfl⟩
  exact ⟨_, denominators_tie m hp, f.evaluate_dry m p⟩

lemma push_joint : push (matchMap f.w) '' f.sourceDenominators = f.targetDenominators := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, ⟨p, h, e⟩, rfl⟩
    exact ⟨p, h, congrArg (matchMap f.w).ring e⟩
  · rintro t ⟨p, h, e⟩
    exact ⟨fun _ => f.sourceEvaluation p, ⟨p, h, rfl⟩, funext fun _ => e⟩

variable (b : Morita.FractionCalculus)

def matchLocalization := b.localize _ f.last_ore

def localizedArrow := (matchMap f.w).compose (f.matchLocalization b).map

lemma loc_direct : Morita.IsLocalization f.sourceDenominators (f.localizedArrow b) :=
  f.loc_restrictionProjector.comp f.factorDenominators_subset_source f.joint_ore (by rw [push_joint]; exact (f.matchLocalization b).isLocalization)

def Pinned (u : Morita.AlgebraMorphism (matchingAlgebra S) (Morita.tensorPower S Cap)) : Prop :=
  ∀ m, u.ring ((factorInclusion _ m).ring f.t₀) =
    (Morita.includePowerFactor _ (capIndex m)).ring f.t₀

namespace Pinned

variable {f} {u : Morita.AlgebraMorphism (matchingAlgebra S) (Morita.tensorPower S Cap)}

lemma dry (h : f.Pinned u) (m) (p) :
    u.ring ((factorInclusion _ m).ring (f.evaluate p)) =
      (Morita.includePowerFactor _ (capIndex m)).ring (f.evaluate p) := by
  have e : (u.ring.comp (factorInclusion _ m).ring).comp f.evaluate =
      (Morita.includePowerFactor _ (capIndex m)).ring.comp f.evaluate :=
    MvPolynomial.algHom_ext (fun | () => h m)
  exact DFunLike.congr_fun e p

lemma image_singles (h : f.Pinned u) :
    u.ring '' singles f.evaluations = powerDenominators Cap f.evaluations := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨m, _, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨p, hp, rfl⟩, (h.dry m p).symm⟩
  · rintro _ ⟨i, _, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨m, rfl⟩ := handleIndexCap_surj i
    exact ⟨_, ⟨m, _, ⟨p, hp, rfl⟩, rfl⟩, h.dry _ _⟩

lemma push_factorDenominators (h : f.Pinned u) :
    push u '' f.factorDenominators = f.capDenominators := by
  rw [ParameterLocalization.factorDenominators, push_generatedFamilies, h.image_singles]; rfl

end Pinned

variable (r : MatchingAction f.t)

lemma round_fresh_X (m : Collar.factors) :
    r.pairMap.ring (f.targetEvaluation (X m)) = (Morita.includePowerFactor _ (capIndex m)).ring
      f.t := by
  rw [fresh_X, ← Morita.comp_algebraMap]
  refine Eq.trans (show ((factorInclusion _ m).compose r.pairMap).ring f.t =
      ((r.factors m).map.compose (Morita.includePowerFactor _ (capIndex m))).ring f.t from
    (r.commutesWithFactor m).some.map f.t.val) ?_
  rw [Morita.comp_algebraMap, show (r.factors m).map.ring f.t = f.t from (r.factors m).fixed]

lemma central_mappedEvaluation (p) : CentralDegreeZero (r.pairMap.ring (f.targetEvaluation p)) :=
  polynomial_centralDegreeZero (r.pairMap.ring.comp f.targetEvaluation)
    (fun m => by rw [AlgHom.comp_apply, round_fresh_X]; exact f.central_parameter.includePowerFactor _) p

lemma central_mappedFactor {s} (hs : s ∈ f.factorDenominators) :
    CentralDegreeZero (r.pairMap.ring ((matchMap f.w).ring (s ()))) := by
  obtain ⟨p, _, e⟩ := f.factorDenominators_subset_source hs
  rw [← e]
  exact f.central_mappedEvaluation r p

lemma round_exposed (s : Slot) :
    r.pairMap.ring (f.targetEvaluation (X (handleIndex (slotCap s)))) =
      (r.capMap s).ring f.t := by
  rw [round_fresh_X, handleIndex_eq, MatchingAction.capMap, Morita.comp_algebraMap,
    show (r.slots s).map.ring f.t = f.t from (r.slots s).fixed]

end ParameterLocalization
end Geometry.ExoticSphere.Charge.ExteriorAction

end

end OAI
