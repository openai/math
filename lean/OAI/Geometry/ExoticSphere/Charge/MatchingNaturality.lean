import OAI.CategoryTheory.BigradedDG.Morita.Braiding
import OAI.CategoryTheory.BigradedDG.Morita.Localization
import OAI.Geometry.ExoticSphere.Charge.MatchingAction

/-!
Changes of slot coordinates extend to the localizations and respect the joint matching action.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.Diagonal
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass ExteriorAction
open MvPolynomial (X)

variable {S E A B C : Morita.DGAlgebra}

/-- Extend across a localization, by inverting given generators only. -/
lemma extend (b : Morita.FractionCalculus) {D : Set (Morita.AlgebraCohomology A)}
    {F : Morita.AlgebraMorphism A B}
    (l : Morita.IsLocalization (Morita.generatedFamilies D) F) (g : Morita.AlgebraMorphismClass A C)
    (h : ∀ x ∈ D, IsUnit (g.algebraMap x)) :
    ∃ k : Morita.AlgebraMorphismClass B C, F.algebraClass ≫ₜ k = g := by
  induction g using ind with | ofAlgebraClass G =>
  obtain ⟨k, q⟩ := b.extendAlong l G (Morita.TensorFractions.inverts_generatedFamilies h)
  exact ⟨k.algebraClass, (ofMorphism_comp ..).symm.trans (ofMorphism_eq.mpr ⟨q⟩)⟩

def oppositeElem (A : Morita.DGAlgebra) (x : Morita.AlgebraCohomology A) :
    Morita.AlgebraCohomology A.op :=
  Morita.toEnd (Morita.opposite A x.val)

private lemma oppositeElem_flip (x y : Morita.AlgebraCohomology A)
    (h : Morita.Homogeneous 0 x.val) :
    oppositeElem A y * oppositeElem A x = oppositeElem A (x * y) ∧ oppositeElem A x *
      oppositeElem A y = oppositeElem A (y * x) := by
  change Morita.opposite A y.val ⋄ Morita.opposite A x.val = Morita.opposite A (x.val ⋄ y.val) ∧
    Morita.opposite A x.val ⋄ Morita.opposite A y.val = Morita.opposite A (y.val ⋄ x.val)
  generalize y.val = z
  constructor
  · induction z using (A.homComplex () ()).coh.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ g => rw [Morita.opposite_mul h g, zero_koszulSign, one_smul]
  · induction z using (A.homComplex () ()).coh.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ g => rw [Morita.opposite_mul g h, koszulSign_zero, one_smul]

lemma oppositeElem_unit {x : Morita.AlgebraCohomology A} (h : Morita.Homogeneous 0 x.val)
    (u : IsUnit x) :
    IsUnit (oppositeElem A x) := by
  rcases u with ⟨u, rfl⟩
  refine ⟨⟨oppositeElem A u, oppositeElem A (↑u⁻¹), ?_, ?_⟩, rfl⟩
  · rw [(oppositeElem_flip _ _ h).2, u.inv_mul]; rfl
  · rw [(oppositeElem_flip _ _ h).1, u.mul_inv]; rfl

def oppositeElem_poly {I : Type} (e : Morita.PolynomialRing I →ₐ[ℂ] Morita.AlgebraCohomology A)
    (g : ∀ p, Morita.Homogeneous 0 (e p).val) :
    Morita.PolynomialRing I →ₐ[ℂ] Morita.AlgebraCohomology A.op :=
  AlgHom.ofLinearMap ((Morita.opposite A).toLinearMap.comp e.toLinearMap)
    (by change oppositeElem A (e 1) = _; rw [map_one]; rfl)
    (fun p q => by
      change oppositeElem A (e (p*q)) = oppositeElem A (e p) * oppositeElem A (e q)
      rw [(oppositeElem_flip _ _ (g p)).2, mul_comm p q, map_mul])

open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions

lemma central_oppositeElem {x : Morita.AlgebraCohomology A} (s : CentralDegreeZero x) :
    CentralDegreeZero (oppositeElem A x) where
  degree := s.degree
  comm y :=
    let u : Morita.AlgebraCohomology A := Morita.toEnd y.val
    ((oppositeElem_flip x u s.degree).2.trans (congrArg (oppositeElem A) (s.comm u).symm.eq)).trans
      (oppositeElem_flip x u s.degree).1.symm

lemma central_evaluation (m : ParameterLocalization S E) (p) : CentralDegreeZero (m.evaluate p) :=
  polynomial_centralDegreeZero _ (fun _ => m.central) p

private lemma oppositeLocalization_loc (m : ParameterLocalization S E)
    (r : Morita.AlgebraMorphism S.op E.op) (w : ∀ x, r.ring (oppositeElem S x) =
        oppositeElem E (m.w.ring x)) :
    Morita.IsLocalization (Morita.constantFamilies (oppositeElem_poly m.evaluate
          (fun p => (central_evaluation m p).degree) '' monoDenominators)) r :=
  by
    let e := oppositeElem_poly m.evaluate (fun p => (central_evaluation m p).degree)
    let M : Submonoid (Morita.PolynomialRing Unit) :=
      ⟨⟨monoDenominators, fun hx hy => mul_ne_zero hx hy⟩, one_ne_zero⟩
    refine ⟨ParameterLocalization.poly_ore e (fun _ => central_oppositeElem m.central) M, ?_, ?_⟩
    · rintro t ⟨p, h, k⟩ ⟨⟩
      change IsUnit (r.ring (t ()))
      change oppositeElem S (m.evaluate p) = t () at k
      rw [← k, w]
      exact oppositeElem_unit (m.w.mapCohomology.map_degree (central_evaluation m p).degree)
        (m.localization.inverts (fun _ => m.evaluate p) ⟨_, h, rfl⟩ ())
    · rintro ⟨⟩ ⟨⟩
      have flip {V : Morita.DGAlgebra} {x : Morita.AlgebraCohomology V} (s : CentralDegreeZero x)
          (y : Morita.AlgebraCohomology V) :
          oppositeElem V (x * y) = oppositeElem V x * oppositeElem V y :=
        (congrArg (oppositeElem V) (s.comm y).eq).trans (oppositeElem_flip _ _ s.degree).2.symm
      refine (m.localization.post () ()).transportAlong (Morita.opposite_bijective S)
        (Morita.opposite_bijective E)
        (map_zero _) (map_zero _) (fun x => w (Morita.toEnd x))
        (fun s t => oppositeElem S (s ()) = t () ∧ CentralDegreeZero (s ())) ?_ ?_ ?_ ?_
      · rintro s ⟨p, h, k⟩
        exact ⟨fun _ => e p, ⟨_, h, rfl⟩, by rw [← k]; exact ⟨rfl, central_evaluation _ _⟩⟩
      · rintro t ⟨p, h, k⟩
        exact ⟨fun _ => m.evaluate p, ⟨_, h, rfl⟩, k, central_evaluation _ _⟩
      · rintro s t ⟨k, g⟩ x
        change oppositeElem S (s () * Morita.toEnd x) = t () * oppositeElem S (Morita.toEnd x)
        rw [← k]
        exact flip g (Morita.toEnd x)
      · rintro s t ⟨k, g⟩ x
        change oppositeElem E (m.w.ring (s ()) * Morita.toEnd x) = r.ring (t ()) *
          oppositeElem E (Morita.toEnd x)
        rw [← k, w]
        exact flip (g.localize m.localization) (Morita.toEnd x)

def oppositeLocalization (m : ParameterLocalization S E) : ParameterLocalization S.op E.op where
  evaluate := oppositeElem_poly m.evaluate (fun p => (central_evaluation m p).degree)
  w := m.w.rightAdjointData.opposite
  central := central_oppositeElem m.central
  localization := oppositeLocalization_loc m _ (fun x => m.w.rightAdjointData.opposite_h x.val)

lemma oppositeLocalization_t (m : ParameterLocalization S E) :
    (oppositeLocalization m).t = oppositeElem E m.t :=
  m.w.rightAdjointData.opposite_h _

lemma oppositeLocalization_w (m : ParameterLocalization S E) (x : Morita.AlgebraCohomology S) :
    (oppositeLocalization m).w.ring (oppositeElem S x) = oppositeElem E (m.w.ring x) :=
  m.w.rightAdjointData.opposite_h _

lemma inverts_parameters {m : ParameterLocalization S E}
    {g : Morita.AlgebraMorphismClass S A} (e : Morita.PolynomialRing Unit →ₐ[ℂ]
        Morita.AlgebraCohomology A)
    (eq : g.algebraMap m.t₀ = e (X ()))
    (units : ∀ p ∈ monoDenominators, IsUnit (e p)) :
    ∀ x ∈ m.evaluations, IsUnit (g.algebraMap x) := by
  have c : g.algebraMap.comp m.evaluate = e := MvPolynomial.algHom_ext fun _ => eq
  rintro _ ⟨p, h, rfl⟩
  change IsUnit ((g.algebraMap.comp m.evaluate) p)
  rw [c]
  exact units p h

set_option genInjectivity false
structure MatchedIso (m : ParameterLocalization S E) (n : ParameterLocalization A B) where
  raw : Morita.AlgebraMorphismClass S A
  pinned : raw.algebraMap m.t₀ = n.t₀
  iso : raw.IsIso

namespace MatchedIso
variable {m : ParameterLocalization S E} {n : ParameterLocalization A B}
  (f : MatchedIso m n) (b : Morita.FractionCalculus)

def inv : MatchedIso n m where
  raw := f.iso.inv
  pinned := by
    rw [← f.pinned, ← comp_algebraMap, f.iso.left, id_algebraMap]
  iso := f.iso.inv_isIso

include b in
lemma exists_arc :
    ∃ k : Morita.AlgebraMorphismClass E B, m.w.algebraClass ≫ₜ k = f.raw ≫ₜ n.w.algebraClass := by
  refine extend b m.localization.of_generated _ (inverts_parameters
      (n.w.algebraClass.algebraMap.comp n.evaluate) ?_ ?_)
  · rw [comp_algebraMap, f.pinned]; rfl
  · exact fun p hp => n.localization.inverts (fun _ => n.evaluate p) ⟨_, hp, rfl⟩ ()

def localizedMap := (f.exists_arc b).choose

lemma square : m.w.algebraClass ≫ₜ f.localizedMap b = f.raw ≫ₜ n.w.algebraClass :=
  (f.exists_arc b).choose_spec

lemma map_ring_commutes (x) :
    (f.localizedMap b).algebraMap (m.w.ring x) = n.w.ring (f.raw.algebraMap x) := by
  rw [← ofMorphism_algebraMap, ← comp_algebraMap, MatchedIso.square, comp_algebraMap,
      ofMorphism_algebraMap]

lemma map_parameter : (f.localizedMap b).algebraMap m.t = n.t :=
  (f.map_ring_commutes b _).trans (congrArg n.w.ring f.pinned)

lemma wet_iso : (f.localizedMap b).IsIso := by
  refine (isIso_iff _).mpr ⟨f.inv.localizedMap b,
    m.localization.cancel_algebraClass b ?_, n.localization.cancel_algebraClass b ?_⟩
  · rw [← assoc, MatchedIso.square, assoc, MatchedIso.square, ← assoc, inv,
      f.iso.left, id_comp, comp_id]
  · rw [← assoc, MatchedIso.square, assoc, MatchedIso.square, ← assoc, inv,
      f.iso.right, id_comp, comp_id]

end MatchedIso
end Charge.Diagonal

end

end OAI.Geometry.ExoticSphere

/-! Round morphism from simultaneous placement of all match and slot legs. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxHeartbeats 10000
set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
namespace Charge.Polygon
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG ExteriorAction Diagonal Incidence
  Collar OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {S E : Morita.DGAlgebra}

abbrev slotTensor (S : Morita.DGAlgebra) := Morita.tensorPower S Slot

abbrev jointTensor (S : Morita.DGAlgebra) := matchingAlgebra S ▪ slotTensor S

structure JointAction (m : ParameterLocalization S E) where
  jointMap : Morita.AlgebraMorphismClass (jointTensor S) (Morita.tensorPower S Cap)
  matchTurn : factors → MatchedIso m m
  slotTurn : Slot → MatchedIso m m
  match_eq (i) : (factorInclusion _ i).algebraClass ≫ₜ (Morita.includeLeft _ _).algebraClass ≫ₜ jointMap =
    (matchTurn i).raw ≫ₜ (Morita.includePowerFactor _ (capIndex i)).algebraClass
  slot_eq (s : Slot) : (Morita.includePowerFactor _ s).algebraClass ≫ₜ (Morita.includeRight _ _).algebraClass ≫ₜ jointMap =
    (slotTurn s).raw ≫ₜ (Morita.includePowerFactor _ (slotCap s)).algebraClass

namespace JointAction

lemma map_match_factor (w : Morita.AlgebraMorphism S E) (i) :
    (factorInclusion _ i).algebraClass ≫ₜ (matchMap w).algebraClass =
      w.algebraClass ≫ₜ (factorInclusion _ i).algebraClass := by
  change _ ≫ₜ (Morita.AlgebraMorphism.prod (Morita.tensorPowerMap _ w)
      (Morita.tensorPowerMap _ w)).algebraClass = _
  cases i with
  | inl i =>
    rw [factorInclusion, factorInclusion, ofMorphism_comp, ofMorphism_comp, ofMorphism_tensor,
        assoc,
      first_tensor, ← assoc, tensorPower_var, assoc]
  | inr i =>
    rw [factorInclusion, factorInclusion, ofMorphism_comp, ofMorphism_comp, ofMorphism_tensor,
        assoc,
      last_tensor, ← assoc, tensorPower_var, assoc]

attribute [local irreducible] Morita.tensorFamily factorInclusion matchMap Morita.includeFactor

variable {m : ParameterLocalization S E} (d : JointAction m) (b : Morita.FractionCalculus)

def raw : Morita.AlgebraMorphismClass (matchingAlgebra S) (Morita.tensorPower S Cap) :=
  (Morita.includeLeft _ _).algebraClass ≫ₜ d.jointMap

def slot (s : Slot) :=
  (Morita.includePowerFactor _ s).algebraClass ≫ₜ (Morita.includeRight _ _).algebraClass ≫ₜ
    d.jointMap

lemma map_match_trace (i) :
    d.raw.algebraMap ((factorInclusion _ i).ring m.t₀) =
      (Morita.includePowerFactor _ (capIndex i)).ring m.t₀ := by
  rw [← ofMorphism_algebraMap, ← comp_algebraMap, raw, d.match_eq, comp_algebraMap,
      (d.matchTurn i).pinned, ofMorphism_algebraMap]

lemma map_cap_factor {m : ParameterLocalization S E} (f : MatchedIso m m) (i : Cap) :
    (f.raw ≫ₜ (Morita.includePowerFactor _ i).algebraClass) ≫ₜ (caps m.w).algebraClass =
      m.w.algebraClass ≫ₜ f.localizedMap b ≫ₜ (Morita.includePowerFactor _ i).algebraClass := by
  rw [assoc, caps_eq, tensorPower_var, ← assoc, ← f.square, assoc]

def localizeSource (w : Morita.AlgebraMorphism S E) :=
  (matchMap w).algebraClass.tensor (Morita.tensorPowerMap Slot w).algebraClass

include b in
private lemma extends_jointMap :
    ∃ k : Morita.AlgebraMorphismClass (jointTensor E) (Morita.tensorPower E Cap),
      localizeSource m.w ≫ₜ k = d.jointMap ≫ₜ (caps m.w).algebraClass := by
  rw [localizeSource, ← ofMorphism_tensor]
  refine extend b (m.loc_restrictionProjector.tensor (m.localization.of_generated.tensorPower Slot))
    _ ?_
  rintro _ (⟨_,⟨i,x,h,rfl⟩,rfl⟩ | ⟨_,⟨i,x,h,rfl⟩,rfl⟩)
  all_goals rw [← ofMorphism_algebraMap, ← comp_algebraMap, ← ofMorphism_algebraMap, ← comp_algebraMap,
    ← assoc (g := d.jointMap), ← assoc]
  · rw [d.match_eq, map_cap_factor b, comp_algebraMap, ofMorphism_algebraMap]
    exact (m.localization.inverts (fun _ => x) h ()).map _
  · rw [d.slot_eq, map_cap_factor b, comp_algebraMap, ofMorphism_algebraMap]
    exact (m.localization.inverts (fun _ => x) h ()).map _

def localizedJointMap := (d.extends_jointMap b).choose

lemma joint_square : localizeSource m.w ≫ₜ d.localizedJointMap b =
    d.jointMap ≫ₜ (caps m.w).algebraClass := (d.extends_jointMap b).choose_spec

def localizedMatchMap := (Morita.includeLeft _ _).algebraClass ≫ₜ d.localizedJointMap b

lemma square : (matchMap m.w).algebraClass ≫ₜ d.localizedMatchMap b =
    d.raw ≫ₜ (caps m.w).algebraClass := by
  rw [raw, assoc, ← d.joint_square b,
    ← assoc (f := (Morita.includeLeft _ _).algebraClass),
    localizeSource, first_tensor, assoc]; rfl

lemma localized_match_eq (i) :
    (factorInclusion _ i).algebraClass ≫ₜ d.localizedMatchMap b =
      (d.matchTurn i).localizedMap b ≫ₜ (Morita.includePowerFactor _
          (capIndex i)).algebraClass := by
  apply m.localization.cancel_algebraClass b
  rw [← assoc, ← map_match_factor, assoc, d.square,
    ← assoc, raw, d.match_eq, map_cap_factor b]

def slotAutomorphism (f : MatchedIso m m) : Morita.ClassAutomorphism m.t where
  map := (f.localizedMap b).representative
  fixed := by
    change (f.localizedMap b).representative.ring m.t = _
    rw [← ofMorphism_algebraMap, ofMorphism_representative, f.map_parameter]
  fullyFaithful := by
    rw [← ofMorphism_isIso, ofMorphism_representative]
    exact f.wet_iso b

def matchingAction : MatchingAction m.t where
  pairMap := (d.localizedMatchMap b).representative
  factors i := slotAutomorphism b (d.matchTurn i)
  slots i := slotAutomorphism b (d.slotTurn i)
  commutesWithFactor i := by
    rw [← ofMorphism_eq, ofMorphism_comp, ofMorphism_comp, ofMorphism_representative]
    erw [ofMorphism_representative, d.localized_match_eq]
  rightAdjoint := (d.localizedMatchMap b).representative.rightAdjointData

lemma match_square :
    d.raw ≫ₜ (caps m.w).algebraClass = (matchMap m.w).algebraClass ≫ₜ
      (d.matchingAction b).pairMap.algebraClass := by
  rw [← d.square, matchingAction, ofMorphism_representative]

lemma slot_square (s : Slot) :
    d.slot s ≫ₜ (caps m.w).algebraClass = m.w.algebraClass ≫ₜ
      ((d.matchingAction b).capMap s).algebraClass := by
  rw [slot, d.slot_eq, map_cap_factor b, MatchingAction.capMap, ofMorphism_comp]
  erw [ofMorphism_representative]

end JointAction
end Charge.Polygon

end

end OAI.Geometry.ExoticSphere
