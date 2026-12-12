import OAI.Geometry.ExoticSphere.Jet.SaddleAlgebra

/-!
Bending identifies the two saddle modules with the diagonal and gives a detector on Hochschild
chains of length four.
-/

/-! ## Natural caps -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Jet.ThroughPair.SaddleAlgebra
open Module Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Algebra.Graded.KoszulDuality MeridianTrace.CupCap MeridianTrace.CupCap.Diagram

variable {S : Morita.BundledCategory} {x : Multiplicity → S} (m : TensorLaw x)
variable {a b c : Diagram}
variable (p : BasedPair (diagramObj x)) (k : SaddleAlgebra.Pairing x)
local notation "F" => p.basisElement (a:=cupCap) (b:=through) SaddleBasis.forward
local notation "G" => p.basisElement (a:=through) (b:=cupCap) SaddleBasis.backward
local notation "W" => west m cupCap
local notation "E" => east m cupCap
local notation "dI" u:max => p.basisElement (SaddleBasis.dot (a:=through) u)
local notation "dC" u:max => p.basisElement (SaddleBasis.dot (a:=cupCap) u)
local notation:70 u:71 " ⬝ " v:70 => ((u :) ⋄ (v :) :)
local notation "U" => diagramObj x through

structure BendingPair where
  dotSide : Bool
  dotSum_west : W (dI false) = dC dotSide
  dotSum_east : E (dI false) = dC (!dotSide)
  evaluation : MeridianTrace.CupCap.Balanced m
  cup : S.cohomology U (double x)
  cap : S.cohomology (double x) U
  cup_gr : Morita.Homogeneous 0 cup
  cap_gr : Morita.Homogeneous 0 cap
  cup_w : W G ⬝ cup = F
  cup_e : E G ⬝ cup = F
  cap_w : cap ⬝ W F = G
  cap_e : cap ⬝ E F = G

include k in
lemma exists_bendingPair (h : MeridianTrace.CupCap.Balanced m) : Nonempty (BendingPair m p) := by
  obtain ⟨t, tw, te⟩ := paired_dot m p k
  obtain ⟨c, hc, cw, ce⟩ := full_g m p k
  obtain ⟨d, hd, dw, de⟩ := full_f m p k
  refine ⟨⟨t, tw, te, h, c⁻¹ • (k.inLo ⬝ F), d⁻¹ • (G ⬝ k.outHi),
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact Morita.Homogeneous.smul _ (k.lo_gr.mul (p.basisElement_gr SaddleBasis.forward) :)
  · exact Morita.Homogeneous.smul _ ((p.basisElement_gr SaddleBasis.backward).mul k.hi_gr :)
  · rw [map_smul, ← Morita.cohomComp_assoc, cw]; simp [Morita.BundledCategory.one, hc]
  · rw [map_smul, ← Morita.cohomComp_assoc, ce]; simp [Morita.BundledCategory.one, hc]
  · rw [map_smul, LinearMap.smul_apply, Morita.cohomComp_assoc, dw]; simp [Morita.BundledCategory.one, hd]
  · rw [map_smul, LinearMap.smul_apply, Morita.cohomComp_assoc, de]; simp [Morita.BundledCategory.one, hd]

namespace BendingPair
variable {m p} (D : BendingPair m p)

def α : (a : Diagram) → S.cohomology U (x (pairMultiplicity a a))
  | .through => S.one _
  | .cupCap => D.cup

def β : (a : Diagram) → S.cohomology (x (pairMultiplicity a a)) U
  | .through => S.one _
  | .cupCap => D.cap

lemma αgr (a) : Morita.Homogeneous 0 (D.α a) := by
  cases a
  exact S.underlying.one_degree _
  exact D.cup_gr

lemma βgr (a) : Morita.Homogeneous 0 (D.β a) := by
  cases a
  exact S.underlying.one_degree _
  exact D.cap_gr

/-- The two naturality equations as one relation. -/
def crossed (u : S.cohomology (diagramObj x b) (diagramObj x a))
    (v : S.cohomology (diagramObj x a) (diagramObj x b)) :=
  west m b u ⬝ D.α b = east m a v ⬝ D.α a ∧
  D.β a ⬝ west m a u = D.β b ⬝ east m b v

lemma cross_mul {u : S.cohomology (diagramObj x b) (diagramObj x a)} {v}
    {u' : S.cohomology (diagramObj x c) (diagramObj x b)} {v'} (h : D.crossed u v)
      (k : D.crossed u' v') :
    D.crossed (u ⬝ u') (v' ⬝ v) := by
  constructor
  · rw [west_mul, Morita.cohomComp_assoc, k.1, ← Morita.cohomComp_assoc, exchange,
        Morita.cohomComp_assoc, h.1, east_mul, Morita.cohomComp_assoc]
  · rw [west_mul, ← Morita.cohomComp_assoc, h.2, Morita.cohomComp_assoc, ← exchange,
        ← Morita.cohomComp_assoc, k.2, east_mul, Morita.cohomComp_assoc]

lemma cross_sub {u u' : S.cohomology (diagramObj x b) (diagramObj x a)} {v v'}
    (h : D.crossed u v) (k : D.crossed u' v') :
    D.crossed (u-u') (v-v') := by
  simp [crossed, h.1, h.2, k.1, k.2]

lemma cross_f : D.crossed F G := by
  constructor
  · rw [west_unit, α, α, D.cup_e]; exact Morita.cohomComp_id _
  · rw [east_unit, β, β, D.cap_w]; exact (Morita.id_cohomComp _).symm

lemma cross_g : D.crossed G F := by
  constructor
  · rw [east_unit, α, α, D.cup_w]; exact (Morita.cohomComp_id _).symm
  · rw [west_unit, β, β, D.cap_e]; exact Morita.id_cohomComp _

lemma cross_id (a) : D.crossed (S.one (diagramObj x a)) (S.one (diagramObj x a)) := by
  simp [crossed, west_one, east_one]

lemma cross_I (v : S.cohomology U U) : D.crossed v v := by
  simp [crossed, east_unit, west_unit]

lemma cross_C (t) : D.crossed (dC t) (dC (!t)) := by
  have h : D.crossed (dC D.dotSide) (dC (!D.dotSide)) := by
    rw [← D.dotSum_west, ← D.dotSum_east]
    constructor
    · exact D.evaluation.coevaluation (dI false) D.cup
    · exact D.evaluation.evaluation (dI false) D.cap
  have k := D.cross_mul D.cross_f D.cross_g
  rw [fg] at k
  have h' := D.cross_sub k h
  cases t <;> cases e : D.dotSide <;> simp [e] at h h' <;> assumption

lemma bend (u : SaddleBasis a b) : D.crossed (p.basisElement u) (p.basisElement u.turn) := by
  cases u
  case identityWord => rw [SaddleBasis.turn_identityWord, p.basisElement_one]; exact D.cross_id _
  case dot t =>
    cases a
    · exact D.cross_I _
    · exact D.cross_C _
  case top =>
    cases a
    · exact D.cross_I _
    · have h := D.cross_mul (D.cross_C false) (D.cross_C true)
      simp [p.basisElement_mul, SaddleBasis.comp] at h; exact h
  case forward => exact D.cross_f
  case backward => exact D.cross_g
  case dottedForward =>
    have h := D.cross_mul D.cross_f (D.cross_I (dI false))
    simp [p.basisElement_mul, SaddleBasis.comp] at h; exact h
  case dottedBackward =>
    have h := D.cross_mul (D.cross_I (dI false)) D.cross_g
    simp [p.basisElement_mul, SaddleBasis.comp] at h; exact h

def bendCup :
    S.cohomology (diagramObj x b) (diagramObj x a) →ₗ[ℂ] S.cohomology U
      (x (pairMultiplicity a b)) :=
  (S.underlying.mul.flip (D.α b)).comp (west m b)

def bendCap :
    S.cohomology (diagramObj x a) (diagramObj x b) →ₗ[ℂ] S.cohomology (x (pairMultiplicity a b))
      U :=
  (S.underlying.mul (D.β b)).comp (west m b)

lemma bendCup_eq (u : S.cohomology (diagramObj x b) (diagramObj x a)) :
    D.bendCup u = west m b u ⬝ D.α b := rfl

lemma bendCap_eq (u : S.cohomology (diagramObj x a) (diagramObj x b)) :
    D.bendCap u = D.β b ⬝ west m b u := rfl

lemma bendCup_gr {g} {u : S.cohomology (diagramObj x b) (diagramObj x a)}
    (h : Morita.Homogeneous g u) :
    Morita.Homogeneous g (D.bendCup u) := by
  rw [bendCup_eq]; simpa using (west_gr m b h).mul (D.αgr b)

lemma bendCap_gr {g} {u : S.cohomology (diagramObj x a) (diagramObj x b)}
    (h : Morita.Homogeneous g u) :
    Morita.Homogeneous g (D.bendCap u) := by
  rw [bendCap_eq]; simpa using (D.βgr b).mul (west_gr m b h)

def close (a) : S.cohomology (diagramObj x a) (diagramObj x a) →ₗ[ℂ] S.cohomology U U :=
  (S.underlying.mul (D.β a)).comp D.bendCup

lemma close_eq (u : S.cohomology (diagramObj x a) (diagramObj x a)) :
    D.close a u = D.β a ⬝ west m a u ⬝ D.α a := rfl

lemma close_top :
    D.close cupCap (p.basisElement (SaddleBasis.top (a := cupCap))) = p.basisElement
      (SaddleBasis.top (a := through)) := by
  have e : F ⬝ dI false ⬝ G = p.basisElement (SaddleBasis.top (a:=cupCap)) := by simp [p.basisElement_mul, SaddleBasis.comp]
  rw [← e, close_eq, β, α, west_mul, west_mul, Morita.cohomComp_assoc, Morita.cohomComp_assoc,
      D.cup_w,
    ← Morita.cohomComp_assoc D.cap, D.cap_w, left_dotSum]
  change G ⬝ p.basisElement SaddleBasis.dottedForward = _
  simp [p.basisElement_mul, SaddleBasis.comp]

lemma closed_trace (u : S.cohomology (diagramObj x a) (diagramObj x a)) :
    p.trace through (D.close a u) = p.trace a u := by
  apply p.tr_natural (D.close a)
  · intro z g h
    change Morita.Homogeneous g (D.β a ⬝ D.bendCup z)
    simpa using (D.βgr a).mul (D.bendCup_gr h)
  · cases a
    · rw [close_eq, β, α, west_unit]; simp [Morita.BundledCategory.one]
    · exact D.close_top

lemma mate (u : S.cohomology (diagramObj x a) (diagramObj x b))
    (v : S.cohomology (diagramObj x b) (diagramObj x a)) :
    p.trace b (u ⬝ v) = p.trace through (D.bendCap u ⬝ D.bendCup v) := by
  rw [← D.closed_trace, close_eq, west_mul, bendCap_eq, bendCup_eq, Morita.cohomComp_assoc,
      Morita.cohomComp_assoc]

include k
lemma bendCup_bij (a b) : Bijective (D.bendCup (a := a) (b := b)) := by
  apply k.bijectiveOfInjective_open p
  intro u v e
  apply p.ext_coeff
  intro z
  rw [← p.tr_pick₁, ← p.tr_pick₁, D.mate, D.mate, e]

lemma bendCap_bij (a b) : Bijective (D.bendCap (a := a) (b := b)) := by
  apply k.bijectiveOfInjective_shut p
  intro u v e
  apply p.ext_coeff
  intro z
  rw [← p.tr_pick₂, ← p.tr_pick₂, D.mate, D.mate, e]

end BendingPair

namespace SaddleBasis

def markedDot (r : Bool) : (a : Diagram) → SaddleBasis a a
  | through => dot false
  | cupCap => dot r

def DetectsClass := ∀ (h : Assoc) (r), HasNonzeroSecondaryClass (A := gradedAlgebra h) (markedDot r)

end SaddleBasis

def forwardCoordinates (a b) :
    HomBasis (SaddleBasis.gradedAlgebra p.assoc) a b (S.homComplex (diagramObj x b)
        (diagramObj x a)) where
  realize := (p.basis a b).repr.symm.toLinearMap
  bijective := (p.basis a b).repr.symm.bijective
  homogeneous u := by
    change Morita.Homogeneous (0, SaddleBasis.q u) ((p.basis a b).repr.symm ⌜u⌝)
    rw [p.repr_eq, extend_basisVec]
    exact p.basisElement_gr u

lemma forwardCoordinates_realize_basis (u : SaddleBasis a b) :
    (forwardCoordinates p a b).realize ⌜u⌝ = p.basisElement u := by
  change (p.basis a b).repr.symm ⌜u⌝ = _
  rw [p.repr_eq, extend_basisVec]

lemma forwardCoordinates_mul (u : SaddleBasis a b) (v : SaddleBasis b c) :
    (forwardCoordinates p a c).realize (u.comp v) = p.basisElement u ⬝ p.basisElement v := by
  change (p.basis a c).repr.symm _ = _
  rw [p.repr_eq, p.basisElement_mul]

def reverseCoordinates (a b) :
    HomBasis (SaddleBasis.gradedAlgebra p.assoc) a b (S.homComplex (diagramObj x a)
        (diagramObj x b)) where
  realize := p.reverseCoordinatesBasis.repr.symm.toLinearMap
  bijective := p.reverseCoordinatesBasis.repr.symm.bijective
  homogeneous u := by
    change Morita.Homogeneous (0, SaddleBasis.q u) (p.reverseCoordinatesBasis.repr.symm ⌜u⌝)
    rw [basisVec, Basis.repr_symm_single, one_smul, p.reverseCoordinates_basis,
        ← SaddleBasis.turn_q u]
    exact p.basisElement_gr _

lemma reverseCoordinates_realize_basis (u : SaddleBasis a b) :
    (reverseCoordinates p a b).realize ⌜u⌝ = p.basisElement u.turn := by
  change p.reverseCoordinatesBasis.repr.symm ⌜u⌝ = _
  rw [basisVec, Basis.repr_symm_single, one_smul, p.reverseCoordinates_basis]

lemma reverseCoordinates_mul (u : SaddleBasis a b) (v : SaddleBasis b c) :
    (reverseCoordinates p a c).realize (u.comp v) = p.basisElement v.turn ⬝ p.basisElement
      u.turn := by
  change p.reverseCoordinatesBasis.repr.symm (u.comp v) = _
  rw [Basis.repr_symm_apply, ← extend_eq, p.turn_mul]
  exact extend_congr (fun w _ => p.reverseCoordinates_basis w)

namespace BendingPair
variable {m p} (D : BendingPair m p)

def cupBasis (a b) :
    HomBasis (SaddleBasis.gradedAlgebra p.assoc) a b (S.homComplex U
        (x (pairMultiplicity a b))) where
  realize := D.bendCup.comp (forwardCoordinates p a b).realize
  bijective := (D.bendCup_bij k a b).comp (forwardCoordinates p a b).bijective
  homogeneous u := D.bendCup_gr (a := a) (b := b) ((forwardCoordinates p a b).homogeneous u)

def capBasis (a b) :
    HomBasis (SaddleBasis.gradedAlgebra p.assoc) a b (S.homComplex (x (pairMultiplicity a b))
        U) where
  realize := D.bendCap.comp (reverseCoordinates p a b).realize
  bijective := (D.bendCap_bij k a b).comp (reverseCoordinates p a b).bijective
  homogeneous u := D.bendCap_gr (a := a) (b := b) ((reverseCoordinates p a b).homogeneous u)

lemma cupBasis_eq (z : Coefficients (SaddleBasis a b)) :
    (D.cupBasis k a b).realize z = D.bendCup ((forwardCoordinates p a b).realize z) := rfl

lemma capBasis_eq (z : Coefficients (SaddleBasis a b)) :
    (D.capBasis k a b).realize z = D.bendCap ((reverseCoordinates p a b).realize z) := rfl

lemma cupBasis_left (u : SaddleBasis a b) (v : SaddleBasis b c) :
    (D.cupBasis k a c).realize (u.comp v) =
      m.tensor b a c c ((forwardCoordinates p a b).realize ⌜u⌝) (S.one _) ⋄
        (D.cupBasis k b c).realize ⌜v⌝ := by
  rw [cupBasis_eq, cupBasis_eq, forwardCoordinates_mul, forwardCoordinates_realize_basis,
      forwardCoordinates_realize_basis, bendCup_eq, bendCup_eq,
    west_mul, Morita.cohomComp_assoc]
  simp only [west, LinearMap.flip_apply]

lemma cupBasis_right (u : SaddleBasis a b) (v : SaddleBasis b c) :
    (D.cupBasis k a c).realize (u.comp v) =
      m.tensor a a b c (S.one _) ((reverseCoordinates p b c).realize ⌜v⌝) ⋄
        (D.cupBasis k a b).realize ⌜u⌝ := by
  rw [cupBasis_eq, cupBasis_eq, forwardCoordinates_mul, forwardCoordinates_realize_basis,
      reverseCoordinates_realize_basis, bendCup_eq, bendCup_eq,
    west_mul, Morita.cohomComp_assoc, (D.bend v).1, ← Morita.cohomComp_assoc, exchange, Morita.cohomComp_assoc]
  rfl

lemma capBasis_left (u : SaddleBasis a b) (v : SaddleBasis b c) :
    (D.capBasis k a c).realize (u.comp v) =
      (D.capBasis k b c).realize ⌜v⌝ ⋄ m.tensor a b c c ((reverseCoordinates p a b).realize ⌜u⌝)
        (S.one _) := by
  rw [capBasis_eq, capBasis_eq, reverseCoordinates_mul, reverseCoordinates_realize_basis,
      reverseCoordinates_realize_basis, bendCap_eq, bendCap_eq,
    west_mul, ← Morita.cohomComp_assoc]
  simp only [west, LinearMap.flip_apply]

lemma capBasis_right (u : SaddleBasis a b) (v : SaddleBasis b c) :
    (D.capBasis k a c).realize (u.comp v) =
      (D.capBasis k a b).realize ⌜u⌝ ⋄ m.tensor a a c b (S.one _)
        ((forwardCoordinates p b c).realize ⌜v⌝) := by
  rw [capBasis_eq, capBasis_eq, reverseCoordinates_mul, reverseCoordinates_realize_basis,
      forwardCoordinates_realize_basis, bendCap_eq, bendCap_eq,
    west_mul, ← Morita.cohomComp_assoc, (D.bend v.turn).2, SaddleBasis.turn_turn, Morita.cohomComp_assoc, ← exchange, ← Morita.cohomComp_assoc]
  rfl

lemma left_dot (a) :
    (forwardCoordinates p a a).realize ⌜SaddleBasis.markedDot D.dotSide a⌝ =
      m.leftAction a ((forwardCoordinates p through through).realize ⌜SaddleBasis.markedDot
        D.dotSide through⌝) := by
  rw [forwardCoordinates_realize_basis, forwardCoordinates_realize_basis]
  cases a
  · simpa only [SaddleBasis.markedDot, TensorLaw.leftAction, west,
        LinearMap.flip_apply] using (west_unit m (dI false)).symm
  · simpa only [SaddleBasis.markedDot, TensorLaw.leftAction, west,
        LinearMap.flip_apply] using D.dotSum_west.symm

lemma right_dot (a) :
    (reverseCoordinates p a a).realize ⌜SaddleBasis.markedDot D.dotSide a⌝ =
      m.rightAction a ((forwardCoordinates p through through).realize ⌜SaddleBasis.markedDot
        D.dotSide through⌝) := by
  rw [reverseCoordinates_realize_basis, forwardCoordinates_realize_basis]
  cases a
  · exact (east_unit m (dI false)).symm
  · exact D.dotSum_east.symm

def dualBases (test : SaddleBasis.DetectsClass) : DualityBases m where
  arrows := SaddleBasis.gradedAlgebra p.assoc
  reversed := forwardCoordinates p
  forward := reverseCoordinates p
  coevaluation := D.cupBasis k
  evaluation := D.capBasis k
  reversed_comp _ _ _ u v := by rw [forwardCoordinates_realize_basis, forwardCoordinates_realize_basis]; exact forwardCoordinates_mul p u v
  forward_comp _ _ _ u v := by rw [reverseCoordinates_realize_basis, reverseCoordinates_realize_basis]; exact reverseCoordinates_mul p u v
  reversed_id _ := by rw [forwardCoordinates_realize_basis]; exact p.basisElement_one _
  forward_id _ := by rw [reverseCoordinates_realize_basis]; exact p.basisElement_one _
  coevaluation_left _ _ _ := D.cupBasis_left k
  coevaluation_right _ _ _ := D.cupBasis_right k
  evaluation_left _ _ _ := D.capBasis_left k
  evaluation_right _ _ _ := D.capBasis_right k
  dot := SaddleBasis.markedDot D.dotSide
  dot_degree a := by cases a <;> rfl
  dot_left := D.left_dot
  dot_right := D.right_dot
  nonzeroSecondaryClass := test p.assoc D.dotSide

end BendingPair

include p k in
lemma exists_dual_bases (h : MeridianTrace.CupCap.Balanced m) (test : SaddleBasis.DetectsClass) :
    Nonempty (DualityBases m) := by
  obtain ⟨D⟩ := exists_bendingPair m p k h
  exact ⟨D.dualBases k test⟩

end Jet.ThroughPair.SaddleAlgebra

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Jet.ThroughPair.SaddleAlgebra
open Module
open Function hiding extend_neg extend_zero extend_add extend_smul
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Algebra.Graded.KoszulDuality MeridianTrace.CupCap MeridianTrace.CupCap.Diagram

open OAI.Algebra.Graded.KoszulDuality.Hochschild

namespace SaddleBasis
variable {a b c : Diagram}

def read (saddle : Bool) : SaddleBasis a b → ℂ
  | .forward | .backward => if saddle then 1 else 0
  | .dot u => if saddle then 0 else (if u then -1 else 1)
  | _ => 0

lemma read_positive {s} (x : SaddleBasis a b) (h : read s x ≠ 0) : 0 < q x := by
  cases x <;> simp [read, q] at *

lemma read_comp (s) (x : SaddleBasis a b) (y : SaddleBasis b c)
    (hx : 0 < q x) (hy : 0 < q y) : Algebra.Graded.KoszulDuality.extend (comp x y) (read s) = 0 := by
  cases x <;> cases y <;> simp [q] at hx hy
  all_goals simp [comp, read]
  all_goals split_ifs <;> simp [read]

def unitCoeff : SaddleBasis a b → ℂ
  | @identityWord through => 1
  | _ => 0

lemma unitCoeff_zero (x : SaddleBasis a b) (h : 0 < q x) : unitCoeff x = 0 := by
  cases x <;> simp_all [unitCoeff, q]

variable [h : Assoc]
local notation "A" => gradedAlgebra h

abbrev CyclicWord (h : Assoc) := Hochschild.CyclicBasis (gradedAlgebra h).delta

def readPath : {a b : Diagram} → List Bool → Path A a b → ℂ
  | _, _, [], .nil => 1
  | _, _, s::t, .cons x p => read s x • readPath t p
  | _, _, _, _ => 0

def detector (t : List Bool) : CyclicWord h → ℂ
  | .w x p => unitCoeff x • readPath t p

lemma path_plus (p : Path A a b) (t) : readPath t p ≠ 0 → p.Positive := by
  induction p generalizing t with
  | nil => intro; trivial
  | cons x p ih =>
      cases t with
      | nil => simp [readPath]
      | cons s t =>
        rw [readPath, smul_eq_mul]
        intro h
        have h' := mul_ne_zero_iff.mp h
        exact ⟨read_positive x h'.1, ih t h'.2⟩

lemma path_front (x : (gradedAlgebra h).A a b) (p : Path A b c)
    (hx : 0 < (gradedAlgebra h).q x) (hp : p.Positive) (t) :
    Algebra.Graded.KoszulDuality.extend (Path.front x p) (readPath t) = 0 := by
  cases p with
  | nil => rw [Path.front_nil,Algebra.Graded.KoszulDuality.extend_zero]
  | cons y p =>
      rw [Path.front_cons, extend_extend]
      cases t with
      | nil => simp [readPath]
      | cons s t =>
        have e (z : ℂ) : z • readPath t p = readPath t p • z := mul_comm ..
        simp only [extend_basisVec, readPath, e, extend_fsmul]
        change readPath t p • Algebra.Graded.KoszulDuality.extend (comp x y) (read s) = 0
        rw [read_comp _ _ _ hx hp.1, smul_zero]

lemma path_μ (p : Path A a b) (hp : p.Positive) (t) :
    Algebra.Graded.KoszulDuality.extend p.μ (readPath t) = 0 := by
  induction p generalizing t with
  | nil => simp [Path.μ]
  | cons x p ih =>
    rw [Path.μ, Algebra.Graded.KoszulDuality.extend_sub, extend_neg, path_front x p hp.1 hp.2, extend_extend]
    cases t with
    | nil => simp [readPath]
    | cons s t =>
      simp only [extend_basisVec, readPath, extend_fsmul, ih hp.2, smul_zero, neg_zero, sub_self]

lemma detector_bad (w : CyclicWord h) (hn : ¬w.Positive) (t) : detector t w = 0 := by
  cases w with
  | w x p =>
    have hp : readPath t p = 0 := by
      by_contra h; exact hn (path_plus _ _ h)
    rw [detector, hp, smul_zero]

lemma dv_zero (w : CyclicWord h) : verticalDiff w = 0 := by
  cases w with
  | w x p =>
    rw [verticalDiff]
    -- Grid d is zero.
    have hd {a b} (x : ((gradedAlgebra h).delta.G a b)) :
        ((gradedAlgebra h).delta.G a b).d x = 0 := rfl
    rw [hd, Algebra.Graded.KoszulDuality.extend_zero, smul_zero]

lemma unitCoeff_face (x : (gradedAlgebra h).A a b) (y : (gradedAlgebra h).A b c) (p : Path A c a)
    (hxy : 0 < (gradedAlgebra h).q x + (gradedAlgebra h).q y) (t) :
    (⨍ₘ u ← comp x y, detector t (.w u p)) = 0 := by
  rw [← extend_const_zero (comp x y)]
  apply extend_congr; intro u hu
  have : 0 < q u := by rw [qcomp _ _ _ hu]; exact hxy
  rw [detector, unitCoeff_zero u this, zero_smul]

lemma detector_left (z : CyclicWord h) (hz : z.Positive) (t) :
    Algebra.Graded.KoszulDuality.extend (Hochschild.left z) (detector t) = 0 := by
  cases z with
  | w x p =>
    cases p with
    | nil => rw [left_nil,extend_zero]
    | cons y p =>
      rw [left_cons, extend_extend]
      simp only [extend_basisVec]
      exact unitCoeff_face x y p (add_pos_of_nonneg_of_pos ((gradedAlgebra h).nonneg x) hz.1) _

lemma detector_right (z : CyclicWord h) (hz : z.Positive) (t) :
    Algebra.Graded.KoszulDuality.extend (Hochschild.right z) (detector t) = 0 := by
  cases z with
  | w x p =>
    induction p using Path.casesSnoc with
    | nil => rw [right_nil,extend_zero]
    | snoc p y =>
      obtain ⟨_, hy⟩ := (Path.positive_snoc p y).mp hz
      rw [right_snoc, extend_neg, extend_smul, extend_extend]
      simp only [extend_basisVec]
      have e := unitCoeff_face y x p (add_pos_of_pos_of_nonneg hy ((gradedAlgebra h).nonneg x)) t

      change -(p.sign • (⨍ₘ u ← comp y x, detector t (.w u p))) = 0
      rw [e, smul_zero, neg_zero]

lemma detector_d (z : CyclicWord h) (t) : Algebra.Graded.KoszulDuality.extend (d z) (detector t) = 0 := by
  by_cases hz : z.Positive
  · rw [d, extend_add, extend_add, extend_add, dv_zero, extend_zero,
      detector_left _ hz, detector_right _ hz, add_zero, add_zero, zero_add]
    cases z with
    | w x p =>
      rw [innerDiff, extend_extend]
      simp only [extend_basisVec, detector, extend_fsmul, path_μ p hz, smul_zero]
  · rw [← extend_const_zero (d z)]; exact extend_congr (fun u hu => detector_bad _ (degenerate_d z hz u hu) _)

open OAI.Algebra.Graded.KoszulDuality.Path

/-! Explicit leading term and cyclic length-three word. Scale Y by two rather than T by its
inverse. -/

def unitDotWord : CyclicWord h := .w (identityWord (a := through)) (.cons (dot true) .nil)

def doubleDotCycle : Coefficients (CyclicWord h) := ⌜unitDotWord⌝ + ⌜unitDotWord⌝

def dotLast (b : Bool) : CyclicWord h :=
  .w identityWord (.cons backward (.cons forward (.cons (dot b) .nil)))

def dotMiddle (b : Bool) : CyclicWord h :=
  .w identityWord (.cons forward (.cons (dot b) (.cons backward .nil)))

def dotFirst (b : Bool) : CyclicWord h :=
  .w identityWord (.cons (dot b) (.cons backward (.cons forward .nil)))

def cyclicSum (b : Bool) : Coefficients (CyclicWord h) := ⌜dotLast b⌝ + ⌜dotMiddle b⌝ + ⌜dotFirst b⌝

def saddleDifference : Coefficients (CyclicWord h) := cyclicSum false - cyclicSum true

lemma doubleDotCycle_degree : (bar (gradedAlgebra h).delta).IsHomogeneous (-1, 2) doubleDotCycle :=
  SupportedOn.add (SupportedOn.basisVec rfl) (SupportedOn.basisVec rfl)

lemma cyclicSum_at (b) : (bar (gradedAlgebra h).delta).IsHomogeneous (-3, 4) (cyclicSum b) :=
  SupportedOn.add (SupportedOn.add (SupportedOn.basisVec rfl) (SupportedOn.basisVec rfl))
    (SupportedOn.basisVec rfl)

lemma saddleDifference_degree :
    (bar (gradedAlgebra h).delta).IsHomogeneous (-3, 4) saddleDifference :=
  SupportedOn.sub (cyclicSum_at _) (cyclicSum_at _)

lemma doubleDotCycle_closed : Algebra.Graded.KoszulDuality.extend doubleDotCycle d = 0 := by
  simp [doubleDotCycle, unitDotWord, d, dv_zero, innerDiff, μ, Hochschild.left, Hochschild.right,
    rear, tail, SaddleBasis.left, SaddleBasis.right]

def insertDot (r : Bool) : CyclicWord h → Coefficients (CyclicWord h) := cyclicInsertDot («A»:=gradedAlgebra h) (markedDot r)

lemma boundary_saddleDifference (r : Bool) :
    Algebra.Graded.KoszulDuality.extend saddleDifference d = Algebra.Graded.KoszulDuality.extend doubleDotCycle (SaddleBasis.insertDot r) := by
  simp [saddleDifference, cyclicSum, dotLast, dotMiddle, dotFirst, doubleDotCycle, unitDotWord, d,
      dv_zero, innerDiff, μ, Hochschild.left, Hochschild.right, rear, tail,
    comp, SaddleBasis.insertDot, cyclicInsertDot, MeridianTrace.CupCap.insertDot, markedDot]
  abel

lemma detector_ne_zero (r : Bool) :
    extend (extend saddleDifference (SaddleBasis.insertDot r)) (detector [true, false, true,
          false]) ≠ 0 := by
  simp [saddleDifference, cyclicSum, dotLast, dotMiddle, dotFirst, SaddleBasis.insertDot,
      cyclicInsertDot, MeridianTrace.CupCap.insertDot, markedDot, detector, readPath, read,
      unitCoeff]
  cases r <;> norm_num

lemma massey_nonboundary (r : Bool) : HasNonzeroSecondaryClass («A»:=A) (markedDot r) := by
  refine ⟨doubleDotCycle, saddleDifference, doubleDotCycle_degree, doubleDotCycle_closed,
      saddleDifference_degree, boundary_saddleDifference r, fun l e => ?_⟩
  apply detector_ne_zero r
  change Algebra.Graded.KoszulDuality.extend saddleDifference (SaddleBasis.insertDot r) = Algebra.Graded.KoszulDuality.extend l d at e
  rw [e, extend_extend]
  simp [detector_d]

end SaddleBasis

lemma detects_massey_class : SaddleBasis.DetectsClass := by
  intro h r
  let := h
  exact SaddleBasis.massey_nonboundary r

end Jet.ThroughPair.SaddleAlgebra

end

end OAI.Geometry.ExoticSphere
