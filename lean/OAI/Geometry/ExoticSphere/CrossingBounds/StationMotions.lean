import OAI.Geometry.ExoticSphere.CrossingBounds.CrossingProfile
import OAI.Geometry.Skein.WeightedTangle.TwistSystem

/-!
The station and bridge motions interpolate between consecutive placements in the two height modes.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CrossingBounds
open Manifold.Gluing Set Function Skein.PhasedTangle Skein.FramedFamily Skein.WeightedTangle

variable (X : Labels)

abbrev erasePhaseIf : Bool → {M : Manifold.Collars.CollaredPiece 2} → Site M → Site M
  | false => fun s => s
  | true => Site.forgetWeights

namespace StationMotions

variable (b : Bool)
  {M N : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
    [Finite I]
  {s : Site M} {t : ∀ i, Site (L i)} {u : Site N}
  {P : Topology.Prism}

def z : RegularTangle s → RegularTangle (erasePhaseIf b s) :=
  match b with
  | false => id
  | true => RegularTangle.forgetWeights

def op : RegularOp t s → RegularOp (fun i => erasePhaseIf b (t i)) (erasePhaseIf b s) :=
  match b with
  | false => id
  | true => RegularOp.forgetWeights

lemma smoothFamily {a : P → RegularOp t s} (h : RegularOpPlot a) :
    RegularOpPlot (fun p => op b (a p)) := by
  cases b
  · exact h
  · exact h.forgetWeights

lemma filled (a : RegularOp t s) (x : ∀ i, RegularTangle (t i)) :
    (op b a).filled (fun i => z b (x i)) = z b (a.filled x) := by
  cases b
  · rfl
  · apply (RegularOp.filled_weightZero _ _ a.pack a.nondegenerateInputs _).trans
    rw [a.pack_act x]
    rfl

def mark : RegularTangle s → ClosedTerm X True (erasePhaseIf b s) :=
  fun x => ClosedTerm.of X (z b x)

def chord (a : RegularOp t s) : Term X True (fun i => erasePhaseIf b (t i)) (erasePhaseIf b s) :=
  .pure X (op b a)

lemma endpoint_eq (a : RegularOp t s) (i : I) :
    (chord X b a).placements i = a.placements i := by cases b <;> rfl

lemma plug (a : RegularOp t s) (x : ∀ i, RegularTangle (t i)) :
    (chord X b a).plug (fun i => mark X b (x i)) =
      mark X b (a.filled x) :=
  (Term.plug_of (op b a) (fun i => z b (x i))).trans (congrArg (ClosedTerm.of X) (filled b a x))

variable {a : Topology.Prism.interval → RegularOp (fun _ : Unit => u) s} (h : RegularOpPlot a)

def air :
    MovingContext X True (fun _ => erasePhaseIf b u) (fun _ => erasePhaseIf b s)
      (0 : Topology.Prism.interval) 1 :=
  .reg 0 1 (.pure X (smoothFamily b h))

lemma air_lo : (air X b h).lo = chord X b (a 0) := rfl

lemma air_hi : (air X b h).hi = chord X b (a 1) := rfl

lemma fill (A : RegularOp (fun _ : Unit => u) s) (x : RegularTangle u) :
    Context.fill (chord X b A) (mark X b x) =
      mark X b (A.filled (fun _ => x)) := plug X b A _

lemma eq {x y : RegularTangle s} (k : x.toColoredTangle = y.toColoredTangle) :
    mark X b x = mark X b y := by cases x; cases y; cases k; rfl

end StationMotions

variable {M : AnnularWords.Models} {m : ℕ} [EvenSize m]
variable (b : Bool)

def inputLabel (i : Fin m) := StationMotions.mark X b (before i)

def outputLabel (i : Fin m) := StationMotions.mark X b (after i)

namespace Station

variable {i : Fin m} (s : Station M i)

abbrev air := StationMotions.air X b s.smoothFamily

def source := Context.fill (s.air X b).lo (inputLabel X b i)

def target := Context.fill (s.air X b).hi (outputLabel X b i)

lemma source_eq :
    s.source X b = StationMotions.mark X b ((s.op 0).filled (fun _ => before i)) :=
  StationMotions.fill X b (s.op 0) (before i)

end Station

namespace Transition

variable {i : Fin m} {s : Station M i} {r : Station M (successor i)}
    (a : Transition s r)

abbrev left := StationMotions.air X b a.left_smoothFamily

abbrev right := StationMotions.air X b a.right_smoothFamily

abbrev pair := StationMotions.chord X b a.centerOp

lemma twoSlotProfile_eq :
    (a.pair X b).binaryFunctor (outputLabel X b i) (inputLabel X b (successor i)) =
      StationMotions.mark X b (a.centerOp.filled (adjoiningLabels i)) := by
  refine Eq.trans ?_ (StationMotions.plug X b a.centerOp (adjoiningLabels i))
  unfold Term.binaryFunctor
  apply congrArg (a.pair X b).plug
  funext j
  cases j <;> rfl

lemma left_lo : (a.left X b).lo = (s.air X b).hi := by
  rw [left, Station.air, StationMotions.air_lo, StationMotions.air_hi]
  apply Context.test (outputLabel X b i) (outputLabel X b i)
  · rw [StationMotions.endpoint_eq, StationMotions.endpoint_eq]; exact a.left_start
  · rw [outputLabel, StationMotions.fill, StationMotions.fill]
    apply StationMotions.eq
    rw [a.clear_left, s.clear_finish, Profile.segment_zero]

lemma right_hi : (a.right X b).hi = (r.air X b).lo := by
  rw [right, Station.air, StationMotions.air_hi, StationMotions.air_lo]
  apply Context.test (inputLabel X b (successor i)) (inputLabel X b (successor i))
  · rw [StationMotions.endpoint_eq, StationMotions.endpoint_eq]; exact a.right_finish
  · rw [inputLabel, StationMotions.fill, StationMotions.fill]
    apply StationMotions.eq
    rw [a.clear_right, r.clear_start, Profile.segment_one, linkWithLoop_carry]

lemma left_hi :
    (a.left X b).hi = (a.pair X b).low (inputLabel X b (successor i)) := by
  rw [left, StationMotions.air_hi]
  apply Context.test (outputLabel X b i) (outputLabel X b i)
  · rw [Term.low, Term.partialSubstitution_placements, pair, StationMotions.endpoint_eq,
        StationMotions.endpoint_eq]
    exact a.left_center
  · rw [Term.fill_low, a.twoSlotProfile_eq, outputLabel, StationMotions.fill]
    apply StationMotions.eq
    rw [a.clear_left, a.clear, Profile.segment_one]

lemma right_lo :
    (a.right X b).lo = (a.pair X b).high (outputLabel X b i) := by
  rw [right, StationMotions.air_lo]
  apply Context.test (inputLabel X b (successor i)) (inputLabel X b (successor i))
  · rw [Term.high, Term.partialSubstitution_placements, pair, StationMotions.endpoint_eq,
        StationMotions.endpoint_eq]
    exact a.right_center
  · rw [Term.fill_high, a.twoSlotProfile_eq, inputLabel, StationMotions.fill]
    apply StationMotions.eq
    rw [a.clear_right, a.clear, Profile.segment_zero]

def leftTrail := (a.left X b).fill (.const _ _ (outputLabel X b i))

def rightTrail := (a.right X b).fill (.const _ _ (inputLabel X b (successor i)))

def jointObject := (a.pair X b).binaryFunctor (outputLabel X b i) (inputLabel X b (successor i))

lemma leftTrail_lo : (a.leftTrail X b).lo = s.target X b := by
  change Context.fill (a.left X b).lo (outputLabel X b i) = _
  rw [a.left_lo]; rfl

lemma leftTrail_hi : (a.leftTrail X b).hi = a.jointObject X b := by
  change Context.fill (a.left X b).hi (outputLabel X b i) = _
  rw [a.left_hi, Term.fill_low]; rfl

lemma rightTrail_lo : (a.rightTrail X b).lo = a.jointObject X b := by
  change Context.fill (a.right X b).lo (inputLabel X b (successor i)) = _
  rw [a.right_lo, Term.fill_high]; rfl

lemma rightTrail_hi : (a.rightTrail X b).hi = r.source X b := by
  change Context.fill (a.right X b).hi (inputLabel X b (successor i)) = _
  rw [a.right_hi]; rfl

end Transition

variable {X} {C : Interpretation X} {W : FunctorialAction C} (D : Transport W True)
    {i : Fin m}

namespace Station
variable (s : Station M i)

def pushCrossing (u : Arrow C (erasePhaseIf b (CrossingBounds.site i))) := D.carry (s.air X b) u

end Station

namespace Transition
variable {s : Station M i} {r : Station M (successor i)}
    (a : Transition s r)

def span := D.transportId (a.rightTrail X b) * D.transportId (a.leftTrail X b)

lemma right_route :
    (D.transportId (a.rightTrail X b)).Route (a.jointObject X b) (r.source X b) := by
  rw [← a.rightTrail_lo, ← a.rightTrail_hi]
  exact D.route_transportId _

lemma left_route : (D.transportId (a.leftTrail X b)).Route (s.target X b) (a.jointObject X b) := by
  rw [← a.leftTrail_lo, ← a.leftTrail_hi]
  exact D.route_transportId _

lemma span_route : (a.span b D).Route (s.target X b) (r.source X b) :=
  (a.right_route b D).mul (a.left_route b D)

end Transition

end CrossingBounds

end

end OAI.Geometry.ExoticSphere
