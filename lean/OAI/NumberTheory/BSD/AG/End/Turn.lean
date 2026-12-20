module
public import OAI.NumberTheory.BSD.AG.Curve.Defs
public import OAI.NumberTheory.BSD.AuxCurve

public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.Curve

set_option autoImplicit false

variable {R S : LR} {A : Type} [CommRing A] {D : Space}

local notation "M" => auxCurve

/-- Weighted-coordinate specification that `q` is the rotation of `p` by `u`. -/
structure IsTurn (u : R) (p q : Curve M R) : Prop where
  unit : IsUnit (Z M p) → Z M q = Z M p ∧ X M q = -X M p ∧ Y M q = u * Y M p
  nonunit : ¬ IsUnit (Z M p) → Z M q = u * Z M p ∧ X M q = X M p ∧ Y M q = Y M p

/-- Data of a pointwise additive operation behaving naturally over a varying root. -/
structure Turning where
  op : (R : LR) → R → Curve M R →+ Curve M R
  plot {A : Type} [CommRing A] {p : Family (Curve M) A} (u : A)
      (hu : ∀ (R : LR) (i : A →+* R), (i u)^2 = -1)
      (hp : (Curve M).plot p) :
      (Curve M).plot (fun R i => op R (i u) (p R i))

instance : Nonempty Turning :=
  ⟨{ op := fun _ _ => 0
     plot := fun _ _ _ => AddSpace.plot_zero }⟩

@[expose] def Turning.Valid (t : Turning) : Prop :=
  ∀ {R : LR} {u : R}, u^2 = -1 → ∀ p, IsTurn u p (t.op R u p)

private def turning : Turning := Classical.epsilon Turning.Valid

/-- Gaussian rotation, for use with a root `u` of `u² = -1`. -/
def turn (R : LR) (u : R) : Curve M R →+ Curve M R := turning.op R u

theorem isTurn_of_exists (h : ∃ t : Turning, t.Valid)
    {u : R} (hu : u^2 = -1) (p : Curve M R) : IsTurn u p (turn R u p) :=
  (show turning.Valid from Classical.epsilon_spec h) hu p

theorem plot_turn {p : Family (Curve M) A} (u : A) (hu : u^2 = -1)
    (hp : (Curve M).plot p) :
    (Curve M).plot (fun R i => turn R (i u) (p R i)) :=
  turning.plot u (fun _ i => by rw [← map_pow, hu, map_neg, map_one]) hp

theorem through_turn {u : R} (hu : u^2 = -1) (p : Curve M R) (f : R →+* S) :
    (Curve M).through (turn R u p) S f = turn S (f u) ((Curve M).through p S f) := by
  have h : (Curve M).through (turn R u p) =
      fun T i => turn T (i u) ((Curve M).through p T i) :=
    ((Curve M).through_point _).unique
      ⟨Space.plot_through .., Space.through_id ..⟩ ⟨plot_turn u hu (Space.plot_through ..), by simp⟩
  rw [h]

private theorem root_eval {u : O D} (hu : u^2 = -1) (x : D R) : (u.val x)^2 = -1 :=
  congrArg (fun v : O D => v.val x) hu

private def rotGood (u : O D) (hu : u^2 = -1) : Hom D (Curve M) →+ Hom D (Curve M) where
  toFun f :=
    { app := fun {R} x => turn R (u.val x) (f x)
      plot := by
        intro A _ x hx
        obtain ⟨v, hv⟩ := u.reg hx
        simp only [hv]
        exact turning.plot v (fun R i => by rw [← hv]; exact root_eval hu _) (f.plot hx) }
  map_zero' := Hom.ext _ _ (fun {R} x => map_zero (turn R (u.val x)))
  map_add' f g := Hom.ext _ _ (fun {R} x => map_add (turn R (u.val x)) (f x) (g x))

open scoped Classical in
/-- Gaussian rotation acting on maps. Zero if `u` isn't a root. -/
def rot (u : O D) : Hom D (Curve M) →+ Hom D (Curve M) :=
  if hu : u^2 = -1 then rotGood u hu else 0

theorem rot_apply {u : O D} (hu : u^2 = -1) (f : Hom D (Curve M)) (x : D R) :
    rot u f x = turn R (u.val x) (f x) := by
  rw [rot, dite_eq_left hu]
  rfl

theorem rot_of_not {u : O D} (hu : u^2 ≠ -1) : rot u = 0 := by rw [rot, dite_eq_right hu]

theorem rot_comp {D' : Space} {u : O D} (hu : u^2 = -1) (f : Hom D (Curve M))
    (g : Hom D' D) :
    (rot u f).comp g = rot (g.reg u) (f.comp g) := by
  have hv : (g.reg u)^2 = -1 := by rw [← map_pow, hu, map_neg, map_one]
  refine Hom.ext _ _ fun x => ?_
  rw [Hom.comp_apply, rot_apply hu, rot_apply hv]
  rfl

/-- Specification and relations for Gaussian rotation. -/
class TurnAPI : Prop where
  isTurn {R : LR} {u : R} (hu : u^2 = -1) (p : Curve M R) : IsTurn u p (turn R u p)
  turn_turn {R : LR} {u : R} (hu : u^2 = -1) (p : Curve M R) :
    turn R u (turn R u p) = -p
  turn_neg_root {R : LR} {u : R} (hu : u^2 = -1) (p : Curve M R) :
    turn R (-u) p = -turn R u p

export TurnAPI (isTurn turn_turn turn_neg_root)

variable [TurnAPI]

theorem rot_rot {u : O D} (hu : u^2 = -1) (f : Hom D (Curve M)) :
    rot u (rot u f) = -f := by
  refine Hom.ext _ _ fun x => ?_
  rw [rot_apply hu, rot_apply hu]
  exact turn_turn (root_eval hu x) _

theorem rot_neg_root {u : O D} (hu : u^2 = -1) (f : Hom D (Curve M)) :
    rot (-u) f = -rot u f := by
  have hneg : (-u)^2 = -1 := by rw [neg_sq, hu]
  refine Hom.ext _ _ fun x => ?_
  rw [Hom.neg_apply, rot_apply hneg, rot_apply hu]
  exact turn_neg_root (root_eval hu x) _

end OAI.NumberTheory.BSD.AG.Curve
