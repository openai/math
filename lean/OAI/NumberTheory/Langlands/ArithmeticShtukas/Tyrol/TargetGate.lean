module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Office
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.YawTransfer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.LoginTransfer

/-!
# Target gates

Payment comparisons with fixed targets.
This is to support measurement comparison on speed change
(cf. P5 wedge:mesh). We want to compare through a composite
movement, even through turns and height changes, using paid
motion before collapse.

As with `Gate`, we want compatibility of paid and bare movements at login.
Here test in a complete target `V` reached by a leg from the paid side.
Login followed by that leg prescribes images for the bare generators in
the target. We want a priced realization (running map realizing this prescription)
to transfer by composing with the bare movement, for the leg composed with
the paid movement.

See `TargetLaws.backward` for a backward principle.
Given a target gate with invertible movements,
we want another gate on the inverses.
We ask for forward bare movement given on generators by a graph map,
with resolution at login along this restriction.
To match generators at a suffix leg, we'll match them on restriction
then extend by the resolution.

We also ask for shifting compatibility (`YawTransfer`); this will give
backing of marks. For a strict movement with boxed generators,
we can use span resolution to earn both transfers in reverse.

Through a composite movement we can use both compatibilities end-to-end.
This gives a means to compare wages without collecting the intermediate
wages separately. We can compare salaries by signatures using the whole
paid motion; and check out through it too, using a target obtained by
deferring from the final paid venue.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Wall
open _root_.CategoryTheory

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ}

/-- Transfer criterion (scale one), specifying both movements. -/
structure Booth.TargetGate (X Y : Booth Q)
    (f : X.bare.C ⟶ Y.bare.C) (g : X.paid.C ⟶ Y.paid.C) : Prop where
  bare : X.bare.Passport Y.bare (.id _) 1 f
  paid : X.paid.Passport Y.paid (.id _) 1 g
  yaw : X.YawTransfer Y g
  transfer {V : Venue (orthant σ)} {u : Y.paid.C ⟶ V.C} {k : Y.bare.C ⟶ V.C} :
    V.Staffed →
    (∀ ⦃z⦄, z ∈ (orthant σ).tube → Seal.Mode.direct.Complete (V.P.price z)) →
    Y.paid.Leg V (orthant σ) Q.dir.old (.id _) u 1 →
    Y.scene.At .direct V.P.price (Y.seed.post u.h) 1 k →
    X.scene.At .direct V.P.price (X.seed.post (g ≫ u).h) 1 (f ≫ k)

/-- Criterion on an arrow: it lifts through discounts to a target gate. -/
def Stall.TargetSpoke {A B : Venue (orthant σ)}
    (X : Stall Q A) (Y : Stall Q B) (h : A.C ⟶ B.C) : Prop :=
  ∃ f g, X.TargetGate Y.toBooth f g ∧ X.discount ≫ h = f ≫ Y.discount

/-- Construction and use of target gates along a journey. -/
structure TargetLaws (Q : Counter S σ) (n : ℕ) : Prop where
  forward {X Y : Booth Q} {f g} :
    X.Valid n → Y.Valid n →
    X.bare.Passport Y.bare (.id _) 1 f →
    X.paid.Passport Y.paid (.id _) 1 g →
    (∀ {V : Venue (orthant σ)} {u : Y.paid.C ⟶ V.C} {k : Y.bare.C ⟶ V.C},
      ((Y.scene.gen .direct).post k.h ≅ Y.seed.post u.h) →
      Nonempty ((X.scene.gen .direct).post (f ≫ k).h ≅ X.seed.post (g ≫ u).h)) →
    X.YawTransfer Y g →
    X.TargetGate Y f g
  backward {X Y : Booth Q} {f : X.bare.C ⟶ Y.bare.C}
      {g : X.paid.C ⟶ Y.paid.C} [IsIso f] [IsIso g] :
    X.Valid n → Y.Valid n → X.TargetGate Y f g → Y.YawTransfer X (inv g) →
    (∃ i, Nonempty ((X.scene.gen .direct).post f.h ≅ (Y.scene.gen .direct).pre i) ∧
      Y.seed.Resolves i) →
    Y.TargetGate X (inv f) (inv g)
  comp {A B C : Venue (orthant σ)} {X : Stall Q A} {Y : Stall Q B} {Z : Stall Q C}
      {h k} :
    X.Certified n → Y.Certified n → Z.Certified n →
    X.TargetSpoke Y h → Y.TargetSpoke Z k → X.TargetSpoke Z (h ≫ k)
  collect {A B : Venue (orthant σ)} {X : Stall Q A} {Y : Stall Q B} {s h} :
    X.Certified n → Y.Certified n → Q.dir.Eligible s →
    X.TargetSpoke Y h → h.collect 1 (Y.wage s) = X.wage s

class TargetKit : Prop where
  laws [OfficeLaw] [BookLaw] [Price.InitialAPI] [SealLaw]
      [CanvasLaw] [CastLaw] [Chord.PlayLaw]
      {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
      (Q : Counter S σ) (n : ℕ) : TargetLaws Q n

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
