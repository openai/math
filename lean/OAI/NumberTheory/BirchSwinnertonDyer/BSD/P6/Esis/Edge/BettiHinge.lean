module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Tilt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic

/-!
# Operators on Betti cohomology
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open CategoryTheory BSD.Common BSD.Plate
open scoped BSD.Common.Analytic Real
open Sing

/-- Betti pullback. -/
abbrev qPull {X Y : QP ℚ} (f : X ⟶ Y) :
    (Betti (Y.pt here) ℚ).Hom (Betti (X.pt here) ℚ) :=
  bPull (f.pt here).hom.continuous _

lemma qPull_comp {X Y Z : QP ℚ} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    qPull (f ≫ g) x = qPull f (qPull g x) :=
  (bPull_bPull (f.pt here).hom.continuous (g.pt here).hom.continuous x).symm

/-- Detect and lift conditions on Betti cohomology. -/
abbrev BettiHinge {U X : QP ℚ} (i : U ⟶ X) {G : Type} [Group G] [Fintype G] (χ : G →* ℤˣ)
    (p : G → (X ⟶ X)) (q : G → (U ⟶ U)) : Prop :=
  Hinge (qPull i) (fun x => tilt χ (fun g => qPull (p g) x))
    (fun y => tilt χ (fun g => qPull (q g) y))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
