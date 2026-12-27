module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Lift


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P3.Selvage
open P2 SharedCat Track
open scoped Cut RootOrder
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} [Fintype I] [LinearOrder I] {p : Nat.Primes}
variable {A : Type*} [Category* A] [Abelian A]

/-- Inertia and slot tests on `Y` via the approximants' event parts `E`. -/
structure Liftable (b : ℝ)
    (E : ∀ {n}, PhaseBlock p n → Sh (Option I) (Root I) A)
    (Y : Sh I (Fine p I) A) : Prop where
  inertia : Inertia 0 0 (RΓ Y)
  exact_at {ps ps'} (h : List.Forall₂ (Lifts b) ps ps') {j : ℤ}
    (z : ∀ᶠ k in mesh, ∀ B D, ((KSlot (RΓ (E B)) (ps'.map (· k B))).obj D).ExactAt j)
    (d) : ((KSlot (RΓ Y) ps).obj d).ExactAt j
  guard {ps ps'} (h : List.Forall₂ (Lifts b) ps ps') {g G} (hg : Lifts b g G)
    (z : ∀ᶠ k in mesh, ∀ B, IsGuard (RΓ (E B)) (ps'.map (· k B)) (G k B)) :
    IsGuard (RΓ Y) ps g

end BSD.P3.Selvage

end OAI.NumberTheory.BirchSwinnertonDyer
