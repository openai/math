module
public import OAI.NumberTheory.HeckeWeil.G.Testable
public import OAI.NumberTheory.HeckeWeil.AR.Present

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rig

open HeckeWeil.AR HeckeWeil.G

/-- Put a point in any one slot of a power, tensoring with origins
in all other slots (including the unit). -/
inductive InPow {F : Frame} {X : Web F} {A : F} (x : X A) :
    ∀ (n : ℕ), X (powReg A n) → Prop
  | here {n} : InPow x (n+1) (x ⊗ᵍ (0 : X (powReg A n)))
  | there {n} {y} : InPow x n y → InPow x (n+1) ((0 : X A) ⊗ᵍ y)

variable {P : Type} {ν : P → ℝ}

/-- Candidate rival on the cuts *of one register only*.
The values off of indicators don't matter. It lies between zero and
the stage height. Submodularity is required after subtracting
any charges with bounded references at finitely many places.
No semicontinuity hypothesis. -/
structure Rival (S : Stage ν) {A : S.F} (q : S.X A → WithTop ℝ) : Prop where
  nonneg {x} (hx : IsInd x) : 0 ≤ q x
  le {x} (hx : IsInd x) : q x ≤ S.h x
  aug_submod (s : Finset P) (z : ∀ v, S.Y v A) (hz : ∀ v, Capped (z v))
      {x y : S.X A} (hx : IsInd x) (hy : IsInd y) :
    let f := fun w => q w + ↑(-∑ v ∈ s, ν v * charge (S.R v) w (z v) : ℝ)
    f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y

/-- Rigidity criterion. If there are rivals on powers of `A` tensored by
a spectator, giving price at most `b` on cylinders of a cut in `A`, then
the stage price of that cut is also at most `b`.

In particular, if there is one rival per register, never increasing
under cylinder, they agree with the stage height on all cuts. The
pointwise statement lets one vary how `A` is to be realized, e.g. as a
bare register or as an array. -/
class API : Prop where
  rigid {P : Type} {ν : P → ℝ} (S : Stage ν) (hw : Witnessed S.tests S.h)
    {A : S.F} {x : S.X A} (hx : IsInd x) (b : WithTop ℝ)
    (h : ∀ n (B : S.F), 0 < n →
      ∃ q : S.X (powReg A n ▣ B) → WithTop ℝ,
        Rival S q ∧ ∀ y, InPow x n y → q (y ⊗ᵍ (0 : S.X B)) ≤ b) :
    S.h x ≤ b

end OAI.NumberTheory.BSD.C02.Rig
