module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Project.Layout
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Project.Layout.Build

/-! Packaging a tuned system for Jump. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

open _root_.CategoryTheory CategoryTheory Limits BSD Common.Hodge SharedCat P3 Jump

variable {p : Nat.Primes} {C : Type 1} [SmallCategory C] [Abelian C]
  [Length C] [Length.Complete C] {M : Type} {L : Levels}
  {W : Windows p (len : C → ℝ) L} {τ : Tuning} {S : Stack (Cp p) M W}

theorem Project.Layout.fits (B : Project.Layout τ S) (i) : B.Fits i := by
  exact B.fits_proof i

/-- With standard markers available, a tuned stack gives a `Jump.Window`
with the given modules, tails and operators. -/
def Tuned.window (h : Tuned τ S) (κ : Marker → M) (hinj : Function.Injective κ)
    (hw : ∀ m, S.width (κ m) = (m.width : ℝ)) (i : L.Index) : Window p C :=
  let B : Project.Layout τ S := ⟨h, κ, hinj, hw⟩
  B.openWith i (B.fits i)

theorem Tuned.companion (h : Tuned τ S) (κ : Marker → M) (hinj : Function.Injective κ)
    (hw : ∀ m, S.width (κ m) = (m.width : ℝ)) (i : L.Index) :
    Nonempty ((h.window κ hinj hw i).Companion i.m) :=
  Project.Layout.companion ..

end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
