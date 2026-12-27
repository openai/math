module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Normal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Germ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim.PurityLocal

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim

open Sing Function Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {C : Scene X} {E : Scene Y} {i : Y → X} {c : ℕ}

/-- Purity with supports: there is a unique degree `2c` class normalized
by all probes, and multiplication by it induces a bijection from
cohomology on germs to cohomology with supports. -/
theorem purity_support (h : E.ClosedCodim C i c) :
    ∃ z : BettiIn (range i) ℤ,
      (∀ z', z' = z ↔
        (BettiIn (range i) ℤ).Deg (2*(c:ℤ)) z' ∧
        ∀ {Z : Type} [TopologicalSpace Z] {D : Scene Z}
          {q : Z → X} {x : Z} {y : Y} (t : h.Probe D q x y),
          (kPullIn t.hol.continuous t.sub ℤ).H z' = D.orientation.point x (1:ℤ)) ∧
      ∀ (M : Type) [AddCommGroup M],
        Bijective (fun a =>
          (gActWith (range i) (AddMonoidHom.smul.flip : M →+ ℤ →+ M)).H a z) := by
  exact h.purity_support_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim
