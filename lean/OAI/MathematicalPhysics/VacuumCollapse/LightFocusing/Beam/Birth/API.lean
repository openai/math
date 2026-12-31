module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Braid
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Forecast
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ConstraintFolio
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionEval
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionBundles

/-!
# Statistical birth of the vacuum data

Interface with the evolution and reduction modules.

`Seedable` packages the input properties asked of a shot of
initial fields for the statistical slab. `BirthAPI` asks for exact
data such that **any** matching evolution launch (of the type
specified in `Braid`) is seedable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open SmoothBranching.Constraint SmoothBranching.Micro SmoothBranching.DeckStat.Rh SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf Filter
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

section
variable [Freq] {Y : Mfd 3} [Pack Y]

open Reduction

/-- The positive-branch launch is exactly the expected polarization lift. -/
def Braid.Matches {L H : Type} [Fintype L] [Fintype H]
    (a : Auxiliary Y) (D : Set Y) (s : Braid I L H) : Prop :=
  ∀ (x : V 3) ⦃η : V 3⦄, η ≠ 0 → ∀ v,
    s.front (a.folio D) x η v = song (a.m (tx 0 x)) true (a.ξ x η) v

def Near (f : Folio Y) (d : Hy Pair) : Prop :=
  ∀ x : Hy (V 3), ‖(d x).1 - (f.base x).1‖ ≺ₛ 1

structure Born (S : Session) (a : Auxiliary Y) (D : Set Y) (d : Toss → Hy Pair) : Prop where
  good : ∀ᶠ w in S.hp, Near (a.folio D) (d w) ∧ Ev (Sheet (a.folio D) (d w))
  seedable {L H : Type} [Fintype L] [Fintype H] {s : Braid I L H} {q : Spect I} :
    s.Tame → s.Matches a D →
    Forecast (a.bundle State) (qsum (a.q Freq.N) 0) q →
    Seedable S q (fun w => s.launch (a.folio D) (d w))
end

class BirthAPI : Prop where
  birth [Freq] [Later] (S : Session) {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)
    {D : Set Y} (hD : IsOpen D) (hf : a.fuel ⊆ D) :
    ∃ d, Born S a D d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth
