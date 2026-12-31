module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tandem.Go
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.There
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Court
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Crossing.ThresholdDispatch

/-!
# Square across an edge of paired legs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {W' : Type} {q : Fuel}
variable {H : Gov g W L} {d : District g W I}
    {H' : Gov g W' L} {e : District g W' J}

namespace Tandem

variable {R : (I → g.clock.Color) → (J → g.clock.Color) → Prop}
    {n : ℕ} {x y z : Tandem g U V}
    {i k : H.Pad U} {j l : H'.Pad V} {t : Tempo U} {t' : Tempo V}

variable [Serre.Available.{0}] {D : Depot L} {b : U.Branch V}
    {s : Shift (H.years I) b (H'.years J)} {r : Face → ℝ}

open _root_.CategoryTheory

namespace Pact

variable (p : Pact D q d e n R s r) (u : t.roll b ≤ t')
    (a : Leg d e n R t t' x i j) (c : Leg d e n R t t' y k l)

variable [Theme.GrowLaw] [CableKit]
include p u a c

lemma edge (le : x.src ≤ y.src) (le' : x.tgt ≤ y.tgt) :
    Square D d e n s x y i j k l := by
  have ht := p.src.pair a.left.pal c.left.pal le
  have ht' := p.tgt.pair a.right.pal c.right.pal le'
  have cy := p.cross c.mated
  have move := cy.enter ht ht' p.law (c.ramp b) c.right.apt (c.roll u)
  have cm := cy.minor ht ht'
  have ha : OnRamp b ⊤ ⊤ (H.bureau.patch d y.src.toRamp) x.shape y.shape i :=
    ⟨p.src.expand a.left.pal.eligible c.left.pal.eligible le a.left.apt, (a.ramp b).time⟩
  have hc : OnRamp b ⊤ ⊤ (H.bureau.patch d y.src.toRamp) x.shape y.shape k :=
    ⟨c.left.lower_apt le.sub, (c.ramp b).time⟩
  have eq := (cm.channel p.law.toBasicLaw).src ha hc (a.left.sync c.left).le
    (c.right.lower_apt le'.sub) (c.roll u)
  have ti : i.tempo.roll b ≤ l.tempo := (a.roll u).trans (a.right.sync c.right).le
  -- Use a common boarding, first in the small patch, then extending to the bigger.
  have dx := p.delivers u a
  have dy := cm.delivers ha (c.right.lower_apt le'.sub) ti
  have X := a.right.toAt
  have Y := c.right.toAt
  have z := dx.board
  have Z : H'.At e n x.tgt (i.roll b (s.board _ i)) := ⟨X.pal, z.fits (a.ramp b)⟩
  have z' : s.Boarded (H'.bureau.patch e y.tgt.toRamp) i _ :=
    ⟨(p.tgt.expand X.pal.eligible Y.pal.eligible le' Z.apt).works, z.links⟩
  -- Through the target corner: Z → X → Y vs Z → Y.
  have corner := p.tgt.through_comp Z X Y (a.roll u) (a.right.sync c.right).le
  rw [p.tgt.through_inc Z X le_rfl (a.roll u), p.tgt.inc_walk X,
     p.tgt.through_inc Z Y le' ti] at corner
  unfold Square
  rw [p.src.journey_inc a.left c.left le]
  unfold Gov.inc go
  rw [Category.assoc, move, ← Category.assoc, eq, dx.eq p.law z, Category.assoc, corner,
    dy.eq p.law z', Category.assoc]

end Pact
end Tandem
end OAI.NumberTheory.Langlands.ArithmeticShtukas
