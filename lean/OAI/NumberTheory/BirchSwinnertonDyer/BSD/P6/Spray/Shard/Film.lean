module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Veil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment.Whorl

/-!
# The finite-level geometric moment test

Data for the residue calculation, independent of arithmetic
cohomology.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Plate

namespace BSD.P6.Spray

open BSD.Common Filter _root_.Topology Topology
open scoped BSD.Common.Analytic

open Esis Polar Edge Garden

attribute [local instance] kiteFact

open Sing
open scoped unitInterval

namespace Shard

variable {p : Nat.Primes} {s : Stair p} {d₀ : Smoother s}
variable (r : Shard d₀)

variable (j t : ℕ) (b : ℚ →+* ℂ)

/-- The loop reading for a single degree-one bracket.
Here `w` is the high-level lift determining the chart, `f`
the universal-cover coordinates of the elliptic loop with increments
`a`. -/
def LoopRead (i : Fin t) (β : Betti ((r.veil j t).space.pt b) (ZMod (p.val ^ j))) : Prop :=
  ∀ M (z : ℂ), 0 < z.im →
  ∀ w (hw : redTile (s.base j) w = display M (r.P 0)),
  ∀ f : I → Fin t → Row ℝ, Continuous f →
  ∀ a : Fin t → Row ℤ, (∀ i, f 1 i = f 0 i + rowCast ℝ (a i)) →
  ∀ γ : I → (r.veil j t).space.pt b,
    (∀ u, γ u = r.veilPt j b M z (fun i => proj (f u i)) _ (r.mark_high j M w hw)) →
    ∀ (hc : Continuous γ) (cc : (Ch _).Cycle (edge hc)),
    bEval _ _ β ((Ch _).cl _ cc) = box (redTile (s.power j) w) (tile _ (a i))

/-- The finite-level geometric moment is a transfer with prescribed
bracket readings. -/
def Film (d : Betti ((vine (s.D 0) t).space.pt b) (ZMod (p.val ^ j))) : Prop :=
  ∃ β : Fin t → Betti ((r.veil j t).space.pt b) (ZMod (p.val ^ j)),
    (∀ i, (Betti _ _).Deg 1 (β i)) ∧
    (∀ i, r.LoopRead j t b i (β i)) ∧
    d = Moment.castCup ((r.drape_cover j t).top b)
      ((r.velvet j t).hom.continuous_app b) ((QP.gmMark b).winding ℤ) β

end Shard

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
