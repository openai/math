module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.ApproxDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Full
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Synth
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Rational
import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Upgrade

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U

public theorem spec (ha : Symp.EquivApprox) : Spec := by
  have t := Transmit.transmission
  exact Focus.focus t Fold.fold (Stage.staggered t (Drive.drive t) (Synth.synth ha))

open Filter Fold
open scoped ContDiff Topology

/-- Lemma U and the corollary on accumulation. -/
public structure FullConclusion : Prop where
  gates : FullSpec Rational.pairs
  /-- See `Fold.finite`, `Fold.touch` for existence (the arc through
  the certified fold) and contact. -/
  accumulation {z : ℝ → Aug} : FoldArc z → ∀ᶠ m in 𝓝 8,
    ∀ (G : GateTest 2) (k : ℕ) (ε : ℝ), 0 < ε →
      (m, (z m).2.2) ∈ closure (interior {p : Plane | Realized G k k ε p.1 p.2})

/-- Any parameter selection set dense near a fold midpoint may be used. -/
private theorem selection (ha : Symp.EquivApprox) {D : Slide} (h : D.Good)
    {S : Set Plane} (hS : closure S ∈ 𝓝 (Midpoint D)) :
    FullSpec S := by
  have t := Transmit.transmission
  have st := Stage.staggered t (Drive.drive t) (Synth.synth ha)
  exact upgrade (Focus.weak t st (rationalApprox ha) h hS)

/-- Therefore for each gate test, the midpoint is in the closure of the
*interior* of the parameter set realizing the test; otherwise we could
use the complement for selection. Hence likewise at limits of midpoints. -/
private theorem limits (ha : Symp.EquivApprox) {z : Plane}
    (hz : z ∈ closure (Midpoint '' {D | D.Good}))
    (G : GateTest 2) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    z ∈ closure (interior {p : Plane | Realized G k k ε p.1 p.2}) := by
  let R := {p : Plane | Realized G k k ε p.1 p.2}
  refine closure_minimal ?_ isClosed_closure hz
  rintro _ ⟨D, h, rfl⟩
  rw [mem_closure_iff_frequently]
  intro hn
  have hS : closure Rᶜ ∈ 𝓝 (Midpoint D) := by rw [closure_compl]; exact hn
  obtain ⟨p, hp, hreal⟩ := selection ha h hS G k ε hε
  exact hp hreal

public theorem complete (ha : Symp.EquivApprox) : FullConclusion where
  gates := by
    obtain ⟨D, h⟩ := Fold.fold
    have hd : Dense Rational.pairs := Rat.denseRange_cast.prodMap Rat.denseRange_cast
    exact selection ha h (by rw [hd.closure_eq]; exact univ_mem)
  accumulation h := (Fold.accum h).mono fun _ hm => limits ha hm

end OAI.MathematicalPhysics.NewtonianGravity.Two.U
