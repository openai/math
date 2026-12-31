module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Depth
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TracksSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.MatchSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.WingsSpec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

open Two Final Filter Topology

/-- Sending/receiving projection of crossed coordinates. -/
def pick {d : ℕ} (b : Bool) (x : PC d) : Rn d :=
  Lab.pick (!b) x

variable {d : ℕ}

/-- Unscaled coordinates (u,X) on a wing, from the crossed wide and narrow
positions. -/
def unscaled (b : Bool) (z : Loc d) (X : PC d) : Loc d :=
  (z.1, pick b z.2, pick b X)

/-- Reached cut point. -/
def tip (P : Plant d) (b : Bool) (l : Option (SyncBranch d)) (a : Atom d)
    (i : ℕ) (z : Loc d) (X : PC d) : Loc d :=
  Wing.extended P b l a i (Wing.units P i (unscaled b z X))

structure Matched (k : Knobs) (M : ℕ) (P : Plant d) (i : ℕ → ℕ)
    (l : Bool → Option (SyncBranch d)) (u : PC d)
    (a : Bool → Atom d) (X : PC d) (m : ℕ → Compact.Middle d)
    (v : ℕ → Loc d → PC d) : Prop where
  middle : Compact.Middle.Long k (k.lo 30700) M (a false).dst (a true).src m
  patch (b) : Wing.Patch P b (l b) (a b) (unscaled b (P.p, u) X)
  tends : Tendsto (Function.uncurry v) (atTop ×ˢ 𝓝 (P.p, u)) (𝓝 X)
  est : AEst atTop (fun _ => (P.p, u)) 1 v 1
  predict : ∃ r > 0, Lab.Parallel (fun _ => Metric.closedBall (P.p, u) r) v
  through : ∀ᶠ j in atTop ×ˢ 𝓝 (P.p, u),
    let t b := tip P b (l b) (a b) (i j.1) j.2 (v j.1 j.2)
    t false ∈ (m j.1).dom ∧
    (m j.1).iso.eval (t false) = t true

/-- Measurement moves. -/
def Spec : Prop :=
  ∀ (d : ℕ), d = 2 ∨ d = 3 → ∀ᶠ k in hierarchy,
    ∀ (M : ℕ) (P : Plant d) {h N D : ℕ}, 1 ≤ h →
      P.p ∈ interior P.patch → 0 < P.radix → Monotone P.p.mass →
      ∀ {K ε}, Match.Rich P K ε → Wing.Estimates P h N D →
      ∀ {i}, Lab.DepthLaw P k i →
      ∀ (l : Bool → Option (SyncBranch d)) (u : PC d),
        (∀ b, l b ∈ Wing.choices P b) →
        (∀ b, Wing.wide P (l b) (pick b u)) →
        ∃ a X m v, Matched k M P i l u a X m v

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
