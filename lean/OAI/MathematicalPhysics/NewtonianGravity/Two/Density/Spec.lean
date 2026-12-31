module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Outcomes
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.LinearSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.HoloSpec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

open Loss.Hol Pair Filter
open scoped Topology FrameCache

variable (S : Station) (σs : ℕ → ℝ)

/-- Collinear holonomy input. The transports extend to available spatial families. -/
structure Holonomy (P : Dock) : Prop where
  dock : IsDock P
  rich : Rich P
  lifts : ∀ f : Passage, P.valid f 0 →
    ∃ g : Shape, Available S σs g ∧
      ∀ᶠ z in 𝓝 0, g (1, z) = (shift (f z).2, lin (f z).2, lin (f z).2)

/-- Pair of rotations as an affine element. -/
def rotations (θ : Pair) : Frm :=
  (0, rot θ.1, rot θ.2)

/-- Two arms with a middle rotation power. -/
def repeatTurn (A B : Shape) (θ : ℝ → Pair) (m : ℕ) : Shape :=
  fun z => ((A z).after (rotations ((m : ℝ) • θ z.1))).after (B z)

/-- Euler turn input. No need to specify the individual factors as special affine;
we only ask for availability of the products. -/
structure Turns (A B : Shape) (θ : ℝ → Pair) : Prop where
  smoothA : A.Smooth
  smoothB : B.Smooth
  phases : Turn.Phases θ
  avail : ∀ m, Available S σs (repeatTurn A B θ m)

structure Input : Prop where
  good : S.Good
  small : SmallSpin σs
  hol : ∃ P, Holonomy S σs P
  turns : ∃ A B θ, Turns S σs A B θ

structure Output : Prop where
  twist : TwistInput S σs
  frames (R : ℝ) : 0 < R → ∀ᶠ n in atTop,
    Frame.Qual (S.setup (σs n) R) R ∧ Frame.Macro (S.setup (σs n) R) R
  saddle : ∀ᶠ R in atTop, ∀ᶠ n in atTop, Saddle (S.setup (σs n) R)

/-- The density argument. -/
def Spec : Prop :=
  ∀ {S σs}, Input S σs → Output S σs

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density
