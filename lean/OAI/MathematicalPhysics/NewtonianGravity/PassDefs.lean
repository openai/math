module

public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.JacobiDefs
public import OAI.MathematicalPhysics.NewtonianGravity.RegDefs

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {ι : Type} {d : ℕ} [Fintype ι]

/-- One ordering of each label pair, for indexing the regularizing atlas. -/
abbrev LabelPair (ι : Type) [Fintype ι] :=
  {p : ι × ι // Fintype.equivFin ι p.1 < Fintype.equivFin ι p.2}

namespace LabelPair

variable (p : LabelPair ι)

def left : ι := p.val.1
def right : ι := p.val.2

lemma ne : p.left ≠ p.right :=
  fun h => p.property.ne (congrArg (Fintype.equivFin ι) h)

def mode : Mode ι := Mode.pair p.left p.right p.ne

end LabelPair

namespace Mass

variable (m : Mass ι)

/-- System for regularizing isolated binary collisions. -/
def reg (d : ℕ) : RegSys (LabelPair ι) d (Phase ι d) where
  proj p := p.mode.readPair m
  inj p := p.mode.writePair m
  k p := m p.left * m p.right * Real.sqrt (p.mode.red m)
  dom := Set.univ
  h0 z := m.K z.2
  pois := (Symp.ofPairing m.pairing).inverse

/-- Regularized passage between ordinary states in signed physical time. -/
def Pass (t : ℝ) (x y : Phase ι d) : Prop :=
  (m.reg d).PassOrd x y t

end Mass
end OAI.MathematicalPhysics.NewtonianGravity
