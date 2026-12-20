module

public import OAI.NumberTheory.HeckeWeil.AR.Arith

/-!
# Transport of HN minimizers on arithmetic registers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR.Arith
variable {P : Type*} {ν : P → ℝ} (A B : Arith ν)

/-- Minimizer for a generic reference and one local reference in V. -/
def hnRef (V : Finset P) (f z : A.X) : A.X :=
  hn (aug ν A.R A.h V (fun v => A.R v z) f)

/-- Reference transport agrees on minimizers. -/
def MapsHN (G : A.X → B.X) : Prop :=
  ∀ V f z, G (A.hnRef V f z) = B.hnRef V (G f) (G z)

end OAI.NumberTheory.HeckeWeil.AR.Arith
