module
public import OAI.NumberTheory.HeckeWeil.G.Stage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.G.Stage
open AR

variable {P : Type} {ν : P → ℝ}
variable (S : Stage ν) {A B : S.F}

/-- Reference family, without validity conditions. -/
abbrev Ref (A : S.F) := (v : P) → S.Y v A

/-- Valid (finitely supported and bounded) references. -/
structure Valid (z : S.Ref A) : Prop where
  finite : Set.Finite {v | z v ≠ 0}
  cap (v) : Capped (z v)

/-- Total volume. -/
def vol (z : S.Ref A) : ℝ :=
  ∑ᶠ v, ν v * len (z v)

/-- Local term in degree. -/
def prize (z : S.Ref A) (x : S.X A) : ℝ :=
  ∑ᶠ v, ν v * charge (S.R v) x (z v)

def val (z : S.Ref A) (x : S.X A) : ℝ :=
  S.prize z x - (S.h x).untopD 0

end OAI.NumberTheory.HeckeWeil.G.Stage
