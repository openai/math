module

public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.Defect
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Score tails and adaptive clipping
-/

@[expose] public section
noncomputable section

/-!
## Bound on square tails

An elementary substitute for an L⁴ moment estimate, convenient when we need control
on UI (uniform square-integrability) to transport along approximately compatible
linear relations.
-/

namespace OAI.NumberTheory.Langlands.Score2

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- L² norm bound and tail bound via clipping. -/
def Thin (f : Score2 L) (A : ℝ) : Prop :=
  dist f 0 ≤ A ∧ ∀ t : ℝ, 0 < t → dist f ((f ⊓ constant t) ⊔ constant (-t)) ≤ A ^ 2 / t

/-- Best tail bound constant, or zero if no finite bound exists. -/
def thickness (f : Score2 L) : ℝ :=
  sInf {A | f.Thin A}

end OAI.NumberTheory.Langlands.Score2

/-!
## Carrying a scored flag along a linear relation

Intended for small defect and thin tails. Adaptive clipping radius balanced to
make the worst-case tail bound comparable with the defect fee.
-/

namespace OAI.NumberTheory.Langlands.RelA

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y : C}

def carryRadius (R : RelA X Y) (f : Score2 (Sb X)) : ℝ :=
  f.thickness / (R.defect (len C)).sqrt.sqrt

/-- Carry a scored flag to another object; choose with cuts given by pushing
levels, clipped at the adaptive radius (no clipping at all if defect zero). -/
def carry (R : RelA X Y) (f : Score2 (Sb X)) : Score2 (Sb Y) := by
  letI : Nonempty (Score2 (Sb Y)) := ⟨0⟩
  exact Classical.epsilon fun g => ∀ t, g.ge t =
    if R.defect (len C) = 0 then R.push (f.ge t)
    else if t ≤ -R.carryRadius f then ⊤
    else if t ≤ R.carryRadius f then R.push (f.ge t)
    else ⊥

end OAI.NumberTheory.Langlands.RelA
