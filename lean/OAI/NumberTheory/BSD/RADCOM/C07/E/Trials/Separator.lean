module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Decode
public import OAI.NumberTheory.BSD.RADCOM.C07.E.KernelDefs
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Phase

/-!
# Separator via trial costs

Conditions in terms of a trial cell on the phase RF slot, with phase
possibly relabelled by a rotation.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Quaternion

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Trials

variable {W : Coh} {P : GoodSet} {G : QGroup}

structure Cell.Realizes (c : Cell W.G) (F : PhaseRF W P G) (B : Box)
    (label : Zraw → Z G) (turn : Zraw → ℍ) : Prop where
  good : c.Good
  box : c.box = B
  host : c.host = W.η.ob (F.fam.S B B.mass)
  clock {A : Box} (ha : A ≤ B) :
    c.clk A = (W.η.arr (F.fam.res B A B.mass)).ker
  measurable_label : Measurable label
  measurable_turn : Measurable turn
  turn_label : ∀ᵐ s ∂c.law, (label s.1).t = s.1.1 ∧
    ((label s.1).g : ℍ) = turn s.1 * s.1.2 ∧ ‖turn s.1‖ = 1
  proj {E : Set (Z G)} (he : MeasurableSet E) :
    F.proj B B.mass E = c.proj (label ⁻¹' E)
  integral {E : Set ℍ} (he : MeasurableSet E) :
    W.Integral (F.fam.S B B.mass) (F.fam.S B B.mass) (c.proj (turn ⁻¹' E))

def Width.Sized (w : Width) (B : Box) (M : ℝ) : Prop :=
  (w.a : ℝ) ∈ Icc (100 * M * B.h) (101 * M * B.h) ∧
    (w.c : ℝ) ∈ Icc (100 * M * B.nuLo * B.h) (101 * M * B.nuLo * B.h)

/-- Cost bound for each trial at some threshold in the prescribed range. -/
def Cell.Cheap (c : Cell W.G) (F : PhaseRF W P G) (B : Box) (M K : ℝ) : Prop :=
  ∀ n, (c.w n).Sized B M →
    ∃ e ∈ Icc (M * B.nuLo * B.h) (2 * M * B.nuLo * B.h), ∀ i s,
      F.cutCost (F.fam.S B B.mass) (c.win ⟨n, e, 2 * B.nuLo⟩ i s) ≤
        ↑(K * B.nuLo * B.h^2 : ℝ)

/-- Trial supply hypothesis for separator. -/
def Supply (F : PhaseRF W P G) : Prop :=
  ∀ M : ℝ, 10 ≤ M → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 0.54 →
    ∃ K : ℝ, ∀ B : Box, B.ell = ℓ → 0 < B.h →
      ∃ c : Cell W.G, ∃ label turn, c.Realizes F B label turn ∧ c.Cheap F B M K

class SeparatorThm : Prop where
  separates {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} {F : PhaseRF W P G} :
    F.Valid → Supply F → F.Separates

end OAI.NumberTheory.BSD.RADCOM.Trials
