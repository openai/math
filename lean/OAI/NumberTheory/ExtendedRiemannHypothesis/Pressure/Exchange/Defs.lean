module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Press
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Local

/-!
# Local comparison and paired rows

We need pressure comparison only up to o(1), uniformly over admissible
pairs of prices. This file also states the paired-rows cancellation law
(`PairedLaw`). Paired rows are used in the two-sided product rule of the
certificate argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R]

/-- Add rows `u,v` (indexed by false and true respectively) at pairs
`A,B`, and a tap of `u` at `J`. We'll also multiply the weight by
a pairing phase: see `LocalData.pairedWeight`. -/
def Bose.paired (T : Bose R L X) (A J B : Pair) : Bose R L (X ⊕ Bool) :=
  (T.addRows (fun i => cond i B A)).addTap J (Signal.var (.inr false))

namespace LocalData

open Filter

variable {K : Type} [Field K] {p : ℕ}

/-- Comparison of the left side (thermal pricing) with the right
side (cold pricing), up to an error o(1) as t → ∞ uniformly in
admissible prices. -/
def Rel (D : LocalData R K p) (f g : Pricing R K → ℝ → EReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    ∀ P H, D.Admissible t P H → f P t ≤ g H t + ε

/-- Pressure comparison on an individual system and weight. -/
def Balanced [Finite X] [Finite L] (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X) : Prop :=
  D.Rel (fun P t => T.press P t w) (fun H t => T.press H t w)

/-- Pair with weight e(-uv). -/
def pairedWeight [Finite X] [CharZero K] (D : LocalData R K p)
    (w : BoseWeight K L X) : BoseWeight K L (X ⊕ Bool) :=
  BoseWeight.rename Sum.inl w *
    D.phase 0 (-Signal.var (.inr false) * Signal.var (.inr true))

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

/-- Cancellation law for paired rows. The needed specialization of ERH
"Paired rows", stated directly in the direction needed for pressure
comparison: an auxiliary pair may be adjoined during such comparisons.
-/
class PairedLaw : Prop where
  cancel {R K L X : Type} [CommRing R] [Field K] [CharZero K]
    [Finite X] [Finite L] {p : ℕ} [Fact p.Prime]
    {D : LocalData R K p} {T : Bose R L X} {w : BoseWeight K L X}
    {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b) :
    D.Balanced (T.paired A J B) (D.pairedWeight w) → D.Balanced T w

namespace Rel

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} {D : LocalData R K p}
  {f g f' g' : Pricing R K → ℝ → EReal}

lemma of_le (h : ∀ t P H, D.Admissible t P H → f P t ≤ g H t) : D.Rel f g :=
  fun _ he => Filter.Eventually.of_forall fun t P H ha =>
    (h t P H ha).trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr he.le))

lemma mono (h : D.Rel f g)
    (hl : ∀ t P H, D.Admissible t P H → f' P t ≤ f P t)
    (hr : ∀ t P H, D.Admissible t P H → g H t ≤ g' H t) :
    D.Rel f' g' := by
  intro ε he
  filter_upwards [h ε he] with t ht P H ha
  exact (hl t P H ha).trans ((ht P H ha).trans (add_le_add_left (hr t P H ha) _))

lemma sub (h : D.Rel f g) (d : ℝ → ℝ) :
    D.Rel (fun P t => f P t - d t) (fun H t => g H t - d t) := by
  intro ε he
  filter_upwards [h ε he] with t ht P H ha
  simp only [sub_eq_add_neg]
  rw [add_right_comm]
  exact add_le_add_left (ht P H ha) _

end Rel
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
