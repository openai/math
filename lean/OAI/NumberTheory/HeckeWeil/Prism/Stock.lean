module

public import OAI.NumberTheory.HeckeWeil.Prism.Trace
public import OAI.NumberTheory.HeckeWeil.Prism.Motion

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Filter

variable {K R S A : Type} [Field K]

/-- Feature with rows (vector values). -/
abbrev Packet (K R : Type) := Feature Site (R → K)

/-- Strictly positive probability mass function (finite). -/
structure Gibbs (m : R → ℝ) : Prop where
  pos : ∀ i, 0 < m i
  total : ∑ᶠ i, m i = 1

/-- Uniform row law on nonempty finite type. -/
def fair (R : Type) : R → ℝ := fun _ => (Nat.card R : ℝ)⁻¹

namespace Feature

/-- Cloud radius bound. -/
def Short (F : Feat A) (r : ℝ) : Prop := ∀ a ∈ F.v.supp, ‖a‖ ≤ r

open scoped Classical in
/-- Decay condition on scores. -/
def Rapid [Zero A] (F : Feat A) : Prop :=
  ∀ t : ℝ, 0 < t → Summable fun x =>
    if F.val x = 0 then 0 else Real.exp (t * F.s x)

variable (F : Packet K R)

/-- Columns span. -/
def Spans : Prop :=
  Submodule.span K (Set.range F.val) = ⊤

/-- Eligibility for hub volume pricing. -/
structure Stock (T : Tariff K) : Prop where
  rapid : F.Rapid
  spans : F.Spans
  bound : ∃ c, ∀ x i, T.abv (F.val x i) ≤ c

/-- Integral entries. -/
def Integral (T : Tariff K) : Prop := ∀ x i, T.abv (F.val x i) ≤ 1

/-- Read row charge additively. -/
def Ink (w : R → ℝ) : Prop :=
  ∃ s, F.v.Score s ∧ ∀ x i, F.val x i ≠ 0 → s x = w i

/-- Left multiply. -/
@[reducible] def left [Fintype R] (M : Matrix S R K) : Packet K S :=
  F.map M.mulVec

/-- Read rows by map. -/
@[reducible] def rows (f : S → R) : Packet K S :=
  F.map fun v => v ∘ f

/-- Tensor on independent registers. -/
@[reducible] def tensor (G : Packet K S) : Packet K (R × S) :=
  F.both G fun v w i => v i.1 * w i.2

/-- Tensor on family. -/
@[reducible] def tenPi {I : Type} [Fintype I] {X : I → Type} (G : ∀ i, Packet K (X i)) :
    Packet K (∀ i, X i) :=
  (Feature.pi G).map fun v x => ∏ i, v i (x i)

variable {T : Tariff K}

/-- Raw hub fee with row scores. -/
def fee (P : Price Site T) (J : ℝ) (w : R → ℝ) : ℝ :=
  (F.run P (podium K J w)).toReal

/-- Gibbs-normalized hub fee. -/
def normFee (P : Price Site T) (m : R → ℝ) (J : ℝ) : ℝ :=
  F.fee P J fun i => J * Real.log (m i)

/-- Gibbs-normalized volume. -/
def book (P : Price Site T) (m : R → ℝ) : ℝ :=
  limUnder atTop (F.normFee P m)

end Feature

end OAI.NumberTheory.HeckeWeil.Prism
