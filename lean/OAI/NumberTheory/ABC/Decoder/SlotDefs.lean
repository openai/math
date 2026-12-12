module

public import OAI.NumberTheory.ABC.Decoder.GroupDefs
public import OAI.NumberTheory.ABC.Witt.Weight

/-!
# Coordinates and weights on the normal-form space

See Section 6. A slot specifies a Witt-vector coordinate on an upper
triangular entry, limited by that entry's step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

variable {s : ℕ}

/-- Coordinate of normal-form space. -/
@[ext] structure Slot (s : ℕ) where
  root : Root s
  idx : Fin s
  lt : idx.val < root.step
  deriving DecidableEq

instance : Fintype (Slot s) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Slot on the central entry. -/
def Slot.central [NeZero s] (j : Fin s) : Slot s :=
  ⟨Root.top s, j, by simp [Root.step, Root.top]⟩

/-- Weight used to measure orders of jets. -/
def smallWt (p : ℕ) (v : Slot s) : ℝ :=
  (p : ℝ)^v.idx.val

/-- Weight used to measure degrees. -/
def carnot (p : ℕ) (v : Slot s) : ℝ :=
  v.root.step * smallWt p v

/-- Monomial basis of the space dual to the decoder's ambient space. -/
abbrev Ambient (p s q : ℕ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (s:ℝ)^2 * q * (p:ℝ)^(s-1)}

/-- Indices for low jets and monomial test functionals. -/
abbrev Aperture (p s q : ℕ) (a : ℝ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}

end OAI.NumberTheory.ABC.Decoder
