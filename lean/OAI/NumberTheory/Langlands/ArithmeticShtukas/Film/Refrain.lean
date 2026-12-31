module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
public import OAI.NumberTheory.Langlands.Jensen.MarkW

/-!
# Marking the disk interpolation

The family of all interpolated cuts moves in Jensen comparisons jointly
with other moving inputs, even at a harmonic width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Film

open CategoryTheory.Langlands

open Cyc Jensen

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime]

/-- On open set U of interpolation, all cuts move. -/
def Refrain (f : Film p S F) (U : Set (BLine (K p))) (g : Rack.Gens (FB.system C) (K p)) : Prop :=
  ∀ {V}, V ⊆ U → IsOpen V → ∀ {d}, Height V d →
    ∀ {X} (x : S.pred X), MarkW V g (fun z => f.cut z (d z) x)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
