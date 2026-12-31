module

public import OAI.NumberTheory.Langlands.ArchBlock
public import OAI.NumberTheory.Langlands.LocalChar.ArchBase

/-!
# Expansion in characters for the archimedean gamma factor
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchBlock

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Expanding a block in lines for gamma factors / generic principal series. `plane` yields a
pair: the character with parameter s+k/2 and weight k+1 (mod 2), then the radial character
with parameter s−k/2. -/
def lines : ArchBlock → List (LocalChar K)
  | real e s => [.arch K e.val s]
  | plane k s => [.arch K (k.val + 1) (s + k.val / 2), .normPow K (s - k.val / 2)]
  | complex m s => [.arch K m s]

@[simp] theorem length_lines (b : ArchBlock) : (b.lines K).length = b.dim := by
  cases b <;> rfl

end OAI.NumberTheory.Langlands.ArchBlock
