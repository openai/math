module

public import OAI.NumberTheory.Langlands.ED.Width

/-!
# Blocks of widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Width

variable {d e K : Type} [CommRing K] [StarRing K]

/-- Principal subwidth. -/
def corner (W : Width d K) (f : e → d) : Width e K :=
  ⟨_, W.hermitian.submatrix f⟩

/-- Mixed block with `xᴴ y` in upper-right and `yᴴ x` in lower-left. -/
def offBlock (x : d → K) (y : e → K) : Width (d ⊕ e) K :=
  sq (Sum.elim x y) - (sq x).sum (sq y)

end OAI.NumberTheory.Langlands.ED.Width
