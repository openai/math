module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TT

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist

open P2 SharedCat
variable {I P S L : Type*}
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [AddCommGroup L] [PartialOrder L]

def legCut (i : I) (p : Cut L) : Cut (LegTwist I P S L) :=
  ⟨oneLeg i p.val, map_nonneg _ p.property⟩

@[simp] theorem coe_legCut (i : I) (p : Cut L) :
    (legCut (P := P) (S := S) i p).val = oneLeg i p.val := rfl

/-- Ordinary pin or (if `b`) leg mark. -/
inductive Mark (b : Bool) (i : I) : Cut (LegTwist I P S L) → Prop where
  | pin (p : Cut P) : Mark b i (pinCut i p)
  | leg (p : Cut L) (h : b) : Mark b i (legCut i p)

/-- Oriented edge cut. -/
inductive Edge (E : Cut S → Prop) (i j : I) : Cut (LegTwist I P S L) → Prop where
  | seam (s : Cut S) (h : E s) : Edge E i j (edgeCut i j s)

theorem Mark.mono {a b : Bool} {i : I} {p : Cut (LegTwist I P S L)}
    (h : Mark a i p) (hab : a ≤ b) : Mark b i p := by
  cases h with
  | pin _ => exact .pin _
  | leg _ h => exact .leg _ (by subst a; exact Bool.le_iff_imp.mp hab rfl)

theorem Edge.mono {E E' : Cut S → Prop} {i j : I} {p : Cut (LegTwist I P S L)}
    (h : Edge E i j p) (sub : E ≤ E') : Edge E' i j p :=
  let .seam _ h := h; .seam _ (sub _ h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist
