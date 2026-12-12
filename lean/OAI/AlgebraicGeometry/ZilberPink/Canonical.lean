module

public import OAI.AlgebraicGeometry.ZilberPink.Pink

/-!
# Canonical model (over the algebraic numbers)
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink
open AG OAI.NumberTheory.Transcendence.Groups

/-- Canonical model requirements of Pink (1990), Definition 11.5,
taken only over the algebraic numbers. In particular we dispense
also with specifying particular models of the finite source spaces
in the torus clause. -/
structure Canonical (s : System) (E : Datum) where
  form (L : E.Level) : QForm (s.S E L)
  hecke (K L : E.Level) (r : E.P.af) (h : ∀ k ∈ K.val, r⁻¹ * k * r ∈ L.val) :
    letI := form K
    letI := form L
    QMorph (s.hecke E K L r h)
  torus (D : Datum) (f : D.Hom E) (K : D.Level) (L : E.Level)
      (h : ∀ k ∈ K.val, f.φ.af k ∈ L.val) :
    IsTorus D.P.sub → f.Emb →
      ∃ _form : QForm (s.S D K),
        letI := form L
        QMorph (s.map f K L h)

/-- As in `IsMixed`, with the canonical model requirement. -/
def IsCanonical (S : Type) [Var S] [QForm S] (special : Set S → Prop) : Prop :=
  ∃ (s : System) (D : Datum) (C : Canonical s D) (K : D.Level) (ι : S → s.S D K),
    letI := C.form K
    Imm ι ∧ QMorph ι ∧ ZC (Set.range ι) ∧ ZO (Set.range ι) ∧
    ∀ Z, special Z ↔ s.Special D K (ι '' Z)

end OAI.AlgebraicGeometry.ZilberPink.Pink
