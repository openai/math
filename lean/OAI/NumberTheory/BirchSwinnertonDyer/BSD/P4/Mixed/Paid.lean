module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Rod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Paid sequences in the model

Exactness of a rod on sheaves, in valid backgrounds, precisely the
condition in the model's `ExactWorks` but for the sequence in question,
not quantifying over designations (nor requiring that our sequence be
designated).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
open P2 Log _root_.CategoryTheory CategoryTheory

variable {α I : Type} {R : Realization} [R.World]

abbrev arrow (x : I) (t : ℝ) (a b : UW) (f : a.coeff ⟶ b.coeff) :
    WOp (a.focus x t) (b.focus x t) :=
  (WAtom.coeff _ _ f.matrix).op

abbrev path (x : I) (t : α → ℝ) (w : α → Wrd I)
    (a b : UW) (f : a.coeff ⟶ b.coeff) :=
  fun i => (arrow x (t i) a b f).right (w i)

namespace Rod

variable {a b c : UW} (s : Rod a b c)

/-- Catalog pays the sequence. For the words to which we apply this
(letters), validity ensures light budget and linear control of cuts. -/
structure PaidOn {M : ModelPlan} (C : Catalog R M ⊤) : Prop where
  left : M.Accepts a
  middle : M.Accepts b
  right : M.Accepts c
  exact {α I : Type} [Finite I] [LinearOrder I] {k : Budget α}
      {B : α → AxBlock ℝ I} (x : I) (t : α → ℝ) (w : α → Wrd I)
      (ha : M.Valid k B (fun i => a.focus x (t i) * w i))
      (hb : M.Valid k B (fun i => b.focus x (t i) * w i))
      (hc : M.Valid k B (fun i => c.focus x (t i) * w i)) :
    IsSES ((C.station k B).evalX 0 (path x t w a b s.i)).nat
      ((C.station k B).evalX 0 (path x t w b c s.p)).nat

abbrev Paid (M : Model R) := s.PaidOn M.catalog

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Rod
