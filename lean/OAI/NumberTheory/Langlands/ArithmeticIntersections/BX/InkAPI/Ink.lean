module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PrivateEdition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Theater

/-! # Fixed literal diagrams in a BX edition pool

Input as in Meters.Theater, now fixing the existential archive.
Output a gathering pool publishing full editions with that archive. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

open Arith Mixed Reel

class InkAPI : Prop where
  pool [HaveSun] {C : GField → ℝ} {B : Base} [B.Valid] {κ T u}
      (ec : B.R.EC κ) {b : Archive B} (hb : b.Valid)
      (w : ∀ E, Initial E →
        ∃ (A : Base) (_ : A.Regular) (_ : Full A.R)
            (m : Map B.R A.R) (h : B.Preserves A m)
            (a : Archive A) (P : Roll A T C u (.wide E)),
          m.Strong ∧ Trimmed A.R ∧ A.R.SizeLE κ ∧
          a.Valid ∧ Archive.Across h b a ∧ P.Valid a.marking E) :
    ∃ P : Pool B, P.Gathers ∧ (∃ m ∈ P, Marking.Joint m) ∧
      ∀ m ∈ P, ∃ D : Edition B T C u,
        D.Valid ∧ (∀ o, (D.ordinary o).Plus) ∧ D.archive = b ∧ editionMark D = m

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

