module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Bare.PadGap
public import OAI.NumberTheory.Langlands.Row.FBLMSCellOps

/-!
# Adding one right spectator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare

open CategoryTheory.Langlands

open scoped Ac
open LForm

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  {P Q : FG C} {L : LForm P} {M : LForm Q}

/-- The y family is the x family after adding a spectator and reframing. -/
def Pads {Ω : Type} (x : Ω → Cell L) (y : Ω → Cell M) : Prop :=
  ∃ (D : FG C) (Z : LForm D) (e : IsoA (P ⊗ₒ D) Q),
    len (FG C) D = 1 ∧
    CForm.reframe e (Cell.tensor (0 : Cell L) (0 : Cell Z)).val = (0 : Cell M).val ∧
    ∀ i, CForm.reframe e (Cell.tensor (x i) (0 : Cell Z)).val = (y i).val

theorem pads_of_rows [LMS.CompletionTheory.{0}] {Ω : Type} {A B Z : Row (FB C)}
    {x : Ω → FB.system C A} {y : Ω → FB.system C B}
    (e : (A * Z).Iso B) (hd : Z.dim = 1)
    (he : ∀ i, (FB.system C).act e ((FB.system C).mul (x i) 0) = y i) :
    Pads (fun i => A.asCell (x i)) (fun i => B.asCell (y i)) := by
  refine ⟨_, LForm.base Z.obj, (gen C).iso e.toIsoA, ?_, ?_, ?_⟩
  · rw [len_gen]
    exact hd
  · rw [← A.asCell_zero, ← B.asCell_zero, ← Z.asCell_zero, Cell.val_tensor,
        ← Row.val_asCell_mul, ← Row.val_asCell_act]
    simp
  · intro i
    rw [← Z.asCell_zero, Cell.val_tensor, ← Row.val_asCell_mul, ← Row.val_asCell_act, he]

theorem Pads.along {Ω Ω' : Type} {x : Ω → Cell L} {y : Ω → Cell M}
    (h : Pads x y) (f : Ω' → Ω) : Pads (fun i => x (f i)) (fun i => y (f i)) := by
  obtain ⟨_,Z,e,u,b,t⟩ := h
  exact ⟨_,Z,e,u,b,fun i => t (f i)⟩

theorem Pads.nonneg [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]
    {Ω : Type} {x : Ω → Cell L} {y : Ω → Cell M}
    (h : Pads x y) (i : Ω) : 0 ≤ x i ↔ 0 ≤ y i := by
  obtain ⟨_,Z,e,u,b,t⟩ := h
  rw [← gap_eq_zero, ← gap_eq_zero, ← gap_pad u _ _ (0 : Cell Z),
    EBT.Cell.gap_eq, EBT.Cell.gap_eq, ← t, ← b, CForm.egap_reframe]

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
