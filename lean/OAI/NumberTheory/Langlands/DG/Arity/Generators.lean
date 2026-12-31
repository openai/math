module

public import OAI.NumberTheory.Langlands.DG.Arity.Preserve
public import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {I : Type}


variable {C : DGCat} [Stable C]

/-- Right orthogonality. -/
def Orth (X Y : C.Obj) : Prop :=
  ∀ n, Subsingleton (X ⟶ C.triCat.shift Y n)

theorem orth_left (X Y : C.Obj) :
    Orth X Y ↔ ∀ n, Subsingleton (C.triCat.shift X n ⟶ Y) := by
  let e n := ((DGCat.Shift.sourceTri C X Y n).symm.trans
    (DGCat.Shift.targetTri C X Y n)).toEquiv
  constructor
  · intro h n
    rw [← neg_neg n, (e (-n)).subsingleton_congr]
    exact h _
  · intro h n
    rw [← (e n).subsingleton_congr]
    exact h _

theorem Orth.base {X Y : C.Obj} (h : Orth X Y) : Subsingleton (X ⟶ Y) := by
  simpa only [TriCat.shift_zero] using h 0

/-- Small family of compact generators (detects zero). -/
structure CompactGen (G : I → C.Obj) : Prop where
  compact (i : I) : FinSupp (G i)
  detect (Y : C.Obj) : (∀ i, Orth (G i) Y) → IsZero Y

theorem reflection_orth {D : DGCat} [Stable D] (F : Strict C D)
    {X : D.Obj} {Y : C.Obj} {u : X ⟶ F.obj Y} (r : F.Reflects u)
    (Z : C.Obj) : Orth Y Z ↔ Orth X (F.obj Z) := by
  refine forall_congr' (fun n => ?_)
  obtain ⟨e⟩ := TriCat.Exact.shift F.exact Z n
  exact ((Equiv.ofBijective _ (r _)).trans e.homToEquiv).subsingleton_congr

theorem Orth.of_right {X Y : C.Obj} (z : IsZero Y) : Orth X Y :=
  (orth_left _ _).mpr (fun _ => ⟨z.eq_of_tgt⟩)

end Arity
end OAI.NumberTheory.Langlands.DG
