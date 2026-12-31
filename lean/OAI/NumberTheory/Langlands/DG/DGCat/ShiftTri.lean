module

public import OAI.NumberTheory.Langlands.DG.DGCat.TR
public import OAI.NumberTheory.Langlands.DG.ShiftH
public import OAI.NumberTheory.Langlands.DG.Vertical
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.DG.Linear
public import OAI.NumberTheory.Langlands.TriCat.Stable
public import OAI.NumberTheory.Langlands.TriCat.TriShift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Compatibility of the two shift conventions.
-/

namespace DGCat.Shift

open CategoryTheory

variable {C : DGCat} [Stable C] {X : C.Obj} {n : ℤ}

theorem susp (s : C.Shift X 1) : C.triCat.susp X s.obj :=
  (C.susp_S X).of_iso (.refl _) ((C.shift X 1).iso s)

theorem step (s : C.Shift X n) (t : C.Shift X (n+1)) :
    C.triCat.susp s.obj t.obj :=
  ((s.symm.trans t).cast (show _ = 1 by omega)).susp

theorem tri_iso (s : C.Shift X n) : Nonempty (s.obj ≅ C.triCat.shift X n) := by
  suffices h : ∀ m, Nonempty ((C.shift X m).obj ≅ C.triCat.shift X m) from
    ⟨s.iso _ ≪≫ (h n).some⟩
  refine TriCat.shift_ind ?_ ?_
  · rw [TriCat.shift_zero]; exact ⟨(C.shift X 0).isoZero.symm⟩
  · intro m
    exact ((C.shift X m).step (C.shift X (m+1))).iso_iff (C.triCat.susp_shift X m)

/-- The cohomology group as morphisms into a triangulated shift. -/
def targetTri (C : DGCat) [Stable C] (Y X : C.Obj) (n : ℤ) :
    (C.hom Y X).H n ≃ₗ[ℚ] (Y ⟶ C.triCat.shift X n) :=
  (C.shift X n).target Y ≪≫ₗ Linear.homCongr ℚ (.refl _) (C.shift X n).tri_iso.some

/-- The cohomology group as morphisms from a triangulated shift. -/
def sourceTri (C : DGCat) [Stable C] (X Y : C.Obj) (n : ℤ) :
    (C.hom X Y).H n ≃ₗ[ℚ] (C.triCat.shift X (-n) ⟶ Y) :=
  (C.shift X (-n)).source Y ≪≫ₗ
    Linear.homCongr ℚ (C.shift X (-n)).tri_iso.some (.refl _)

theorem stable_iff (s : C.Shift X n) {p : C.Obj → Prop} (h : C.triCat.Stable p) :
    p s.obj ↔ p X := by
  rw [← h.susp (s.step (C.shift X (n+1)))]
  suffices ∀ m, p (C.shift X m).obj ↔ p X from this _
  refine TriCat.shift_ind ?_ ?_
  · rw [← h.susp ((C.shift X 0).step (C.shift X (0+1)))]
    exact h.susp ((refl X).step _)
  · intro m
    rw [h.susp ((C.shift X m).step (C.shift X (m+1)))]

end DGCat.Shift

theorem DGCat.susp_post (D : DGCat) [Stable D] {K : Shape} (f : Diag K D) :
    (K ⤇ D).triCat.susp f (((D.shiftF 1).post K).obj f) :=
  (D.shiftPost f 1).susp

end OAI.NumberTheory.Langlands.DG
