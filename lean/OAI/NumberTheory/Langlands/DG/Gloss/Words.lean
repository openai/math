module

public import OAI.NumberTheory.Langlands.DG.DGCat.WordRec.BarRec

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Gloss

open CategoryTheory Limits

variable (C : DGCat.{0})

/-- Freeness of bar words with bilinear cons. Together with grading,
coproduct and differential formulas of `DGCat.bar_laws`. -/
theorem words (W : C.Obj → C.Obj → Gr)
    (pt : ∀ i, W i i) (f : ∀ i j k, C.hom j k →ₗ[ℚ] W i j →ₗ[ℚ] W i k) :
    ∃! g : ∀ i j, C.bar.edge i j →ₗ[ℚ] W i j,
      (∀ i, g i i (C.bar.point i) = pt i) ∧
      (∀ i j k (b : C.hom j k) (a : C.bar.edge i j),
        g i k (C.cons b a) = f i j k b (g i j a)) := by
  let R : DGCat.WordRec C := ⟨W,pt,f⟩
  refine ⟨fun _ _ => R.fold, ⟨R.fold_point,fun _ _ _ => R.fold_cons⟩, fun g h => ?_⟩
  funext i j
  refine LinearMap.ext fun x => ?_
  change g i j x = R.fold x
  induction x using C.bar_ind with
  | point => rw [map_smul,h.1,map_smul,R.fold_point]
  | add _ _ _ _ a b => rw [map_add,a,b,map_add]
  | cons _ _ _ _ _ _ _ a => rw [h.2,a,R.fold_cons]

/-- Bar markings: precisely suspended closed representatives of isos. -/
theorem bar_marked {x y : C.Obj} (a : C.bar.edge x y) :
    C.bar.marked a ↔ ∃ f : C.Z x y, IsIso (C.π f) ∧ C.single f.1 = a := by
  constructor
  · intro h
    obtain ⟨f,e,p⟩ := C.eta.mark a h
    exact ⟨f,p,by rw [e]; exact C.single_eta _ (C.bar.arrow h).prim⟩
  · rintro ⟨f,h,rfl⟩
    exact C.marked_single f h

end Gloss
end OAI.NumberTheory.Langlands.DG
