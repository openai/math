module
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Panel
public import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Range
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD

/-!
# Horizontal frames and diagonal evaluation for cubes
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube

open Mix Translation Conservation

variable {T : Tower} {D : Coh} [D.Coords] {n d : ℕ} (M : Mix T D n)
    (p : Fin d → Post n)

section
variable [M.Laws] [M.Linear]

lemma frame_mixed {b} (hb : Frame.Valid b) :
    Mixed (M.pen b) b.mark b.aux 0 where
  toEx := M.ex hb
  toLinear := M.linear hb
  disjoint := hb.disj
  tail := .zero
  supp := M.supp hb
  dom := M.dom hb
  bun := M.all_bundle hb

lemma refs_mixed :
    Mixed (refs M p) ∅ (marks p).refs 0 := by
  rw [marks_refs]; exact frame_mixed M (apart_frames p).right

lemma zFrame_mixed :
    Mixed (M.pen (zFrame p)) (zs p) ∅ 0 := by
  simpa [zFrame] using frame_mixed M (apart_frames p).left

lemma frames_mixed :
    Mixed (M.pen (frames p)) (zs p) (marks p).refs 0 := by
  rw [marks_refs]
  exact frame_mixed M (frames_valid p)

end

lemma refs_mem [M.Laws] {u : HMat ℕ} :
    u ∈ (refs M p).dom ↔ u.Width (marks p).refs := by
  rw [← refFrame_ok]
  exact M.mem_dom (apart_frames p).right

lemma refs_zero [M.Laws] : (0 : HMat ℕ) ∈ (refs M p).dom :=
  (refs_mem M p).mpr .zero

namespace Panel

variable {M p} {V A F : Pen T D.C} {ta tw : ℚ} (h : Panel M V p ta tw A F)
    {a w : Fin d → ℚ} (ha : ∀ i, ta < a i) (hw : ∀ i, tw < w i)

include h

lemma tail_sub : tail p ta tw ⊆ A.dom := by
  rw [h.core.dom]
  exact mixedDom.mono_free (Finset.empty_subset _)

include ha hw

lemma diag_mem : (marks p).diag a w ∈ A.dom :=
  h.core.mem
    ⟨((marks p).width_diag ..).mono Finset.subset_union_left,
      (h.ambient.marks.diag_mem ha hw).2⟩

lemma diag_mem_full : (marks p).diag a w ∈ F.dom :=
  h.ambient.both.mem (h.ambient.marks.diag_mem ha hw)

lemma center_mem (t) : (marks p).center a w t ∈ F.dom :=
  h.ambient.both.mem (h.ambient.marks.center_mem ha hw t)

lemma add_diag_mem {u : HMat ℕ} (hu : u.Width {va}) :
    u + (marks p).diag a w ∈ A.dom := by
  rw [add_comm]
  exact h.core.mem (mixedDom.add_free (h.core.mixed (h.diag_mem ha hw)) h.core.disjoint hu)

lemma slice_mem {u : HMat ℕ} (hu : u.Width {va}) :
    u ∈ (A.slice {va} ((marks p).diag a w)).dom :=
  ⟨hu,h.add_diag_mem ha hw hu⟩

lemma add_diag_obj {u : HMat ℕ} (hu : u.Width {va}) :
    A.obj (u + (marks p).diag a w) =
      V.obj (u + yWidth a) * zObj M p w :=
  (h.slice ha hw).obj hu

lemma diag_obj :
    A.obj ((marks p).diag a w) = V.obj (yWidth a) * zObj M p w := by
  simpa only [zero_add] using h.add_diag_obj ha hw .zero

omit ha hw in
lemma obj_full [M.Laws] {x} (hx : x ∈ A.dom) :
    F.obj x = A.obj x * (refs M p).obj 0 := by
  simpa only [add_zero] using h.joint.obj hx (refs_zero M p)

end Panel
end OAI.NumberTheory.BSD.RADCOM.C13.Cube
