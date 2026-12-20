module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WireTests
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-!
# Uniqueness and naturality from wire and cell cut tests
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Ob Arr
variable {C : Sheet} {f g a b : C.Arr} {U V : C.Cut} {X : C.Ob}

variable {D : Sheet} (F G : C.Map D) [F.Total] [F.PP] [G.Total] [G.PP]

theorem Test.pp (h : Test f U a b) : Test (F.arr f) (F.cut U) (F.arr a) (F.arr b) := by
  refine ⟨by simp [h.mid], by simp [h.src], by simp [h.tgt],
    F.cut_le_src (F.dom_all _) h.full, ?_⟩
  have p : (f ⊚ a).Par b := ⟨h.mid,h.tgt.symm⟩
  have le : U ≤ ((f ⊚ a) - b).ker := by
    intro x hx
    rw [mem_ker, sub_apply p, comp_apply, h.eq x hx, sub_self]
    exact ⟨h.full hx,rfl⟩
  intro x hx
  have e := F.cut_mono le hx
  rw [F.cut_ker (F.dom_all _) (F.dom_all _), F.arr_sub p (F.dom_all _) (F.dom_all _),
    mem_ker, sub_apply (F.arr_par p), sub_eq_zero,
    F.arr_comp h.src (F.dom_all _) (F.dom_all _) (F.dom_all _)] at e
  exact e.2

theorem Cover.pp (h : Cover f U a b) : Cover (F.arr f) (F.cut U) (F.arr a) (F.arr b) := by
  refine ⟨h.toTest.pp F, ?_⟩
  rw [← F.cut_map (F.dom_all _) (F.dom_all _) h.full, h.surj, F.cut_full (F.dom_all _), F.src_arr]

namespace Wires

variable (w : Wires C)

/-- PP maps agreeing on wires and cell cuts agree on arrows. -/
theorem arr_eq (wire : ∀ f, w.Has f → F.arr f = G.arr f)
    (cut : ∀ X : C.Ob, ∀ U, U ≤ X.full → F.cut U = G.cut U)
    (f : C.Arr) : F.arr f = G.arr f := by
  obtain ⟨U,a,b,wa,wb,h⟩ := w.exists_cover f
  apply (h.pp F).unique
  rw [cut _ _ h.full, wire _ wa, wire _ wb]
  exact (h.pp G).toTest

/-- To check naturality between PP maps, it suffices to check on wires
and inclusion on cell cuts. -/
theorem natural (app : C.Ob → D.Arr)
    (on : ∀ X, app X :ₒ F.ob X ⟶ G.ob X)
    (wire : ∀ f, w.Has f → G.arr f ⊚ app f.src = app f.tgt ⊚ F.arr f)
    (cut : ∀ X : C.Ob, ∀ U, U ≤ X.full → (app X).map (F.cut U) ≤ G.cut U)
    (f : C.Arr) : G.arr f ⊚ app f.src = app f.tgt ⊚ F.arr f := by
  obtain ⟨U,a,b,wa,wb,h⟩ := w.exists_cover f
  apply Arr.ext_mem
  · constructor
    · exact (on _).src.trans (F.src_arr _).symm
    · exact (G.tgt_arr _).trans (on _).tgt.symm
  intro y hy
  rw [src_comp, (on _).src, ← F.src_arr] at hy
  obtain ⟨x,hx,rfl⟩ := (h.pp F).lift hy
  have hx' : app a.src x ∈ G.cut U := cut _ _ h.full ⟨x,hx,rfl⟩
  rw [comp_apply, comp_apply, (h.pp F).eq x hx, ← h.src, ← comp_apply (app _),
    ← wire _ wa, comp_apply, (h.pp G).eq _ hx', h.mid]
  rw [← h.tgt]
  exact congr_apply (wire _ wb) x

end Wires

end OAI.NumberTheory.BSD.RADCOM.Builder
