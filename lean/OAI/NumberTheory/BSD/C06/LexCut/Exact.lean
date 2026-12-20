module
public import OAI.NumberTheory.BSD.C06.LexCut.Closure
public import OAI.NumberTheory.BSD.C12.Amp.Lex

/-!
# Cuts in exact modules on spaces with lines

* Length formula (no strictness needed).
* All cuts exact for strict Stage.
* Consequently, order detection on any one line,
  and sups and images evaluated pointwise.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.LexMod

open AG
open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR

variable {S : LexChart} {C : Stage} {F G : LexMod S C}

namespace Exact

variable (h : F.Exact) (hX : S.X.HasLines)
include h hX

private theorem bounded (X : F.Cut) (V : VB S.X) :
    ∃ (L : Line S.X) (n : ℕ)
      (f : V ⟶ᵥ VB.pi (fun _ : Fin n => L.vb)),
      f.Inj ∧ (X.sub.sec L).vol ≤ F.base.vol := by
  obtain ⟨L,n,f,hf⟩ := hX V
  refine ⟨L,n,f,hf,?_⟩
  rw [← h.vol_sec hX L, ← Obj.len_top (F.sec L), X.sub_vol]
  exact len_mono le_top

theorem cut [C.Strict] (X : F.Cut) : X.Exact :=
  exact_of_bounded (h.bounded hX X)

theorem len_obj (X : F.Cut) (U : S.Obj) :
    len (X.obj U) = U.vb.rank * len X.base := by
  simpa only [base, sec, «on», X.sub_vol] using vol_of_bounded (h.bounded hX X) U

theorem len_on (X : F.Cut) (V : VB S.X) :
    len (X.on V) = V.rank * len X.base :=
  h.len_obj hX X _

theorem len_sec (X : F.Cut) (L : Line S.X) :
    len (X.sec L) = len X.base := by
  simpa using h.len_on hX X L.vb

section

variable [C.Strict] {X Y : F.Cut}

theorem eq_of_len_base_eq (hl : X ≤ Y) (he : len X.base = len Y.base) : X = Y := by
  refine Cut.ext fun U => eq_of_len_eq (hl U) ?_
  rw [h.len_obj hX, h.len_obj hX Y U, he]

theorem le_iff_obj (U : S.Obj) (hU : U.vb.rank ≠ 0) :
    X ≤ Y ↔ X.obj U ≤ Y.obj U := by
  refine ⟨fun hl => hl _, fun hl => inf_eq_left.mp ?_⟩
  apply h.eq_of_len_base_eq hX inf_le_left
  have e : (X ⊓ Y).obj U = X.obj U := inf_eq_left.mpr hl
  have l := congrArg len e
  rw [h.len_obj hX, h.len_obj hX X U] at l
  exact mul_left_cancel₀ (by exact_mod_cast hU) l

theorem eq_iff_obj (U : S.Obj) (hU : U.vb.rank ≠ 0) :
    X = Y ↔ X.obj U = Y.obj U := by
  rw [le_antisymm_iff, h.le_iff_obj hX U hU, h.le_iff_obj hX U hU, ← le_antisymm_iff]

theorem le_iff_sec (L : Line S.X) :
    X ≤ Y ↔ X.sec L ≤ Y.sec L :=
  h.le_iff_obj hX _ (show L.vb.rank ≠ 0 by simp)

theorem eq_iff_sec (L : Line S.X) :
    X = Y ↔ X.sec L = Y.sec L :=
  h.eq_iff_obj hX _ (show L.vb.rank ≠ 0 by simp)

theorem le_iff_base : X ≤ Y ↔ X.base ≤ Y.base := h.le_iff_sec hX 0

theorem eq_iff_base : X = Y ↔ X.base = Y.base := h.eq_iff_sec hX 0

end

variable [C.Full]

theorem image_obj (p : F.Hom G) (U : S.Obj) :
    p.image.obj U = (p.app U).range :=
  p.image_obj U (h.cut hX _ _)

theorem map_obj (p : F.Hom G) (X : F.Cut) (U : S.Obj) :
    (p.map X).obj U = (p.app U).map (X.obj U) :=
  p.map_obj X U (h.cut hX _ _)

theorem sup_obj (X Y : F.Cut) (U : S.Obj) :
    (X ⊔ Y).obj U = X.obj U ⊔ Y.obj U :=
  X.sup_obj Y U (h.cut hX _ _)

theorem finset_sup_obj {ι : Type*} (s : Finset ι) (X : ι → F.Cut) (U : S.Obj) :
    (s.sup X).obj U = s.sup fun i => (X i).obj U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, h.sup_obj hX, ih]

private theorem iSup_obj' {ι : Type*} (X : ι → F.Cut) (U : S.Obj) :
    (⨆ i, X i).obj U = ⨆ i, (X i).obj U := by
  rw [iSup_eq_iSup_finset X, iSup_eq_iSup_finset (fun i => (X i).obj U)]
  simp only [← Finset.sup_eq_iSup]
  have hm : Monotone (fun s : Finset ι => s.sup X) := fun _ _ le => Finset.sup_mono le
  rw [Cut.iSup_obj_of_directed hm.directed_le]
  simp_rw [h.finset_sup_obj hX]

theorem iSup_obj {ι : Sort*} (X : ι → F.Cut) (U : S.Obj) :
    (⨆ i, X i).obj U = ⨆ i, (X i).obj U := by
  let hs : Function.Surjective (PLift.down : PLift ι → ι) := fun i => ⟨⟨i⟩,rfl⟩
  rw [← hs.iSup_comp X, ← hs.iSup_comp (fun i => (X i).obj U)]
  exact h.iSup_obj' hX _ _

theorem sSup_obj (s : Set F.Cut) (U : S.Obj) :
    (sSup s).obj U = ⨆ X ∈ s, X.obj U := by
  rw [sSup_eq_iSup]
  simp_rw [h.iSup_obj hX]

end Exact
end OAI.NumberTheory.BSD.LexMod
