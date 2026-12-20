module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.EvalExact
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Sums
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive

/-!
# Baseline good-evaluation lemmas

Besides exactness wrappers we record the isometries
arising in changes of frame or presentation, and stability
at a free bundle.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open AG Sheet

variable {k : Type} [Field k] {X : Space k}
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

namespace Spot

theorem frame_free (P : Spot X) : P.Frame (.free X ι) 1 :=
  ⟨(Bundle.free _ _).one_mem, isUnit_one⟩

theorem lframe_zero (P : Spot X) : P.LFrame 0 1 := by
  exact ⟨by simp, isUnit_one⟩

end Spot

namespace Op

variable {C : Sheet} [C.Linear k] {W : C.Ob} {P : Op W X}
variable [C.Ab] {S : Shell C} {c : Chart S ℝ} {q : S.Shapes} {F : S.F}

namespace Good
variable (h : P.Good c q F)
include h

section

variable {s : C.Stack ι} {t : C.Stack κ} {r : C.Stack τ}
variable {U : Bundle X ι} {V : Bundle X κ} {Z : Bundle X τ}
variable {e : Matrix ι ι P.aff.Fn} {e' : Matrix κ κ P.aff.Fn} {e'' : Matrix τ τ P.aff.Fn}
variable {f : Matrix κ ι X.Fn} {g : Matrix τ κ X.Fn}

theorem tight_mono (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (he : P.Frame U e) (he' : P.Frame V e')
    (hf : f ∈ U.hom V) (mono : Mat.SplitMono f) :
    c.Tight (P.obj q F s U e) (P.obj q F t V e') (P.arr s t e e' f) :=
  h.tight hs ht he he' hf (.inl mono)

theorem tight_epi (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (he : P.Frame U e) (he' : P.Frame V e')
    (hf : f ∈ U.hom V) (epi : Mat.SplitEpi f) :
    c.Tight (P.obj q F s U e) (P.obj q F t V e') (P.arr s t e e' f) :=
  h.tight hs ht he he' hf (.inr epi)

theorem isom (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W)
    (he : P.Frame U e) (he' : P.Frame V e')
    (hf : f ∈ U.hom V) (mono : Mat.SplitMono f) (epi : Mat.SplitEpi f) :
    c.Isom (P.obj q F s U e) (P.obj q F t V e') (P.arr s t e e' f) :=
  ⟨h.tight_mono hs ht he he' hf mono, P.arr_iso hs ht he he' hf mono epi⟩

theorem isom_change {s' : C.Stack ι} {d : Matrix ι ι P.aff.Fn}
    (hs : ∀ i, s.part i = W) (hs' : ∀ i, s'.part i = W)
    (he : P.Frame U e) (hd : P.Frame U d) :
    c.Isom (P.obj q F s U e) (P.obj q F s' U d) (P.arr s s' e d 1) :=
  h.isom hs hs' he hd U.one_mem (.of_unit isUnit_one) (.of_unit isUnit_one)

theorem exact_pair
    (hs : ∀ i, s.part i = W) (ht : ∀ i, t.part i = W) (hr : ∀ i, r.part i = W)
    (he : P.Frame U e) (he' : P.Frame V e') (he'' : P.Frame Z e'')
    (hf : f ∈ U.hom V) (hg : g ∈ V.hom Z) (ex : Mat.Split f g) :
    c.Tight (P.obj q F s U e) (P.obj q F t V e') (P.arr s t e e' f) ∧
    c.Tight (P.obj q F t V e') (P.obj q F r Z e'') (P.arr t r e' e'' g) ∧
    ShortExact (P.arr s t e e' f) (P.arr t r e' e'' g) :=
  ⟨h.tight_mono hs ht he he' hf ex.mono, h.tight_epi ht hr he' he'' hg ex.epi,
    P.arr_exact hs ht hr he he' he'' hf hg ex,
    P.arr_mono hs ht he he' hf ex.mono, P.arr_epi ht hr he' he'' hg ex.epi⟩

end

variable {L M : Line X} {s t : P.aff.Fn} {f : X.Fn}

theorem integral_val (hs : P.LFrame L s) (ht : P.LFrame M t) (hf : f ∈ (M-L).sects) :
    c.Integral (P.objL q F L s) (P.objL q F M t) (P.val s t f).arr := by
  rw [← P.arr_single hs ht hf]
  exact h.integral (fun _ => rfl) (fun _ => rfl) hs.bundle ht.bundle
    (by rw [Line.mem_bundle_hom]; exact hf)

theorem isom_val (hs : P.LFrame L s) (ht : P.LFrame M t)
    (hf : f ∈ (M-L).sects) (uf : IsUnit f) :
    c.Isom (P.objL q F L s) (P.objL q F M t) (P.val s t f).arr := by
  rw [← P.arr_single hs ht hf]
  have mo : Mat.SplitMono (Matrix.of (m := Unit) (n := Unit) fun _ _ => f) := by
    refine ⟨.of fun _ _ => Ring.inverse f, ?_⟩
    ext
    simp [Matrix.mul_apply, Ring.inverse_mul_cancel _ uf]
  exact h.isom (fun _ => rfl) (fun _ => rfl) hs.bundle ht.bundle
    (by rw [Line.mem_bundle_hom]; exact hf) mo (.of_unit mo.unit)

theorem isom_change_line (hs : P.LFrame L s) (ht : P.LFrame L t) :
    c.Isom (P.objL q F L s) (P.objL q F L t) (P.val s t 1).arr :=
  h.isom_val hs ht (by simp) isUnit_one

theorem stable_free {a : C.Stack ι} (ha : ∀ i, a.part i = W) :
    c.Stable a (fun _ => F) (P.obj q F a (.free X ι) 1) := by
  have h0 := h.stable_lines ha (fun _ => P.lframe_zero)
  rw [Bundle.lines_zero, Matrix.diagonal_one] at h0
  refine ⟨h0.ok, h0.total, fun i => ?_, fun i => ?_⟩
  · simpa [ha] using (h0.inc i).comp h.law h.isom_zero.toIntegral
  · have hi : W.id.inv = W.id := h.isom_zero.iso.inv_eq_of_right rfl (by simp)
    simpa [ha, hi] using (h.isom_zero.inv h.law).toIntegral.comp h.law (h0.pr i)

end Good
end Op
end OAI.NumberTheory.BSD.RADCOM.C11
