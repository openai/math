module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GoodBasic
public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Degree
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Reframe
import Mathlib.Tactic.LinearCombination

/-!
# Pencil exactness for good evaluation

Evaluating a two-section pencil gives a tight exact pair. Thus we
can use `LinePencilDegree` for the degree function on lines,
assuming subdegrees bounded above.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Op
open AG Sheet

variable {k : Type} [Field k] {X : Space k} {C : Sheet} [C.Linear k] {W : C.Ob}
variable (P : Op W X)

@[expose] def pencilCol (s t : P.aff.Fn) (f g : X.Fn) : C.Arr :=
  (P.val s t f).arr.pair (P.val s t g).arr

@[expose] def pencilRow (s t : P.aff.Fn) (f g : X.Fn) : C.Arr :=
  (-(P.val s t g).arr).copair (P.val s t f).arr

section

variable {L M : Line X} {s t : P.aff.Fn} {f g : X.Fn}

theorem val_neg (hs : P.LFrame L s) (ht : P.LFrame M t) (hf : f ∈ (M-L).sects) :
    P.val s t (-f) = -P.val s t f :=
  eq_neg_of_add_eq_zero_left (by rw [← P.val_add hs ht (Submodule.neg_mem _ hf) hf,
    neg_add_cancel, P.val_zero])

private def kLeft (f g : X.Fn) : Matrix Bool Unit X.Fn :=
  Matrix.of fun i _ => cond i g f

private def kRight (f g : X.Fn) : Matrix Unit Bool X.Fn :=
  Matrix.of fun _ i => cond i f (-g)

private theorem kSplit (h : AG.Bpf f g) : Mat.Split (kLeft f g) (kRight f g) := by
  obtain ⟨a, b, e⟩ := h.isCoprime
  apply Mat.Split.of_card _ _ _ (by simp)
  · ext
    simp [Matrix.mul_apply, kLeft, kRight, mul_comm]
  · refine ⟨Matrix.of fun _ i => cond i b a, ?_⟩
    ext : 1
    simpa [Matrix.mul_apply, kLeft, add_comm] using e
  · refine ⟨Matrix.of fun i _ => cond i a (-b), ?_⟩
    ext : 1
    simpa [Matrix.mul_apply, kRight, mul_comm] using e

private theorem pair_copies (W : C.Ob) (i : Bool) : (Stack.pair W W).part i = W := by
  cases i <;> rfl

private theorem pencilCol_eq (hs : P.LFrame L s) (ht : P.LFrame M t)
    (hf : f ∈ (M-L).sects) (hg : g ∈ (M-L).sects) :
    P.pencilCol s t f g =
      P.arr (.single W) (.pair W W) (.of fun _ _ => s)
        (Matrix.diagonal fun _ => t) (kLeft f g) := by
  rw [pencilCol, ← P.arr_single hs ht hf, ← P.arr_single hs ht hg]
  refine Eq.trans ?_ ((Stack.pair W W).lift_pr_comp P.arr_on)
  rw [Stack.pair_lift]
  · simp only [P.pr_arr_lines (t := .single W)
      (pair_copies W) (fun _ => rfl) (fun _ => ht.unit)]
    rfl
  · intro i; cases i <;> constructor <;> simp

private theorem pencilRow_eq (hs : P.LFrame L s) (ht : P.LFrame M t)
    (hf : f ∈ (M-L).sects) (hg : g ∈ (M-L).sects) :
    P.pencilRow s t f g =
      P.arr (.pair W W) (.single W) (Matrix.diagonal fun _ => s)
        (.of fun _ _ => t) (kRight f g) := by
  rw [pencilRow, ← Ob.Hom.arr_neg, ← P.val_neg hs ht hg, ← P.arr_single hs ht hf,
    ← P.arr_single hs ht (Submodule.neg_mem _ hg)]
  refine Eq.trans ?_ ((Stack.pair W W).desc_comp_inc P.arr_on)
  rw [Stack.pair_desc]
  · simp only [P.arr_inc_lines (t := .single W) (pair_copies W) (fun _ => rfl)]
    rfl
  · intro i; cases i <;> constructor <;> simp

end

variable [C.Ab] {S : Shell C}

/-- Degree of a line evaluated in any frame. -/
@[expose] def lineDegree (c : Chart S ℝ) (q : S.Shapes) (F : S.F) (L : Line X) : ℝ :=
  c.d (P.objL q F L (P.lframe L))

namespace Good

variable {P} {c : Chart S ℝ} {q : S.Shapes} {F : S.F} (h : P.Good c q F)
include h

/-- Evaluating a two-section pencil.
We use arbitrary three lines with common difference,
written L, L+D, L+D+D. -/
theorem pencil {L D : Line X} {s t u : P.aff.Fn} {f g : X.Fn}
    (hs : P.LFrame L s) (ht : P.LFrame (L+D) t) (hu : P.LFrame (L+D+D) u)
    (hf : f ∈ D.sects) (hg : g ∈ D.sects) (bpf : AG.Bpf f g) :
    c.Tight (P.objL q F L s)
      (S.plus (P.objL q F (L+D) t) (P.objL q F (L+D) t)) (P.pencilCol s t f g) ∧
    c.Tight (S.plus (P.objL q F (L+D) t) (P.objL q F (L+D) t))
      (P.objL q F (L+D+D) u) (P.pencilRow t u f g) ∧
    ShortExact (P.pencilCol s t f g) (P.pencilRow t u f g) := by
  rw [P.pencilCol_eq hs ht (by simpa) (by simpa),
    P.pencilRow_eq ht hu (by simpa) (by simpa)]
  let m := Bundle.lines (fun _ : Bool => L + D)
  have hj : kLeft f g ∈ L.bundle.hom m := by
    apply Bundle.mem_lines_right.mpr
    intro i
    rw [Line.mem_bundle_hom, add_sub_cancel_left]
    cases i
    · exact hf
    · exact hg
  have hp : kRight f g ∈ m.hom (L+D+D).bundle := by
    apply Bundle.mem_lines_left.mpr
    intro i
    rw [Line.mem_bundle_hom, add_sub_cancel_left]
    cases i
    · exact Submodule.neg_mem _ hg
    · exact hf
  obtain ⟨a, b, e⟩ := h.exact_pair (s := .single W) (r := .single W)
    (fun _ => rfl) (pair_copies W) (fun _ => rfl)
    (U := L.bundle) (Z := (L+D+D).bundle)
    hs.bundle (P.frame_lines (fun _ => ht)) hu.bundle hj hp (kSplit bpf)
  have st := h.law.stable_pair (h.ok_objL ht) (h.ok_objL ht)
  rw [h.eta_objL] at st
  simp at st
  have i := (h.stable_lines (pair_copies W) (fun _ => ht)).isom_id h.law st
  exact ⟨a.reframe_tgt h.law i, b.reframe_src h.law i, e⟩

theorem d_objL {L : Line X} {s : P.aff.Fn} (hs : P.LFrame L s) :
    c.d (P.objL q F L s) = P.lineDegree c q F L :=
  (h.isom_change_line (P.lframe_spec L) hs).d_eq h.law

theorem lineDegree_zero : P.lineDegree c q F 0 = c.d F := by
  rw [← h.d_objL P.lframe_zero]
  exact h.isom_zero.d_eq h.law

theorem lineDegree_congr {L M : Line X} (e : L.pic = M.pic) :
    P.lineDegree c q F L = P.lineDegree c q F M := by
  obtain ⟨f,hf,uf⟩ := Line.pic_eq.mp e
  exact ((h.isom_val (P.lframe_spec L) (P.lframe_spec M) hf uf).d_eq h.law).symm

/-- Degree increments for lines are governed by the pencil law. -/
theorem linePencilDegree (bd : ∀ A, S.Ok A → ∃ B, ∀ U, c.Reg A U → c.deg A U ≤ B) :
    LinePencilDegree (P.lineDegree c q F) where
  iso := h.lineDegree_congr
  affine L D pen := by
    obtain ⟨f,hf,g,hg,bpf⟩ := pen
    obtain ⟨a,b,e⟩ := h.pencil (P.lframe_spec L) (P.lframe_spec (L+D))
      (P.lframe_spec _) hf hg bpf
    have h1 := a.deg_im_mono h.law e.mono
    have h2 := b.deg_ker_epi e.epi
    rw [← e.eq, h1, h.law.d_plus (h.ok_objL (P.lframe_spec (L+D)))
      (h.ok_objL (P.lframe_spec (L+D)))] at h2
    unfold lineDegree
    linear_combination h2
  backward L := by
    obtain ⟨B,hB⟩ := bd _ (S.ok_plus (h.ok_objL (P.lframe_spec L))
      (h.ok_objL (P.lframe_spec L)))
    refine ⟨B, ?_⟩
    rintro D ⟨f,hf,g,hg,bpf⟩
    obtain ⟨a,_,e⟩ := h.pencil (P.lframe_spec (L-D)) (P.lframe_spec (L-D+D))
      (P.lframe_spec _) hf hg bpf
    rw [lineDegree, ← a.deg_im_mono h.law e.mono]
    have rg := a.toRational.im h.law
    rw [sub_add_cancel] at rg ⊢
    exact hB _ rg

end Good

end OAI.NumberTheory.BSD.RADCOM.C11.Op
