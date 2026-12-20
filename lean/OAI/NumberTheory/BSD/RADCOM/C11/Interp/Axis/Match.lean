module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Grid
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Binary
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.Selector.Sheet

/-!
# From axial predictions to matching

Surface evaluations in high rectangles satisfy axial codes,
thus lie in actual surface tuples. Restriction onto primitive
curves proves cofinal matches.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC AG
open scoped Classical

section
variable {I J : Type} [Fintype J] {D : Sheet} {W : D.Ob}

private def evalF (M : Matrix I J W.End) (x : D.El) (i : I) : D.El :=
  ∑ j, (M i j).arr ((W.colsStack J).pr j x)

private lemma eval_pack (M : Matrix I J W.End) (S : Finset I) (x : D.El) :
    pack W S (evalF M x) = W.opMat (M.submatrix (fun i : S => i.val) id) x := by
  unfold pack
  let M' := M.submatrix (fun i : S => i.val) id
  refine Eq.trans ?_ ((W.colsStack S).pack_pr_of_mem ((W.opMat M').apply_mem x))
  exact congrArg _ (funext fun i => (W.pr_opMat_apply M' i x).symm)

private lemma eval_project {S : Finset I} {U : D.Cut}
    (M : Matrix I J W.End) (p : W.End)
    (good : ∀ j z, pack W S (fun i => (p * M i j).arr z) ∈ U)
    {f} (hf : pack W S f ∈ (W.opMat (M.submatrix (fun i : S => i.val) id)).im) :
    pack W S (fun i => p.arr (f i)) ∈ U := by
  obtain ⟨x,_,he⟩ := Arr.mem_im.mp hf
  rw [← cols_pack, ← he, ← eval_pack, cols_pack]
  simp only [evalF, map_sum]
  change pack W S (fun i => ∑ j, (p * M i j).arr ((W.colsStack J).pr j x)) ∈ U
  generalize (Finset.univ : Finset J) = T
  induction T using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, pack, Stack.pack_zero] using U.zero_mem
  | insert a t h ih =>
    simp only [Finset.sum_insert h]
    rw [pack, Stack.pack_add]
    exact U.add_mem (good _ _) ih

private lemma surf_extend [D.Linear KB] {P : GaugeOp W (Fin 2)} {L B S} {x : D.El}
    (hx : x ∈ P.surfSec L B S) :
    ∃ f, (∀ R, pack W R f ∈ P.surfSec L B R) ∧ pack W S f = x := by
  obtain ⟨z,_,rfl⟩ := Arr.mem_im.mp hx
  let m := P.gaugedMat id (P.frame (surfVB L B)) (surfRow L B)
  refine ⟨evalF m z,fun R => ?_,eval_pack m S z⟩
  rw [eval_pack]
  exact (P.surfSecArr L B R).apply_mem_im z

private lemma sel_fixed {Λ : Type} (sel : Selector W.End Λ) (t : Λ) (z : D.El) :
    (sel {t}).arr z ∈ sel.cut {t} :=
  (sel {t}).arr.apply_mem_im z

end

namespace Sharp

variable {Ω : Type} {C : Ω → Sheet} {D : Sheet}
variable [∀ ω, (C ω).Linear KB] [D.Linear KB]
variable {X : (ω : Ω) → (C ω).Ob} {W : D.Ob}
variable {gr : GrAssign X W}
variable [∀ ω, (C ω).Length] [D.Length]
variable {Λ : Type} [Fintype Λ] {sel : Selector W.End Λ} {T : Λ → BMat}
variable {ops : (ω : Ω) → GaugeOp (X ω) (Fin 2)}
variable (h : Sharp gr ops sel T)
variable {b : ℕ} (hb : Long T b)

def Predicts (b : ℕ) (P : GaugeOp W (Fin 2)) : Prop :=
  ∀ (i : Fin 2) (c : Γ) (n : ℕ), b ≤ n → ∀ j,
    (fun x => P.secMat (anchor i c) (dir i) (n • theta) n x j) ∈ h.U i c n

variable {P : GaugeOp W (Fin 2)} (pred : h.Predicts b P)
include pred

lemma predict_axis (t i c) {n : ℕ} (hn : b ≤ n) {f}
    (hf : ∀ S, pack W S f ∈ P.sec (anchor i c) (dir i) (n • theta) n S) :
    Tuple sel (h.ax i c n t) t (fun x => (sel {t}).arr (f x)) :=
  fun S => ⟨fun _ => sel_fixed sel t _,
    eval_project (P.secMat (anchor i c) (dir i) (n • theta) n) (sel {t})
      (fun j z => (pred i c n hn j t z S).mem) (hf S)⟩

variable [GaugeOp.SecService] [D.Ranked]
include hb
section
variable {d : Size} (hd : ∀ i, b ≤ d i)
include hd

lemma predict_plane (t) {f}
    (hf : ∀ S, pack W S f ∈ P.surfSec (thetaMat (rect d)) (rect d) S) :
    Tuple sel (h.plane d t) t (fun z => (sel {t}).arr (f z)) := by
  refine h.plane_of_axes hb hd _ (fun _ => sel_fixed sel t _) ?_
  intro i c
  let g := pathT (anchor i c) (dir i)
  refine h.predict_axis pred t i c (hd i) (f := fun x => f (g x)) (fun R => ?_)
  let S := R.image g
  have hi : ∀ x ∈ R, g x ∈ S := fun _ => Finset.mem_image_of_mem _
  rw [← rect_pull, ← rect_dir, ← sel_pack W f g hi]
  exact ((GaugeOp.SecService.surf P).surf_path
    (isMat_thetaMat (rect_symm d)) (rect_pos (fun j => hb.one_le.trans (hd j)))
    (anchor i c) (dir i) (dir_prim i) (fun x : R => (⟨_,hi _ x.prop⟩ : S))
    (fun _ => rfl)).1 (Arr.mem_map.mpr ⟨_,hf S,rfl⟩)

lemma predict_path (t a) {w : BVec} (hw : IsCoprime (w 0) (w 1))
    (hp : BinPos (rect d - outer (perp w))) (R : Finset Γ) :
    ((sel {t}).cols R).arr.map
        (P.sec a w (adj a w (rect d)) (qval (rect d) w) R) ≤
      piece sel (gr.grSec ops a w (adj a w (rect d - T t)) (qval (rect d - T t) w)) t R := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Arr.mem_map.mp hy
  let S := R.image (pathT a w)
  have hi : ∀ j ∈ R, pathT a w j ∈ S := fun _ => Finset.mem_image_of_mem _
  have on := ((GaugeOp.SecService.surf P).surf_path
    (isMat_thetaMat (rect_symm d)) (rect_pos (fun i => hb.one_le.trans (hd i)))
    a w hw (fun x : R => (⟨_,hi _ x.prop⟩ : S)) (fun _ => rfl)).2 hp
  rw [adj, ← on] at hx
  obtain ⟨z,hz,rfl⟩ := Arr.mem_map.mp hx
  obtain ⟨f,hf,rfl⟩ := surf_extend hz
  rw [sel_pack, cols_pack]
  exact (h.surf_tuple_path (hb.well t hd) (h.predict_plane hb pred hd t hf) a hw R).piece_mem

end

lemma matched [GrAssign.BinaryService] [D.Ab] [∀ ω, (C ω).Ab] [∀ ω, (C ω).Ranked]
    (comm : ∀ s, P.Comm (sel s)) {w : BVec} (hw : IsCoprime (w 0) (w 1)) :
    gr.MatchAt ops sel T P w := by
  refine GrAssign.BinaryService.cofinal h.toSetup comm ?_
  intro a t N
  obtain ⟨d,hd,hn,hp⟩ := high_test (T t) b hw N
  have twist := isTwist_adj ((rect_symm d).sub (h.symm t)) a w
  refine ⟨_, _, hn, twist, fun S hS => ?_⟩
  rw [map_piece _ _ _ _ (h.stable_grSec ops ..)]
  symm
  refine len_eq ?_ ?_
  · rw [← adj_add, ← add_qval, sub_add_cancel]
    exact h.predict_path hb pred hd t a hw hp S
  · rw [(h.curve_perfect a hw twist (positive_of_large hS)).len_piece hS,
      (comm {t}).len_map_sec (twist.add (isTwist_adj (h.symm t) ..))
        (hS.pos_add t) a w (hS.lt_add t)]
    rfl

end Sharp
end OAI.NumberTheory.BSD.RADCOM.C11.XY
