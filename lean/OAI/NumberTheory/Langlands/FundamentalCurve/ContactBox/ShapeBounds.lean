module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Street
import Mathlib.Tactic.Linarith

/-!
# Shape consequences of erosion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set

variable {I : Type} [Fintype I] {w u : Shape I} {B : Street I}

lemma Shape.vol_div (w : Shape I) (i : I) [DecidableEq I] :
    w.vol / w i = ∏ j ∈ Finset.univ.erase i, w j :=
  (div_eq_iff (w.pos _).ne').mpr (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm

lemma Shape.Slice.vol_div (S : u.Slice w) : u.vol / u S.i = w.vol / w S.i := by
  classical
  rw [Shape.vol_div,Shape.vol_div]
  exact Finset.prod_congr rfl (fun j hj => S.other j (Finset.mem_erase.mp hj).1)

namespace Street.Action

variable (T : B.Action)

lemma pre_axis (S : u.Slice w) (h : S.b = w S.i) :
    (T.act w).pre ((B.b w).axis S.i S.a) = B.lift S (T.ker u) := by
  rw [ker,T.pre,(B.fits S).bot,(B.fits S).top,h,Frame.axis_width,top_inf_eq]

lemma pre_axis_of_self {i : I} {c : ℝ} (hc : 0 ≤ c)
    (h : T.kerMark = B.axis i c) {a : ℝ} (ha : 0 ≤ a) :
    (T.act w).pre ((B.b w).axis i a) = (B.b w).axis i (a+c) := by
  rcases le_or_gt (w i) a with hw|hw
  · rw [Frame.axis_top _ _ hw, Frame.axis_top _ _ (by linarith)]
    exact top_unique ((T.act w).le_pre _)
  let S := Shape.Slice.ofInterval w i a (w i) ha le_rfl hw
  change (T.act w).pre ((B.b w).axis S.i S.a) = (B.b w).axis S.i (S.a+c)
  have e : S.b = w S.i := rfl
  have h' : T.kerMark = B.axis S.i c := h
  rw [T.pre_axis S e, ← kerMark_val,h',axis_val,(B.fits S).axis,S.shift_self,
    (B.fits S).top,e,Frame.axis_width,inf_top_eq,(B.fits S).bot,add_comm c,
    sup_eq_right.mpr ((B.b w).mono _ (le_add_of_nonneg_right hc))]

lemma ker_mul_self (U : B.Action) {i} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : T.kerMark = B.axis i c) (k : U.kerMark = B.axis i d) :
    (T * U).kerMark = B.axis i (c+d) := by
  ext w
  change (U.act w).pre (T.kerMark.val w) = (B.b w).axis i (c+d)
  rw [h,axis_val,U.pre_axis_of_self hd k hc]

section

variable {T} {i j : I} {r c m : ℝ}
    (ne : i ≠ j) (hr : 0 < r) (hc : 0 ≤ c)
    (h : ∀ w : Shape I, c + w j / r ≤ w i → rk (T.ker w) = w.vol / w i * m)
include ne hr hc h

lemma strip (w) : T.ker w ≤ (B.b w).axis i (c + w j / r) := by
  rcases le_or_gt (w i) (c + w j / r) with hw|hw
  · rw [Frame.axis_top _ _ hw]; exact le_top
  have p := add_pos_of_nonneg_of_pos hc (div_pos (w.pos j) hr)
  let u := w.set i (c + w j / r) p
  let S : u.Slice w := ⟨i,0,c + w j / r, le_rfl, hw.le,
    (by simp [u]), fun _ hh => w.set_other _ _ hh⟩
  have d : u.vol / u i = w.vol / w i := S.vol_div
  change T.ker w ≤ (B.b w).axis S.i S.b
  rw [← gap_eq_zero,gap,inf_comm,T.rk_inf_ker S rfl,h w hw.le,
    h u (by simp [u,w.set_other _ _ (Ne.symm ne)]),d,sub_self]

lemma wedge (w) (a : ℝ) : T.ker w ≤
    (B.b w).axis j a ⊔ (B.b w).axis i (c + (w j - a) / r) := by
  rcases le_or_gt a 0 with ha|ha
  · exact (strip ne hr hc h w).trans (le_sup_of_le_right ((B.b w).mono _
      (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hr.le))))
  rcases le_or_gt (w j) a with hw|hw
  · rw [Frame.axis_top _ _ hw,top_sup_eq]; exact le_top
  let u := w.set j (w j - a) (by simpa)
  let S : u.Slice w := .ofInterval _ _ _ _ ha.le le_rfl hw
  apply le_trans ((T.act w).pre_mono (bot_le (a := (B.b w).axis S.i S.a)))
  rw [pre_axis _ S rfl]
  apply le_trans (OrderHomClass.monotone _ (strip ne hr hc h u))
  rw [(B.fits S).axis,(B.fits S).bot,S.shift_other (show i ≠ S.i from ne),add_zero,
    show u j = w j - a by simp [u]]
  exact sup_le_sup le_rfl inf_le_left

lemma shape (w) : T.ker w ≤
    (B.b w).cube.cut {x | -x i + (-x j)/r ≤ c + w j / r} := by
  let f (a : ℝ) := c + (w j - a) / r
  have eq : {x | -x i + (-x j)/r ≤ c + w j / r} =
      ⋂ a : ℚ, ray j a ∪ ray i (f a) := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,mem_union,ray]
    have e : f (-x j) = c + w j / r - (-x j)/r := by rw [add_sub_assoc, ← sub_div]
    have m : Antitone f := fun _ _ h => add_le_add le_rfl
      (div_le_div_of_nonneg_right (sub_le_sub le_rfl h) hr.le)
    rw [← le_sub_iff_add_le, ← e]
    constructor
    · intro h a
      rcases le_total (-x j) a with h'|h'
      · left; exact neg_le.mp h'
      · right; exact neg_le.mp (h.trans (m h'))
    · intro h
      suffices ∀ b < -x j, -x i ≤ f b by
        have fc : Continuous f := by unfold f; fun_prop
        exact ge_of_tendsto (fc.continuousWithinAt (s := Iio (-x j)))
          (eventually_mem_nhdsWithin.mono (fun b hb => this b (show b ∈ Iio _ from hb)))
      intro b hb
      obtain ⟨q,hbq,hq⟩ := exists_rat_btwn hb
      exact (neg_le.mp ((h q).resolve_left (fun l => hq.not_ge (neg_le.mp l)))).trans (m hbq.le)
  rw [eq,Grid.cut_iInter _ (fun _ => (ray_upper ..).union (ray_upper ..))]
  refine le_iInf fun a => ?_
  rw [Grid.cut_union _ (ray_upper ..) (ray_upper ..),Brick.cut,Brick.cut]
  exact wedge ne hr hc h _ _

end
end Street.Action
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
