module

public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
public import OAI.NumberTheory.BSD.C11.Script.Grading
public import OAI.NumberTheory.BSD.C11.H.Spect.Script
public import OAI.NumberTheory.BSD.C11.Mural.Grid
import OAI.NumberTheory.BSD.C11.Script.GradeAPI
import OAI.NumberTheory.BSD.C11.GradeColumn.Warp
import OAI.NumberTheory.BSD.C11.H.Spect.Pressure
import OAI.NumberTheory.BSD.Prob.Degree.Ops

/-!
# Spectators through grading

Interval calls sum over pieces; tensor pieces are exactly
the corner intervals covered by `Spect.corners`. On a
tensor for which the second probe is zero, so is the shift on each
second-factor cell. The equality on calls for regular intervals
in each active cell now gives such an equality after grading.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.Degree

-- Interval version of Degree.call_pi.
lemma callBetween_pi {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]
    (D : ∀ i, Degree (M i)) {a b : LatPi M} (ha : (pi D).reg a) (hab : a ≤ b) (t : ℝ) :
    (pi D).callBetween a b t = ∑ i, (D i).callBetween (a i) (b i) t := by
  let rate i x := (D i).d x - (D i).d (a i) - t * (len x - len (a i))
  have obj x (hx : (pi D).reg x) :
      (pi D).d x - (pi D).d a - t * (len x - len a) = ∑ i, rate i (x i) := by
    simp [rate, d_pi _ hx, d_pi _ ha, WProd.len_eq, mul_sub,
      Finset.mul_sum, Finset.sum_sub_distrib]
  apply le_antisymm
  · refine (pi D).callBetween_le ha hab fun x hx hax hxb => ?_
    rw [obj x hx]
    exact Finset.sum_le_sum fun i _ => (D i).le_callBetween (hx i) (hax i) (hxb i) t
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hsum⟩ := exists_small_errors ι hε
    have approx (i : ι) : ∃ x, (D i).reg x ∧ a i ≤ x ∧ x ≤ b i ∧
        (D i).callBetween (a i) (b i) t - δ < rate i x := by
      by_contra! hh
      exact (sub_lt_self _ hδ).not_ge ((D i).callBetween_le (ha i) (hab i) hh)
    choose x hx hax hxb hx' using approx
    let y : LatPi M := WProd.mk x
    have hy : (pi D).reg y := hx
    have hy' := (pi D).le_callBetween (a := a) (b := b) hy hax hxb t
    rw [obj y hy] at hy'
    refine le_trans ?_ (add_le_add hy' hsum.le)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => sub_le_iff_le_add.mp (hx' i).le

lemma Grades.callBetween {ι : Type} [PartialOrder ι] [Fintype ι]
    {C : Stage} [C.Full] {X Y : C.Obj} {m : Mural ι X Y} {q : ι → ℝ}
    {D : Degree X.Cut} {E : Degree Y.Cut} (g : D.Grades E m q)
    {a b} (ha : E.reg a) (hab : a ≤ b) (hb : E.reg b) (t : ℝ) :
    E.callBetween a b t =
      ∑ i, D.callBetween (m.back i a) (m.back i b) (t + q i) := by
  have h := g.fullEmbedding_pack.callBetween (m.unpack a) (m.unpack b)
  rw [(g.split ha).pack_unpack, (g.split hb).pack_unpack] at h
  have ha' := (g.reg a).mp ha |>.2
  have hab' := m.pack_gc.monotone_u hab
  rw [h, Net.gShift, callBetween_pi]
  case ha => exact ha'
  case hab => exact hab'
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [callBetween_shift,
      callBetween_interval, Pi.neg_apply, sub_neg_eq_add]
  · rfl
  · exact ha' i
  · exact hab' i
  · exact ha' i
  · exact hab' i

end OAI.NumberTheory.BSD.Degree

namespace OAI.NumberTheory.BSD.Rect.Spect

open Obj

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]
  {ι κ : Type} [PartialOrder ι] [PartialOrder κ]
  [Fintype ι] [Fintype κ] {X Y X' Y' : C.Obj}
  {D : Degree X.Cut} {E : Degree Y.Cut} {F : Degree (X ⊗ₒ Y).Cut}
  {D' : Degree X'.Cut} {E' : Degree Y'.Cut} {F' : Degree (X' ⊗ₒ Y').Cut}
  {m : Mural ι X X'} {n : Mural κ Y Y'}
  {q : ι → ℝ} {r : κ → ℝ}

lemma grades (hs : (X.rect Y).Spect D F) (g : (X.rect Y).Grid D E F)
    (hd : D.Grades D' m q) (he : E.Grades E' n r)
    (hf : F.Grades F' (m.tens n) (fun ij => q ij.1 + r ij.2))
    (hE : ∀ z, E.d z = 0) (hr : ∀ j, r j = 0)
    (hF : F.RegularUSC) :
    (X'.rect Y').Spect D' F' := by
  have g' := g.grades hd he hf
  intro a b ha hb hab t
  rw [hf.callBetween (g'.reg_left ha) ((X'.rect Y').left_mono hab) (g'.reg_left hb),
      hd.callBetween ha hab hb, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : ∑ j, n.net.wt j = total Y'.Cut := by
    rw [n.net.sum_wt_top, Cut.len_bot, sub_zero]
    exact n.vol_eq
  rw [← hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hr, add_zero, m.back_left, m.back_left]
  exact hs.corners g hE hF (hd.reg_back ha i) (hd.reg_back hb i) (hd.flat.reg_hi i)
    (m.back_mono i hab) (m.back_le_hi ..) (he.flat.reg_lo j)
    (he.flat.reg_hi j) (n.net.lo_le_hi j) _

end OAI.NumberTheory.BSD.Rect.Spect

namespace OAI.NumberTheory.BSD.C11.Script

variable {G : Stage} [G.Tensor] [G.Full] [G.TensorFlat] [G.TensorVol]
  {X Y : G.Obj} {ι : Type} {J : Type} [PartialOrder J] [Fintype J]
  {m : Mural J X Y} {S : Script X ι} {T : Script Y ι}
  {b : Book m} {q : J → QHerm ι}

theorem Grading.spect [Fintype ι]
    (h : S.Grading T b q) (hw : S.Warps) (hs : S.Spect)
    (husc : ∀ w s x, (((S.col w).d s).probe x).RegularUSC) :
    T.Spect := by
  intro u v s' t' x
  let w := u.onLeft X
  let z := v.onLeft X
  let s := Sheet.copies w.leftObj s'.idx
  let t := Sheet.copies z.leftObj t'.idx
  have cs := (b.mur w).columns_sheet s s' (.refl _)
  have ct := (b.mur z).columns_sheet t t' (.refl _)
  exact fun _ _ => Rect.Spect.grades
    (hs w.left z.left s t x)
    ((hw.qgrid w.left z.left s t) x 0)
    (((h.col w).probe x).columns cs)
    (((h.col z).probe 0).columns ct)
    ((h.probe_add w z x 0).columns (cs.tens ct))
    (fun _ => by rw [QDegree.d_probe, QHerm.eval_zero_vec])
    (fun _ => QHerm.eval_zero_vec _)
    (husc _ _ _)

end OAI.NumberTheory.BSD.C11.Script
