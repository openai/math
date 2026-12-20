module
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.Choose
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.Trial
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TensorStack
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Send
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.LinkTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp

/-!
# Boosting a trial with a spectator

Tensor a record display by a whole-object spectator slice. It remains
a valid display. Grade commutes with amplifying a flag. Use a grid-rich
spectator of required size to normalize the chosen grade to unit rank.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Choose
open Sheet Ob Cut Arr MRP C10 OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {J Λ : Type} [Fintype J] [Fintype Λ]

omit [C.Rectangle] [Fintype J] in
private theorem lane_tensor (X : C.Stack Λ) (Z : C.Ob) (l) :
    (X.tensorRight Z).inc l ⊚ (X.tensorRight Z).pr l = (X.inc l ⊚ X.pr l) * Z.id := by
  rwₒ [Stack.tensorRight_inc, Stack.tensorRight_pr, ← comp_mul_comp, id_comp]

section

variable {t : Test C J} {X : C.Stack Λ} {π : Λ → Equiv.Perm J}

private def tensor (d : Display t X π) (Z : C.Ob) : Display t (X.tensorRight Z) π where
  Y r := (d.Y r).tensorRight Z
  slice r := d.slice r * Z.whole

private theorem hi_tensor (Z : C.Ob) (r : Record J) :
    t.recHi (X.tensorRight Z) π r = t.recHi X π r * Z.full := by
  simp only [Test.recHi, Stack.tensorRight_inc, im_mul, im_id, finset_sup_mul, mul_assoc]

variable [C.Ab] [C.Biexact] {d : Display t X π}

private theorem tensor_valid (h : d.Valid) (Z : C.Ob) : (tensor d Z).Valid := by
  refine ⟨h.test, fun r => ?_⟩
  let s := h.shows_at r
  change t.Shows _ _ _ ((d.Y r).tensorRight Z) (d.slice r * Z.whole)
  exact {
    valid := s.valid.mul Z.valid_whole
    host := by rw [Slice.host_mul, s.host, mul_assoc]; rfl
    obj := by rw [Slice.obj_mul, s.obj]; rfl
    hi := by rw [Slice.hi_mul, s.hi, hi_whole, hi_tensor]
    lo := by
      rw [s.valid.lo_mul_whole, s.lo]
      simp only [Test.recLo, Stack.tensorRight_inc, im_mul, im_id, finset_sup_mul, mul_assoc]
    over := fun l => by
      rw [lane_tensor, lane_tensor, ← mul_assoc]
      exact (s.over l).mul Z.valid_whole.over_id
  }

variable [C.Length] [C.Complete] [C.ProductLength] [RecordLaws]

private theorem grade_tensor (h : d.Valid) (Z : C.Ob) (r : Record J) (F : X.total.Flag) :
    (tensor d Z).grade r (X.total.lFlag Z F) =
      (d.Y r).total.lFlag Z (d.grade r F) := by
  have pv : t.prev (X.tensorRight Z) π r = t.prev X π r * Z.full := by
    rw [Test.prev, Test.prev, finset_sup_mul]
    exact congrArg _ (funext fun _ => hi_tensor Z _)
  refine atCut_ext fun a => ?_
  rw [(RecordLaws.laws (tensor_valid h Z)).atCut, Display.gradeCut, pv]
  change (d.slice r * Z.whole).push
      (_ ⊔ _ * ((X.total.lFlag Z F).atCut a)) =
    ((d.Y r).total.lFlag Z (d.grade r F)).atCut a
  rw [atCut_lFlag, ← mul_assoc, ← sup_mul_cut,
    (h.shows_at r).valid.push_mul_any (V := Z.full) Z.valid_whole _ le_rfl,
    push_whole, inf_idem, atCut_lFlag, (RecordLaws.laws h).atCut]
  · rfl
  · rw [(h.shows_at r).host]
    refine sup_le (Finset.sup_le fun q _ => ?_) ?_
    · rw [← (h.shows_at q).host, ← (h.shows_at q).hi]
      exact (h.shows_at q).valid.hi_le
    · rw [full_mul]; exact mul_le_mul' le_rfl (F.atCut_le a)
end

variable [C.Length] [C.Complete] [C.Ab] [C.Biexact] [C.ProductLength]
  {N : Sheet} [N.Tensor] [N.Rectangle]
  {B : Backdrop C} {Φ : N.Map C} [Φ.PP] [Φ.Sym] [Φ.Rect]
  [LinearOrder Λ] {r : ℕ} {K γ η : ℝ} {n : ℕ}

namespace Trial
variable {T : Trial Φ B J Λ r}

private def boost (T : Trial Φ B J Λ r) (z : Φ.Link) : Trial Φ B J Λ r where
  E := T.E.tensorRight z.src
  X := T.X.tensorRight z.tgt
  y := T.y * z
  F := T.X.total.lFlag z.tgt T.F
  π := T.π
  R := T.R
  a := T.a
  d := tensor T.d z.tgt

variable [RecordLaws]

private theorem Warm.boost (w : T.Warm K γ η n) (z : Φ.Link) (hz : 0 < z.tgt.rk) :
    (T.boost z).Warm K γ η n where
  link := by
    obtain ⟨p,l⟩ := w.link
    exact ⟨_, l.tensorRight z⟩
  level t := by
    obtain ⟨p,l⟩ := w.link
    obtain ⟨U,hu,e⟩ := w.level t
    refine ⟨U * z.src.full, ?_, ?_⟩
    · change _ ≤ (T.E.total * z.src).full; wt
    · change (T.X.total.lFlag _ T.F).atCut t = (T.y * z).cut _
      rw [atCut_lFlag, e, T.y.cut_mul z (l.src.symm ▸ hu) le_rfl, z.cut_full]
  record := tensor_valid w.record _
  cap := (via_lFlag ..).inCap w.cap
  width := by
    change (PermObj.mk ((T.d.Y T.R).tensorRight z.tgt) T.a.τ
      ((tensor T.d z.tgt).grade T.R (T.X.total.lFlag z.tgt T.F))).GoodWidth K γ n
    rw [grade_tensor w.record, ← link_tensorRight_flagTo]
    exact w.width.send ((T.d.Y T.R).linked_tensorRight z.tgt) z.tgt.scale_tensorRight hz
  close := by
    change dist
      (((T.d.Y T.R).tensorRight z.tgt).gradedFlag
        ((tensor T.d z.tgt).grade T.R (T.X.total.lFlag z.tgt T.F)))
      ((tensor T.d z.tgt).grade T.R
        ((T.X.tensorRight z.tgt).gradedFlag (T.X.total.lFlag z.tgt T.F))) ^ 2 ≤
      _ * ((T.d.Y T.R).total * z.tgt).rk
    rw [Stack.tensorRight_graded_lFlag T.X,
      grade_tensor w.record, grade_tensor w.record, Stack.tensorRight_graded_lFlag]
    refine ((via_lFlag ..).dist_map_sq _ _).le.trans ?_
    rw [rk_mul]
    exact (mul_le_mul_of_nonneg_left w.close hz.le).trans_eq (by ring)

public theorem Warm.normalize [N.Length] [N.Linear KB] [Φ.Total] [Φ.LengthPreserving]
    (w : T.Warm K γ η n) (grid : GridRich N) :
    ∃ T' : Trial Φ B J Λ r, T'.Warm K γ η n ∧
      T'.arena.lane.total.rk = 1 ∧ Spectator B T'.arena T'.G := by
  have hp : 0 < (T.d.Y T.R).total.rk := w.width.pos
  obtain ⟨z,g,hg,e⟩ :
      ∃ (z : Φ.Link) (g : WordGrid z.src ((Fin r × Bool) ⊕ Unit) Unit), g.Valid ∧
        z.tgt.rk = ((T.d.Y T.R).total.rk)⁻¹ := by
    obtain ⟨P,g,e,hg⟩ := grid ((Fin r × Bool) ⊕ Unit) _ (inv_pos.mpr hp)
    refine ⟨Φ.link P, ?_⟩
    rw [Φ.scaleLen_one.rk_tgt, one_mul, Φ.src_link (by wt)]
    exact ⟨g,hg,e⟩
  refine ⟨T.boost z, w.boost z (e.symm ▸ inv_pos.mpr hp), ?_, ?_⟩
  · change ((T.d.Y T.R).total * z.tgt).rk = 1
    rw [rk_mul, e, mul_inv_cancel₀ hp.ne']
  obtain ⟨p,l⟩ := w.link
  have s := w.record.shows_at T.R
  refine ⟨T.y, z, T.d.slice T.R, g, T.d.Y T.R, rfl, s.valid, ?_, rfl,
    s.obj, rfl, hg, fun _ => lane_tensor .., ?_⟩
  · rw [s.host, l.tgt]; rfl
  · intro a t
    have cut :
        (T.boost z).G.atCut t = T.G.atCut t * z.tgt.full := by
      have H := grade_tensor w.record z.tgt T.R T.F
      exact (congrArg (fun F => atCut F t) H).trans (atCut_lFlag ..)
    change ((T.d.Y T.R).total.id * a.arr).map ((T.boost z).G.atCut t) ≤ (T.boost z).G.atCut t
    have ha := a.on
    rw [cut, map_id_mul (T.G.atCut_le t) (by wt)]
    exact mul_le_mul' le_rfl (by wt)

end Trial
end OAI.NumberTheory.BSD.RADCOM.C11.Choose
