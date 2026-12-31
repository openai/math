module

public import OAI.NumberTheory.Langlands.ED.Rigid
public import OAI.NumberTheory.Langlands.ED.Square
public import OAI.NumberTheory.Langlands.ED.Realize
import OAI.NumberTheory.Langlands.ED.Width.WidthPolar
import OAI.NumberTheory.Langlands.ED.TE.TowerMaps

/-!
# Constructing the line and arrow data

From the parallelogram identity and countability.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG QC Line

variable [Curve] [OriginData]

section Lines

variable [CurveSquare] {d e : Type} [Fintype d] [Fintype e]

set_option backward.isDefEq.respectTransparency.types false in
lemma exists_pic :
    ∃ f : Width d →+ Pic (TE d), ∀ x, f (Width.sq x) = thetaClass (TE.eval x) := by
  refine Width.exists_lift _ (CurveSquare.zero _ (by simp)) (fun x y =>
    CurveSquare.parallelogram _ _ _ _ ?_ ?_) ?_
  · rw [TE.eval_add]
    exact fun _ => rfl
  · rw [TE.eval_sub]
    exact fun _ => rfl
  · intro x
    have h : GaussRat.I • x = gi • x := by
      funext i
      change GaussRat.I * x i = gi • x i
      rw [Algebra.smul_def]
      congr 1
      change _ = GaussRat.ofInt gi
      ext <;> simp [gi]
    rw [h, TE.eval_smul, CurveSquare.rotate_comp]

def pic : Width d →+ Pic (TE d) := exists_pic.choose

lemma pic_sq (x : d → GaussRat) : pic (Width.sq x) = thetaClass (TE.eval x) :=
  exists_pic.choose_spec x

lemma pic_pull (T : Matrix d e GaussRat) (W : Width d) :
    Pic.pull (TE.change T) (pic W) = pic (W.pull T) := by
  induction W using Width.sq_induction with
  | square => rw [Width.sq_pull, pic_sq, pic_sq, ← thetaClass_comp, TE.change_eval]
  | add W V h k => rw [map_add, map_add, h, k, Width.add_pull, map_add]
  | neg W h =>
    rw [map_neg, map_neg, h, show (-W).pull T = _ from map_neg (Width.pullLinear ℚ T) W, map_neg]
    rfl

lemma pic_sum (W : Width d) (V : Width e) :
    Pic.pull (TE.restrict Sum.inl) (pic W) +
      Pic.pull (TE.restrict Sum.inr) (pic V) = pic (W.sum V) := by
  classical
  rw [← TE.change_fromCols_left, ← TE.change_fromCols_right, pic_pull, pic_pull,
      Width.pull_fst, Width.pull_snd, ← map_add, ← Width.sum_eq_add]

def obj (W : Width d) : Line (TE d) := (pic W).rep

lemma cls_obj (W : Width d) : (obj W).cls = pic W := Pic.cls_rep _

def base (W : Width d) : (obj W).Frame (TE.origin d) :=
  (Frame.nonempty _ _).some

public theorem exists_lineData : ∃ _ : LineData, Rigid := by
  let u (D : Type) [Fintype D] := exists_to (Frame.one _) (base (0 : Width D))
    (by rw [cls_one, cls_obj, map_zero])
  let m {D : Type} [Fintype D] (W V : Width D) :=
    exists_to ((base W).mul (base V)) (base (W + V)) (by simp [cls_obj])
  let v {D : Type} [Fintype D] (x : D → GaussRat) := exists_to
    (Walk.framePull _ (TE.eval_origin x) thetaFrame) (base (Width.sq x))
    (by rw [cls_obj, pic_sq]; rfl)
  let p {D E : Type} [Fintype D] [Fintype E] (T : Matrix D E GaussRat) (W : Width D) :=
    exists_to (Walk.framePull _ (TE.change_origin T) (base W)) (base (W.pull T))
      (by rw [← Pic.pull_cls, cls_obj, cls_obj, pic_pull])
  let b {D E : Type} [Fintype D] [Fintype E] (W : Width D) (V : Width E) :=
    exists_to
      ((Walk.framePull (x := TE.origin (D ⊕ E)) (TE.restrict Sum.inl) rfl (base W)).mul
        (Walk.framePull (TE.restrict Sum.inr) rfl (base V)))
      (base (W.sum V))
      (by rw [cls_mul, ← Pic.pull_cls, ← Pic.pull_cls, cls_obj, cls_obj, cls_obj, pic_sum])

  let l : LineData :=
    { L := obj
      frame := base
      unitIso := fun _ _ => (u _).choose
      mulIso := fun _ _ => (m _ _).choose
      evalIso := fun _ => (v _).choose
      pullIso := fun _ _ => (p _ _).choose
      boxIso := fun _ _ => (b _ _).choose }
  exact ⟨l, {
    unit := fun _ _ => (u _).choose_spec
    mul := fun _ _ => (m _ _).choose_spec
    eval := fun _ => (v _).choose_spec
    pull := fun _ _ => (p _ _).choose_spec
    box := fun _ _ => (b _ _).choose_spec }⟩

end Lines

section Arrows

open LineData
variable [LineData]

public theorem exists_division
    (h : ∀ {d : Type} [Fintype d] (W V : Width d),
      Countable ((L W).sheaf ⟶ (L V).sheaf)) :
    ∃ _ : Division, Nonempty Realize := by
  let r {d : Type} [Fintype d] (W V : Width d) :=
    (equivShrink.{0} ((L W).sheaf ⟶ (L V).sheaf)).symm
  let D : Division :=
    { Arrow := fun W V => Shrink ((L W).sheaf ⟶ (L V).sheaf)
      group := fun W V => (r W V).addCommGroup
      vector := fun W V => (r W V).addEquiv.module K0
      countable := fun W V => (r W V).injective.countable
      id := fun W => (r W W).symm (𝟙 _)
      comp := fun f g => (r _ _).symm (r _ _ f ≫ r _ _ g)
      tensor := fun f g => (r _ _).symm ((mulIso ..).inv ≫ tensorHom (r _ _ f) (r _ _ g) ≫
        (mulIso ..).hom)
      box := fun f g => (r _ _).symm ((boxIso ..).inv ≫ tensorHom
        ((QC.pull (TE.restrict Sum.inl)).map (r _ _ f))
        ((QC.pull (TE.restrict Sum.inr)).map (r _ _ g)) ≫ (boxIso ..).hom)
      pull := fun T f => (r _ _).symm ((pullIso T _).inv ≫
        (QC.pull (TE.change T)).map (r _ _ f) ≫ (pullIso T _).hom)
      s := fun _ i => (r _ _).symm ((Sec.ofHom (axisSec i thetaS)).right _ ≫ (mulIso ..).hom)
      t := fun _ i => (r _ _).symm ((Sec.ofHom (axisSec i thetaT)).right _ ≫ (mulIso ..).hom) }
  refine ⟨D, ⟨{
    realize := fun {_} _ {W V} => (r W V).addEquiv.linearEquiv K0
    realize_id := fun _ => (r _ _).apply_symm_apply _
    realize_comp := fun _ _ => (r _ _).apply_symm_apply _
    realize_tensor := fun _ _ => (r _ _).apply_symm_apply _
    realize_box := fun _ _ => (r _ _).apply_symm_apply _
    realize_pull := fun _ _ _ _ => (r _ _).apply_symm_apply _
    realize_s := ?_
    realize_t := ?_ }⟩⟩
  all_goals
    intros
    change (r _ _ ((r _ _).symm _)).app _ _ = _
    rw [Equiv.apply_symm_apply]
    rfl

end Arrows

end OAI.NumberTheory.Langlands.ED
