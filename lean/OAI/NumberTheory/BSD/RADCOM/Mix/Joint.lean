module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.Defs
import OAI.NumberTheory.BSD.RADCOM.Mix.Width
import OAI.NumberTheory.BSD.RADCOM.C13.MixedProduct

/-!
# Mix as exterior product
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

variable {T : Tower} {W : Coh} {a : ℕ} {b c : Frame a}

lemma Frame.Apart.dom (hd : b.Apart c) :
    (b ⊔ c).dom = Pen.hull (b.axes ∪ c.axes) (Pen.boxDom b.dom c.dom) := by
  simpa only [Frame.axes, Frame.dom, Frame.mark_sup, Frame.aux_sup, add_zero] using
    (mixedDom.product hd.disj hd.left.disj hd.right.disj
      HMat.Width.zero HMat.Width.zero).symm

lemma Frame.valid_aux (hm : b.mark = ∅) : b.Valid := by
  cases b with
  | mk i s =>
    change i = ∅ at hm
    simp [hm]

lemma Frame.axes_aux (hm : b.mark = ∅) : b.axes = b.aux := by simp [axes, hm]

lemma Frame.dom_aux (hm : b.mark = ∅) : b.dom = Pen.all b.aux := by
  unfold dom
  rw [hm, mixedDom.empty_left]

variable (M : Mix T W a) [W.Strict] [M.Laws]

lemma joint (hd : b.Apart c) :
    (M.pen (b ⊔ c)).Joint (M.pen b) (M.pen c) where
  supp := by rw [M.supp hd.valid, M.supp hd.left, M.supp hd.right, Frame.axes_sup]
  disjoint := by rw [M.supp hd.left, M.supp hd.right]; exact hd.disj
  mem hu hv :=
    (((M.mem_dom hd.left).mp hu).add ((M.mem_dom hd.right).mp hv) hd).mem _
  obj hu hv := M.obj_add hd ((M.mem_dom hd.left).mp hu) ((M.mem_dom hd.right).mp hv)
  map hu hu' hv hv' := M.map_mul hd
    ((M.mem_dom hd.left).mp hu) ((M.mem_dom hd.left).mp hu')
    ((M.mem_dom hd.right).mp hv) ((M.mem_dom hd.right).mp hv')

lemma product (hd : b.Apart c) :
    (M.pen (b ⊔ c)).Product (M.pen b) (M.pen c) where
  toJoint := M.joint hd
  dom := by rw [M.dom hd.valid, M.dom hd.left, M.dom hd.right,
    M.supp hd.left, M.supp hd.right, hd.dom]

lemma product_split (h : b.Valid) :
    (M.pen b).Product (M.pen ⟨b.mark,∅⟩) (M.pen ⟨∅,b.slots⟩) := by
  simpa only [Frame.split] using M.product h.split

lemma supp_aux (hm : b.mark = ∅) : (M.pen b).supp = b.aux :=
  (M.supp (Frame.valid_aux hm)).trans (Frame.axes_aux hm)

lemma dom_aux (hm : b.mark = ∅) : (M.pen b).dom = Pen.all b.aux :=
  (M.dom (Frame.valid_aux hm)).trans (Frame.dom_aux hm)

variable [W.C.Linear KB] [M.Linear]

lemma family (hm : b.mark = ∅) : (M.pen b).Family := by
  have v := Frame.valid_aux hm
  exact ⟨M.ex v, M.linear v, M.all_bundle v, by rw [M.dom_aux hm, M.supp_aux hm]⟩

lemma isOne : (M.pen ⊥).IsOne where
  toEx := M.ex Frame.valid_bot
  toLinear := M.linear Frame.valid_bot
  supp := (M.supp Frame.valid_bot).trans Frame.axes_bot
  dom := by
    rw [M.dom_aux Frame.mark_bot, Frame.aux_bot]
    ext u
    change u.Width ∅ ↔ u = 0
    constructor
    · intro hu
      apply HMat.ext
      apply QMat.ext
      intro i j
      exact hu.on.rows.eq_zero (by simp) _
    · rintro rfl
      exact .zero
  obj := M.unit

end OAI.NumberTheory.BSD.RADCOM.Mix
