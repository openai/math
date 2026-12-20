module

public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.GramDiag
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Lattice
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.System
import OAI.NumberTheory.BSD.RADCOM.HMat.Cone
import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Rank Grams of flat cuts

For a Fine pen on a product length category. The Grams of sub- and
quotient-pens are valuations (for pairs of flat cuts with flat meet,
equivalently with flat join). At domain widths these valuations are
PSD monotone and antitone respectively, with continuity along limits
from above.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Eul Filter Topology

variable {C : Sheet} [C.Linear KB] [C.Ab]
variable {T : Tower} {F : Pen T C} {X Y : HMat ℕ → C.Cut}

namespace Pen.Fine

variable [T.BasicLaws] (f : F.Fine)
include f

lemma fine_sub (x : F.FlatCut X) : (F.sub X).Fine :=
  ⟨x.sub f.toLex, f.toLinear.sub x.toStable, f.nonempty⟩

lemma fine_quot (x : F.FlatCut X) : (F.quot X).Fine :=
  ⟨x.quot f.toEx, f.toLinear.quot x.toStable, f.nonempty⟩

lemma fine_cell (x : F.FlatCut X) (y : F.FlatCut Y) (hle : ∀ u ∈ F.dom, X u ≤ Y u) :
    (F.cell X Y).Fine :=
  ⟨x.cell y hle f.toLex, f.toLinear.cell x.toStable y.toStable, f.nonempty⟩

lemma fine_cell_inf (y : F.FlatCut Y) (i : F.FlatCut (X ⊓ Y)) : (F.cell X Y).Fine :=
  let e := (y.cell_inf X).symm
  let h := f.fine_cell i y (fun _ _ => inf_le_right)
  ⟨e.ex_congr h.toEx rfl rfl, e.linear h.toLinear (fun _ h => h), h.nonempty⟩

end Pen.Fine

namespace Tests.Good

variable [T.Laws] [Pen.Laws] [C.Tensor] [C.Compatible KB] [C.Length]
    [C.Biexact] [C.Rectangle] [C.ProductLength]
    {z : Tests T C} (h : z.Good) (f : F.Fine) {w : HMat ℕ}
include h f

lemma gram_quot (x : F.FlatCut X) (w) :
    (F.quot X).gram z Ob.rk w = F.gram z Ob.rk w - (F.sub X).gram z Ob.rk w := by
  have e := h.gram_ses (f.fine_sub x) f (f.fine_quot x) rfl rfl
    (x.incl.mono Set.inter_subset_right) (x.proj.mono Set.inter_subset_left)
    (fun _ hw _ _ => x.shortExact hw) w
  rw [e, add_sub_cancel_left]

lemma gram_cell (x : F.FlatCut X) (y : F.FlatCut Y)
    (hle : ∀ u ∈ F.dom, X u ≤ Y u) (w) :
    (F.cell X Y).gram z Ob.rk w =
      (F.sub Y).gram z Ob.rk w - (F.sub X).gram z Ob.rk w := by
  have e := h.gram_ses (f.fine_sub x) (f.fine_sub y) (f.fine_cell x y hle) rfl rfl
    ((x.subTo y.toStable hle).mono Set.inter_subset_right)
    ((x.cls y.toStable).mono Set.inter_subset_left)
    (fun _ hw _ _ => x.ses_cls_of_le y.toStable hle hw) w
  rw [e, add_sub_cancel_left]

lemma gram_cell_inf (x : F.FlatCut X) (y : F.FlatCut Y) (i : F.FlatCut (X ⊓ Y)) (w) :
    (F.cell X Y).gram z Ob.rk w =
      (F.sub Y).gram z Ob.rk w - (F.sub (X ⊓ Y)).gram z Ob.rk w := by
  have e := h.gram_ses (f.fine_sub i) (f.fine_sub y) (f.fine_cell_inf y i) rfl rfl
    ((i.subTo y.toStable (fun _ _ => inf_le_right)).mono Set.inter_subset_right)
    ((x.cls y.toStable).mono Set.inter_subset_left)
    (fun _ hw _ _ => x.ses_cls y.toStable hw) w
  rw [e, add_sub_cancel_left]

lemma gram_sub_sup_inf (x : F.FlatCut X) (y : F.FlatCut Y) (i : F.FlatCut (X ⊓ Y)) (w) :
    (F.sub (X ⊔ Y)).gram z Ob.rk w + (F.sub (X ⊓ Y)).gram z Ob.rk w =
      (F.sub X).gram z Ob.rk w + (F.sub Y).gram z Ob.rk w := by
  have s := x.sup_of_inf y f.toLex i
  have e := h.gram_iso (f.fine_cell_inf y i) (f.fine_cell x s (fun _ _ => le_sup_left)) rfl
    ((x.cell_sup y.toStable).mono Set.inter_subset_left) w
  rw [h.gram_cell_inf f x y i, h.gram_cell f x s (fun _ _ => le_sup_left)] at e
  rw [← sub_add_cancel ((F.sub (X ⊔ Y)).gram z Ob.rk w) ((F.sub X).gram z Ob.rk w), ← e]
  abel

lemma gram_quot_sup_inf (x : F.FlatCut X) (y : F.FlatCut Y) (i : F.FlatCut (X ⊓ Y)) (w) :
    (F.quot (X ⊔ Y)).gram z Ob.rk w + (F.quot (X ⊓ Y)).gram z Ob.rk w =
      (F.quot X).gram z Ob.rk w + (F.quot Y).gram z Ob.rk w := by
  rw [h.gram_quot f (x.sup_of_inf y f.toLex i), h.gram_quot f i, h.gram_quot f x, h.gram_quot f y,
    sub_add_sub_comm, h.gram_sub_sup_inf f x y i]
  abel

variable [GramTheory]

lemma gram_sub_mono (x : F.FlatCut X) (y : F.FlatCut Y) (hle : ∀ u ∈ F.dom, X u ≤ Y u)
    (hw : w ∈ F.dom) :
    (F.sub X).gram z Ob.rk w ≤ (F.sub Y).gram z Ob.rk w := by
  rw [← sub_nonneg, ← h.gram_cell f x y hle]
  exact h.gram_nonneg (f.fine_cell x y hle) hw

lemma gram_quot_anti (x : F.FlatCut X) (y : F.FlatCut Y) (hle : ∀ u ∈ F.dom, X u ≤ Y u)
    (hw : w ∈ F.dom) :
    (F.quot Y).gram z Ob.rk w ≤ (F.quot X).gram z Ob.rk w := by
  rw [h.gram_quot f y, h.gram_quot f x]
  exact sub_le_sub_left (h.gram_sub_mono f x y hle hw) _

lemma gram_tr (hw : w ∈ F.dom) :
    (F.gram z Ob.rk w).tr = ∑ i ∈ F.supp,
      ((F.obj (w + HMat.diagId {i})).rk - (F.obj w).rk) := by
  rw [(F.gram_on ..).tr]
  exact Finset.sum_congr rfl fun _ hi => h.diagonal_gram f hw hi

omit h [C.Ab] [T.Laws] [Pen.Laws] [C.Tensor] [C.Compatible KB] [C.Length]
    [C.Biexact] [C.Rectangle] [C.ProductLength] [GramTheory] in
private lemma forward (hw : w ∈ F.dom) {i} (hi : i ∈ F.supp) :
    w + HMat.diagId {i} ∈ F.dom :=
  f.add_step hw ((HMat.on_diagId _).mono (Finset.singleton_subset_iff.mpr hi)) (.axis _)

lemma gram_of_rank_zero (hw : w ∈ F.dom) (h0 : ∀ u ∈ F.dom, (F.obj u).rk = 0) :
    F.gram z Ob.rk w = 0 := by
  rw [← HMat.tr_eq_zero (h.gram_nonneg f hw), h.gram_tr f hw]
  exact Finset.sum_eq_zero fun i hi => by rw [h0 w hw, h0 _ (forward f hw hi), sub_self]

lemma gram_tr_sub (x : F.FlatCut X) (hw : w ∈ F.dom) :
    ((F.sub X).gram z Ob.rk w).tr = ∑ i ∈ F.supp,
      (len (X (w + HMat.diagId {i})) - len (X w)) := by
  rw [h.gram_tr (f.fine_sub x) hw]
  exact Finset.sum_congr rfl fun i hi => congrArg₂ (· - ·)
    (Ob.rk_sub (x.le (forward f hw hi))) (Ob.rk_sub (x.le hw))

lemma gram_sub_bot (hw : w ∈ F.dom) : (F.sub ⊥).gram z Ob.rk w = 0 :=
  h.gram_of_rank_zero (f.fine_sub f.toSeparated.flatCut_bot) hw fun _ _ =>
    (Ob.rk_sub bot_le).trans Cut.len_bot

lemma gram_quot_full (hw : w ∈ F.dom) : (F.quot F.full).gram z Ob.rk w = 0 :=
  h.gram_of_rank_zero (f.fine_quot f.flatCut_full) hw fun _ _ =>
    (Ob.rk_quot le_rfl).trans (sub_self _)

lemma gram_sub_full (hw : w ∈ F.dom) :
    (F.sub F.full).gram z Ob.rk w = F.gram z Ob.rk w := by
  rw [eq_comm, ← sub_eq_zero, ← h.gram_quot f f.flatCut_full, h.gram_quot_full f hw]

variable {α : Type*} {l : Filter α} {U : α → HMat ℕ → C.Cut}
    (u : ∀ i, F.FlatCut (U i)) (x : F.FlatCut X)
    (hle : ∀ i a, a ∈ F.dom → X a ≤ U i a)
    (ht : ∀ a ∈ F.dom, Tendsto (fun i => U i a) l (𝓝 (X a)))
include u x hle ht

lemma tendsto_gram_sub_of_le (hw : w ∈ F.dom) :
    Tendsto (fun i => (F.sub (U i)).gram z Ob.rk w) l (𝓝 ((F.sub X).gram z Ob.rk w)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm fun i =>
    HMat.norm_le_tr (sub_nonneg.mpr (h.gram_sub_mono f x (u i) (hle i) hw))
  simp only [HMat.tr_sub, h.gram_tr_sub f (u _) hw, h.gram_tr_sub f x hw]
  have ha a (ha : a ∈ F.dom) : Tendsto (fun i => len (U i a)) l (𝓝 (len (X a))) :=
    (continuous_len.tendsto _).comp (ht a ha)
  exact tendsto_sub_nhds_zero_iff.mpr <|
    tendsto_finsetSum _ fun _ hi => (ha _ (forward f hw hi)).sub (ha _ hw)

lemma tendsto_gram_quot_of_le (hw : w ∈ F.dom) :
    Tendsto (fun i => (F.quot (U i)).gram z Ob.rk w) l (𝓝 ((F.quot X).gram z Ob.rk w)) := by
  simp only [h.gram_quot f (u _), h.gram_quot f x]
  exact tendsto_const_nhds.sub (h.tendsto_gram_sub_of_le f u x hle ht hw)

end Tests.Good
end OAI.NumberTheory.BSD.RADCOM
