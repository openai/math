module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireValid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Darts.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fund

/-!
Leaf voucher for layouts by darts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat LegTwist _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Invoice

variable {C : Context} {W : WX C}

namespace Darts

variable {p q : W.Pose} {D : W.α → Dart}
variable (h : W.Darts p q D) {i : W.I}

def cost (i : W.I) : W.Depth := ⟨_,h.ctrl.share (fun j => W.k j i)⟩

lemma cost_nonneg (i) : 0 ≤ h.cost i := fun j => (D j).share_nonneg _

lemma total_le (j) : Invoice.total p.root h.cost j ≤ (D j).reserve := by
  rw [Invoice.total,Ctrl.sum_apply]
  simpa only [Finset.sum_map] using!
    (D j).sum_share_le ((Finset.univ.erase p.root).map (W.k j))

private def scale : W.Depth := ⟨_, h.X.geo.scale⟩

private lemma scale_ok : Invoice.Scale h.scale :=
  ⟨fun j => (h.X.valid j).pos,h.X.geo.inv_scale⟩

private def delta (i : W.I) : W.Depth := mass (h.X.base i) - mass (h.offset i)

section extra

variable (out : i ∉ p.leaves) (added : i ∈ q.leaves)

include h out added

private lemma extra (j) : W.k j i ∈ (D j).extra :=
  Finset.mem_sdiff.mpr ⟨(h.Y.mem_leaves j i).mpr added,(h.X.mem_leaves j i).not.mpr out⟩

private lemma delta_eq (j) :
    h.delta i j = (D j).Y.width (W.k j i) - ((D j).Y.star.spoke (W.k j i)).mass := by
  rw [delta,Ctrl.sub_apply,Ctrl.mass_apply,Sample.base_apply,(h.valid j).trim.base,
    Ctrl.mass_apply,h.offset_apply,(D j).offset_mem ((h.valid j).extra (h.extra out added j))]
  rfl

private lemma delta_ok : Invoice.Scale (h.delta i) := by
  constructor
  · intro j
    rw [h.delta_eq out added]
    exact sub_pos.mpr ((h.valid j).gap _ (h.extra out added j))
  · exact (ExpLin.comp h.gap (fun j => ⟨(j,W.k j i),h.extra out added j⟩)).congr
      (fun j => congrArg Inv.inv (h.delta_eq out added j).symm)

end extra

/-- Voucher at each non-hub axis, allowing even additional hub cuts.
In the lower test we needn't (and here don't) count the spectators or
the added leaves. -/
lemma voucher (g : Glass C.R) (a : W.Cap) {ps} (r : h.Rows ps) (n : i ≠ p.root)
    {U : Set W.I} {dir : Dir} (count : i ∉ p.leaves → i ∈ U → dir = .high) :
    Voucher (RΓ (W.XG g h.box.w)) dir (W.margins h.valid_word)
      ps (h.dAt a) U p.root i (h.cost i) := by
  by_cases m : i ∈ p.leaves
  · refine voucher_active h.valid_word g n h.scale_ok (h.position n a) (h.margin_ne n)
      (r.focus _ m) (h.offset_nonneg _) (h.X.spoke m) ?_ ?_ ?_
    · intro j; rw [h.seam_eq m,Ctrl.sub_apply,add_sub_cancel,h.X.seam_apply m]
    · exact fun j => (D j).core_le_share ((h.X.mem_leaves j i).mpr m)
    · exact fun j => (h.valid j).offset_le_share ((h.X.mem_leaves j i).mpr m)
  by_cases added : i ∈ q.leaves
  · exact voucher_added h.valid_word g (h.delta_ok m added) (h.position n a) (h.margin_ne n)
      (r.away _ n m) (h.offset_nonneg _) (count m) (by simp [delta])
      (fun j => (h.valid j).extra_le_share (h.extra m added j))
  exact voucher_spectator h.valid_word g ((h.offset_out added) ▸ h.position n a)
    (h.margin_ne n) (r.away _ n m) (count m) (h.mass_out n m) (h.cost_nonneg _)

lemma budget_high {a : W.Cap} (m : h.wireBox.High a) :
    Invoice.total p.root h.cost ≤ budget .high (W.margins h.valid_word) (h.dAt a) p.root := by
  intro j
  apply (h.total_le j).trans
  rw [budget,wt_high,Ctrl.sub_apply,h.mass_root,h.margin_root]
  have t := m j
  rw [h.shows.ceil,(h.valid j).ceil_eq] at t
  linarith only [t]

lemma budget_low {a : W.Cap} (m : h.wireBox.Low a) :
    Invoice.total p.root h.cost ≤ budget .low (W.margins h.valid_word) (h.dAt a) p.root := by
  intro j
  apply (h.total_le j).trans
  rw [budget,wt_low,Ctrl.sub_apply,Ctrl.neg_apply,h.mass_root,h.margin_root]
  have t := m j
  rw [h.shows.floor,(h.valid j).floor_eq] at t
  linarith only [t]

variable (g : Glass C.R)

lemma upper_of_covers (a) {ps} (r : h.Rows ps)
    (b : Invoice.Covers (RΓ (W.XG g h.box.w)) .high (W.margins h.valid_word)
      ps (h.dAt a) p.root (Invoice.total p.root h.cost)) :
    ((KSlot (RΓ (W.XG g h.box.w)) ps).obj (h.dAt a)).IsLE 0 := by
  simpa using Invoice.upper (W.flex_ord g h.valid_word) (Set.mem_univ _) b
    (fun _ n => h.voucher g a r n (fun _ _ => rfl))

lemma upper {a : W.Cap} (m : h.wireBox.High a) :
    ((KSlot (RΓ (W.XG g h.box.w)) h.box.ps).obj (h.dAt a)).IsLE 0 :=
  h.upper_of_covers g a h.rows
    (.pure ((h.fixed _ _ _).mono (fun _ e => (h.budget_high m).trans_eq e.symm)))

lemma upper_pin (a) (c : Cut W.P) :
    ((KSlot (RΓ (W.XG g h.box.w)) (pinCut p.root c :: h.box.ps)).obj (h.dAt a)).IsLE 0 :=
  h.upper_of_covers g a (h.rows.pin c)
    (.free ((W.flex_ord g h.valid_word).allows.free_of_mem (.pin _) List.mem_cons_self))

lemma lower {a : W.Cap} (m : h.wireBox.Low a) :
    ((KSlot (RΓ (W.XG g h.box.w)) h.box.ps).obj (h.dAt a)).IsGE 1 := by
  have size : p.leaves.card = h.box.ps.length := by simp [Finset.card]
  let U := insert p.root (p.leaves : Set W.I)
  rw [show (1:ℤ) = U.ncard - (h.box.ps.length : ℤ) from by
    simp [U, Set.ncard_insert_of_notMem, size]]
  exact Invoice.lower (W.flex_ord g h.valid_word) (Set.mem_insert ..)
    (.pure ((h.fixed _ _ _).mono (fun _ e => (h.budget_low m).trans_eq e.symm)))
    (fun _ n => h.voucher g a h.rows n (fun out u => (out (u.resolve_left n)).elim))


lemma blankG : h.box.BlankG g :=
  (W.loose_ord g).blankG h.valid_word (h.rooted _).forest

lemma soundG_pin (a) (c : Cut W.P) :
    ((h.wireBox.boxE a).cut (pinCut p.root c)).SoundG g := by
  have b : ((h.wireBox.boxE a).cut (pinCut p.root c)).BlankG g :=
    (W.loose_ord g).blankG h.valid_word (h.rooted_mark (.pin _)).forest
  exact ⟨b,b.regular.concentrated_iff.mpr (h.upper_pin g a c)⟩

lemma soundG_R (v a t) : (h.wireBox.boxR v a t).SoundG g :=
  h.soundG_pin g a
    ⟨(v.single (max t 0)).uniform,by
      rw [← Ctrl.uniform_zero,Ctrl.uniform_le_uniform]; simp⟩

lemma valid_impl : h.wireBox.Valid where
  blank := h.blankG _
  high _ m := (h.blankG _).regular.concentrated_iff.mpr (h.upper _ m)
  low _ m := (h.blankG _).regular.Γ_zero (h.lower _ m) (by decide)
  band _ _ _ := h.soundG_R ..

end Darts

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
