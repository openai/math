module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Covered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Darts.Layout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fund
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.See
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ControlMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
Activation retract under explicit spoke allowances.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P2 SharedCat LegTwist Invoice

variable {C : Context}

namespace WX

variable {W : WX C}

namespace Box

abbrev uncut (x : W.Box) : W.Box := {x with ps := []}

lemma retract {x : W.Box} {X Y : Dress C} {i}
    (hx : x.Sees i X) (hy : x.uncut.Sees i Y)
    (hc : Corners x.ps x.d (Concentrated (W.XG (.clear _) x.w))) :
    ∃ (j : X.raw ⟶ Y.raw) (p : Y.raw ⟶ X.raw), j ≫ p = 𝟙 _ := by
  let f : x.uncut.sec ⟶ x.sec := (Γmap (QSlot.π _ x.ps)).app x.d
  have : Epi f := (hx.blank.regular.isProjection hc).epi
  have s : IsSplitEpi (hy.send hx f) :=
    ((hy.send_eq hx).mp rfl).epi.mp (by infer_instance)
  obtain ⟨⟨⟨_,e⟩⟩⟩ := s
  exact ⟨_,_,e⟩

lemma uncut_sees {x : W.Box} {X Y : Dress C} {i}
    (hx : x.Sees i X) (hy : Y.Valid) (sub : Y.support ⊆ X.support)
    (ew : X.cell.w = Y.cell.w) (ed : X.cell.d = Y.cell.d) (ep : Y.cell.ps = 0) :
    x.uncut.Sees i Y := by
  refine ⟨⟨hx.blank.valid,by simp⟩, hy, sub.trans hx.subset,
    TCell.ext ((congrArg TCell.w hx.addr).trans ew) ?_ ((congrArg TCell.d hx.addr).trans ed)⟩
  rw [ep]; rfl

end Box

lemma high_stamp [Subsingleton W.α] (j : W.α) {counted : Prop} {e : W.S} {b c : W.Depth}
    {x y : ℝ} (t : Allowance (-e j) x y)
    (l : mass (e j) + x ≤ b j) (r : mass (rev (e j)) + y ≤ c j) :
    Stamp .high counted e b c := by
  obtain ⟨t,h,rfl,rfl⟩ := t
  refine Stamp.of_fees (x := Ctrl.const _ (mass t.total)) (y := Ctrl.const _ (mass (rev t.total)))
    (allowance_ctrl_iff.mpr ⟨fun _ => t,
      ⟨fun _ => .const ..,fun _ => .const ..⟩,
      fun i => ⟨Subsingleton.elim j i ▸ h,rfl,rfl⟩⟩)
    (fun i => Subsingleton.elim j i ▸ l) (fun i => Subsingleton.elim j i ▸ r)

namespace Darts

variable {p : W.Pose} {X : Ribbon} {σ : ℝ → ℝ}
variable (h : W.Darts p p (fun _ => Dart.one X))

abbrev rowCost (X : Ribbon) (σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (X.star.spoke x).cash X.scale (X.width x) + σ x

def payment (p : W.Pose) (X : Ribbon) (σ : ℝ → ℝ) (j : W.α) (i : W.I) : W.Depth :=
  Ctrl.const _ (if i ∈ p.leaves then rowCost X σ (W.k j i) else 0)

lemma no_offset (i : W.I) : h.offset i = 0 :=
  Ctrl.ext (funext fun _ => by simp [Dart.offset_one])

include h in
lemma payment_total (σ : ℝ → ℝ) (j) : Invoice.total p.root (payment p X σ j) j =
    X.buffer + ∑ i ∈ X.leaves, σ i := by
  have e : (Finset.univ.erase p.root).filter (· ∈ p.leaves) = p.leaves := by
    ext i; simp; exact p.ne_root
  rw [Invoice.total, Ctrl.sum_apply]
  change (∑ i ∈ Finset.univ.erase p.root,
    if i ∈ p.leaves then rowCost X σ (W.k j i) else 0) = _
  rw [← Finset.sum_filter, e, Ribbon.buffer, ← Finset.sum_add_distrib,
    ← show p.leaves.map (W.k j) = X.leaves from h.X.leaves j, Finset.sum_map]

variable [Subsingleton W.α] (j : W.α)

lemma spoke_bill (c : X.Covered σ) (i) (m : i ∈ p.leaves) :
    Stamp .high (i ∈ @Set.univ W.I) (h.X.seam i)
      (mass (h.X.base i)) (payment p X σ j i) := by
  obtain ⟨x,y,t,l,r⟩ := c (W.k j i) ((h.X.mem_leaves j i).mpr m)
  apply high_stamp (x := x) (y := y) j <;> rw [h.X.seam_apply m]
  · exact t
  · exact le_sub_iff_add_le'.mp l
  · rw [payment, ite_eq_left m]
    exact add_le_add ((mass_le_half_core ..).trans
      ((half_le_self (Spoke.core_nonneg ..)).trans (Spoke.core_le_cash ..))) r

lemma bills (c : X.Covered σ) (a) (i) (n : i ≠ p.root) :
    Corners h.box.ps (h.dAt a)
      (Leaf .high (W.margins h.valid_word) Set.univ p.root i (payment p X σ j i) 0 0) := by
  by_cases m : i ∈ p.leaves
  · have s := h.spoke_bill j c i m
    refine (h.between m a).leaf (h.margin_ne n) ?_ (by simpa)
    rw [h.no_offset]
    simp only [wt_high,sub_zero,add_zero]
    have w := map_nonneg mass (h.X.seam_nonneg i)
    exact .zero (fun u =>
      let ⟨_,_,t,l,_⟩ := s.fees u
      (add_nonneg w t.nonneg_left).trans l)
      ((map_nonneg mass (map_nonneg rev (h.X.seam_nonneg i))).trans s.root)
  refine ((h.position n a).corners (h.rows.away i n m)).mono (fun _ pos =>
    pos.leaf (h.margin_ne n) ?_)
  rw [h.no_offset]
  simp only [wt_high,sub_zero,add_zero]
  exact .zero (fun _ => h.mass_out n m) (by simp [payment,m])

include j in
lemma paid (c : X.Covered σ) {a}
    (m : X.ceil C + ∑ i ∈ X.leaves, σ i ≤ Wide.deg a) :
    Corners h.box.ps (h.dAt (Ctrl.const _ a))
      (Concentrated (W.XG (.clear _) h.box.w)) := by
  intro qs q
  refine ⟨by infer_instance, Invoice.high (W.flex_ord _ h.valid_word) ?_
    (fun i n => h.bills j c _ i n qs q)⟩
  rw [h.fixed _ _ _ qs q]
  intro k; rw [Subsingleton.elim k j]
  rw [h.payment_total, budget, wt_high, Ctrl.sub_apply, h.mass_root, h.margin_root]
  change _ ≤ X.width X.star.root + Wide.deg a - X.margin C
  unfold Ribbon.ceil at m
  linarith only [m]

include h j in
lemma retract (c : X.Covered σ) {a}
    (m : X.ceil C + ∑ i ∈ X.leaves, σ i ≤ Wide.deg a) :
    ∃ (i : (X.wide C).E a ⟶ ((X.keep ∅).wide C).E a)
      (p : ((X.keep ∅).wide C).E a ⟶ (X.wide C).E a), i ≫ p = 𝟙 _ := by
  have hx : X.Valid C := h.X.valid j
  have see : (h.wireBox.boxE (Ctrl.const _ a)).Sees j ((X.wire C).dressE a) :=
    ⟨(W.loose_ord _).blankG h.valid_word (h.rooted _).forest, hx.dressE (c.high m), h.X.axes j, by
      rw [h.shows.addrE,Dart.data_one]
      rfl⟩
  exact Box.retract see
    (Box.uncut_sees see ((c.keep hx ∅).dressE (c.keep_high ∅ m))
      (X.live_keep ..) rfl rfl X.cuts_keep_empty)
    (h.paid j c m)

end Darts
end WX

public theorem Ribbon.coveredLaw (C : Context) : Ribbon.CoveredLaw C := by
  intro X hx _ c _ m
  obtain ⟨p,h⟩ := (WX.covers_basis hx.block).lays hx
  have := (WX.covers_basis hx.block).one
  exact (WX.Darts.one h).retract () c m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
