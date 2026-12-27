module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WireData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Mirror

/-!
# Geometry and control with spectators

The operation of adjoining plain spectators to a ribbon respects
the cells on the wire (by attachment), mirror, keeping, and changes
of coefficient; it interacts transparently with restriction, reset
and their fees. Conversely we can crop off spectators.
Control of a family is equivalent to control of the core family
and of the spectator rectangles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Ribbon
open P2
variable {X Y X' Y' : Ribbon} {C : Context} {D D' : C.R.Rect}
  {s : Set ℝ} {v : Place ℚ}

namespace More
variable (h : More C X D Y)
include h

theorem twist : Y.twist = X.twist.boxplus C.R.ref (LegTwist.rectangle D) := by
  rw [Ribbon.twist, show Y.base = X.base + (D.pole - fun _ => C.R.ref) from funext h.base,
    map_add,map_sub,LegTwist.boxplus_eq]
  rfl

theorem cell : Y.cell = X.cell.attach C.R.ref (C.plainCell D) :=
  TCell.ext h.word ((cuts_of_star h.star).trans (add_zero _).symm) h.twist

theorem cellE (a) :
    (Y.wireData C).cellE a = ((X.wireData C).cellE a).attach C.R.ref (C.plainCell D) := by
  refine TCell.ext h.word ((cuts_of_star h.star).trans (add_zero _).symm) ?_
  simp only [TCell.attach_d, TreeWireData.cellE_d, TreeWireData.pole, wireData_root,
    wireData_cell, cell_d, h.root]
  rw [h.twist,LegTwist.boxplus_eq,LegTwist.boxplus_eq]
  exact add_right_comm ..

theorem cellB (v k l) :
    (Y.wireData C).cellB v k l =
      ((X.wireData C).cellB v k l).attach C.R.ref (C.plainCell D) := by
  refine TCell.ext h.word ?_ ?_
  · simp only [TreeWireData.cellB_ps,wireData_cell,cell_ps,cuts_of_star h.star,TCell.attach_ps]
    simp [TreeWireData.mark,h.root]
  · simp only [TCell.attach_d, TreeWireData.cellB_d, TreeWireData.depth, wireData_root,
      wireData_cell, cell_d, h.root]
    rw [h.twist,LegTwist.boxplus_eq,LegTwist.boxplus_eq]
    exact add_right_comm ..

theorem tag (x) : More C (X.tag x) D (Y.tag x) :=
  ⟨h.src.tag x,h.plain,h.disjoint,h.star,rfl,h.scale,h.base⟩

theorem keep (s) (hx : (X.keep s).Valid C) : More C (X.keep s) D (Y.keep s) := by
  refine ⟨hx,h.plain,h.disjoint.mono_left (live_keep ..),?_,h.coeff,h.scale,h.base⟩
  simp [Ribbon.keep,h.star]
  ext; simp [h.root]

theorem pane (hx : X.Passive) : More C X.pane D Y.pane := by
  refine ⟨h.src.pane hx,h.plain,h.disjoint.mono_left (live_pane ..),?_,h.coeff,rfl,h.base⟩
  simp [Ribbon.pane,h.star]

private theorem reset (v) (f : Ribbon → ℝ → ℝ)
    (hf : ∀ Z i, i ∉ Z.leaves → f Z i = Z.width i)
    (he : ∀ i ∈ X.leaves, f Y i = f X i) :
    More C (X.reset v (f X)) D (Y.reset v (f Y)) := by
  have off i (hi : i ∉ X.star.face) := hf X i (fun hj => hi (X.mem_leaves.mp hj).1)
  refine ⟨h.src.reset _ _ off,h.plain,h.disjoint.mono_left (live_reset _ _ _ off).le,
    h.star,h.coeff,h.scale,fun i => ?_⟩
  by_cases hi : i ∈ X.leaves
  · rw [base_reset,base_reset,h.base,he i hi,h.width_leaf hi]
    exact add_right_comm ..
  · rw [reset_of_eq _ _ _ (hf _ _ (by rwa [h.leaves])),reset_of_eq _ _ _ (hf _ _ hi)]
    exact h.base i

theorem adjust (v) : More C (X.adjust v) D (Y.adjust v) := by
  refine h.reset v target (fun _ _ => target_off _) (fun i hi => ?_)
  rw [target_leaf Y (by rwa [h.leaves]),target_leaf X hi,h.star]

theorem raise (v) : More C (X.raise v) D (Y.raise v) := by
  refine h.reset v raised (fun _ _ => raised_off _) (fun i hi => ?_)
  rw [raised_leaf Y (by rwa [h.leaves]),raised_leaf X hi,h.star,h.width_leaf hi,h.scale]

theorem mirror (v) : More C (X.mirror v) D (Y.mirror v) :=
  (h.adjust _).pane ((X.critical_adjust _).passive (h.adjust _).src)

theorem patch (v s) : More C (X.patch v s) D (Y.patch v s) := by
  refine h.reset v (fun Z => Z.patchWidth s) (fun _ _ => patchWidth_off _ _) (fun i hi => ?_)
  simp only [patchWidth,h.width_leaf hi,target_leaf Y (by rwa [h.leaves]),
    target_leaf X hi,h.star]

theorem ghost (v s) : More C (X.ghost v s) D (Y.ghost v s) :=
  (h.patch ..).keep _ (h.src.ghost _ _)

theorem width_add (i) :
    Y.width i = X.width i + ((D i).width - C.R.ref.width) := by
  simp [Ribbon.width,h.base]

theorem base_le (h' : More C X' D' Y') (hb : X.base ≤ X'.base) (hd : D ≤ D') :
    Y.base ≤ Y'.base := by
  intro i
  rw [h.base,h'.base]
  exact add_le_add (hb i) (sub_le_sub_right (hd i) _)

theorem crossed (h' : More C X' D Y') :
    Disjoint (X.axes C ∪ X'.axes C) (D.live ∪ D.live) := by
  rw [Set.union_self]
  exact h.disjoint.union_left h'.disjoint

theorem resetFee (h' : More C X' D' Y') (hl : X.leaves ⊆ X'.leaves) (v) :
    Y.resetFee v Y'.width = X.resetFee v X'.width := by
  rw [Ribbon.resetFee,h.leaves,h.star]
  exact Finset.sum_congr rfl fun i hi => by rw [h.width_leaf hi,h'.width_leaf (hl hi)]

end More

theorem Restrict.more (r : Restrict X X') (h : More C X D Y) (h' : More C X' D' Y')
    (hd : D ≤ D') : Restrict Y Y' :=
  ⟨by rw [h.star,h'.star]; exact r.star,
    h.root.trans (r.root.trans h'.root.symm), h.coeff.trans (r.coeff.trans h'.coeff.symm),
    h.base_le h' r.base hd⟩

theorem Reset.more (r : Reset X X' v) (h : More C X D Y) (h' : More C X' D Y') :
    Reset Y Y' v := by
  refine ⟨h.star.trans (r.star.trans h'.star.symm),?_,?_,?_⟩
  · exact h.coeff.trans (r.coeff.trans h'.coeff.symm)
  · rw [h.leaves]
    intro i hi
    rw [h.base,h'.base,r.fixed i hi]
  · intro i
    rw [h'.base,h.base,r.shift,h'.width_add,h.width_add,add_sub_add_right_eq_sub]
    exact add_right_comm ..

theorem base_crop_le (hb : Y.base ≤ Y'.base) (C s) :
    (Y.crop C s).base ≤ (Y'.crop C s).base := by
  intro i
  by_cases hi : i ∈ s <;> simp [hi,hb i]

theorem fringe_le (hy : Y.Valid C) (hy' : Y'.Valid C) (hb : Y.base ≤ Y'.base) (s) :
    Y.fringe C s ≤ Y'.fringe C s := by
  intro i
  by_cases hi : i ∈ s
  · simp [hi]
  · rw [hy.fringe_notMem hi,hy'.fringe_notMem hi]
    exact hb i

theorem fringe_eq (hy : Y.Valid C) (hy' : Y'.Valid C)
    (hb : ∀ i ∉ s, Y.base i = Y'.base i) : Y.fringe C s = Y'.fringe C s := by
  refine Box.ext fun i => ?_
  by_cases hi : i ∈ s
  · simp [hi]
  · rw [hy.fringe_notMem hi,hy'.fringe_notMem hi,hb i hi]

theorem crop_crossed (hs : (Y.star.face : Set ℝ) ⊆ s)
    (hs' : (Y'.star.face : Set ℝ) ⊆ s) (C) :
    Disjoint ((Y.crop C s).axes C ∪ (Y'.crop C s).axes C)
      ((Y.fringe C s).live ∪ (Y'.fringe C s).live) := by
  rw [axes_crop _ _ hs,axes_crop _ _ hs']
  exact disjoint_compl_right.mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
    (Set.union_subset (live_fringe ..) (live_fringe ..))

theorem Restrict.crop (r : Restrict Y Y') (C s) : Restrict (Y.crop C s) (Y'.crop C s) :=
  ⟨r.star,r.root,r.coeff,base_crop_le r.base C s⟩

theorem Reset.crop (r : Reset Y Y' v) (C s) : Reset (Y.crop C s) (Y'.crop C s) v := by
  refine ⟨r.star,r.coeff,fun i hi => ?_,fun i => ?_⟩
  · by_cases h : i ∈ s <;> simp [h,r.fixed i hi]
  · by_cases h : i ∈ s
    · simpa [width,h] using r.shift i
    · simp [width,h]

theorem Reset.fringe (r : Reset Y Y' v) (hy : Y.Valid C) (hy' : Y'.Valid C)
    (hs : (Y.star.face : Set ℝ) ⊆ s) :
    Y.fringe C s = Y'.fringe C s :=
  fringe_eq hy hy' fun i hi => r.fixed i fun hj => hi (hs (Y.mem_leaves.mp hj).1)

end BSD.P4.Ribbon

namespace BSD.P2.Box
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {I α β : Type} {r : Pole}

/-- Geometric control for rectangle families. -/
structure RectCtrl (u : α → ℝ) (D : α → Box I r) : Prop where
  poles : Controlled (fun i : α × I => u i.1) (fun i => D i.1 i.2)
  size : Poly u (fun i => (D i).live.ncard)

namespace RectCtrl
variable {u : α → ℝ} {D E : α → Box I r}

theorem base (u : α → ℝ) : RectCtrl u (fun _ => (Box.base : Box I r)) :=
  ⟨.const _ _,.const ..⟩

theorem pole (h : RectCtrl u D) (a : α → I) :
    Controlled u (fun i => D i (a i)) :=
  h.poles.comp (fun i => (i,a i))

theorem width (h : RectCtrl u D) :
    ExpLin (fun i : α × I => u i.1) (fun i => (D i.1 i.2).width) :=
  h.poles.pole_mass

theorem congr (h : RectCtrl u D) (e : ∀ i, D i = E i) : RectCtrl u E :=
  funext e ▸ h

theorem mono (h : RectCtrl u D) {v : α → ℝ} (hv : Lin v u) : RectCtrl v D :=
  ⟨h.poles.mono (hv.comp Prod.fst), h.size.mono hv.poly⟩

theorem comp (h : RectCtrl u D) (f : β → α) :
    RectCtrl (fun i => u (f i)) (fun i => D (f i)) :=
  ⟨h.poles.comp (fun i : β × I => (f i.1,i.2)), h.size.comp f⟩

theorem reindex (h : RectCtrl u D) (f : β → α) {v} (hf : Lin v (u ∘ f)) :
    RectCtrl v (fun i => D (f i)) :=
  (h.comp f).mono hf

theorem fast_scaled {b : Budget α} (h : RectCtrl b.u D)
    (hs : Poly b.v (fun i => (D i).live.ncard)) : Fast b D :=
  Fast.joint_iff.mpr ⟨hs,(b.comp Prod.fst).scaledModerate_of_expLin
    (h.width.max (.const _ 0))⟩

theorem fast (h : RectCtrl u D) : Fast (.basic u) D :=
  (h.mono (Budget.basic u).v_lin).fast_scaled h.size

theorem paste (hd : RectCtrl u D) (he : RectCtrl u E) (s : α → Set I) :
    RectCtrl u (fun i => Box.paste (s i) (D i) (E i)) := by
  classical
  refine ⟨hd.poles.ite he.poles (fun i => i.2 ∈ s i.1),
    (hd.size.add he.size).of_le' fun i => ?_⟩
  rw [abs_of_nonneg (by positivity),← Nat.cast_add,Nat.cast_le]
  refine (Set.ncard_le_ncard ?_ ((D i).finite_live.union (E i).finite_live)).trans
    (Set.ncard_union_le ..)
  intro j
  by_cases hj : j ∈ s i <;> simp [hj]
  · exact Or.inl
  · exact Or.inr

theorem update (hd : RectCtrl u D) (a : α → I) {p} (hp : Controlled u p) :
    RectCtrl u (fun i => (D i).update (a i) (p i)) := by
  classical
  refine ⟨(hp.comp Prod.fst).ite hd.poles (fun i => i.2 = a i.1),
    (hd.size.add (.const _ 1)).of_le' fun i => ?_⟩
  rw [abs_of_nonneg (by positivity),← Nat.cast_add_one,Nat.cast_le]
  refine (Set.ncard_le_ncard ?_ ((D i).finite_live.insert (a i))).trans
    (Set.ncard_insert_le ..)
  intro j
  by_cases hj : j = a i <;> simp [hj]

end RectCtrl
end BSD.P2.Box

namespace BSD.P4.Ribbon
open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

theorem Valid.axes_ncard {X : Ribbon} {C} (hx : X.Valid C) :
    (X.axes C).ncard = (X.support C.R.ref).card := by
  rw [axes,← hx.coe_support,Set.ncard_coe_finset]

variable {α : Type} {C : Context} {u : α → ℝ} {X Y : α → Ribbon} {D : α → C.R.Rect}

theorem Geo.crop (hx : Geo u X) (C) (s : α → Set ℝ) :
    Geo u (fun i => (X i).crop C (s i)) := by
  classical
  exact ⟨hx.bases.ite (.const _ C.R.ref) (fun i => i.2 ∈ s i.1),
    hx.edges,hx.coeff,hx.scale,hx.inv_scale⟩

theorem Geo.addMore (hx : Geo u X) (hd : Box.RectCtrl u D) :
    Geo u (fun i => (X i).addMore C (D i)) :=
  ⟨hx.bases.add (hd.poles.sub (.const _ C.R.ref)),hx.edges,hx.coeff,hx.scale,hx.inv_scale⟩

namespace Ctrl

theorem axes_ncard (hx : Ctrl C u X) : Poly u (fun i => ((X i).axes C).ncard) :=
  hx.card.congr fun i => by rw [(hx.valid i).axes_ncard]

theorem baseRect (hx : Ctrl C u X) : Box.RectCtrl u (fun i => (X i).baseRect C) := by
  refine ⟨hx.bases.congr (fun i => by rw [(hx.valid _).baseRect]),
    hx.axes_ncard.of_le' fun i => ?_⟩
  rw [abs_of_nonneg (by positivity),Nat.cast_le]
  exact Set.ncard_le_ncard (fun j hj => .inr (by rw [← (hx.valid _).baseRect]; exact hj)) (hx.valid _).finite

theorem crop (hx : Ctrl C u X) (s : α → Set ℝ) :
    Ctrl C u (fun i => (X i).crop C (s i)) :=
  hx.of_axes (hx.toGeo.crop ..) (fun i => (hx.valid i).crop _) (fun _ => axes_crop_sub _ _ _)

theorem fringeRect (hx : Ctrl C u X) (s : α → Set ℝ) :
    Box.RectCtrl u (fun i => (X i).fringe C (s i)) :=
  (Box.RectCtrl.base _).paste hx.baseRect s

theorem more (hx : Ctrl C u X) (hd : Box.RectCtrl u D)
    (h : ∀ i, More C (X i) (D i) (Y i)) : Ctrl C u Y := by
  refine ⟨(hx.toGeo.addMore hd).congr (fun i => (h i).addMore.symm),
    fun i => (h i).tgt, (hx.axes_ncard.add hd.size).of_le' fun i => ?_⟩
  rw [abs_of_nonneg (by positivity),← (h i).tgt.axes_ncard,← Nat.cast_add,Nat.cast_le,(h i).axes]
  exact Set.ncard_union_le ..

theorem more_src (hy : Ctrl C u Y) (h : ∀ i, More C (X i) (D i) (Y i)) :
    Ctrl C u X :=
  (hy.crop _).congr fun i => (h i).crop Set.Subset.rfl (h i).disjoint

theorem more_rect (hy : Ctrl C u Y) (h : ∀ i, More C (X i) (D i) (Y i)) :
    Box.RectCtrl u D :=
  (hy.fringeRect _).congr fun i => (h i).fringe Set.Subset.rfl (h i).disjoint

theorem frameRoot (hx : Ctrl C u X) {v : α → Place ℚ} {k l : α → ℝ}
    (hv : ExpLin u (fun i => (v i).sizeR)) (hk : ExpLin u k) (hl : ExpLin u l) :
    Controlled u (fun i => (X i).frameRoot (v i) (k i) (l i)) :=
  let r i := (X i).star.root
  ((hx.base r).add ((Controlled.pole_atBase hv).pole_smul hk.neg)).add
    ((Controlled.pole_atBase (spare_ctrl _ v)).pole_smul
      ((((hl.sub hk).max (.const _ 0)).add hk).sub (hx.width r)))

theorem frameRect (hx : Ctrl C u X) {v : α → Place ℚ} {k l : α → ℝ}
    (hv : ExpLin u (fun i => (v i).sizeR)) (hk : ExpLin u k) (hl : ExpLin u l) :
    Box.RectCtrl u (fun i => (X i).frameRect C (v i) (k i) (l i)) :=
  hx.baseRect.update _ (hx.frameRoot hv hk hl)

end Ctrl
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
