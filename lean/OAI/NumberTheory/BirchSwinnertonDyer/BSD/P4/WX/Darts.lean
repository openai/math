module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layout

/-!
# Laying out interval stars
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

namespace WX

variable {C : Context}

/-- Fixed positions for both ends. Key set need not occupy fixed positions.
New leaves have controlled reciprocal gaps. -/
structure Darts (W : WX C) (p q : W.Pose) (D : W.α → Dart) : Prop where
  X : p.Lays (fun i => (D i).X)
  Y : q.Lays (fun i => (D i).Y)
  valid (i) : (D i).Valid C
  gap : Ribbon.Gaps W.b.u (fun i => (D i).X) (fun i => (D i).Y)

namespace Darts

variable {W V : WX C} {p q : W.Pose} {D : W.α → Dart}

theorem one {X} (h : p.Lays X) : W.Darts p p (fun i => .one (X i)) :=
  ⟨h,h,fun _ => Dart.valid_one _ (h.valid _),.of_subset fun _ => le_rfl⟩

variable (h : W.Darts p q D)

include h in
theorem ctrl : Dart.Ctrl C W.b.u D :=
  ⟨h.X.ctrl,h.Y.ctrl,h.valid,h.gap⟩

include h in
theorem step (s : W.Step V) : V.Darts (p.map s.e) (q.map s.e) (D ∘ s.r) :=
  ⟨h.X.step s, h.Y.step s, fun _ => h.valid _, h.gap.reindex s.r s.linLe.lin⟩

def offset (a : W.I) : W.S :=
  ⟨_, (h.ctrl.offset (fun i => W.k i a)).seam⟩

theorem offset_nonneg (a) : 0 ≤ h.offset a := fun _ => Spoke.seam_nonneg _

def back (a : W.I) : W.T :=
  LegTwist.pair a p.root (h.offset a)

def twist : W.T :=
  h.X.twist - ∑ a ∈ q.leaves, h.back a

open scoped Classical in
def seam (a : W.I) : Cut W.S :=
  if ha : h.offset a ≤ h.X.seam a then Cut.ofLE ha else 0

def cut (a : W.I) : Cut W.T :=
  LegTwist.edgeCut a p.root (h.seam a)

@[instance_reducible]
def box : W.Box where
  w := p.word (fun i => (D i).X)
  ps := p.nodes.map h.cut
  d := h.twist

@[instance_reducible]
def wireBox : W.WireBox where
  base := h.box
  root := p.root
  ceil := ⟨_, h.ctrl.ceil⟩
  floor := ⟨_, h.ctrl.floor⟩

@[simp] lemma wireBox_base : h.wireBox.base = h.box := rfl
@[simp] lemma wireBox_root : h.wireBox.root = p.root := rfl

@[simp] lemma offset_apply (a i) : h.offset a i = ((D i).offset (W.k i a)).seam := rfl

@[simp] lemma stamp_back (a i) : (W.stamp i).lin (h.back a) = (D i).back (W.k i a) := by
  simp [back,Dart.back,h.X.root]

@[simp] lemma stamp_twist (i) : W.stamp i h.twist = (D i).twist := by
  simp [TMap.sub,twist,Dart.twist, ← h.Y.leaves]

variable {a : W.I}

lemma offset_le (ha : a ∈ p.leaves) : h.offset a ≤ h.X.seam a := by
  intro i
  rw [offset_apply,h.X.seam_apply ha]
  exact (h.valid i).seam_le ((h.X.mem_leaves i a).mpr ha)

lemma seam_eq (ha : a ∈ p.leaves) : (h.seam a).val = h.X.seam a - h.offset a := by
  simp [seam,h.offset_le ha]

lemma coe_cut (ha : a ∈ p.leaves) : (h.cut a).val = (h.X.cut a).val - h.back a := by
  simp [cut,h.seam_eq ha,back]

lemma stamp_cut (ha : a ∈ p.leaves) (i) : (W.stamp i).cut (h.cut a) = (D i).cut (W.k i a) := by
  apply Subtype.ext
  rw [TMap.coe_cut,h.coe_cut ha,map_sub,← TMap.coe_cut,h.X.stamp_cut ha,h.stamp_back,
    (h.valid i).coe_cut ((h.X.mem_leaves i a).mpr ha)]

@[simp] lemma box_w : h.box.w = p.word (fun i => (D i).X) := rfl
@[simp] lemma box_ps : h.box.ps = p.nodes.map h.cut := rfl
@[simp] lemma box_d : h.box.d = h.twist := rfl

lemma addr_box (i) : h.box.addr i = (D i).cell := by
  refine TCell.ext (h.X.stamp_word i) ?_ (h.stamp_twist i)
  change h.box.stampCuts i = (D i).X.leaves.val.map (D i).cut
  rw [Tray.stampCuts,box_ps,List.map_map,← h.X.leaves,Finset.map_val,Multiset.map_map]
  exact Multiset.map_congr (s := p.leaves.val) rfl (fun _ ha => h.stamp_cut ha i)

lemma shows : h.wireBox.Shows (fun i => (D i).data C) where
  addr := h.addr_box
  root := h.X.root
  ceil _ := rfl
  floor _ := rfl
  support := h.Y.axes

lemma box_one {X} (h : p.Lays X) : (one h).box = h.box := by
  refine Box.ext (((one h).box_w).trans h.box_w.symm) ?_ ?_
  · rw [box_ps,h.box_ps,List.map_inj_left]
    exact fun a ha => stamp_cut_ext fun i => by
      rw [(one h).stamp_cut ha,Dart.cut_one,h.stamp_cut ha]
  · exact stamp_ext fun i => by
      rw [box_d,h.box_d,stamp_twist,Dart.twist_one,h.stamp_twist]

lemma wireBox_one {X} (h : p.Lays X) : (one h).wireBox = h.wireBox :=
  WireBox.ext (((one h).wireBox_base).trans ((box_one h).trans h.wireBox_base.symm))
    (((one h).wireBox_root).trans h.wireBox_root.symm)
    (Ctrl.ext (funext fun i => by rw [(one h).shows.ceil,h.shows.ceil,Dart.data_one]))
    (Ctrl.ext (funext fun i => by rw [(one h).shows.floor,h.shows.floor,Dart.data_one]))

lemma cut_step (s : W.Step V) (ha : a ∈ p.leaves) :
    (h.step s).cut (s.e a) = s.tm.cut (h.cut a) := by
  apply stamp_cut_ext
  intro i
  have hae : s.e a ∈ (p.map s.e).leaves := by simpa
  rw [(h.step s).stamp_cut hae]
  simp [h.stamp_cut ha]

lemma box_step (s : W.Step V) : (h.step s).box = s.box h.box := by
  refine Box.ext (p.word_step (fun i => (D i).X) s) ?_ ?_
  · change (h.step s).box.ps = (p.nodes.map h.cut).map s.tm.cut
    rw [box_ps,NodePose.nodes_map,List.map_map,List.map_map,List.map_inj_left]
    exact fun _ ha => h.cut_step s ha
  · change (h.step s).twist = s.tm h.twist
    exact stamp_ext fun i => by simp

lemma wireBox_step (s : W.Step V) : (h.step s).wireBox = s.wireBox h.wireBox :=
  WireBox.ext (h.box_step s) rfl rfl rfl

lemma perm_ps [Nonempty W.α] {p' q'} (h' : W.Darts p' q' D) :
    h.box.ps.Perm h'.box.ps := by
  rw [box_ps,box_ps]
  refine List.Perm.trans ?_ ((h.X.perm h'.X.toFits).map _)
  apply List.Perm.of_eq (List.map_inj_left.mpr fun a ha => stamp_cut_ext fun i => ?_)
  rw [h.stamp_cut ha,h'.stamp_cut]
  rwa [← h.X.leaves_unique h'.X.toFits]

lemma matchBox (s : W.Step V) [Nonempty V.α] {p' q'} (h' : V.Darts p' q' (D ∘ s.r)) :
    s.MatchBox h.box h'.box := by
  refine ⟨⟨?_,?_⟩,stamp_ext fun i => by simp⟩
  · rw [box_w,box_w]
    simpa only [Pose.Lays.box_w,Function.comp_apply] using (h.X.matchBox_step s h'.X).toMatchTray.w
  · change (s.box h.box).ps.Perm _
    rw [← h.box_step]
    exact (h.step s).perm_ps h'

lemma matchWire (s : W.Step V) [Nonempty V.α] {p' q'} (h' : V.Darts p' q' (D ∘ s.r)) :
    s.MatchWire h.wireBox h'.wireBox :=
  ⟨h.matchBox s h',(h.step s).X.root_unique h'.X.toFits,rfl,rfl⟩

end Darts

theorem Covers.darts {W : WX C} {i} {d : Dart} (h : W.Covers (d.data C).support i)
    (hd : d.Valid C) : ∃ p q, W.Darts p q (fun _ => d) := by
  have := h.one
  obtain ⟨q,hq⟩ := h.lays hd.Y
  obtain ⟨p,hp⟩ := (h.mono (hd.trim.live _)).lays hd.X
  exact ⟨p,q,hp,hq,fun _ => hd,.of_finite⟩

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
