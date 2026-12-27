module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WireData

/-!
# The box laid out by a pose
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open Log BSD.Bound

namespace WX

variable {C : Context} {W V : WX C} {p q : W.Pose} {X Y : W.α → Ribbon}

namespace Sample

variable (h : W.Sample X)

/-- Pole on each axis in the layout, even passive. -/
def base (a : W.I) : W.P :=
  ⟨_,h.geo.base (fun i => W.k i a)⟩

@[simp] theorem base_apply (a : W.I) (i : W.α) :
    h.base a i = (X i).base (W.k i a) := rfl


/-- Seam data (zero when default). -/
def seam (a : W.I) : W.S :=
  ⟨_,(h.geo.edge (fun i => W.k i a)).seam⟩

@[simp] theorem seam_apply (a : W.I) (i : W.α) :
    h.seam a i = ((X i).edge (W.k i a)).seam := rfl

theorem seam_nonneg (a : W.I) : 0 ≤ h.seam a := fun _ => Spoke.seam_nonneg _


/-- The base twist on this layout. -/
def twist : W.T := LegTwist.rectangle h.base

@[simp] theorem stamp_twist (i : W.α) : W.stamp i h.twist = (X i).twist := by
  rw [stamp_eq_iff]
  refine ⟨?_, ((X i).live_twist _).trans (h.axes i)⟩
  rw [twist,LegTwist.eval_rectangle]
  rfl


theorem twist_eq (g : W.Sample Y) (e : ∀ i, (X i).base = (Y i).base) :
    h.twist = g.twist :=
  stamp_ext fun _ => by simp [Ribbon.twist,e]

theorem twist_le_iff (g : W.Sample Y) :
    h.twist ≤ g.twist ↔ ∀ i, (X i).base ≤ (Y i).base := by
  rw [le_iff_stamp]; simp


variable (s : W.Step V)

theorem base_step (a) :
    (h.step s).base (s.e a) = s.ctrl (h.base a) := by
  apply Ctrl.ext; funext; simp

theorem base_outside (b : V.I) (hb : b ∉ Set.range s.e) :
    (h.step s).base b = V.ref := by
  apply Ctrl.ext; funext j; rw [base_apply]
  apply h.outside
  rintro ⟨a,ha⟩
  exact hb ⟨a, (V.k j).injective ((s.eq j a).trans ha)⟩

theorem seam_step (a) :
    (h.step s).seam (s.e a) = s.ctrl (h.seam a) := by
  apply Ctrl.ext; funext; simp

theorem twist_step :
    (h.step s).twist = s.tm h.twist :=
  stamp_ext fun _ => by simp

end Sample


namespace Pose

/-- Coefficient word on layout. -/
@[instance_reducible]
def word (p : W.Pose) (X : W.α → Ribbon) (i : W.α) : Wrd W.I :=
  (X i).coeff.reaxis fun _ => p.root

theorem Fits.stamp_word (h : p.Fits X) (i : W.α) :
    (p.word X i).reaxis (W.k i) = (X i).word := by
  rw [word,WW.reaxis_reaxis,Ribbon.word]
  congr 1
  funext; exact h.root _


theorem word_axes (p : W.Pose) (X : W.α → Ribbon) (i : W.α) :
    (p.word X i).axes ⊆ {p.root} := by
  rw [word,WW.axes_reaxis]; simp

theorem margin_root (p : W.Pose) (X : W.α → Ribbon) (i : W.α) :
    (p.word X i).margin C.model.cost p.root = (X i).margin C :=
  WW.margin_reaxis _ _ () (f := fun _ => p.root) (fun _ _ _ => Subsingleton.elim ..)

theorem margin_ne {a : W.I} (ha : a ≠ p.root) (X : W.α → Ribbon) (i : W.α) :
    (p.word X i).margin C.model.cost a = 0 :=
  WW.margin_of_notMem _ _ _ (fun h => ha (p.word_axes _ _ h))

theorem word_step (p : W.Pose) (X : W.α → Ribbon) (s : W.Step V) :
    word (W := V) (p.map s.e) (fun j => X (s.r j)) = s.word (p.word X) :=
  funext fun j => (WW.reaxis_reaxis (X (s.r j)).coeff (fun _ => p.root) s.e).symm


namespace Lays

variable (h : p.Lays X)

include h in
theorem valid_word : W.Valid (p.word X) :=
  ⟨W.allows,h.geo.coeff.reaxis _,fun _ => C.model.accepts _,
    by simpa [word] using h.weight⟩


/-- Spoke cut on layout. -/
def cut (a : W.I) : Cut W.T :=
  LegTwist.edgeCut a p.root ⟨h.seam a,h.seam_nonneg a⟩


@[simp] theorem coe_cut (a) :
    (h.cut a).val = LegTwist.pair a p.root (h.seam a) := rfl

theorem seam_apply {a} (ha : a ∈ p.leaves) (i) :
    h.seam a i = ((X i).star.spoke (W.k i a)).seam := by
  rw [Sample.seam_apply,Ribbon.edge_of_mem _ ((h.mem_leaves i a).mpr ha)]

theorem stamp_cut {a} (ha : a ∈ p.leaves) (i) :
    (W.stamp i).cut (h.cut a) = (X i).cut (W.k i a) := by
  apply Subtype.ext
  rw [TMap.coe_cut,coe_cut,stamp_pair,h.root,h.seam_apply ha,Ribbon.coe_cut]


/-- Layout box for the ribbon cell. -/
@[instance_reducible] def box : W.Box where
  w := p.word X
  ps := p.nodes.map h.cut
  d := h.twist

@[simp] theorem box_w : h.box.w = p.word X := rfl

@[simp] theorem box_ps : h.box.ps = p.nodes.map h.cut := rfl

@[simp] theorem box_d : h.box.d = h.twist := rfl

theorem cut_mem {a} (ha : a ∈ p.leaves) : h.cut a ∈ h.box.ps :=
  List.mem_map.mpr ⟨a,ha,rfl⟩

theorem mem_ps {z} : z ∈ h.box.ps ↔ ∃ a ∈ p.leaves, h.cut a = z := List.mem_map


@[simp] theorem stampW (i) : h.box.stampW i = (X i).word := h.stamp_word i

@[simp] theorem stampCuts (i) : h.box.stampCuts i = (X i).cuts := by
  rw [Tray.stampCuts,box_ps,List.map_map,Ribbon.cuts,← h.leaves,
    Finset.map_val,Multiset.map_map]
  exact Multiset.map_congr (s := p.leaves.val) rfl (fun _ ha => h.stamp_cut ha i)

@[simp] theorem addr_box (i) : h.box.addr i = (X i).cell :=
  TCell.ext (h.stampW i) (h.stampCuts i) (h.stamp_twist i)


theorem cut_step (s : W.Step V) (a) :
    (h.step s).cut (s.e a) = s.tm.cut (h.cut a) := by
  apply Subtype.ext
  simp only [coe_cut,TMap.coe_cut,NodePose.root_map,Step.tm_pair]
  rw [h.seam_step s a]

theorem box_step (s : W.Step V) :
    (h.step s).box = s.box h.box := by
  refine Box.ext (p.word_step _ s) ?_ (h.twist_step s)
  change _ = (p.nodes.map h.cut).map s.tm.cut
  rw [box_ps,NodePose.nodes_map,List.map_map,List.map_map]
  exact congrArg (fun f => p.nodes.map f) (funext (h.cut_step s))


theorem perm_ps [Nonempty W.α] (h' : q.Lays X) :
    h.box.ps.Perm h'.box.ps := by
  have e : h.cut = h'.cut := by
    funext a
    apply Subtype.ext
    rw [coe_cut,coe_cut,h.root_unique h'.toFits]
  rw [box_ps,box_ps,e]; exact (h.perm h'.toFits).map _


/-- Comparison whenever both poses lay out the same reindexed family.
Need a nonempty index for uniqueness of positions. -/
theorem matchBox_step (s : W.Step V) {q : V.Pose} [Nonempty V.α]
    (h' : q.Lays (fun j => X (s.r j))) :
    s.MatchBox h.box h'.box := by
  let g := h.step s
  refine ⟨⟨?_,?_⟩,(h.twist_step s).symm⟩
  · rw [box_w,← word_step,box_w]
    funext j
    rw [word,word,g.root_unique h'.toFits]
  · change (s.box h.box).ps.Perm _
    rw [← h.box_step]
    exact g.perm_ps h'



variable (h' : q.Lays Y)

theorem w_eq (e : ∀ i, (X i).word = (Y i).word) :
    h.box.w = h'.box.w := by
  funext i
  apply WW.reaxis_injective (W.k i)
  change h.box.stampW i = h'.box.stampW i
  simp [e]

theorem cut_eq {a} (ha : a ∈ p.leaves) (ha' : a ∈ q.leaves)
    (r : ∀ i, (X i).star.root = (Y i).star.root)
    (e : ∀ i, (X i).star.spoke (W.k i a) = (Y i).star.spoke (W.k i a)) :
    h.cut a = h'.cut a :=
  stamp_cut_ext fun i => by
    rw [h.stamp_cut ha,h'.stamp_cut ha',Ribbon.cut,Ribbon.cut,r,e]

theorem cut_le {a} (ha : a ∈ p.leaves) (ha' : a ∈ q.leaves)
    (r : ∀ i, (X i).star.root = (Y i).star.root)
    (e : ∀ i, (X i).star.spoke (W.k i a) ≤ (Y i).star.spoke (W.k i a)) :
    h.cut a ≤ h'.cut a := by
  apply le_iff_stamp_lin.mpr
  intro i
  change (W.stamp i).cut (h.cut a) ≤ (W.stamp i).cut (h'.cut a)
  rw [h.stamp_cut ha,h'.stamp_cut ha',Ribbon.cut,Ribbon.cut,r]
  exact Spoke.Valid.cut_mono _ _
    ((h.valid i).spoke ((h.mem_leaves i _).mpr ha))
    ((h'.valid i).spoke ((h'.mem_leaves i _).mpr ha')) (e i)


theorem ps_eq {Y} (h' : p.Lays Y) (e : ∀ i, (X i).star = (Y i).star) :
    h.box.ps = h'.box.ps := by
  simp only [box_ps,List.map_inj_left]
  exact fun a ha => h.cut_eq h' ha ha (by simp [e]) (by simp [e])

/-- Adding a leaf at the head. -/
theorem ps_cons (a : W.I) (hp : p.nodes = a :: q.nodes)
    (r : ∀ i, (X i).star.root = (Y i).star.root)
    (e : ∀ i, ∀ b ∈ (Y i).leaves, (X i).star.spoke b = (Y i).star.spoke b) :
    h.box.ps = h.cut a :: h'.box.ps := by
  rw [box_ps,box_ps,hp,List.map_cons]
  congr 1
  refine List.map_inj_left.mpr fun b hb => ?_
  exact h.cut_eq h' (by simp [NodePose.mem_leaves,hp,hb]) hb r
    (fun i => e i _ ((h'.mem_leaves i _).mpr hb))

end Lays
end Pose

namespace Sample
variable (h : W.Sample X)

def ceil : W.Depth := ⟨_,h.ctrl.ceil⟩
def floor : W.Depth := ⟨_,h.ctrl.floor⟩

@[simp] theorem ceil_apply (i) : h.ceil i = (X i).ceil C := rfl
@[simp] theorem floor_apply (i) : h.floor i = (X i).floor C := rfl

end Sample

namespace Pose.Lays

variable (h : p.Lays X)

/-- Ribbon wire layout. -/
@[instance_reducible] def wireBox : W.WireBox where
  base := h.box
  root := p.root
  ceil := h.ceil
  floor := h.floor

@[simp] theorem wireBox_base : h.wireBox.base = h.box := rfl
@[simp] theorem wireBox_root : h.wireBox.root = p.root := rfl
@[simp] theorem wireBox_ceil : h.wireBox.ceil = h.ceil := rfl
@[simp] theorem wireBox_floor : h.wireBox.floor = h.floor := rfl

theorem shows : h.wireBox.Shows (fun i => (X i).wireData C) where
  addr := h.addr_box
  root := h.root
  ceil := h.ceil_apply
  floor := h.floor_apply
  support := h.axes

theorem wireBox_step (s : W.Step V) :
    (h.step s).wireBox = s.wireBox h.wireBox :=
  WireBox.ext (h.box_step s) rfl rfl rfl

theorem matchWire_step (s : W.Step V) [Nonempty V.α] {q : V.Pose}
    (h' : q.Lays (fun j => X (s.r j))) :
    s.MatchWire h.wireBox h'.wireBox where
  base := h.matchBox_step s h'
  root := (h.step s).root_unique h'.toFits
  ceil := rfl
  floor := rfl

end Pose.Lays

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
