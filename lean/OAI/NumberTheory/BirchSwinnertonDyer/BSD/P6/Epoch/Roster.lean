module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Y
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZoneLimb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layout
public import Mathlib.Data.Finset.Sort

/-!
# A stellar layout at a window

A roster names a star family with fixed root and face,
in a window for a fixed finite axes block.
We set them as PM slots via the TreeWire poses.

Geometry is nominal except where indicated otherwise.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k : I → Docking}

/-- A good family with fixed face and root. -/
@[ext] structure Roster (e : Epoch) {s} (_hs : e.Zone s) (b : Bgt I) (k : I → Docking) where
  root : ℝ
  face : Finset ℝ
  root_mem : root ∈ face
  fits : face ⊆ s
  A : I → Short s
  q : I → ℝ
  vertex : ∀ i, (A i).val.root = root
  active : ∀ i, (A i).val.face = face
  good : e.Good b k q A

namespace Roster

variable (X : e.Roster hs b k)

abbrev a (i : I) : Aster ℝ Unit := (X.A i).val

lemma root_fits : X.root ∈ s := X.fits X.root_mem

abbrev rx : ↥s := ⟨X.root, X.root_fits⟩

abbrev leaves : Finset ℝ := X.face.erase X.root

abbrev lx (x : ℝ) (h : x ∈ X.leaves) : ↥s := ⟨x, X.fits (Finset.mem_of_mem_erase h)⟩

@[simp] lemma val_rx : (X.rx : ℝ) = X.root := rfl

@[simp] lemma val_lx (x h) : (X.lx x h : ℝ) = x := rfl

lemma mem_face {x} (h : x ∈ X.leaves) : x ∈ X.face := Finset.mem_of_mem_erase h

lemma ne_root {x} (h : x ∈ X.leaves) : x ≠ X.root := (Finset.mem_erase.mp h).1

lemma leaf_iff (i x) : (X.a i).Leaf x ↔ x ∈ X.leaves := by
  simp [Aster.Leaf, a, X.active, X.vertex, leaves, and_comm]

/-- Reindex the family and its budget. -/
@[instance_reducible] def pull (h : b.Change c r) : e.Roster hs c (k ∘ r) where
  root := X.root
  face := X.face
  root_mem := X.root_mem
  fits := X.fits
  A := X.A ∘ r
  q := X.q ∘ r
  vertex _ := X.vertex _
  active _ := X.active _
  good := X.good.reindex h

@[instance_reducible] def fixed (e : Epoch) {s} (hs : e.Zone s)
    (h : b.Orb k) (q : ℝ) (A : Short s) : e.Roster hs b k where
  root := A.val.root
  face := A.val.face
  root_mem := A.val.root_mem
  fits := A.face_subset
  A _ := A
  q _ := q
  vertex _ := rfl
  active _ := rfl
  good := h.good e q A

-- Restriction to a singleton may not be definitionally fixed (pose
-- identified by h.vertex). This has no bearing on the static
-- stationary objects themselves.


@[instance_reducible] def point (i : I) : e.Roster hs .spark (fun _ => k i) :=
  X.pull (b.change_point i)

lemma point_fixed (i : I) : X.point i = fixed e hs (Bgt.orb_const ..) (X.q i) (X.A i) :=
  Roster.ext (X.vertex i).symm (X.active i).symm rfl rfl

lemma uniq [Nonempty I] (Y : e.Roster hs b k) (h : X.A = Y.A) (p : X.q = Y.q) :
    X = Y := by
  let i := Classical.ofNonempty (α := I)
  refine Roster.ext ?_ ?_ h p
  · rw [← X.vertex i, ← Y.vertex i,h]
  · rw [← X.active i, ← Y.active i,h]

/-- Change just cutoff. -/
@[instance_reducible] def offset {q : I → ℝ} (h : b.Cut q) : e.Roster hs b k :=
  { X with q, good := X.good.change h }

/-- Pose indices (on s). -/
def leafSet : Finset ↥s := X.leaves.subtype (· ∈ s)

lemma mem_leafSet (j) : j ∈ X.leafSet ↔ j.val ∈ X.leaves := Finset.mem_subtype

/-- Pose, increasing order of leaves. -/
@[instance_reducible] def pose : (hs.wx b.u).Pose where
  root := X.rx
  nodes := X.leafSet.sort
  nodup := List.nodup_cons.mpr ⟨by
    simp [X.mem_leafSet, leaves]
    , X.leafSet.sort_nodup _⟩

@[simp] lemma pose_root : X.pose.root = X.rx := rfl

lemma pose_sorted : X.pose.nodes.SortedLT := X.leafSet.sortedLT_sort

lemma pose_leaves : X.pose.leaves = X.leafSet := by
  ext; exact Finset.mem_sort _


lemma mem_pose (j : ↥s) : j ∈ X.pose.leaves ↔ j.val ∈ X.leaves := by
  rw [X.pose_leaves]
  exact X.mem_leafSet j

lemma lx_pose (x h) : X.lx x h ∈ X.pose.leaves := (X.mem_pose _).mpr h

lemma map_pose : X.pose.leaves.map (Function.Embedding.subtype _) = X.leaves := by
  ext x
  rw [Finset.mem_map]
  exact ⟨by rintro ⟨j,h,rfl⟩; exact (X.mem_pose j).mp h,
    fun h => ⟨_, X.lx_pose x h, rfl⟩⟩

abbrev band (i : I) : Ribbon := e.ribbon s (k i) (X.q i) (X.a i)

lemma band_root (i) : (X.band i).star.root = X.root := X.vertex i

lemma band_leaves (i) : (X.band i).leaves = X.leaves := by
  change (X.A i).val.face.erase (X.A i).val.root = _
  rw [X.active,X.vertex]

lemma lay : X.pose.Lays X.band where
  root i := (X.band_root i).symm
  leaves i := X.map_pose.trans (X.band_leaves i).symm
  ctrl := (X.good.ctrl hs).mono (hs.wx b.u).b.v_lin
  weight := .inl (Budget.light_basic _)
  axes i := (e.axes_ribbon (X.A i).face_subset _ _).trans (hs.wx_range b.u i).ge


abbrev tray : (hs.wx b.u).Tray := X.lay.box.toTray

abbrev w := X.tray.w

abbrev ps := X.tray.ps

abbrev baseline := X.lay.box.d

abbrev edge (j : ↥s) := X.lay.cut j

lemma ps_eq : X.ps = X.pose.nodes.map X.edge := rfl

lemma mem_ps {z} : z ∈ X.ps ↔ ∃ x, ∃ h, X.edge (X.lx x h) = z := by
  rw [ps_eq,List.mem_map]
  exact ⟨by rintro ⟨j,h,rfl⟩; exact ⟨j.val, (X.mem_pose j).mp h,rfl⟩,
    by rintro ⟨x,h,rfl⟩; exact ⟨_, X.lx_pose x h,rfl⟩⟩

/-- Physical cutoff. -/
abbrev cutoff (i : I) : ℝ := (k i).cut (X.a i).root (X.q i)

lemma cutoff_eq (i) : X.cutoff i = X.q i + (k i).logLen X.root :=
  ((k i).cut_eq _ _).trans (congrArg (fun x => _ + (k i).logLen x) (X.vertex i))

lemma cutoff_lin : Lin b.u X.cutoff := X.good.physical_cut

lemma w_eq (i) : X.w i = .ins (.plus e.V) X.rx (X.cutoff i) := rfl

abbrev spur (x : ℝ) (i : I) := (k i).spoke (X.a i) x


lemma baseline_eq : X.baseline = hs.anchor b.u (fun i => (k i).dock) := by
  change LegTwist.rectangle X.lay.toSample.base =
    LegTwist.rectangle (fun j : ↥s => Motion.Dock.poleC e.R _ (fun i => (k i).dock j))
  apply congrArg
  funext j
  exact Ctrl.ext (funext fun i => (k i).pole_in _ j.property)

private lemma box_pull_aux {C : Context} {W V : WX C} (s : W.Step V)
    {p : W.Pose} {X : W.α → Ribbon} (h : p.Lays X)
    {q : V.Pose} (k : q.Lays (X ∘ s.r)) (u : p.map s.e = q) :
    s.box h.box = k.box := by
  subst q
  exact (h.box_step s).symm

variable (h : b.Change c r)

lemma box_pull :
    (hs.step r h.param).box X.lay.box = (X.pull h).lay.box :=
  box_pull_aux _ _ _ (NodePose.map_refl X.pose)

lemma tray_pull :
    (hs.step r h.param).tray X.tray = (X.pull h).tray :=
  congrArg WX.Box.toTray (X.box_pull h)

lemma matchTray : (hs.step r h.param).MatchTray X.tray (X.pull h).tray :=
  X.tray_pull h ▸ (hs.step r h.param).match_tray _


lemma baseline_pull : (hs.step r h.param).tm X.baseline = (X.pull h).baseline :=
  congrArg WX.Box.d (X.box_pull h)

lemma spur_ctrl {x} (hx : x ∈ X.leaves) :
    Spoke.Ctrl (hs.wx b.u).b.u (X.spur x) :=
  X.lay.spoke (X.lx_pose x hx)

/-- Root dilation. At families this must be defined using
`(X.a i).root` to match the literal cable rescaling. -/
abbrev dil (i : I) := (k i).dil (X.a i).root

abbrev scale (i : I) : ℝ := (X.dil i).s

lemma scale_pos (i) : 0 < X.scale i := (X.dil i).pos

lemma scale_eq (i) : X.scale i = (k i).scale X.root :=
  congrArg (k i).scale (X.vertex i)

lemma scale_len (i) : X.scale i = ((k i).dock X.root).len :=
  (X.scale_eq i).trans ((k i).scale_eq _)

/-- Nominal height. -/
abbrev height (x : ℝ) (i : I) := (Docking.spoke none (X.a i) x).height

lemma spur_height (x i) : (X.spur x i).height = X.scale i * X.height x i :=
  (k i).height ..

lemma height_bound {x} (hx : x ∈ X.leaves) :
    ∃ c, 0 < c ∧ ∀ i, X.height x i ≤ c * b.rate i := by
  obtain ⟨c,hc,p⟩ := X.good.charge
  exact ⟨c,hc,fun i => (p i x ((X.leaf_iff i x).mpr hx)).high⟩

abbrev spool (i : I) := e.cable s (k i) (X.q i) (X.a i)

lemma ready : e.signal.Ready (e.base s b) X.spool := X.good.ready hs

abbrev y : PCat (e.base s b) := X.good.y hs


lemma y_pull : (PCat.reindex (h.can e s)).obj X.y = (X.pull h).y := rfl

end Roster
end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
