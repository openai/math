module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePose

/-!
# Pose in a cabin

Position a sheet ribbon in the test window with node order exactly
matching the cabin's spoke list.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open P4 P2

abbrev Sheet.tune {C} (D : Sheet C) (a : Spokes) (w : Wrd Unit) :=
  (D.ribbon a).tag w

namespace Cabin.Covers

variable {C : Context} {b : Cabin C} {D : Sheet C} {a : Spokes}

lemma k_nodes (h : b.Covers D a) :
    (((a.face.erase a.root).toList.map b.axis).map b.k) =
      (a.face.erase a.root).toList := by
  rw [List.map_map]
  exact (List.map_congr_left (g := id) fun i hi =>
      b.k_axis (h.face (Finset.mem_erase.mp (Finset.mem_toList.mp hi)).2)).trans (List.map_id _)

@[instance_reducible] def pose (h : b.Covers D a) : b.W.Pose where
  root := b.axis a.root
  nodes := (a.face.erase a.root).toList.map b.axis
  nodup := by
    refine List.Nodup.of_map b.k ?_
    rw [List.map_cons, b.k_axis h.root, h.k_nodes]
    simp [Finset.nodup_toList]

variable (h : b.Covers D a)

lemma pose_leaves : h.pose.leaves.map b.k = a.face.erase a.root := by
  apply Finset.val_inj.mp
  change Multiset.map b.k (↑h.pose.nodes) = _
  rw [Multiset.map_coe]
  simp only [pose,h.k_nodes,Finset.coe_toList]

lemma lays (w : Wrd Unit) :
    h.pose.Lays (fun _ => D.tune a w) where
  root _ := b.k_axis h.root
  leaves _ := h.pose_leaves
  toSample := WX.Sample.of_cover ((D.valid h.valid).tag _) (i := ())
    ⟨inferInstanceAs (Subsingleton Unit),h.axes⟩

end Cabin.Covers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
