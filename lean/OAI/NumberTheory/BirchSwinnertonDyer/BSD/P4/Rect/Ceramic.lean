module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Halo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ProtoOver

/-!
# Packet stem; reference pool

Also integral plate value on an available face.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Log

variable {C : Context} (D : Backdrop C)

namespace Backdrop
variable {p : Packet}

@[instance_reducible]
def stalk (D : Backdrop C) (p : Packet) : Stem C where
  z τ := D.groundZ τ p
  res l := plumb (le_refl D) (.lower p l)

theorem alive (hp : Here C p.face) : (D.stalk p).Alive (D.foot p.face) where
  over _ := D.groundZ_over _ hp
  res_over _ l := by simpa using! plumb_over (le_refl D) (.lower p l) hp
  id _ := D.plumb_id _ hp
  comp _ l m := plumb_plumb (le_refl D) (.lower p l) (le_refl D) (.lower p m) hp

theorem fresh (hp : Here C p.face) {P : Pool C} (e : Free P (D.foot p.face)) :
    FreshZone P (D.foot p.face) :=
  ⟨D.foot_axes hp,e⟩

/-- Common convenience when `p` is not inferable. -/
theorem zone {f} (hp : Here C f) {P : Pool C} (e : Free P (D.foot f)) :
    FreshZone P (D.foot f) :=
  ⟨D.foot_axes hp,e⟩

theorem foot_nonempty (p : Packet) : (D.foot p.face).Nonempty :=
  ⟨_,D.face_foot _ p.root_mem⟩


opaque referImpl (D : Backdrop C) (p : Packet) :
    { P : Pool C // Free P (D.foot p.face) ∧
      (Here C p.face → P.active ⊆ C.halo (D.foot p.face)) } := Classical.indefiniteDescription _ (by
  by_cases h : Here C p.face
  · obtain ⟨P,i,e⟩ := C.exists_pool_halo (D.foot_axes h) (D.foot_nonempty p) (D.foot_finite p.face)
    exact ⟨P,e,fun _ => i⟩
  · obtain ⟨P,e⟩ := Pool.exists_disjoint C (D.foot_finite p.face).countable
    exact ⟨P,e.mono_left P.active_subset_supp,fun g => (h g).elim⟩)

def reference (D : Backdrop C) (p : Packet) : Pool C :=
  (referImpl D p).1

theorem reference_free (p : Packet) :
    Free (D.reference p) (D.foot p.face) :=
  (referImpl D p).2.1

theorem reference_active (hp : Here C p.face) :
    (D.reference p).active ⊆ C.halo (D.foot p.face) :=
  (referImpl D p).2.2 hp

theorem reference_foot (hp : Here C p.face) :
    D.foot p.face ∪ (D.reference p).active ⊆ C.halo (D.foot p.face) :=
  Set.union_subset (C.subset_halo _) (D.reference_active hp)
end Backdrop

namespace Splitter
variable (Y : Primary)

/-- Integral plate value on an available face. -/
noncomputable def ceramic (D : Backdrop C) (Y : Primary) (A : Plate) (_ha : Here C A.face) : Log.Raw C.R.A :=
  (D.stalk (.cell A)).reed (D.reference (.cell A)) Y


theorem ceramic_over (A : Plate) (ha : Here C A.face) :
    (ceramic D Y A ha).over (C.inBlock (C.halo (D.foot A.face))) :=
  fun i j => C.inBlock_mono (D.reference_foot (p := .cell A) ha)
    ((D.alive (p := .cell A) ha).reed_over _ Y i j)

end Splitter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
