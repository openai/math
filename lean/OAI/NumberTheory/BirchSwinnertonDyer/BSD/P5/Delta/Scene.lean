module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Tent

/-!
# Pinned scenes

A finite nonempty block of live axes with a list of cuts. Pins
of positive durations, edges monochrome. A forest with one mark
per component, given by building backwards through the list
(or read reversed as building forwards). We always store an
edge from a fresh vertex down toward the marked vertex, using
the corresponding Window convention; the time coordinate on the profile is
fresh-minus-old.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open P3.Stars

/-- One cut. -/
inductive SpanCut
  | pin (i t : ℝ)
  | edge (i j : ℝ) (w : Window)

/-- Rooted forest of such cuts. -/
inductive Planted : Finset ℝ → List SpanCut → Prop
  | nil : Planted ∅ []
  | pin {i t : ℝ} {J l} (ih : Planted J l) (n : i ∉ J) (p : 0 < t) :
      Planted (insert i J) (.pin i t :: l)
  | edge {i j : ℝ} {w : Window} {J l} (ih : Planted J l) (n : i ∉ J) (m : j ∈ J) :
      Planted (insert i J) (.edge i j w :: l)

/-- Scene, possibly empty (e.g. as a spectator). -/
structure Ground (s : Setting) where
  face : Finset ℝ
  live : (face : Set ℝ) ⊆ s.k.axes
  cuts : List SpanCut
  planted : Planted face cuts

/-- A nonempty block of live axes with rooted forest of cuts. -/
structure Scene (s : Setting) extends Ground s where
  nonempty : face.Nonempty

/-- A box. Arbitrary durations; depths strictly positive. -/
structure Chest (s : Setting) where
  face : Finset ℝ
  live : (face : Set ℝ) ⊆ s.k.axes
  nonempty : face.Nonempty
  time : ℝ → ℝ
  pos (i : ℝ) : i ∈ face → 0 < time i

variable {s : Setting} {I J : Finset ℝ} {l r : List SpanCut}
variable {i j t : ℝ} {w : Window}

namespace Planted

lemma pin_mem (h : Planted I l) (m : SpanCut.pin i t ∈ l) : i ∈ I ∧ 0 < t := by
  induction h with
  | nil => cases m
  | pin _ _ p ih =>
    rcases List.mem_cons.mp m with e|e
    · cases e; exact ⟨Finset.mem_insert_self ..,p⟩
    · exact (ih e).imp_left Finset.mem_insert_of_mem
  | edge _ _ _ ih =>
    exact (ih (by simpa using m)).imp_left Finset.mem_insert_of_mem

lemma edge_mem (h : Planted I l) (m : SpanCut.edge i j w ∈ l) :
    i ∈ I ∧ j ∈ I ∧ i ≠ j := by
  induction h with
  | nil => cases m
  | pin _ _ _ ih =>
    obtain ⟨x,y,n⟩ := ih (by simpa using m)
    exact ⟨Finset.mem_insert_of_mem x,Finset.mem_insert_of_mem y,n⟩
  | edge _ n p ih =>
    rcases List.mem_cons.mp m with e|e
    · cases e
      exact ⟨Finset.mem_insert_self ..,Finset.mem_insert_of_mem p,ne_of_mem_of_not_mem p n |>.symm⟩
    · obtain ⟨x,y,b⟩ := ih e
      exact ⟨Finset.mem_insert_of_mem x,Finset.mem_insert_of_mem y,b⟩

lemma cuts_nil (h : Planted I l) (e : ¬ I.Nonempty) : l = [] := by
  cases h with
  | nil => rfl
  | pin => exact (e (Finset.insert_nonempty ..)).elim
  | edge => exact (e (Finset.insert_nonempty ..)).elim

lemma union (h : Planted I l) (g : Planted J r) (d : Disjoint I J) :
    Planted (I ∪ J) (l ++ r) := by
  induction h with
  | nil => simpa
  | pin _ n p ih =>
    rw [Finset.disjoint_insert_left] at d
    rw [Finset.insert_union,List.cons_append]
    exact (ih d.2).pin (by simp [n,d.1]) p
  | edge _ n m ih =>
    rw [Finset.disjoint_insert_left] at d
    rw [Finset.insert_union,List.cons_append]
    exact (ih d.2).edge (by simp [n,d.1]) (Finset.mem_union_left _ m)

private lemma pins_aux (a : ℝ → ℝ) (l : List ℝ)
    (h : ∀ i ∈ l, 0 < a i) (n : l.Nodup) :
    Planted l.toFinset (l.map fun i => .pin i (a i)) := by
  induction l with
  | nil => simpa using Planted.nil
  | cons i l ih =>
    rw [List.nodup_cons] at n
    rw [List.forall_mem_cons] at h
    rw [List.toFinset_cons,List.map_cons]
    exact (ih h.2 n.2).pin (by simpa using n.1) h.1

lemma pins (a : ℝ → ℝ) (h : ∀ i ∈ I, 0 < a i) :
    Planted I (I.toList.map fun i => .pin i (a i)) := by
  simpa using pins_aux a I.toList (by simpa) I.nodup_toList

lemma single (i) (p : 0 < t) : Planted {i} [.pin i t] := by
  simpa using nil.pin (Finset.notMem_empty i) p

lemma star (p : 0 < t) (f : ℝ → Window) {l : List ℝ} (n : (j :: l).Nodup) :
    Planted (insert j l.toFinset)
      ((l.map fun i => .edge i j (f i)) ++ [.pin j t]) := by
  induction l with
  | nil => simpa using single j p
  | cons i l ih =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at n
    rw [List.toFinset_cons,Finset.insert_comm,List.map_cons,List.cons_append]
    exact (ih (List.nodup_cons.mpr ⟨n.1.2,n.2.2⟩)).edge
      (by simp [Ne.symm n.1.1,n.2.1]) (Finset.mem_insert_self ..)

end Planted

namespace Ground

variable (X : Ground s)

/-- One pin here. -/
abbrev Pin (i t : ℝ) := SpanCut.pin i t ∈ X.cuts

/-- One edge here, in its stored orientation. -/
abbrev Edge (i j : ℝ) (w : Window) := SpanCut.edge i j w ∈ X.cuts

section
variable {X}

lemma Pin.mem (p : X.Pin i t) : i ∈ X.face := (X.planted.pin_mem p).1
lemma Pin.pos (p : X.Pin i t) : 0 < t := (X.planted.pin_mem p).2

lemma Edge.left (p : X.Edge i j w) : i ∈ X.face := (X.planted.edge_mem p).1
lemma Edge.right (p : X.Edge i j w) : j ∈ X.face := (X.planted.edge_mem p).2.1
lemma Edge.ne (p : X.Edge i j w) : i ≠ j := (X.planted.edge_mem p).2.2

end

/-- Use a spectator as scene on its own when nonempty. -/
@[instance_reducible] def scene (h : X.face.Nonempty) : Scene s :=
  ⟨X,h⟩

lemma block : s.C.Block X.face := ⟨X.face.finite_toSet,X.live⟩

/-- A box (possibly empty). -/
@[instance_reducible] def box (b : (I : Set ℝ) ⊆ s.k.axes)
    (a : ℝ → ℝ) (p : ∀ i ∈ I, 0 < a i) : Ground s where
  face := I
  live := b
  cuts := _
  planted := .pins a p

lemma box_pin (b : (I : Set ℝ) ⊆ s.k.axes) (a p) :
    (box b a p).Pin i t ↔ i ∈ I ∧ a i = t := by
  simp [box,Pin]

lemma box_edge (b : (I : Set ℝ) ⊆ s.k.axes) (a p) :
    ¬ (box b a p).Edge i j w := by
  simp [box,Edge]

end Ground

namespace Chest

variable (B : Chest s)

/-- Pin every axis. -/
@[instance_reducible] def scene : Scene s :=
  ⟨.box B.live B.time B.pos,B.nonempty⟩

lemma pin_iff : B.scene.Pin i t ↔ i ∈ B.face ∧ B.time i = t :=
  Ground.box_pin B.live B.time B.pos

lemma no_edge : ¬ B.scene.Edge i j w := Ground.box_edge B.live B.time B.pos

/-- All durations positive integers. -/
def Whole : Prop := ∀ i ∈ B.face, ∃ n : ℕ, B.time i = (n:ℝ)+1

/-- Critical pin. -/
@[instance_reducible] def one (h : i ∈ s.k.axes) : Chest s where
  face := {i}
  live := by simpa
  nonempty := Finset.singleton_nonempty _
  time _ := s.R.b
  pos _ _ := s.R.b_pos

/-- Activate and shorten. -/
structure Allows (B D : Chest s) : Prop where
  sub : B.face ⊆ D.face
  le {i : ℝ} : i ∈ B.face → D.time i ≤ B.time i

instance : Preorder (Chest s) where
  le := Allows
  le_refl _ := ⟨Finset.Subset.rfl,fun _ => le_rfl⟩
  le_trans _ _ _ h g := ⟨h.sub.trans g.sub,fun hi => (g.le (h.sub hi)).trans (h.le hi)⟩

end Chest

namespace Desk

variable {B D : Desk s.k}

@[instance_reducible] def chest (B : Desk s.k) : Chest s where
  face := B.face
  live := B.live
  nonempty := ⟨_,B.has⟩
  time := B.time
  pos i _ := B.positive i

abbrev scene (B : Desk s.k) := B.chest.scene

lemma chest_le (u : B ≤ D) : B.chest ≤ D.chest := ⟨u.sub,time_le u⟩

end Desk

namespace Venue

variable (S : Venue s.k)

/-- Spokes with root pinned. -/
@[instance_reducible] def scene : Scene s where
  face := S.face
  live := S.live
  nonempty := ⟨_,S.root_mem⟩
  cuts := ((S.face.erase S.root).toList.map fun i => SpanCut.edge i S.root (S.wind i ())) ++
    [SpanCut.pin S.root S.rim]
  planted := by
    have n : (S.root :: (S.face.erase S.root).toList).Nodup :=
      List.nodup_cons.mpr ⟨by simp,Finset.nodup_toList _⟩
    simpa only [Finset.toList_toFinset,Finset.insert_erase S.root_mem] using
      Planted.star S.rim_pos (fun i => S.wind i ()) n

lemma pin_iff : S.scene.Pin i t ↔ i = S.root ∧ t = S.rim := by
  simp [scene,Ground.Pin]

lemma edge_iff : S.scene.Edge i j w ↔ S.Leaf i ∧ S.root = j ∧ S.wind i () = w := by
  simp [scene,Ground.Edge,Finset.mem_erase,Aster.Leaf,and_comm]

lemma leaf_edge (h : S.Leaf i) : S.scene.Edge i S.root (S.wind i ()) :=
  S.edge_iff.mpr ⟨h,rfl,rfl⟩

end Venue

namespace Scene

variable (X : Scene s) (Y : Ground s)

/-- Add components. -/
@[instance_reducible] def plus (h : Disjoint X.face Y.face) : Scene s where
  face := X.face ∪ Y.face
  live := by simpa using Set.union_subset X.live Y.live
  nonempty := X.nonempty.mono Finset.subset_union_left
  cuts := X.cuts ++ Y.cuts
  planted := X.planted.union Y.planted h

/-- Decomposition into components X and Y (Y possibly empty). -/
structure Joint (X : Scene s) (Y : Ground s) (Z : Scene s) : Prop where
  disjoint : Disjoint X.face Y.face
  face : Z.face = X.face ∪ Y.face
  cuts : Z.cuts.Perm (X.cuts ++ Y.cuts)

lemma joint_plus (h) : X.Joint Y (X.plus Y h) := ⟨h,rfl,.refl _⟩

namespace Joint

variable {X Y} {Z : Scene s}

lemma left (h : X.Joint Y Z) : X.face ⊆ Z.face := by rw [h.face]; exact Finset.subset_union_left
lemma right (h : X.Joint Y Z) : Y.face ⊆ Z.face := by rw [h.face]; exact Finset.subset_union_right

lemma pin (h : X.Joint Y Z) : Z.Pin i t ↔ X.Pin i t ∨ Y.Pin i t :=
  h.cuts.mem_iff.trans List.mem_append

lemma edge (h : X.Joint Y Z) : Z.Edge i j w ↔ X.Edge i j w ∨ Y.Edge i j w :=
  h.cuts.mem_iff.trans List.mem_append

lemma symm {Y : Scene s} (h : X.Joint Y.toGround Z) : Y.Joint X.toGround Z :=
  ⟨h.disjoint.symm,h.face.trans (Finset.union_comm ..),h.cuts.trans List.perm_append_comm⟩

end Joint

/-- Activate one axis with a critical pin if not yet present. -/
@[instance_reducible] def light (h : i ∈ s.k.axes) : Scene s where
  face := insert i X.face
  live := by simpa using Set.insert_subset_iff.mpr ⟨h,X.live⟩
  nonempty := Finset.insert_nonempty ..
  cuts := if i ∈ X.face then X.cuts else .pin i s.R.b :: X.cuts
  planted := by
    split
    next m => rw [Finset.insert_eq_of_mem m]; exact X.planted
    next n => exact X.planted.pin n s.R.b_pos

lemma light_pin (h : i ∈ s.k.axes) :
    (X.light h).Pin j t ↔ X.Pin j t ∨ (i ∉ X.face ∧ j = i ∧ t = s.R.b) := by
  by_cases e : i ∈ X.face <;> simp [light,e,Ground.Pin,or_comm]

lemma light_edge (v) (h : v ∈ s.k.axes) :
    (X.light h).Edge i j w ↔ X.Edge i j w := by
  by_cases e : v ∈ X.face <;> simp [light,e,Ground.Edge]

lemma joint_light (h : i ∈ s.k.axes) (n : i ∉ X.face) :
    (Chest.one h).scene.Joint X.toGround (X.light h) := by
  refine ⟨Finset.disjoint_singleton_left.mpr n,(Finset.singleton_union ..).symm,?_⟩
  simp [light,n,Chest.one,Chest.scene,Ground.box]

end Scene

/-- Activate spare if needed. -/
abbrev Venue.house (S : Venue s.k) := S.scene.light s.k.has

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
