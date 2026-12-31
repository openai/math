module

public import OAI.Geometry.PlaneColoring.CornerDisk.CarrierTemplate
public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.DiskResolution
public import OAI.Geometry.PlaneColoring.Cover.AdjacentReadings
public import OAI.Geometry.PlaneColoring.Cover.SeamPinning

/-!
# Resolving crowns

At a crown we can prescribe which narrow color has the southern role
in the local layout.
-/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild
open CornerDisk Slot

variable {H : Cover} {v : ℂ}

/-- Four sectors with a distinguished starting label. -/
structure Dial (H : Cover) (v : ℂ) where
  s : H.Sectors v
  k : ℤ
  start : s.color k ∈ H.narrow v

namespace Dial

variable (D : Dial H v)

def idx : Slot → ℤ
  | south => D.k
  | east => D.k+1
  | north => D.k+2
  | west => D.k+3

lemma idx_spec (i) : D.k ≤ D.idx i ∧ D.idx i < D.k + 4 := by
  cases i <;> simp only [idx] <;> omega

lemma idx_inj : Function.Injective D.idx := by
  intro i j
  cases i <;> cases j <;> simp [idx]

def color (i : Slot) := D.s.color (D.idx i)

lemma mem (i) : D.color i ∈ H.M v :=
  D.s.mem _

variable [H.SignatureRules]

lemma n_eq : D.s.n = 4 :=
  D.s.n_eq.trans D.s.crown.card_four

lemma color_inj : Function.Injective D.color := by
  intro i j h
  have h' := D.s.eq_iff.mp h
  rw [D.n_eq,Int.ModEq] at h'
  exact D.idx_inj (by have := D.idx_spec i; have := D.idx_spec j; omega)

lemma per : D.s.angle (D.k+4) = D.s.angle D.k + 6 := by
  simpa [D.n_eq] using D.s.per D.k

def fan : Fan where
  a := D.s.angle D.k
  b := D.s.angle (D.k+1)
  c := D.s.angle (D.k+2)
  d := D.s.angle (D.k+3)
  ab := D.s.ang_mono (by omega)
  bc := D.s.ang_mono (by omega)
  cd := D.s.ang_mono (by omega)
  da := by rw [← D.per]; exact D.s.ang_mono (by omega)

lemma span (i) : D.fan.span i =
    Icc (D.s.angle (D.idx i)) (D.s.angle (D.idx i+1)) := by
  cases i <;> simp only [Fan.span,fan,Fan.low,Fan.high,idx,add_assoc,← D.per] <;> rfl

/-- All hull directions at the label of the slot. -/
def hull (i : Slot) : Set ℂ := ray '' {t | H.Hull v (D.color i) t}

lemma sector (i) : D.fan.rays i ⊆ D.hull i := by
  rintro _ ⟨t,ht,rfl⟩
  rw [D.span] at ht
  exact ⟨t,(D.s.inHull _ _ ht).hull,rfl⟩

variable [H.Good] [H.HasParity]

omit [H.SignatureRules] in
lemma hull_topology (i) : IsCompact (D.hull i) ∧ IsConnected (D.hull i) := by
  obtain ⟨l,r,_,_,hl,_,e⟩ := (D.s.crown.pointed (D.mem i)).hull_bounds
  have : D.hull i = ray '' Icc l r := by
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact (e t).mp ht
    · refine image_mono ?_
      exact fun t ht => (e t).mpr ⟨t,ht,rfl⟩
  rw [this]
  exact ⟨isCompact_Icc.image continuous_ray,
    (isConnected_Icc hl).image _ continuous_ray.continuousOn⟩

omit [H.SignatureRules] in
lemma disjoint {i j} (h : H.Blocker v {D.color i,D.color j}) :
    Disjoint (D.hull i) (D.hull j) := by
  have through (i) := (D.s.crown.solid (D.mem i)).through
  rw [disjoint_left]
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
  exact h.hull_disjoint (through i) (through j) hs (Hull.congr ht e)

lemma vert : H.Blocker v {D.color south,D.color north} :=
  D.s.blocker_four D.n_eq _

lemma horiz : H.Blocker v {D.color east,D.color west} := by
  simpa [color,idx,add_assoc] using D.s.blocker_four D.n_eq (D.k+1)

def board : Template where
  fan := D.fan
  hull := D.hull
  unit := by rintro _ _ ⟨_,_,rfl⟩; exact norm_ray _
  sector := D.sector
  compact i := (D.hull_topology i).1
  connected i := (D.hull_topology i).2
  vert := D.disjoint D.vert
  horiz := D.disjoint D.horiz

lemma narrow : H.narrow v = {D.color south,D.color north} := by
  rcases D.s.crown.blocker_iff_pair.mp D.vert with h|h
  · exact h.symm
  · have hw : D.color south ∈ H.wide v := by rw [←h]; simp
    exact (Finset.disjoint_left.mp D.s.crown.narrow_disjoint D.start hw).elim

lemma wide : H.wide v = {D.color east,D.color west} := by
  rcases D.s.crown.blocker_iff_pair.mp D.horiz with h|h
  · have hn : D.color south ∈ H.narrow v := D.start
    simp [←h,D.color_inj.eq_iff] at hn
  · exact h.symm

lemma exists_slot {a} (ha : a ∈ H.M v) : ∃ i, D.color i = a := by
  simp only [D.s.crown.mem_iff_pairs,D.narrow,D.wide,
    Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with (rfl|rfl)|(rfl|rfl) <;> exact ⟨_,rfl⟩

lemma exists_side {a} (ha : a ∈ H.wide v) : ∃ i : Slot, i.Side ∧ D.color i = a := by
  simp only [D.wide,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨east,Or.inl rfl,rfl⟩
  · exact ⟨west,Or.inr rfl,rfl⟩

lemma north_eq {b} (hb : H.narrow v = {D.color south,b}) : D.color north = b := by
  have h : D.color north ∈ H.narrow v := by rw [D.narrow]; simp
  simpa [hb,D.color_inj.eq_iff] using h

def pal (r : ℝ) (x : ℂ) : Palette :=
  (toFinite {a | ∃ i, x ∈ D.board.zone v r i ∧ a = D.color i}).toFinset

variable {r : ℝ} {x : ℂ} {a : Color}

lemma pal_iff : a ∈ D.pal r x ↔ ∃ i, x ∈ D.board.zone v r i ∧ a = D.color i :=
  Finite.mem_toFinset _

lemma entry {i} : D.color i ∈ D.pal r x ↔ x ∈ D.board.zone v r i := by
  simp [D.pal_iff,D.color_inj.eq_iff]

lemma occupancy (r i) : {x | D.color i ∈ D.pal r x} = D.board.zone v r i :=
  Set.ext fun _ => D.entry

lemma legal (hr : 0 < r) (x) : H.Legal v (D.pal r x) := by
  refine D.s.crown.legal_iff.mpr ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨i,_,rfl⟩ := D.pal_iff.mp ha
    exact D.mem i
  · rw [D.wide]
    intro h
    exact disjoint_left.mp (D.board.separated v hr)
      (D.entry.mp (h (by simp))) (D.entry.mp (h (by simp)))

def resolution (hr : 0 < r) : Resolution H v r where
  south := D.color south
  narrow := D.start
  pal := D.pal r
  occupied := by
    intro x
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨_,h,_⟩ := D.pal_iff.mp ha
      exact D.board.inside hr h
    · intro h
      obtain ⟨i,hi⟩ := D.board.cover hr h
      exact ⟨_,D.entry.mpr hi⟩
  closed a := by
    by_cases h : a ∈ H.M v
    · obtain ⟨_,rfl⟩ := D.exists_slot h
      rw [D.occupancy]
      exact D.board.closed ..
    · have : {x | a ∈ D.pal r x} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => h ((D.legal hr x).subset hx)
      rw [this]
      exact isClosed_empty
  legal := D.legal hr
  rim := by
    intro a t ha ht
    obtain ⟨i,rfl⟩ := D.exists_slot ha
    exact D.entry.mpr (D.board.through_rim v r ⟨t,ht,rfl⟩)
  connected := by rw [D.occupancy]; exact D.board.connected_south v hr
  junction := by
    intro b c hb hc
    obtain rfl := D.north_eq hb
    obtain ⟨i,hi,rfl⟩ := D.exists_side hc
    simp only [D.entry,D.board.junction hr hi]
    exact ⟨_,rfl,fun _ e => e⟩
  cross := by
    intro b c x hb hc
    obtain rfl := D.north_eq hb
    obtain ⟨i,hi,rfl⟩ := D.exists_side hc
    intro hs hn he
    obtain rfl := (D.board.junction hr hi).mp ⟨D.entry.mp hs,D.entry.mp hn,D.entry.mp he⟩
    exact ⟨(node_dist v i hr).trans (by linarith),
      (D.board.cross v hr hi).map D.color (Eventually.of_forall fun _ _ => D.pal_iff)⟩

end Dial

theorem exists_resolution [H.Good] [H.HasParity] [H.SignatureRules]
    (hv : H.Crown v) {r} (hr : 0 < r) {a} (ha : a ∈ H.narrow v) :
    ∃ D : Resolution H v r, D.south = a := by
  obtain ⟨s⟩ := hv.exists_sectors
  obtain ⟨k,rfl⟩ := s.mem_iff.mp (hv.narrow_subset ha)
  exact ⟨(Dial.mk s k ha).resolution hr,rfl⟩

end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
