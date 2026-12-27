module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RectBerth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward

/-!
# Anchors for layouts

Slot leg band in place. In particular `Pose.Lays.legging` wraps a
ribbon layout adding the band.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Rect

variable {τ υ ξ : ℕ}
variable {C : Context} {W : WX C}

def legPiece (τ : ℕ) (b : W.b.Light) (I : Slab) : Cut W.L :=
  ⟨ClosedLeg.const b (τ • I.leg), fun _ => nsmul_nonneg I.leg_nonneg τ⟩

def legBand (τ : ℕ) (b : W.b.Light) (x : W.I) (I : Slab) : Cut W.T :=
  LegTwist.legCut x (legPiece τ b I)

theorem legBand_eq (τ : ℕ) (b : W.b.Light) (x : W.I) (I : Slab) :
    legBand τ b x I = τ • W.bandCut b x I.bottom_hi := by
  apply Subtype.ext
  change LegTwist.oneLeg x _ = τ • LegTwist.oneLeg x _
  rw [← map_nsmul]; rfl

theorem stamp_legBand (i : W.α) (τ : ℕ) (b : W.b.Light) (x : W.I) (I : Slab) :
    (W.stamp i).cut (legBand τ b x I) = τ • I.cut (W.k i x) := by
  rw [legBand_eq,map_nsmul]
  exact congrArg (τ • ·) (Subtype.ext (W.stamp_oneLeg ..))

namespace Anchor

variable {i : W.α} {D : Backdrop C}
variable {p : Packet} {ps : List (Cut W.T)} {x : W.I}
variable (h : W.Anchor i D τ p ps x)
include h

theorem bounded : W.b.Bounded :=
  have := h.one
  Budget.bounded_finite _

theorem light : W.b.Light := h.bounded.light

theorem leg_mem : legBand τ h.light x p.slab ∈ ps := by
  apply h.cut_mem
  rw [stamp_legBand,h.root]
  exact p.cut_mem τ

theorem band_mem : τ • W.bandCut h.light x p.slab.bottom_hi ∈ ps := by
  simpa only [legBand_eq] using h.leg_mem

theorem restr_leg : W.station.Restr [legBand τ h.light x p.slab] ps :=
  W.station.restr_of_le (by
    intro q hq; obtain rfl := List.mem_singleton.mp hq; exact ⟨_,h.leg_mem,le_rfl⟩)

theorem band_restr :
    W.station.Restr [τ • W.bandCut h.light x p.slab.bottom_hi] ps := by
  simpa only [legBand_eq] using h.restr_leg

end Anchor



variable {D : Backdrop C} {s : Scene}

theorem Covers.legLays {i : W.α} (h : W.Covers (D.foot s.face) i) (w) :
    ∃ p : W.Pose, p.Lays (fun _ => (D.ribbon s).tag w) :=
  let v : (D.ribbon s).Valid C :=
    D.ribbon_valid ((D.face_foot _).trans h.block.subset)
  h.lays (v.tag w)

namespace Pose.Lays

variable {p : W.Pose} {w : Wrd Unit}
variable (h : p.Lays (fun _ => (D.ribbon s).tag w))
variable [Subsingleton W.α]

/-- The actual list of cuts with anchor band on top. -/
abbrev pants (τ : ℕ) (I : Slab) : List (Cut W.T) :=
  legBand τ (Budget.light_finite W.b) p.root I :: h.box.ps

theorem legging (i : W.α) (τ : ℕ) (I : Slab) :
    W.Anchor i D τ (.step s I) (h.pants τ I) p.root := by
  refine ⟨⟨‹_›,h.axes i⟩,?_,h.root i⟩
  rw [pants,List.map_cons,stamp_legBand,h.root,Packet.step_cuts]
  exact congrArg ((τ • I.cut s.root) ::ₘ ·) (h.stampCuts i)


omit [Subsingleton W.α] in
theorem legging_deck (i : W.α) (I : Slab) (a : W.Cap) :
    W.Deck i D (.step s I) (a i) (h.twist + W.pole p.root a) :=
  Anchor.deck_base (h.stamp_twist i) _ (by rw [stamp_pole,h.root]; rfl)



theorem pants_perm (I : Slab) {i : W.α} {x : W.I} {ps}
    (k : W.Anchor i D τ (.step s I) ps x) :
    (h.pants τ I).Perm ps :=
  (h.legging i τ I).perm k


end Pose.Lays


namespace Anchor


variable {x : W.I} {ps : List (Cut W.T)} {i : W.α}

section
variable {p : Packet} (h : W.Anchor i D τ p ps x)
include h

/-- Positions on the packet face. -/
def nodes (_ : W.Anchor i D τ p ps x) : Finset W.I :=
  Finset.univ.filter (fun y => W.k i y ∈ p.face)

theorem mem_nodes {y} : y ∈ h.nodes ↔ W.k i y ∈ p.face := by simp [nodes]

theorem map_nodes : h.nodes.map (W.k i) = p.face := by
  ext a
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact h.mem_nodes.mp hy
  intro ha
  obtain ⟨y,rfl⟩ := h.covers.subset (D.face_foot p.face ha)
  exact ⟨y,h.mem_nodes.mpr ha,rfl⟩

theorem root_nodes : x ∈ h.nodes :=
  h.mem_nodes.mpr (by rw [h.root]; exact p.root_mem)

end

variable {A : Plate}
variable (h : W.Anchor i D τ (.cell A) ps x)
include h

def tooth (y : W.I) : Cut W.T :=
  legBand τ h.light y (A.slab (W.k i y))

theorem stamp_tooth (y) :
    (W.stamp i).cut (h.tooth y) = τ • (A.slab (W.k i y)).cut (W.k i y) :=
  stamp_legBand ..


theorem tooth_mem {y} (hy : y ∈ h.nodes) : h.tooth y ∈ ps :=
  h.cut_mem (by rw [stamp_tooth]; exact A.cut_mem τ (h.mem_nodes.mp hy))

theorem teeth :
    h.nodes.val.map h.tooth = (ps : Multiset (Cut W.T)) := by
  apply Multiset.map_injective (W.stamp_cut_injective i h.one)
  rw [Multiset.map_map, Multiset.map_coe,h.cuts,Packet.cell_cuts,Plate.cuts,
    ← show h.nodes.map (W.k i) = A.face from h.map_nodes, Finset.map_val,Multiset.map_map]
  exact Multiset.map_congr rfl (fun _ _ ↦ h.stamp_tooth _)

theorem mem_iff_teeth {p : Cut W.T} :
    p ∈ ps ↔ ∃ y ∈ h.nodes, h.tooth y = p := by
  rw [← Multiset.mem_coe, ← h.teeth]
  exact Multiset.mem_map

end Anchor

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
