module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell

/-!
# The thin filter on strips

First the open cell tends to a **location** (the cell need not contain the location).
Then with cell fixed the positive age tends to zero. Thus "thin enough" can depend
on the cell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

/-- Cells near a location. -/
def Cell.near (z : TimeGroup G) : Filter (Cell G) where
  sets := {s | ∃ U ∈ 𝓝 z, ∀ c : Cell G, closure c.set ⊆ U → c ∈ s}
  univ_sets := ⟨univ, univ_mem, fun _ _ ↦ trivial⟩
  sets_of_superset := by
    rintro s t ⟨U, hU, hs⟩ h
    exact ⟨U, hU, fun c hc ↦ h (hs c hc)⟩
  inter_sets := by
    rintro s t ⟨U, hU, hs⟩ ⟨V, hV, ht⟩
    exact ⟨_, inter_mem hU hV, fun c hc ↦
      ⟨hs c (hc.trans inter_subset_left), ht c (hc.trans inter_subset_right)⟩⟩

/-- Strips on a fixed cell, of tiny age. -/
def Cell.tiny (c : Cell G) : Filter (Strip G) where
  sets := {s | ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, ∀ ha : 0 < a, a < δ → Strip.mk c a ha ∈ s}
  univ_sets := ⟨1, zero_lt_one, fun _ _ _ ↦ trivial⟩
  sets_of_superset := by
    rintro s t ⟨δ, hδ, hs⟩ h
    exact ⟨δ, hδ, fun a ha h' ↦ h (hs a ha h')⟩
  inter_sets := by
    rintro s t ⟨δ, hδ, hs⟩ ⟨ε, hε, ht⟩
    exact ⟨_, lt_min hδ hε, fun a ha h ↦ ⟨hs a ha (lt_min_iff.mp h).1, ht a ha (lt_min_iff.mp h).2⟩⟩

namespace Cell

theorem eventually_near {z} {P : Cell G → Prop} :
    (∀ᶠ c in near z, P c) ↔ ∃ U ∈ 𝓝 z, ∀ c : Cell G, closure c.set ⊆ U → P c :=
  Iff.rfl

theorem fine_iff {P : Cell G → Prop} : Fine P ↔ ∀ z, ∀ᶠ c in near z, P c := Iff.rfl

theorem Fine.eventually {P : Cell G → Prop} (h : Fine P) (z) : ∀ᶠ c in near z, P c :=
  fine_iff.mp h z

theorem eventually_closure_subset {z} {U : Set (TimeGroup G)} (hU : U ∈ 𝓝 z) :
    ∀ᶠ c in near z, closure c.set ⊆ U :=
  eventually_near.mpr ⟨_, hU, fun _ h ↦ h⟩

theorem eventually_tiny {c : Cell G} {P : Strip G → Prop} :
    (∀ᶠ s in c.tiny, P s) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, ∀ ha : 0 < a, a < δ → P ⟨c, a, ha⟩ :=
  Iff.rfl

theorem eventually_tiny_cell (c : Cell G) : ∀ᶠ s in c.tiny, s.cell = c :=
  eventually_tiny.mpr ⟨_, zero_lt_one, fun _ _ _ ↦ rfl⟩

instance (c : Cell G) : c.tiny.NeBot := by
  refine ⟨fun h ↦ ?_⟩
  have : ∀ᶠ _ in c.tiny, False := by rw [h]; simp
  obtain ⟨δ, hδ, h⟩ := eventually_tiny.mp this
  obtain ⟨a, ha, ha'⟩ := exists_between hδ
  exact h a ha ha'

theorem tendsto_age_tiny (c : Cell G) : Tendsto Strip.age c.tiny (𝓝[>] 0) := by
  intro V hV
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hV
  exact eventually_tiny.mpr ⟨δ, hδ, fun a ha ha' ↦ h ⟨ha, ha'⟩⟩

end Cell

/-- The thin strip filter. -/
def thin (z : TimeGroup G) : Filter (Strip G) :=
  (Cell.near z).bind Cell.tiny

theorem eventually_thin {P : Strip G → Prop} {z} :
    (∀ᶠ s in thin z, P s) ↔ ∀ᶠ c in Cell.near z, ∀ᶠ s in c.tiny, P s :=
  eventually_bind

theorem tendsto_cell_thin (z : TimeGroup G) :
    Tendsto Strip.cell (thin z) (Cell.near z) := by
  intro S hS
  change ∀ᶠ s in thin z, s.cell ∈ S
  rw [eventually_thin]
  filter_upwards [hS] with c hc
  filter_upwards [c.eventually_tiny_cell] with s hs
  rwa [hs]

theorem tendsto_age_thin (z : TimeGroup G) :
    Tendsto Strip.age (thin z) (𝓝[>] 0) := by
  intro V hV
  change ∀ᶠ s in thin z, s.age ∈ V
  exact eventually_thin.mpr (.of_forall fun c ↦ c.tendsto_age_tiny hV)

/-- Nominal band mass. -/
def Strip.mass (s : Strip G) : ℝ := s.profile.mass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
