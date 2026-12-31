module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.TimeGrid
import OAI.Probability.Langlands.JordanApproximation

/-! More strip geometry: moving tests, trimming cells. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

namespace Strip

variable (s : Strip G) (z x : TimeGroup G)

/-- Transport strip by `x ↦ x * z`. -/
def right : Strip G where
  cell := s.cell.right z
  age := s.age
  pos := s.pos

@[simp] theorem cell_right : (s.right z).cell = s.cell.right z := rfl

@[simp] theorem age_right : (s.right z).age = s.age := rfl

@[simp] theorem profile_right : (s.right z).profile = s.profile.right z :=
  s.cell.strip_right _ _

@[simp] theorem mass_right : (s.right z).mass = s.mass := by simp [mass_eq]

@[simp] theorem right_one : s.right 1 = s := by
  apply Strip.ext <;> simp

@[simp] theorem right_right : (s.right z).right x = s.right (z * x) := by
  apply Strip.ext <;> simp

theorem tendsto_right_tiny (c : Cell G) :
    Tendsto (fun s ↦ s.right z) c.tiny (c.right z).tiny := by
  rintro S ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun a ha ha' ↦ h a ha ha'⟩

theorem tendsto_right : Tendsto (fun s ↦ s.right z) (thin x) (thin (x * z)) := by
  intro S hS
  have h : ∀ᶠ c in Cell.near (x * z), ∀ᶠ s in c.tiny, s ∈ S := eventually_thin.mp hS
  change ∀ᶠ s in thin x, s.right z ∈ S
  rw [eventually_thin]
  filter_upwards [(Cell.tendsto_right z x).eventually h] with c hc
  exact (tendsto_right_tiny z c).eventually hc

end Strip

theorem Test.right {f : Profile G} {s t : Strip G} (h : Test f s t) (z : TimeGroup G) :
    Test f (s.right z) (t.right z) := by
  simp only [Test, Strip.cell_right, Strip.age_right, Cell.closure_right, mem_preimage]
  intro r hr v hv
  simpa [mul_assoc] using h _ hr _ hv

@[simp] theorem test_right_iff (f : Profile G) (s t : Strip G) (z : TimeGroup G) :
    Test f (s.right z) (t.right z) ↔ Test f s t :=
  ⟨fun h ↦ by simpa using h.right z⁻¹, fun h ↦ h.right _⟩

namespace Cell

open MeasureTheory.Langlands Langlands Probability.Langlands

theorem area_mono {c d : Cell G} (h : c.set ⊆ d.set) : c.area ≤ d.area :=
  measureReal_mono h d.jordanSet.measure_lt_top.ne

variable [T2Space G]

open Multiplicative in
theorem exists_cell_between (c : Cell G) {K : Set (TimeGroup G)} (hK : IsCompact K)
    (hne : K.Nonempty) (h : K ⊆ c.set) :
    ∃ d : Cell G, K ⊆ d.set ∧ closure d.set ⊆ c.set := by
  obtain ⟨a, b, u, hu, -, he⟩ := c.rect
  rw [he] at h ⊢
  obtain ⟨l, r, h₁, h₂⟩ := exists_Ioo_between
    (a := a) (b := b) (hK.image continuous_fst.toAdd)
    (image_subset_iff.mpr fun x hx ↦ (h hx).1)
  obtain ⟨v, hv, hj, h₃, h₄⟩ := exists_isOpen_jordanSet (haarProb G)
    (hK.image continuous_snd) hu (image_subset_iff.mpr fun x hx ↦ (h hx).2)
  have h' : K ⊆ (toAdd ⁻¹' Ioo l r) ×ˢ v :=
    fun x hx ↦ ⟨h₁ (mem_image_of_mem _ hx), h₃ (mem_image_of_mem _ hx)⟩
  refine ⟨⟨_, ⟨l, r, v, hv, hj, rfl⟩, hne.mono h'⟩, h', ?_⟩
  change closure (_ ×ˢ v) ⊆ _
  rw [closure_prod_eq]
  exact prod_mono (show closure (toAdd ⁻¹' Ioo l r) ⊆ _ from h₂) h₄

variable [SecondCountableTopology G]

theorem exists_trim (c : Cell G) {a : ℝ} (ha : a < c.area) :
    ∃ d : Cell G, a < d.area ∧ closure d.set ⊆ c.set := by
  have h : ENNReal.ofReal a < kappa G c.set := by
    rw [← ENNReal.ofReal_toReal c.jordanSet.measure_lt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff c.area_pos).mpr ha
  obtain ⟨K, hk, hK, h⟩ := c.isOpen.exists_lt_isCompact h
  obtain ⟨d, hd, hd'⟩ := c.exists_cell_between hK
    (nonempty_of_measure_ne_zero (bot_le.trans_lt h).ne') hk
  refine ⟨d, (ENNReal.ofReal_lt_ofReal_iff d.area_pos).mp (h.trans_le ?_), hd'⟩
  rw [area, measureReal_def, ENNReal.ofReal_toReal d.jordanSet.measure_lt_top.ne]
  exact measure_mono hd

end Cell

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
