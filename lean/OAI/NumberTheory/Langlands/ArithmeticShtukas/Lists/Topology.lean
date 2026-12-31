module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
# Margins on absolute and relative clocks
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

open LatticeModifications Filter Topology

variable {n : ℕ} {Emb : Type} {d : Lists n Emb} {c : ClockData d.Leg}
variable {t : c.Color} {B : ℝ}

lemma Packets.eventually {A : Type*} {axis : d.High → A} (h : d.Packets c axis t) :
    ∀ᶠ u in 𝓝 t, d.Packets c axis u := by
  have bef : ∀ᶠ u in 𝓝 t, ∀ i k, c.Before t i k → c.Before u i k := by
    simp only [eventually_all]
    exact fun _ _ hik ↦ hik.eventually
  have low : ∀ᶠ u in 𝓝 t, ∀ i j, c.time u (.inl (.inl i)) j ∈ Set.Ioo 0 (1 / 2) := by
    simp only [eventually_all]
    intro i j
    exact (isOpen_Ioo.preimage (c.continuous_time _ j)).mem_nhds (h.low i j)
  filter_upwards [h.basic.eventually, bef, low] with u hu hb hl
  exact ⟨hu, fun i k lt ↦ hb _ _ (h.low_order i k lt), hl,
    fun i k lt e ↦ hb _ _ (h.high_order i k lt e)⟩

lemma Regular.eventually (h : d.Regular c t) :
    ∀ᶠ u in 𝓝 t, d.Regular c u := by
  have pos : ∀ᶠ u in 𝓝 t, ∀ j, 0 < u j := by
    rw [eventually_all]
    intro j
    exact (isOpen_lt continuous_const (continuous_apply j)).mem_nhds (h.pos j)
  filter_upwards [h.strict.eventually, pos, (h.packets id).eventually] with u hu hp ha
  exact ⟨hu, hp, fun i j ↦ (ha.low i j).2⟩

lemma Range.eventually (h : d.Range c B t) :
    ∀ᶠ u in 𝓝 t, d.Range c B u := by
  have bound : ∀ᶠ u in 𝓝 t, ∀ j, u j < B := by
    rw [eventually_all]
    intro j
    exact (isOpen_lt (continuous_apply j) continuous_const).mem_nhds (h.lt j)
  filter_upwards [h.regular.eventually, bound] with u a b
  exact ⟨a, b⟩

lemma Short.eventually (h : d.Short c t) :
    ∀ᶠ u in 𝓝 t, d.Short c u :=
  h.range.eventually

variable (d c)

lemma isOpen_packets {A : Type*} (axis : d.High → A) : IsOpen {t | d.Packets c axis t} :=
  isOpen_iff_mem_nhds.2 (fun _ h ↦ Packets.eventually h)

lemma isOpen_regular : IsOpen {t | d.Regular c t} :=
  isOpen_iff_mem_nhds.2 (fun _ h ↦ Regular.eventually h)

lemma isOpen_range (B) : IsOpen {t | d.Range c B t} :=
  isOpen_iff_mem_nhds.2 (fun _ h ↦ Range.eventually h)

lemma isOpen_short : IsOpen {t | d.Short c t} :=
  d.isOpen_range c _

lemma exists_short : ∃ t, d.Short c t ∧ c.RatLen t := by
  obtain ⟨t, hr, hs, ht⟩ := c.exists_short_strict d.nodup_order (show (0 : ℝ) < 1 / 2 by norm_num)
  exact ⟨t, ⟨⟨hs, fun j ↦ (ht j).1, fun _ _ ↦ (ht _).2⟩, fun j ↦ (ht j).2⟩, hr⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
