module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open P2 P4 SharedCat

theorem positive_iff {A : Type*} [Category* A] [Abelian A] [Length A]
    (W : Wire A) (h : W.Standard) (p : Pole) :
    0 < p.width ↔ ¬ IsZero (W.obj p) := by
  rw [← len_eq_zero, h p, posPart_eq_zero, not_le]

structure Mount (C : Context) (I : Type) where
  axes : I ↪ ℝ
  live : ∀ i, axes i ∈ C.model.axes

namespace Mount
variable {C : Context} {I : Type}

instance [Finite I] : Nonempty (Mount C I) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  let k := (⟨f,hf⟩ : I ↪ ℕ).trans (Infinite.natEmbedding C.model.axes)
  exact ⟨k.trans (.subtype _), fun i => (k i).property⟩

variable (m : Mount C I)

def active (J : Finset I) : Finset ℝ :=
  J.map m.axes

theorem active_live (J : Finset I) :
    (m.active J : Set ℝ) ⊆ C.model.axes := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
  exact m.live i

theorem active_card (J : Finset I) :
    (m.active J).card = J.card := Finset.card_map _

def distinguished : I ↪ ℝ := m.axes.trans realAxis

variable [Fintype I]
variable (p : I → Pole) (hp : ∀ i, 0 < (p i).width)

/-- Sheet realizing the given positive rectangle. -/
def sheet : Raw.Sheet C where
  box := Box.window C.R.ref m.axes p
  live := (Box.window_live _ _).trans (Set.range_subset_iff.mpr m.live)
  pos x := by
    by_cases h : x ∈ Set.range m.axes
    · obtain ⟨i,rfl⟩ := h
      rw [Box.window_hit]; exact hp i
    · rw [Box.window_miss _ _ h]
      exact (Raw.Sheet.base C).pos x

theorem sheet_hit (i : I) :
    m.sheet p hp (m.axes i) = p i := Box.window_hit ..

theorem sheet_miss {x} (h : x ∉ Set.range m.axes) :
    m.sheet p hp x = C.R.ref := Box.window_miss _ _ h

theorem sheet_width (i : I) :
    (m.sheet p hp).width (m.axes i) = (p i).width := by
  rw [Raw.Sheet.width, sheet_hit]

theorem sheet_volume :
    (m.sheet p hp).volume = ∏ i, ((p i).width / C.R.b) := by
  rw [Raw.Sheet.volume_eq _ (Finset.univ.map m.axes), Finset.prod_map]
  · simp only [sheet_width]
  · simpa using! (Box.window_live (r := C.R.ref) m.axes p)

/-- Physical rectangle. In particular by `R.Link.top`, the label
field for the sheet uses exactly the sensor of that rectangle. -/
theorem sheet_rect :
    (m.sheet p hp).rect = Box.window C.R.ref m.distinguished p := by
  refine Box.ext fun x => ?_
  by_cases hin : x ∈ Set.range m.distinguished
  · obtain ⟨i,rfl⟩ := hin
    rw [Box.window_hit]
    exact ((m.sheet p hp).rect_apply _).trans (m.sheet_hit p hp i)
  rw [Box.window_miss _ _ hin]
  by_cases hr : x ∈ Set.range realAxis
  · obtain ⟨y,rfl⟩ := hr
    rw [Raw.Sheet.rect_apply]
    exact m.sheet_miss p hp (by rintro ⟨i,rfl⟩; exact hin ⟨i,rfl⟩)
  · exact Box.onAxes_off _ _ hr

end Mount

/-- Conversely all the sheet setups can be read in finite rectangle
terms, including all active axes. -/
theorem mounts {C : Context} (D : Raw.Sheet C) (active : Finset ℝ)
    (live : ↑active ⊆ C.model.axes) :
    ∃ (I : Type) (_ : Fintype I) (m : Mount C I) (J : Finset I)
      (p : I → Pole) (hp : ∀ i, 0 < (p i).width),
      active = m.active J ∧ D = m.sheet p hp := by
  classical
  let s := D.box.live ∪ (active : Set ℝ)
  have fs : s.Finite := D.box.finite_live.union active.finite_toSet
  let := fs.fintype
  let m : Mount C s := ⟨.subtype _, fun i => Set.union_subset D.live live i.property⟩
  let J := Finset.univ.filter fun i : s => m.axes i ∈ active
  refine ⟨s, inferInstance, m, J, fun i => D (m.axes i), fun _ => D.pos _, ?_, ?_⟩
  · ext x
    simp only [Mount.active, Finset.mem_map, J, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨⟨x, .inr hx⟩, hx, rfl⟩, by rintro ⟨_, h, rfl⟩; exact h⟩
  · apply Raw.Sheet.box_injective
    symm
    exact Box.window_self m.axes D.box (fun x h => ⟨⟨x, .inl h⟩, rfl⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline
