module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafBasic

/-!
# Neighborhood filter upstairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Set Topology

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]
  {j : CMap Y X} {k : CMap W Z} {x : X}

namespace CMap

/-- Neighborhood filter of x, lifted upstairs. -/
def up (j : CMap Y X) (x : X) : Filter Y := comap j (𝓝 x)

theorem tendsto_up (j : CMap Y X) (x : X) : Tendsto j (j.up x) (𝓝 x) :=
  tendsto_comap

theorem nhds_le_up (j : CMap Y X) (y : Y) : 𝓝 y ≤ j.up (j y) :=
  tendsto_iff_comap.mp (j.tendsto y)

theorem up_eq (h : IsEmbedding j) (y : Y) : j.up (j y) = 𝓝 y :=
  (h.nhds_eq_comap y).symm

theorem up_open {P : Y → Prop} (h : ∀ᶠ y in j.up x, P y) :
    ∃ u, IsOpen u ∧ x ∈ u ∧ ∀ y, j y ∈ u → P y := by
  obtain ⟨s, hs, sub⟩ := h
  obtain ⟨u, hu, op, hx⟩ := mem_nhds_iff.mp hs
  exact ⟨u, op, hx, fun _ hy => sub (hu hy)⟩


theorem persist {P : Y → Prop} (h : ∀ᶠ y in j.up x, P y) :
    ∀ᶠ z in 𝓝 x, ∀ᶠ y in j.up z, P y := by
  obtain ⟨s, hs, sub⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr hs] with _ hs
  exact ⟨s, hs, sub⟩

theorem near {P : Y → Prop} (h : ∀ᶠ y in j.up x, P y) :
    ∀ᶠ y in j.up x, ∀ᶠ z in 𝓝 y, P z :=
  ((j.tendsto_up x).eventually (persist h)).mono fun y hy => j.nhds_le_up y hy

theorem tendsto_square {q : Y → W} {f : X → Z}
    (e : ∀ y, k (q y) = f (j y)) (h : ContinuousAt f x) :
    Tendsto q (j.up x) (k.up (f x)) := by
  rw [up, up, tendsto_comap_iff]
  exact (h.tendsto.comp (j.tendsto_up x)).congr (fun y => (e y).symm)

theorem of_denseRange {P : X → Prop} (d : DenseRange j)
    (h : ∀ᶠ y in j.up x, P (j y)) : ∃ᶠ z in 𝓝 x, P z := by
  intro g
  obtain ⟨u, ou, hx, p⟩ := up_open (h.and ((j.tendsto_up x).eventually g))
  obtain ⟨y, hy⟩ := d.exists_mem_open ou ⟨x, hx⟩
  exact (p y hy).2 (p y hy).1


theorem here {y : Y} {P : Y → Prop} (h : ∀ᶠ z in j.up (j y), P z) : P y :=
  (h.filter_mono (j.nhds_le_up y)).self_of_nhds

theorem up_eq_bot : j.up x = ⊥ ↔ x ∉ closure (range j) := by
  rw [up,comap_eq_bot_iff_compl_range,mem_closure_iff_frequently,not_frequently]
  rfl

theorem up_id : (CMap.id X).up x = 𝓝 x := comap_id

variable {i : CMap Z Y}

theorem tendsto_up_comp (i : CMap Z Y) (j : CMap Y X) (x : X) :
    Tendsto i ((j.comp i).up x) (j.up x) :=
  tendsto_comap_iff.mpr ((j.comp i).tendsto_up x)

theorem up_comp_le (i : CMap Z Y) (j : CMap Y X) (y : Y) :
    i.up y ≤ (j.comp i).up (j y) :=
  tendsto_iff_comap.mp ((j.tendsto y).comp (i.tendsto_up y))

theorem up_comp_eventually {P : Z → Prop} :
    (∀ᶠ z in (j.comp i).up x, P z) ↔
      ∀ᶠ y in j.up x, ∀ᶠ z in i.up y, P z :=
  ⟨fun h => ((j.tendsto_up x).eventually (persist h)).mono fun y e =>
      e.filter_mono (up_comp_le i j y),
    fun h => ((i.tendsto_up_comp j x).eventually h).mono fun _ => here⟩

end CMap


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
