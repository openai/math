module

public import OAI.CategoryTheory.Langlands.Fishing.RangeStatement
public import OAI.NumberTheory.Langlands.CocycleCalculus

/-!
# Equation functoriality
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter MeasureTheory Set

variable {G H : Type} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]
  (i : G →* H)

section

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α] {a b c : Meter α G}

private theorem pull {Ω : Type} [MeasurableSpace Ω] {m : Meter α Ω} (hi : MeasurableEmbedding i)
    {f : Ω → H} (hr : m.Read (a.map i hi.measurable) f) :
    ∃ f', m.Read a f' ∧ ∀ᵐ w ∂m.measure, i (f' w) = f w := by
  refine ⟨fun w => hi.invFun (f w), hr.trans ⟨hi.measurable_invFun,
    ((a.read_map i hi.measurable).map _ hi.measurable_invFun).eq a.read_self
      (.of_forall hi.leftInverse_invFun)⟩, ?_⟩
  · apply hr.ae (P := fun y => i (hi.invFun y) = y)
    suffices ∀ᵐ y ∂(a.map i hi.measurable).measure, y ∈ range i by
      filter_upwards [this]
      rintro _ ⟨x, rfl⟩
      rw [hi.leftInverse_invFun]
    rw [measure_map]
    apply (ae_map_iff hi.measurable.aemeasurable hi.measurableSet_range).mpr
    exact .of_forall (mem_range_self)

theorem equation_map (hi : MeasurableEmbedding i) :
    Equation (a.map i hi.measurable) (b.map i hi.measurable) (c.map i hi.measurable) ↔ Equation a b c := by
  constructor
  · rintro ⟨Ω, mΩ, m, f, g, h, hf, hg, hh, he⟩
    obtain ⟨_, hf', ef⟩ := pull i hi hf
    obtain ⟨_, hg', eg⟩ := pull i hi hg
    obtain ⟨_, hh', eh⟩ := pull i hi hh
    refine ⟨Ω, mΩ, m, _, _, _, hf', hg', hh', ?_⟩
    filter_upwards [ef, eg, eh, he] with w ew gw hw hew
    apply hi.injective
    rw [map_mul, ew, gw, hw, hew]
  · rintro ⟨Ω, mΩ, m, f, g, h, hf, hg, hh, he⟩
    refine ⟨Ω, mΩ, m, _, _, _, hf.map i _, hg.map i _, hh.map i _, ?_⟩
    filter_upwards [he] with w hw
    rw [← map_mul, hw]

theorem equation_iff [MeasurableMul₂ G] : Equation a b c ↔ a.HasMul b c := by
  constructor
  · rintro ⟨Ω, mΩ, m, f, g, h, hf, hg, hh, he⟩
    exact hf.hasMul hg hh he
  · exact fun h => ⟨_, _, _, _, _, _, h.joint.left, h.joint.right,
      h.read h.joint.left h.joint.right, .of_forall (fun _ => rfl)⟩

end

variable {e : S.Label (X ⊗ₒ X) G} {u : S.Label X G}

theorem triangle_map (hi : MeasurableEmbedding i) :
    Fishing.Triangle (e.map i hi.measurable) ↔ Fishing.Triangle e := by
  unfold Fishing.Triangle cyl12 lcyl cyl13
  rw [push_map, push_map, push_map, equation_map i hi]

theorem resolved_map (hi : MeasurableEmbedding i) :
    Resolved (e.map i hi.measurable) (u.map i hi.measurable) ↔ Resolved e u := by
  unfold Resolved cyl lcyl
  rw [push_map, push_map, equation_map i hi]

variable [MeasurableMul₂ G]

theorem triangle_iff (hx : 0 < S.mass X) : Fishing.Triangle e ↔ S.IsCocycle X e := by
  unfold Fishing.Triangle
  rw [equation_iff]
  exact ⟨fun h => ⟨hx, h⟩, fun h => h.triangle⟩

theorem resolved_iff [S.Complete] [S.Independent] [MeasurableInv G] [StandardBorelSpace G] :
    Resolved e u ↔ S.Splits X e u := by
  unfold Resolved WireSys.Splits
  rw [equation_iff]
  exact ⟨fun h => h.cancel_right (u.cross_hasMul u), fun h => h.symm ▸ u.cross_hasMul u⟩

end OAI.CategoryTheory.Langlands.Fishing
