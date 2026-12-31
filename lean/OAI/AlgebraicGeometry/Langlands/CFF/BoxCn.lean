module

public import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-! # Classical approaches in a box -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
open BLine
variable (b : Box K) {x : BLine K}

def cnBox (x : BLine K) : Filter K := comap pt (𝓝[b.set] x)

theorem cnBox_within (x) : Tendsto pt (cnBox b x) (𝓝[b.set] x) := tendsto_comap

theorem cnBox_pt (x) : Tendsto pt (cnBox b x) (𝓝 x) :=
  (cnBox_within b x).mono_right nhdsWithin_le_nhds

theorem cnBox_mem (x) : ∀ᶠ z in cnBox b x, pt z ∈ b.set :=
  (cnBox_within b x).eventually self_mem_nhdsWithin

theorem cnBox_eq (h : x ∈ interior b.set) : cnBox b x = x.cn := by
  rw [cnBox, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp h)]
  rfl

theorem eventually_cnBox {p : K → Prop} (h : ∀ᶠ z in cnBox b x, p z) :
    ∀ᶠ y in 𝓝[b.set] x, ∀ᶠ z in cnBox b y, p z := by
  obtain ⟨U, hU, he⟩ := h
  filter_upwards [eventually_eventually_nhdsWithin.mpr hU] with y hy
  exact ⟨U, hy, he⟩

variable [IsAlgClosed K]

theorem cnBox_neBot (hx : x ∈ b.set) : (cnBox b x).NeBot := by
  have hf : ∃ᶠ y in 𝓝[b.set] x, y ∈ interior b.set := by
    rw [nhdsWithin, frequently_inf_principal]
    exact (mem_closure_iff_frequently.mp (b.subset_closure_interior hx)).mono
      (fun _ h => ⟨interior_subset h, h⟩)
  refine ⟨fun hb => ?_⟩
  have hU : ∀ᶠ _ in cnBox b x, False := by rw [hb]; simp
  obtain ⟨y, hy, he⟩ := (hf.and_eventually (eventually_cnBox b hU)).exists
  rw [cnBox_eq b hy] at he
  obtain ⟨_, h⟩ := he.exists
  exact h

theorem continuousOn_cnBox {E : Type*} [TopologicalSpace E] [RegularSpace E]
    {f : BLine K → E} {g : K → E}
    (h : ∀ x ∈ b.set, Tendsto g (cnBox b x) (𝓝 (f x))) :
    ContinuousOn f b.set := by
  intro x hx
  apply (closed_nhds_basis (f x)).tendsto_right_iff.mpr
  rintro U ⟨hU, hc⟩
  filter_upwards [eventually_cnBox b ((h x hx).eventually hU), self_mem_nhdsWithin] with y hy hm
  have := cnBox_neBot b hm
  exact hc.mem_of_tendsto (h y hm) hy

end OAI.AlgebraicGeometry.Langlands.CFF
