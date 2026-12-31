module

public import OAI.NumberTheory.Langlands.MP
public import OAI.NumberTheory.Langlands.Profile.Mass

/-! Mass and distance of multi-profiles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

namespace MP

open Langlands

variable {ι κ : Type*} (f g h : MP G ι)

theorem mass_eq_sum {f : MP G ι} {s : Finset ι} (hf : f.support ⊆ s) :
    f.mass = ∑ i ∈ s, (f i).mass :=
  Finsupp.sum_of_support_subset _ hf _ fun _ _ ↦ Profile.mass_zero

/-- Multi-profile mass as a linear map. -/
def massLinear : MP G ι →ₗ[ℝ≥0] ℝ :=
  Finsupp.lsum ℝ≥0 (fun _ ↦ Profile.massLinear)

theorem massLinear_apply : massLinear f = f.mass := rfl

@[simp] theorem mass_zero : (0 : MP G ι).mass = 0 :=
  map_zero (massLinear (G := G) (ι := ι))

@[simp] theorem mass_single (i : ι) (p : Profile G) :
    (Finsupp.single i p).mass = p.mass := by
  simp [Finsupp.mass]

@[simp] theorem mass_add : (f + g).mass = f.mass + g.mass :=
  map_add massLinear _ _

@[simp] theorem mass_sum (s : Finset κ) (f : κ → MP G ι) :
    (∑ i ∈ s, f i).mass = ∑ i ∈ s, (f i).mass :=
  map_sum massLinear _ _

@[simp] theorem mass_smul (c : ℝ≥0) : (c • f).mass = c * f.mass :=
  massLinear.map_smul c f

@[simp] theorem mass_nsmul (n : ℕ) : (n • f).mass = n • f.mass :=
  map_nsmul massLinear _ _

@[simp] theorem mass_mapDomain (i : ι → κ) : (f.mapDomain i).mass = f.mass :=
  Finsupp.sum_mapDomain_index (fun _ ↦ Profile.mass_zero) (fun _ ↦ Profile.mass_add)

@[gcongr] theorem mass_le_mass {f g : MP G ι} (h : f ≤ g) : f.mass ≤ g.mass := by
  rw [mass_eq_sum (Finsupp.support_mono h), mass_eq_sum (f := g) (subset_refl _)]
  exact Finset.sum_le_sum fun i _ ↦ Profile.mass_le_mass (h i)

@[simp] theorem mass_nonneg : 0 ≤ f.mass :=
  mass_zero (G := G) (ι := ι) ▸ mass_le_mass (show 0 ≤ f from bot_le)

section
omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem sup_add_inf : (f ⊔ g) + (f ⊓ g) = f + g :=
  Finsupp.ext fun _ ↦ Profile.sup_add_inf _ _

theorem sub_add_eq_sup : (f - g) + g = f ⊔ g :=
  Finsupp.ext fun _ ↦ Profile.sub_add_eq_sup _ _

theorem sub_add_inf : (f - g) + (f ⊓ g) = f :=
  Finsupp.ext fun _ ↦ Profile.sub_add_inf _ _

end

theorem mass_sup_add_mass_inf : (f ⊔ g).mass + (f ⊓ g).mass = f.mass + g.mass := by
  rw [← mass_add, sup_add_inf, mass_add]

theorem mass_sub : (f - g).mass = f.mass - (f ⊓ g).mass := by
  rw [eq_sub_iff_add_eq, ← mass_add, sub_add_inf]

theorem mass_sub_of_le {f g : MP G ι} (h : g ≤ f) :
    (f - g).mass = f.mass - g.mass := by rw [mass_sub, inf_eq_right.mpr h]

theorem mass_sup : (f ⊔ g).mass = (f - g).mass + g.mass := by
  rw [← mass_add, sub_add_eq_sup]

theorem mass_sup_le_add : (f ⊔ g).mass ≤ f.mass + g.mass :=
  (le_add_of_nonneg_right (mass_nonneg _)).trans (mass_sup_add_mass_inf ..).le

theorem mass_sub_triangle :
    (f - h).mass ≤ (f - g).mass + (g - h).mass := by
  rw [← mass_add]
  apply mass_le_mass
  rw [tsub_le_iff_right, add_assoc, sub_add_eq_sup]
  exact (le_sup_left.trans (sub_add_eq_sup f g).ge).trans (by gcongr; exact le_sup_left)

theorem dist_eq_mass_sub_add : dist f g = (f - g).mass + (g - f).mass := by
  classical
  let s := f.support ∪ g.support
  have hf : f.support ⊆ s := Finset.subset_union_left
  have hg : g.support ⊆ s := Finset.subset_union_right
  rw [dist_eq_sum hf hg,
    mass_eq_sum ((Finsupp.support_mono (show f - g ≤ f from tsub_le_self)).trans hf),
    mass_eq_sum ((Finsupp.support_mono (show g - f ≤ g from tsub_le_self)).trans hg),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Profile.dist_eq_mass_sub_add _ _

theorem dist_eq_mass_sup_sub_inf : dist f g = (f ⊔ g).mass - (f ⊓ g).mass := by
  rw [dist_eq_mass_sub_add, mass_sup, mass_sub g f, inf_comm g, add_sub_assoc]

theorem mass_sub_le_dist : (f - g).mass ≤ dist f g := by
  rw [dist_eq_mass_sub_add]
  exact le_add_of_nonneg_right (mass_nonneg _)

theorem dist_of_le {f g : MP G ι} (h : f ≤ g) : dist f g = g.mass - f.mass := by
  rw [dist_eq_mass_sup_sub_inf, sup_eq_right.mpr h, inf_eq_left.mpr h]

@[simp] theorem dist_zero_left : dist 0 f = f.mass := by
  rw [dist_of_le (show 0 ≤ f from bot_le), mass_zero, sub_zero]

@[simp] theorem dist_zero_right : dist f 0 = f.mass := by rw [dist_comm, dist_zero_left]

theorem lipschitzWith_mass : LipschitzWith 1 (Finsupp.mass (G := G) (ι := ι)) := by
  refine LipschitzWith.of_le_add fun f g ↦ ?_
  simpa [add_comm] using dist_triangle f g 0

@[fun_prop] theorem continuous_mass : Continuous (Finsupp.mass (G := G) (ι := ι)) :=
  lipschitzWith_mass.continuous

end MP

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
