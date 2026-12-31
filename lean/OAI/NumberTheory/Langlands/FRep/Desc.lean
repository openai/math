module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.Topology.Maps.Basic

/-!
# Descending a representation along a surjection
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Function Topology

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
  (X : FRep k G) (f : G →* H) (hf : Surjective f) (h : f.ker ≤ X.ρ.ker)

include hf h in
theorem desc_exists : ∃ ρ : Representation k H X, ∀ g, ρ (f g) = X.ρ g := by
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  have p (g : G) : X.ρ (s (f g)) = X.ρ g := by
    have he : X.ρ (s (f g) * g⁻¹) = 1 := h (by rw [MonoidHom.mem_ker, map_mul, hs, map_inv,
      mul_inv_cancel])
    calc
      X.ρ (s (f g)) = X.ρ (s (f g) * g⁻¹ * g) := by simp
      _ = X.ρ g := by rw [map_mul, he, one_mul]
  refine ⟨{ toFun := fun x => X.ρ (s x), map_one' := ?_, map_mul' := ?_ }, p⟩
  · simpa using p 1
  · intro x y
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    rw [← map_mul, p, p, p, map_mul]

/-- Descend a representation killing the kernel. -/
@[instance_reducible] def desc (hf : Surjective f) (h : f.ker ≤ X.ρ.ker) : FRep k H :=
  of (X.desc_exists f hf h).choose

@[simp] theorem dim_desc : (X.desc f hf h).dim = X.dim := rfl

theorem ρ_desc (g : G) : (X.desc f hf h).ρ (f g) = X.ρ g :=
  (X.desc_exists f hf h).choose_spec g

@[simp] theorem ρ_desc_apply (g : G) (x : X.desc f hf h) :
    (X.desc f hf h).ρ (f g) x = X.ρ g x :=
  DFunLike.congr_fun (X.ρ_desc f hf h g) x

@[simp] theorem comp_desc : (X.desc f hf h).comp f = X :=
  congrArg of (MonoidHom.ext (X.ρ_desc f hf h))

theorem ker_le_ker_comp (Y : FRep k H) : f.ker ≤ (Y.comp f).ρ.ker := by
  intro g hg
  change f g = 1 at hg
  change Y.ρ (f g) = 1
  rw [hg, map_one]

@[simp] theorem desc_comp (Y : FRep k H) :
    (Y.comp f).desc f hf (Y.ker_le_ker_comp f) = Y := by
  change of ((Y.comp f).desc f hf (Y.ker_le_ker_comp f)).ρ = of Y.ρ
  apply congrArg of
  apply MonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := hf x
  exact ρ_desc ..

include hf in
theorem comp_injective : Injective (fun Y : FRep k H => Y.comp f) := by
  intro Y Z he
  rw [← desc_comp f hf Y, ← desc_comp f hf Z]
  congr 1

variable [TopologicalSpace k] [TopologicalSpace G] [TopologicalSpace H]

theorem isContinuous_comp_of_quotient (hq : IsQuotientMap f) (Y : FRep k H) :
    (Y.comp f).IsContinuous ↔ Y.IsContinuous :=
  forall₂_congr (fun x m => (hq.continuous_iff (g := fun g => m (Y.ρ g x))).symm)

theorem IsContinuous.desc {X : FRep k G} (hc : X.IsContinuous)
    (hq : IsQuotientMap f) (h : f.ker ≤ X.ρ.ker) :
    (X.desc f hq.surjective h).IsContinuous := by
  rw [← isContinuous_comp_of_quotient f hq, comp_desc]
  exact hc

end OAI.NumberTheory.Langlands.FRep
