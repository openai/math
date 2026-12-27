module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Prod

/-!
Stable hull: smallest closed convex W-stable set containing a subset.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set CAT

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]

/-- W-stable hull. -/
@[expose] def hull (s : Set X) : Set X :=
  ⋂ t : Set X, ⋂ (_ : Stable t), ⋂ (_ : s ⊆ t), t

instance stable_hull (s : Set X) : Stable (hull s) :=
  .iInter fun _ => .iInter fun h => .iInter fun _ => h

theorem subset_hull (s : Set X) : s ⊆ hull s :=
  subset_iInter fun _ => subset_iInter fun _ => subset_iInter fun h => h

theorem hull_min {s t : Set X} (ht : Stable t) (hst : s ⊆ t) : hull s ⊆ t :=
  iInter_subset_of_subset t (iInter_subset_of_subset ht (iInter_subset _ hst))

theorem hull_mono : Monotone (hull (X:=X)) :=
  fun _ _ h => hull_min (stable_hull _) (Subset.trans h (subset_hull _))

theorem Stable.hull_eq {s : Set X} (h : Stable s) : hull s = s :=
  Subset.antisymm (hull_min h Subset.rfl) (subset_hull s)

@[simp] theorem hull_hull (s : Set X) : hull (hull s) = hull s :=
  (stable_hull s).hull_eq

theorem Stable.preimage_mix {s : Set Y} (h : Stable s) {f : X → Y}
    (p : Preserves f)
    (m : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x y, f (CAT.mix t x y) = CAT.mix t (f x) (f y)) :
    Stable (f ⁻¹' s) := by
  refine ⟨h.closed.preimage p.continuous, ⟨?_⟩, fun {b} hb hm => ?_⟩
  · intro t ht x y hx hy
    rw [mem_preimage,m t ht]
    exact h.mix.mix_mem ht hx hy
  · rw [mem_preimage,p.map_center hb]
    exact h.center_mem (p.continuous.comp_continuousOn hb) hm

theorem Stable.preimage_iso {s : Set Y} (h : Stable s) {f : X → Y}
    (p : Preserves f) (i : Isometry f) :
    Stable (f ⁻¹' s) :=
  h.preimage_mix p (fun t _ => i.catMix t)

theorem Preserves.mapsTo_hull {f : X → Y} (p : Preserves f) (i : Isometry f)
    {s : Set X} {t : Set Y} (m : MapsTo f s t) :
    MapsTo f (hull s) (hull t) :=
  hull_min ((stable_hull t).preimage_iso p i)
    (fun _ hx => subset_hull _ (m hx))

namespace Preserves₂

variable {f : X → Y → Z}

theorem preserves_left (p : Preserves₂ f) (y : Y) : Preserves (fun x => f x y) :=
  ⟨p.continuous.comp (continuous_id.prodMk continuous_const),
   fun h => p.disk h (isDisk_const y)⟩

theorem preserves_right (p : Preserves₂ f) (x : X) : Preserves (f x) :=
  ⟨p.continuous.comp (continuous_const.prodMk continuous_id),
   fun h => p.disk (isDisk_const x) h⟩

theorem mapsTo_hull (p : Preserves₂ f) (i : IsTensor f)
    {s : Set X} {t : Set Y} {u : Set Z}
    (m : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ t → f x y ∈ u) :
    ∀ ⦃x⦄, x ∈ hull s → ∀ ⦃y⦄, y ∈ hull t → f x y ∈ hull u := by
  intro x hx y hy
  refine hull_min ((stable_hull u).preimage_iso (p.preserves_left y) (i.isometry_left y))
    (fun x hx => (p.preserves_right x).mapsTo_hull (i.isometry_right x)
      (fun _ hy => m hx hy) hy) hx

end Preserves₂
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W
