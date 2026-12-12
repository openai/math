module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Support
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
import OAI.NumberTheory.Transcendence.Geo.An.ImageDensity

/-!
# Irreducibility of holomorphic images
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {M : Type*} [TopologicalSpace M] [Plots M] [CManifold M]
variable {X : Type} [Var X] {f : M → X}

lemma dense_hol_preimage [PreconnectedSpace M] (hf : ∀ m, HolAt f m)
    {s : Set X} (hs : ZO s) (hne : (f ⁻¹' s).Nonempty) : Dense (f ⁻¹' s) := by
  obtain ⟨u,hu,rfl⟩ := hs
  exact Scheme.pt.dense_hol_preimage
    (fun m => regAt_subtype_val.comp ((regAt_points _).comp (hf m))) hu hne

lemma zi_hol_range [ConnectedSpace M] (hf : ∀ m, HolAt f m) : ZI (range f) := by
  suffices h : IsIrreducible (range (supp ∘ f)) by
    let := zar X
    change IsIrreducible (range f)
    rwa [← irreducible_image_iff supp_isEmbedding.isInducing, ← range_comp]
  exact Scheme.pt.isIrreducible_hol_range
    (fun m => regAt_subtype_val.comp ((regAt_points _).comp (hf m)))

lemma zi_hol_image {u : Set M} (hu : IsOpen u) (hc : _root_.IsConnected u)
    (hf : ∀ m ∈ u, HolAt f m) : ZI (f '' u) := by
  have := cManifold_subtype hu
  have := isConnected_iff_connectedSpace.mp hc
  rw [← Subtype.range_val (s := u), ← range_comp]
  exact zi_hol_range (fun m => (hf m m.prop).comp regAt_subtype_val)

lemma hol_range_subset_of_iUnion [ConnectedSpace M] [BaireSpace M] (hf : ∀ m, HolAt f m)
    {ι : Type*} [Countable ι] {s : ι → Set X} (hc : ∀ i, ZC (s i))
    (h : range f ⊆ ⋃ i, s i) :
    ∃ i, range f ⊆ s i := by
  by_contra! hn
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun m => (hf m).continuousAt
  have hd (i) : Dense (f ⁻¹' (s i)ᶜ) :=
    dense_hol_preimage hf (hc i).compl (by
      obtain ⟨_,⟨m,rfl⟩,hm⟩ := not_subset.mp (hn i)
      exact ⟨m,hm⟩)
  obtain ⟨m,hm⟩ := (dense_iInter_of_isOpen
    (fun i => (hc i).compl.isOpen.preimage cf) hd).nonempty
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h (mem_range_self m))
  exact mem_iInter.mp hm i hi

end OAI.AlgebraicGeometry.ZilberPink.AG
