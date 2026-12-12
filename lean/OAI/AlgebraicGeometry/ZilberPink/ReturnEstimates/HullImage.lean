module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Rank
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsDim

/-!
# Projecting hulls

Lemma for projection onto a captured locus.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Set AG Topology Filter

namespace Root

variable {ι κ : Type} [Fintype ι] [Fintype κ] (r : Root ι)
variable {x : ι → ℂ}

/-- Germ and closedness together. -/
theorem maps_hull (hx : x ∈ r.base) (p : Root κ)
    {f} (hf : Morph f) (hy : f x ∈ p.base)
    (h : MapsTo f (r.hull x) p.zeros) :
    MapsTo f (r.hull x) (p.hull (f x)) := by
  refine r.hull_minimal hx ((p.zc_hull hy).preimage hf) ?_
  rw [← r.nhdsWithin_hull hx]
  exact hf.continuous.continuousWithinAt.tendsto_nhdsWithin h
    (p.hull_germ_of_zeros hy)

theorem subset_hull (hx : x ∈ r.base) (p : Root ι) (hy : x ∈ p.base)
    (h : r.hull x ⊆ p.zeros) : r.hull x ⊆ p.hull x :=
  r.maps_hull hx p Morph.id hy h

theorem zcl_project (hx : x ∈ r.base)
    (π : κ → ι) (hi : Function.Injective π) (h : range π ⊆ range r.idx) :
    zcl ((fun z => z ∘ π) '' r.hull x) = univ := by
  choose v hv using fun j => h (mem_range_self j)
  have e : r.idx ∘ v = π := funext hv
  subst π
  have surj : Function.Surjective (fun z : r.σ → ℂ => z ∘ v) :=
    hi.of_comp.surjective_comp_right
  have morph : Morph (fun z : r.σ → ℂ => z ∘ v) := Morph.pi fun _ => Morph.id.apply _
  have w := image_zcl_subset (s := r.param '' r.hull x) morph
  rw [r.zcl_param hx,image_univ,surj.range_eq,image_image] at w
  exact eq_univ_of_univ_subset w

theorem projection (hx : x ∈ r.base)
    (π : κ → ι) (hi : Function.Injective π) (p : Root κ)
    (h : range (π ∘ p.idx) ⊆ range r.idx)
    (hy : x ∘ π ∈ p.base)
    (hz : MapsTo (fun z => z ∘ π) (r.hull x) p.zeros) :
    zcl ((fun z => z ∘ π) '' r.hull x) = p.hull (x ∘ π) := by
  have morph : Morph (fun z : ι → ℂ => z ∘ π) := Morph.pi fun _ => Morph.id.apply _
  refine (p.zi_hull hy).eq_of_dimZ
    ⟨_,subset_zcl ⟨_,r.mem_hull hx,rfl⟩⟩ zc_zcl
    (zcl_minimal (r.maps_hull hx p morph hy hz).image_subset (p.zc_hull hy)) ?_
  rw [p.dimZ_hull hy,dimZ_zcl]
  refine le_trans ?_ (dimZ_image_le p.qmorph_param.morph _)
  rw [image_image, ← dimZ_zcl]
  change _ ≤ dimZ (zcl ((fun z => z ∘ (π ∘ p.idx)) '' _))
  rw [r.zcl_project hx _ (hi.comp p.inj) h, dimZ_univ_pi_complex, Nat.card_eq_fintype_card]

end Root
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
