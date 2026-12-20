module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Quasi-finiteness by codimension

For a flat morphism between finite type schemes over a field,
dimension of the point closure and codimension both cannot increase.
-/

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Order

universe u

variable {X Y : Scheme.{u}} {k : Type u} [Field k]

-- (to avoid large import closure).
public lemma coheight_apply_le (f : X ⟶ Y) [Flat f] (x : X) :
    coheight (f x) ≤ coheight x := by
  refine coheight_le_iff'.mpr fun chain eq => ?_
  induction chain using RelSeries.inductionOn generalizing x with
  | singleton => simp
  | cons p y step ih =>
    simp only [RelSeries.head_cons] at eq
    subst y
    change f x < p.head at step
    obtain ⟨z,le,e⟩ := Flat.generalizingMap f step.le
    have lt : x < z := lt_of_le_not_ge le fun ge => step.not_ge (by
      rw [← e]; exact Specializes.map ge f.continuous)
    simpa using (add_le_add_left (ih z e.symm) 1).trans (coheight_add_one_le lt)
public lemma lqf_of_strictMono (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f]
    (hf : StrictMono f) : LocallyQuasiFinite f := by
  refine .of_finite_preimage_singleton _ fun y => ?_
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) := by
    unfold fiberToSpecResidueField fiber; infer_instance
  have : QuasiCompact (f.fiberToSpecResidueField y) := by
    unfold fiberToSpecResidueField fiber; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y)
  have : AlgebraicGeometry.IsNoetherian (f.fiber y) :=
    { toCompactSpace :=
        (quasiCompact_iff_compactSpace (f.fiberToSpecResidueField y)).mp inferInstance }
  have eq (x : f.fiber y) : f (f.fiberι y x) = y := (f.fiberHomeo y x).property
  have gen : Set.univ ⊆ genericPoints (f.fiber y) := by
    intro x _
    apply isMax_iff_generic.mp
    intro z hz
    by_contra h
    have := hf ((f.fiberι y).lt_iff_of_isPreimmersion.mpr (lt_of_le_not_ge hz h))
    rw [eq, eq] at this
    exact this.false
  have : Finite (f.fiber y) := Set.finite_univ_iff.mp ((genericPoints.finite
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset gen)
  exact Finite.of_equiv _ (f.fiberHomeo y).toEquiv

section

variable (f : X ⟶ Y) [LocallyOfFiniteType f] [Flat f]
  (p : Y ⟶ Sp k) [LocallyOfFiniteType p]
  [IrreducibleSpace X] [IrreducibleSpace Y]

include f p

public lemma lqf_of_flat_dim [QuasiCompact f]
    (hd : topologicalKrullDim X ≤ topologicalKrullDim Y) : LocallyQuasiFinite f := by
  have eq (x : X) : height (f x) = height x := by
    refine (p.height_apply_le f x).antisymm ?_
    rw [← ENat.add_le_add_iff_right (p.coheight_lt_top (f x)).ne]
    refine (add_le_add le_rfl (f.coheight_apply_le x)).trans ?_
    rw [← WithBot.coe_le_coe, (f ≫ p).height_add_coheight_of_irreducible x,
      p.height_add_coheight_of_irreducible]
    exact hd
  apply f.lqf_of_strictMono
  intro x y h
  refine lt_of_le_not_ge (Specializes.map h.le f.continuous) fun h' => ?_
  have := height_strictMono h ((f ≫ p).height_lt_top x)
  rw [← eq, ← eq] at this
  exact this.not_ge (height_mono h')

end

public lemma dim_le_of_surj (f : X ⟶ Y) [LocallyOfFiniteType f] [Surjective f]
    (p : Y ⟶ Sp k) [LocallyOfFiniteType p] :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  rw [topologicalKrullDim_eq Y, krullDim_eq_iSup_height]
  apply iSup_le
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  exact (WithBot.coe_le_coe.mpr (p.height_apply_le f x)).trans (height_le_dim x)

end AlgebraicGeometry.Scheme.Hom
