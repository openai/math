module

public import OAI.AlgebraicTopology.AugmentedSingular.SubdivisionNaturality
public import OAI.AlgebraicTopology.AugmentedSingular.Diameter
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Iterated barycentric subdivision makes chains subordinate to a cover. -/

namespace OAI
open OAI.AlgebraicTopology.SimplexGeometry

@[expose] public section

/-!
# Eventually carry each eligible chain in the sum of two subspace subcomplexes
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.Subdivide
open Set Function Topology TopologicalSpace Metric Filter AugmentedComplex AugmentedComplex.Subcomplex FaceSystem FaceSystem.Tuple SimplexInterpolation
universe u v
variable {k : Type u} [CommRing k]
variable {X : Type v} {n : ℕ} [TopologicalSpace X]
variable {A B C : Set X}

-- iterate models. tiltbound relative to coefficient diameter.
namespace SmallChains

def iterateTuples (n : ℕ) : ℕ → (complex k (Δ n)).M n
 | 0 => Tuple.generator vertex
 | t+1 => subdivideTuples (standard n) n (iterateTuples n t)
lemma iterate_basis (x : Simplex X n) (t : ℕ) : (iterateSubdivision t).f (basis x) =
    (mapChains x).f ((standard n).realize.f (iterateTuples n t (k := k))) := by
 induction t with
 | zero => rw [iterateTuples, iterateSubdivision, realize_vertices, map_basis, ContinuousMap.comp_id]; rfl
 | succ t ih => rw [iterateSubdivision_succ, ih, iterateTuples,← subdivide_move, subdivide_realize associative_standard]; rfl
lemma diameter_iterate (t) : iterateTuples n t (k := k) ∈ carrier (A := Tuple (Δ n))
    {a | DiameterBound (meshRatio n^t) a} := by
 induction t with
 | zero =>
   rw [iterateTuples, pow_zero]; apply basis_mem_support; intro i j
   change dist (vertex i).1 (vertex j).1 ≤ _
   exact le_trans (Metric.dist_le_diam_of_mem (bounded_simplexSet (Fin n)) (vertex i).2 (vertex j).2) diam_simplexSet_le
 | succ t ih =>
   rw [iterateTuples, pow_succ']
   apply maps_support _ (L := carrier (A := Tuple (Δ n)) {a | DiameterBound (meshRatio n*meshRatio n^t) a}) (f := subdivideTuples (standard n) n) _ ih
   intro a ha; exact subdivision_diameterBound (convex_simplexSet ..) (pow_nonneg (meshRatio_pos _) _) ha

variable (K : Set (Δ n))
-- monoid plus. If the tile has relative preimages covering the standard simplex by interiors.

lemma tile_smaller (x : Simplex X n) (u v : Set (Δ n)) (uo : IsOpen u) (vo : IsOpen v)
    (W : ∀ w, w ∈ u ∪ v)
  (a : MapsTo x u A) (b : MapsTo x v B) : ∀ᶠ t in atTop, (iterateSubdivision t).f (basis x)∈ ((supportedComplex k A).plus (supportedComplex k B)).S := by
 cases n with
 | zero => exact Eventually.of_forall fun t => (supportedComplex k A).left_le_sum (supportedComplex k B) _ (supported_degree_zero _)
 | succ n =>
   let c : Bool → Set _ | false => u | true => v
   have P : ∀ i, IsOpen (c i) := Bool.rec uo vo
   obtain ⟨δ, E, G⟩ := lebesgue_number_lemma_of_metric isCompact_univ P (fun w _ => (W w).elim (fun h => mem_iUnion.mpr ⟨false, h⟩) (fun h => mem_iUnion.mpr ⟨true, h⟩))
   refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (meshRatio_pos (n+1)) (meshRatio_lt _)).eventually (gt_mem_nhds E)).mono fun t ht => ?_
   rw [iterate_basis]
   apply maps_support (L:=((supportedComplex k A).plus (supportedComplex k B)).S) (f:=(AugmentedSingular.mapChains x).f ∘ₗ (standard _).realize.f) _ _ (diameter_iterate t)
   intro d h
   simp only [LinearMap.comp_apply]; change (AugmentedSingular.mapChains x).f ((standard _).realize.f (Tuple.generator d)) ∈ _
   rw [realize_basis, map_basis]
   obtain ⟨j, l⟩ := G (d 0) (mem_univ _)
   have J (y : Δ (n+1)) : (standard _).κ d y ∈ c j := l (by
     rw [mem_ball,←(standard _).map_vertex d 0]
     exact lt_of_le_of_lt (diameter_interpolation (convex_simplexSet ..) h y _) ht)
   cases j
   · exact ((supportedComplex k A).left_le_sum (supportedComplex k B)) _ (SupportedIn.basis (fun v => a (J v)))
   exact ((supportedComplex k A).right_le_sum (supportedComplex k B)) _ (SupportedIn.basis (fun v => b (J v)))

lemma eventually_small_basis (x : Simplex X n) (h : Within (interior A ∪ interior B) x) :
    ∀ᶠ t in atTop,
    (iterateSubdivision t).f (basis x) ∈ ((supportedComplex k A).plus (supportedComplex k B)).S :=
 tile_smaller x (x ⁻¹' interior A) (x ⁻¹' interior B) (isOpen_interior.preimage x.continuous) (isOpen_interior.preimage x.continuous)
    h (fun _ hx => interior_subset hx) (fun _ hx => interior_subset hx)

-- eventual property is a submodule. avoiding repeats
def eventuallySmall (A B : Set X) : Submodule k (ChainGroup k X n) where
 carrier := {x | ∀ᶠ t in atTop, (iterateSubdivision t).f x∈ ((supportedComplex k A).plus (supportedComplex k B)).S}
 zero_mem' := Eventually.of_forall fun t => by rw [map_zero]; exact Submodule.zero_mem _
 add_mem' {x y} p q := (Filter.Eventually.and p q).mono fun t ⟨p, q⟩ => by rw [map_add]; exact Submodule.add_mem _ p q
 smul_mem' a x p := Filter.Eventually.mono p fun t w => by rw [map_smul]; exact Submodule.smul_mem _ a w

lemma eventually_small_chain {x : ChainGroup k X n}
    (p : SupportedIn (interior A ∪ interior B) x) : ∀ᶠ t in atTop,
  (iterateSubdivision t).f x ∈ ((supportedComplex k A).plus (supportedComplex k B)).S :=
 (show x ∈ eventuallySmall A B from supported_le_of_generators _ (L := eventuallySmall ..) (fun y h => (eventually_small_basis y h)) p)
end SmallChains
end AlgebraicTopology.AugmentedSingular.Subdivide

end

end

end OAI
