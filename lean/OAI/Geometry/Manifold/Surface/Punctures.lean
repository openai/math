import OAI.Topology.DiscNeighborhood

/-!
A finite family of disjoint disk charts admits a uniform collar width. Removing the open disks gives
a retract of the surface punctured at their centers.
-/

namespace OAI.Geometry.Manifold.Surface.Punctures

open Set Filter Function Metric _root_.Topology TopologicalSpace _root_.Manifold Gluing Surface
  RiemannSphere OAI.AlgebraicTopology.GroupoidVanKampen
open scoped unitInterval ContDiff
noncomputable section
variable {A X ι : Type} {r : ℝ} [TopologicalSpace X] {Q : SmoothStructure X 2} (P : DiskFamily Q ι)

section

lemma exists_uniform_radius [Finite ι] : ∃ y : ℝ, 1 < y ∧ ∀ i, y ≤ (P.chart i).radius := by
  cases isEmpty_or_nonempty ι with
  | inl e => exact ⟨2,one_lt_two,fun x=> isEmptyElim x⟩
  | inr e =>
    let f (i : ι) := (P.chart i).radius
    obtain ⟨i, H⟩ := exists_eq_ciInf_of_finite (f := f)
    exact ⟨f i, (P.chart i).one_lt_radius, H.symm ▸ (fun j => ciInf_le
          (finite_range _ |>.bddBelow) j)⟩

variable [TopologicalSpace ι] [DiscreteTopology ι]
variable {P} (W : 1 < r) (D : ∀ i, r ≤ (P.chart i).radius)

def discInclusion (i : ι) : openDisk r → openDisk (P.chart i).radius :=
  _root_.Set.inclusion (show (openDisk r).1 ⊆ (openDisk _).1 from ball_subset_ball (D i))

omit [TopologicalSpace ι] [DiscreteTopology ι] in
lemma isOpenEmbedding_discInclusion (i : ι) : IsOpenEmbedding (discInclusion D i) :=
  .inclusion (ball_subset_ball (D i)) ((openDisk r).2.preimage continuous_subtype_val)

def parametrization : ι × openDisk r → X := fun x => (P.chart x.1).map (discInclusion D x.1 x.2)

def discNeighborhood : Topology.DiscNeighborhood ι X r := by
  refine ⟨W, parametrization D, DiscreteProduct.isOpenEmbedding_of_fibers
      (fun i => (show IsOpenEmbedding (parametrization D ∘ DiscreteProduct.includeFiber _
          i) from ?_)) ?_⟩
  · exact (P.chart i).isOpenEmbedding.comp (isOpenEmbedding_discInclusion D i)
  rintro ⟨i, x⟩ ⟨j, y⟩ e; obtain rfl := P.index_eq_of_map_eq i j e; exact Prod.ext rfl ((isOpenEmbedding_discInclusion D i).injective ((P.chart i).injective e))

lemma exterior_eq : (discNeighborhood W D).exterior = P.complement := by
  ext x; apply not_congr; constructor
  · rintro ⟨⟨i, w⟩, e, rfl⟩; exact mem_iUnion.2 ⟨i, discInclusion D i w, e.2, rfl⟩
  intro k; obtain ⟨i, w, u, rfl⟩ := mem_iUnion.1 k; let y : openDisk r := ⟨w, mem_openDisk.mpr ((mem_openDisk.mp u).trans W)⟩; exact ⟨(i, y), ⟨mem_univ _, u⟩, rfl⟩

variable [Finite ι][T2Space X]

variable (P) in
abbrev uniformNeighborhood :=
  discNeighborhood (P := P) (exists_uniform_radius P).choose_spec.1
    (exists_uniform_radius P).choose_spec.2

variable (P)

abbrev punctured := (range fun i => (P.chart i).center)ᶜ

omit [T2Space X] in
lemma subset_punctured : P.complement ⊆ punctured P := by
  rw [← exterior_eq (exists_uniform_radius P).choose_spec.1 (exists_uniform_radius P).choose_spec.2]
  exact (uniformNeighborhood P).exterior_subset_punctured

lemma pathConnected_exterior [PathConnectedSpace X] : PathConnectedSpace P.complement :=
  ((exterior_eq (exists_uniform_radius P).choose_spec.1 (exists_uniform_radius P).choose_spec.2) ▸
      (uniformNeighborhood P).pathConnected_exterior)

def inclusion : C(P.complement, punctured P) := inclusionOfSubset (subset_punctured P)

def retract : C(punctured P, P.complement) :=
  (inclusionOfSubset
      (by rw [show (uniformNeighborhood P).exterior = P.complement from exterior_eq ..])).comp
    (uniformNeighborhood P).retract

lemma retract_inclusion (x : P.complement) : retract P (inclusion P x) = x := by
  apply Subtype.ext; let y : (uniformNeighborhood P).exterior := ⟨x, (exterior_eq (exists_uniform_radius P).choose_spec.1 (exists_uniform_radius P).choose_spec.2).symm ▸ x.2⟩
  exact congrArg (Subtype.val : (uniformNeighborhood P).exterior → X)
    ((uniformNeighborhood P).retract_inclusion y)

end

instance : PathConnectedSpace RiemannSphere := by

  have h (x : RiemannSphere) : Joined (ofComplex 1) x := by
    rcases eq_infty_or_mem_range x with h|⟨z,rfl⟩
    · have k : ofReciprocal 1=ofComplex 1 := by rw [ofReciprocal_eq_ofComplex_inv 1 one_ne_zero]; simp
      rw [← k, h, ← ofReciprocal_zero]; exact (PathConnectedSpace.joined 1 (0 : ℂ)).map isOpenEmbedding_ofReciprocal.continuous
    exact (PathConnectedSpace.joined 1 z).map isOpenEmbedding_ofComplex.continuous
  exact { nonempty := ⟨ofComplex 0⟩, joined x y := (h x).symm.trans (h y) }

instance [TopologicalSpace ι] [DiscreteTopology ι] [T2Space X] [Finite ι] [PathConnectedSpace X] :
    PathConnectedSpace P.complement :=
  pathConnected_exterior P

end

end OAI.Geometry.Manifold.Surface.Punctures
