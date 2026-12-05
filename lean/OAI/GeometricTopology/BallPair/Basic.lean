module

public import OAI.GeometricTopology.CompactGraph.Basic
public import OAI.GeometricTopology.CubeModels
public import Mathlib.Analysis.Convex.GaugeRescale

namespace OAI

@[expose] public section

namespace GeometricTopology

open Set Function Topology TopologicalSpace Metric
set_option autoImplicit false
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {U A : Set X} {V B : Set Y} {W : Set Z} {n n' : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev closedUnitBall (E : Type*) [NormedAddCommGroup E] := Metric.closedBall (0 : E) 1
abbrev unitSphereSet (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1
abbrev CoordinateSpace (n : ℕ) := Fin n → ℝ

/-- A TOP n-cell with specified boundary (not making a claim about local flatness or a
regular neighborhood in its ambient X). -/
def BallPair (n : ℕ) (C D : Set X) : Prop := D ⊆ C ∧
    ∃ p : CompactGraph (closedUnitBall (CoordinateSpace n)) C, p.Matches (unitSphereSet (CoordinateSpace n)) D

namespace BallPair

theorem edge_subset (h : BallPair n U A) : A ⊆ U := h.1

theorem compact (h : BallPair n U A) : IsCompact U := h.2.choose.ran_compact

theorem edge_compact (h : BallPair n U A) : IsCompact A :=
  (h.2.choose.restrict sphere_subset_closedBall h.1 h.2.choose_spec isClosed_sphere).ran_compact

theorem copy [T2Space X] (h : BallPair n U A) (sub : B ⊆ V) (p : CompactGraph U V)
    (k : p.Matches A B) :
    BallPair n V B :=
  ⟨sub, h.2.choose.trans p, h.2.choose.matchesTrans p h.2.choose_spec k⟩

theorem image [T2Space X] {f : X → Y} (h : BallPair n U A) (c : ContinuousOn f U) (k : InjOn f U) :
    BallPair n (f '' U) (f '' A) := by
  refine h.copy (image_mono h.1) (CompactGraph.ofInjection h.compact f c rfl k) ?_
  rintro x y t
  obtain ⟨v, rfl⟩ := CompactGraph.ofInjection_iff.mp t
  constructor
  · exact (mem_image_of_mem _ ·)
  rintro ⟨a, m, e⟩
  exact k (h.1 m) v e ▸ m

/-- Obtain a brick easily from convexity. This also avoids transporting among all the
orders/choices of model space factors of Euclidean space. -/
theorem convex {B : Set E} (dim : Module.finrank ℝ E = n) (h : Convex ℝ B)
    (c : IsCompact B) (k : (interior B).Nonempty) : BallPair n B (frontier B) := by
  let i : E ≃L[ℝ] CoordinateSpace n := ContinuousLinearEquiv.ofFinrankEq (dim.trans (by simp [CoordinateSpace]))
  have f : Convex ℝ (i '' B) := h.linear_image (i : E →ₗ[ℝ] CoordinateSpace n)
  have e : i '' interior B = interior (i '' B) := i.toHomeomorph.image_interior _
  have d : IsCompact (i '' B) := c.image i.continuous
  obtain ⟨g, -, ht, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    f (show (interior (i '' B)).Nonempty from e ▸ k.image _) d.isBounded
  rw [d.isClosed.closure_eq] at ht
  let G := i.toHomeomorph.trans g
  have m : G '' B = closedUnitBall (CoordinateSpace n) := by
    change (⇑g ∘ ⇑i) '' B = _; rw [Set.image_comp]; exact ht
  have l : G '' frontier B = unitSphereSet (CoordinateSpace n) := by
    rw [Homeomorph.image_frontier, m, closedUnitBall, frontier_closedBall _ one_ne_zero]
  let p := CompactGraph.ofInjection c G G.continuous.continuousOn m G.injective.injOn
  refine ⟨c.isClosed.frontier_subset, p.symm, p.matchesSymm ?_⟩
  rintro x y t
  obtain ⟨-, rfl⟩ := CompactGraph.ofInjection_iff.mp (show p.rel x y from t)
  rw [← l, G.injective.mem_set_image]

theorem cube (dim : Module.finrank ℝ E = n) : BallPair n (closedUnitBall E) (unitSphereSet E) := by
  have h : 0 ∈ interior (closedUnitBall E) := by rw [closedUnitBall, interior_closedBall _ one_ne_zero]; simp
  rw [show unitSphereSet E = frontier (closedUnitBall E) from (frontier_closedBall _ one_ne_zero).symm]
  exact convex dim (convex_closedBall ..) (isCompact_closedBall ..) ⟨0, h⟩

theorem full (dim : Module.finrank ℝ E = n) : BallPair n (univ : Set (Ball E)) rim := by
  let p := CompactGraph.ofInjection (X := Ball E) isCompact_univ Subtype.val continuous_subtype_val.continuousOn
    (show Subtype.val '' (univ : Set (Ball E)) = closedUnitBall E from by change Subtype.val '' (univ : Set (closedUnitBall E)) = _; rw [image_univ, Subtype.range_coe])
    Subtype.val_injective.injOn
  apply (cube dim).copy (subset_univ _) p.symm (p.matchesSymm ?_)
  rintro x y h
  obtain ⟨-, rfl⟩ := CompactGraph.ofInjection_iff.mp (show p.rel x y from h)
  exact mem_sphere_zero_iff_norm.symm

/-- Product, including the exact (cornered) boundary. -/
theorem prod (h : BallPair n U A) (k : BallPair n' V B) :
    BallPair (n + n') (U ×ˢ V) ((A ×ˢ V) ∪ (U ×ˢ B)) := by
  let C : Set (CoordinateSpace n × CoordinateSpace n') := closedUnitBall (CoordinateSpace n) ×ˢ closedUnitBall (CoordinateSpace n')
  let p := h.2.choose
  let q := k.2.choose
  have a : BallPair (n+n') C (unitSphereSet _) := by
    unfold C; unfold closedUnitBall; rw [closedBall_prod_same]; apply cube (E := CoordinateSpace n × CoordinateSpace n')
    simp [CoordinateSpace]
  apply a.copy (union_subset (prod_mono h.1 Subset.rfl) (prod_mono Subset.rfl k.1)) (p.prod q)
  unfold unitSphereSet; rw [sphere_prod]
  exact (p.prod q).matchesUnion (p.matchesTensor q h.2.choose_spec q.matches_all)
    (p.matchesTensor q p.matches_all k.2.choose_spec)

omit [FiniteDimensional ℝ E] in
theorem ray (x : E) (t : ℝ) (h : x ∈ unitSphereSet E) (b : 0 ≤ t) : ‖t • x‖ = t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b, mem_sphere_zero_iff_norm.mp h, mul_one]

-- Work polar with graphs (cone construction). Add center point manually, so works
-- even for dimension zero.
def radial (p : CompactGraph (unitSphereSet E) (unitSphereSet E)) (x y : E) := x = 0 ∧ y = 0 ∨
    ∃ a b : E, p.rel a b ∧ ∃ t ∈ Icc (0 : ℝ) 1, x = t • a ∧ y = t • b

omit [FiniteDimensional ℝ E] in
theorem radius {p : CompactGraph (unitSphereSet E) (unitSphereSet E)} {x y : E}
    (h : radial p x y) : ‖x‖ = ‖y‖ := by
  rcases h with ⟨rfl, rfl⟩|⟨a, b, r, t, ht, rfl, rfl⟩; rfl
  exact (ray _ _ (p.mem_source r) ht.1).trans (ray _ _ (p.mem_target r) ht.1).symm

omit [FiniteDimensional ℝ E] in
theorem reverse_radial {p : CompactGraph (unitSphereSet E) (unitSphereSet E)} {x y : E} :
    radial p.symm y x ↔ radial p x y := by
  unfold radial
  apply or_congr and_comm; constructor
  all_goals rintro ⟨a, b, h, t, u, r, s⟩; exact ⟨b, a, h, t, u, s, r⟩

omit [FiniteDimensional ℝ E] in
theorem has_radial {p : CompactGraph (unitSphereSet E) (unitSphereSet E)} {x : E} :
    (∃ y, radial p x y) ↔ x ∈ closedUnitBall E := by
  constructor
  · rintro ⟨y, ⟨rfl, rfl⟩|⟨a, b, h, t, u, rfl, rfl⟩⟩
    · simp [closedUnitBall]
    exact mem_closedBall_zero_iff.mpr (le_of_eq_of_le (ray _ _ (p.mem_source h) u.1) u.2)
  intro u
  rcases eq_or_ne x 0 with rfl|m; exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨b, k⟩ := p.source_iff.mpr (show ‖x‖⁻¹ • x ∈ unitSphereSet E from mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr m)]))
  exact ⟨_, Or.inr ⟨_, b, k, ‖x‖, ⟨norm_nonneg _, mem_closedBall_zero_iff.mp u⟩,
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr m) x).symm, rfl⟩⟩

omit [FiniteDimensional ℝ E] in
theorem radial_unique {p : CompactGraph (unitSphereSet E) (unitSphereSet E)} {x a b : E}
    (h : radial p x a) (k : radial p x b) : a = b := by
  by_cases v : ‖x‖ = 0
  · rw [norm_eq_zero.mp ((radius h).symm.trans v), norm_eq_zero.mp ((radius k).symm.trans v)]
  rcases h with ⟨m, r⟩|⟨A, y, q, t, tt, h, rfl⟩; exact (v (m ▸ norm_zero)).elim
  rcases k with ⟨m, r⟩|⟨B, w, r, u, ut, k, rfl⟩; exact (v (m ▸ norm_zero)).elim
  have g : ‖x‖ = t := (congrArg Norm.norm h).trans (ray _ _ (p.mem_source q) tt.1)
  obtain rfl : u = t := ((congrArg _ k).trans (ray _ _ (p.mem_source r) ut.1)).symm.trans g

  rw [p.unique_right q (show p.rel A w from
    (smul_right_injective E (show u ≠ 0 from g ▸ v) (k.symm.trans h)) ▸ r)]

omit [FiniteDimensional ℝ E] in
theorem extendBox (p : CompactGraph (unitSphereSet E) (unitSphereSet E)) :
    ∃ q : CompactGraph (closedUnitBall E) (closedUnitBall E), q.Enlarges p := by
  refine ⟨{
    rel := radial p
    compact := ?_
    source_iff := has_radial
    target_iff := ?_
    injective_iff := fun u v => ⟨fun e => radial_unique (e ▸ u) v, fun e =>
      radial_unique (p := p.symm) (e ▸ reverse_radial.mpr u) (reverse_radial.mpr v)⟩
  }, fun ⟨x, y⟩ h => Or.inr ⟨x, y, h, 1, ⟨zero_le_one, le_rfl⟩, (one_smul ℝ _).symm, (one_smul ℝ _).symm⟩⟩
  · let f (x : (E × E) × ℝ) := x.2 • x.1
    have e : {r : E × E | radial p r.1 r.2} = {(0, 0)} ∪ f '' (p.graph ×ˢ Icc (0 : ℝ) 1) := by
      ext ⟨x, y⟩
      apply or_congr (show (x = 0 ∧ y = 0) ↔ (x, y) = (0, 0) from by simp)
      constructor
      · rintro ⟨a, b, h, z, u, rfl, rfl⟩; exact ⟨((a, b), z), ⟨h, u⟩, rfl⟩
      rintro ⟨⟨⟨a, b⟩, t⟩, ⟨h, u⟩, e⟩; exact ⟨a, b, h, t, u, congrArg Prod.fst e.symm, congrArg Prod.snd e.symm⟩
    rw [e]; exact isCompact_singleton.union ((p.compact.prod isCompact_Icc).image (by unfold f; fun_prop))
  · simp_rw [← reverse_radial (p := p)]; exact has_radial -- maybe intro

/-- Can extend any map of the boundaries. -/
theorem extend [T2Space X] [T2Space Y] (a : BallPair n U A) (b : BallPair n V B)
    (e : CompactGraph A B) :
    ∃ p : CompactGraph U V, p.Enlarges e := by
  obtain ⟨aA, f, hf⟩ := a
  obtain ⟨bB, g, hg⟩ := b
  let F := f.restrict sphere_subset_closedBall aA hf isClosed_sphere
  let G := g.restrict sphere_subset_closedBall bB hg isClosed_sphere
  obtain ⟨K, L⟩ := extendBox ((F.trans e).trans G.symm)
  refine ⟨(f.symm.trans K).trans g, fun ⟨x, y⟩ r => ?_⟩
  obtain ⟨u, v⟩ := F.target_iff.mpr (e.mem_source (show e.rel x y from r))
  obtain ⟨t, w⟩ := G.target_iff.mpr (e.mem_target (show e.rel x y from r))
  exact ⟨t, ⟨u, (show f.rel u x ∧ _ from v).1,
    L.maps (show ((F.trans e).trans G.symm).rel u t from ⟨y, ⟨x, v, r⟩, w⟩)⟩, (show g.rel t y ∧ _ from w).1⟩

end BallPair

end
end GeometricTopology

end

end OAI
