module

public import OAI.AlgebraicGeometry.Resolution.Graded.Cox.Frame
import OAI.AlgebraicGeometry.Resolution.Graded.Cox.Ampleness
import OAI.AlgebraicGeometry.Resolution.Graded.Cox.LatticeIndex
import OAI.AlgebraicGeometry.Resolution.Graded.Cox.Subdivision

/-!
# Refining a Cox frame

Theorem `Frame.exists_ample_refinement` combines two kinds of ray subdivision.

* Integral rays remove sign conflicts for each comparison, preserving all weights.
* Rational rays decrease the maximal index of an active lattice or the number
  of active sets attaining that index, until all active lattices have index one.

Both procedures preserve ampleness and all componentwise inequalities already
established. At index one the basis characters lift to Laurent monomials in
active variables, and ampleness gives the required common degree.
-/

namespace OAI.AlgebraicGeometry.Resolution.Graded.Cox

universe uX uJ uΓ uT

namespace Frame

variable {X J Γ : Type*} [AddCommGroup Γ] [Fintype J]
  {T₀ T : Type uT} [Fintype T₀] [Fintype T]
  [LinearOrder Γ]

omit [Fintype J] in
private lemma Refines.trans {T' : Type uT} [Fintype T']
    {F₀ : Frame X J Γ T₀} {F : Frame X J Γ T} {G : Frame X J Γ T'}
    (hg : G.Refines F) (hf : F.Refines F₀) : G.Refines F₀ where
  weight_le := hg.weight_le.trans hf.weight_le
  radius_zero x h := hg.radius_zero x (hf.radius_zero x h)
  degree_eq i j h := hg.degree_eq i j (hf.degree_eq i j h)
  degree_zero j h := hg.degree_zero j (hf.degree_zero j h)
  degree_nonpos j h := hg.degree_nonpos j (hf.degree_nonpos j h)

/-- A refinement maintaining ampleness and the comparisons already made componentwise. -/
private structure AmpleRefinement (F : Frame X J Γ T) (F₀ : Frame X J Γ T₀)
    (v : X → J → Γ) (D : Set (J → ℤ)) : Prop where
  bounds : F.Bounds v
  refines : F.Refines F₀
  ample : F.Ample v
  refinesComparisons : F.RefinesComparisons F₀ v D

variable [IsOrderedAddMonoid Γ] [Module ℚ Γ]
  {F₀ : Frame X J Γ T₀} {v : X → J → Γ} {D : Set (J → ℤ)}

private lemma AmpleRefinement.subdivide {F : Frame X J Γ T} (h : F.AmpleRefinement F₀ v D) (R : Ray T) :
    ∃ G, Subdivision F v R G ∧ G.AmpleRefinement F₀ v D ∧ (R.denominator = 1 →
      G.weight = F.weight) := by
  obtain ⟨G, s, b, r, e⟩ := R.exists_subdivision h.bounds
  exact ⟨G, s, ⟨b, r.trans h.refines, h.ample.subdivide s,
    s.refinesComparisons h.bounds h.refines h.refinesComparisons⟩, e⟩

/-- First phase: achieve the comparison bounds, without changing weights. -/
private lemma prepare (hb : F₀.Bounds v) (ha : F₀.Anchored v) (hd : D.Finite) :
    ∃ (T : Type uT) (_ : Fintype T) (F : Frame X J Γ T), F.AmpleRefinement F₀ v D ∧
      F.weight = F₀.weight := by
  induction D, hd using Set.Finite.induction_on with
  | empty =>
    have h : F₀.Refines F₀ :=
      ⟨le_rfl, fun _ => id, fun _ _ => id, fun _ => id, fun _ => id⟩
    exact ⟨T₀, inferInstance, F₀, ⟨hb, h, ha.ample, fun _ _ h => h.elim⟩, rfl⟩
  | @insert d D _ _ ih =>
    -- Minimize conflicts for the next comparison among the frames given by induction.
    let scores := {n | ∃ (T : Type uT) (_ : Fintype T) (F : Frame X J Γ T),
      F.AmpleRefinement F₀ v D ∧ F.weight = F₀.weight ∧ F.conflictCount d = n}
    have hne : scores.Nonempty := by
      obtain ⟨T, f, F, h, e⟩ := ih
      exact ⟨_, T, f, F, h, e, rfl⟩
    obtain ⟨_, ⟨T, f, F, h, e, rfl⟩, hmin⟩ := wellFounded_lt.has_min scores hne
    refine ⟨T, f, F, ⟨h.bounds, h.refines, h.ample, ?_⟩, e⟩
    intro x a ha
    rcases ha with hda | ha
    · subst a
      intro he hw t ht
      by_contra! hneg
      rw [← e] at hw
      obtain ⟨R, hq, progress⟩ := exists_ray_of_degree_neg h.bounds ht hw hneg
      obtain ⟨G, s, hG, eq⟩ := h.subdivide R
      exact hmin _ ⟨Option T, inferInstance, G, hG, (eq hq).trans e, rfl⟩ (progress G s)
    · exact h.refinesComparisons x a ha

end Frame

/--
An anchored Cox frame bounding the log values admits a refinement with a common ample
degree. For every admissible comparison in the finite set `D`, a nonnegative weight
difference becomes a nonnegative degree difference on the support of each new radius.
-/
public theorem Frame.exists_ample_refinement
    {X : Type uX} {J : Type uJ} {Γ : Type uΓ} {T₀ : Type uT}
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
    [Fintype J] [Fintype T₀] (v : X → J → Γ) (F₀ : Frame X J Γ T₀)
    (hb : F₀.Bounds v) (ha : F₀.Anchored v) (D : Set (J → ℤ)) (hd : D.Finite) :
    ∃ (T : Type uT) (_ : Fintype T) (F : Frame X J Γ T),
      F.Bounds v ∧ F.Refines F₀ ∧ F.RefinesComparisons F₀ v D ∧ F.HasAmpleDegree v := by
  -- Second phase: minimize the lattice descent rank among good frames.
  let scores := {n | ∃ (T : Type uT) (_ : Fintype T) (F : Frame X J Γ T),
    F.AmpleRefinement F₀ v D ∧ F.indexPair v = n}
  have hne : scores.Nonempty := by
    obtain ⟨T, f, F, h, _⟩ := Frame.prepare hb ha hd
    exact ⟨_, T, f, F, h, rfl⟩
  obtain ⟨_, ⟨T, f, F, h, rfl⟩, hmin⟩ := wellFounded_lt.has_min scores hne
  have hgen : F.GeneratesLattice v := by
    by_contra hn
    obtain ⟨R, progress⟩ := h.ample.fullRank.exists_ray_decreasing_indexPair hn
    obtain ⟨G, s, hG, _⟩ := h.subdivide R
    exact hmin _ ⟨Option T, inferInstance, G, hG, rfl⟩ (progress G s)
  exact ⟨T, f, F, h.bounds, h.refines, h.refinesComparisons, h.ample.hasAmpleDegree hgen⟩

end OAI.AlgebraicGeometry.Resolution.Graded.Cox
