module

public import OAI.GeometricTopology.Shrinking.NullFamily

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking
open Set Function Topology TopologicalSpace Filter Metric

set_option autoImplicit false
noncomputable section

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
 [CompactSpace X] [CompactSpace Y] [CompactSpace Z] {K E : Set X}
 {f g : X → X} {r : X → Y} {q : X → Z}

omit [CompactSpace Y] [CompactSpace Z] in
theorem homeomorph_of_same_fibers (v : Continuous r) (s : Surjective r) (v' : Continuous q)
    (s' : Surjective q)
    (h : ∀ x y, r x = r y ↔ q x = q y) : ∃ t : Y ≃ₜ Z, ∀ x, t (r x) = q x := by
  let T := CompactGraph.ofImages isCompact_univ r q v.continuousOn v'.continuousOn
    (by rw [image_univ, s.range_eq]) (by rw [image_univ, s'.range_eq]) (fun x _ y _ => h x y)
  exact ⟨((Homeomorph.Set.univ _).symm.trans T.map).trans (Homeomorph.Set.univ _), fun x =>
    T.map_eq (x := ⟨r x, mem_univ _⟩) ⟨x, mem_univ _, rfl, rfl⟩⟩

omit [CompactSpace X] [CompactSpace Y] in
lemma CollapsesExactly.image_comap (i : K ⊆ E) (p : CollapsesExactly K r) : r ⁻¹' (r '' E) = E := by
  ext x; constructor
  · rintro ⟨u, v, h⟩; rcases (p.fiber_eq_iff u x).mp h with rfl|t; exact v; exact i t.2
  exact (mem_image_of_mem r ·)

omit [CompactSpace Y] in
lemma CollapsesExactly.neighborhood (i : K ⊆ E) (p : CollapsesExactly K r) {U : Set X}
    (u : U ∈ 𝓝ˢ E) :
    r '' U ∈ 𝓝ˢ (r '' E) := by
  let V := (r '' (interior U)ᶜ)ᶜ
  have H : V ∈ 𝓝ˢ (r '' E) := ((p.cont.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl).mem_nhdsSet.mpr
    (by
      rintro y ⟨x, g, rfl⟩ ⟨z, m, h⟩; exact m (subset_interior_iff_mem_nhdsSet.mpr u
        (subset_of_eq (p.image_comap i) (show z ∈ r ⁻¹' (r '' E) from ⟨x, g, h.symm⟩))) )
  refine mem_of_superset H ?_; intro x h; obtain ⟨y, rfl⟩ := p.surjective x
  by_contra b
  exact h ⟨y, (fun t => b (mem_image_of_mem r (interior_subset t))), rfl⟩

omit [CompactSpace Y] in
lemma CollapsesExactly.transport {C : Set (Set X)} (c : DisjointNullFamily E C) (i : K ⊆ E)
    (p : CollapsesExactly K r) :
    DisjointNullFamily (r '' E) ((r '' ·) '' C) := by
  constructor
  · rintro _ ⟨f, t, rfl⟩; exact (c.compact_sets _ t).image p.cont
  · rintro _ ⟨f, t, rfl⟩; refine disjoint_left.mpr ?_
    rintro _ ⟨x, b, rfl⟩ h
    exact disjoint_left.mp (c.disjoint_target _ t) b (subset_of_eq (p.image_comap i) h)
  intro δ h; obtain ⟨w, k, d⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
    p.cont) δ h
  refine ((c.null w k).image (r '' ·)).subset ?_
  rintro c ⟨⟨a, v, rfl⟩, e⟩; refine ⟨a, ⟨v, fun p => e ?_⟩, rfl⟩
  rintro _ ⟨x, t, rfl⟩ _ ⟨y, b, rfl⟩; exact d (p x t y b)

lemma ApproximableRel.comp (a : ApproximableRel K f) (p : ApproximableRel K g)
    (c : Continuous f) : ApproximableRel K (f ∘ g) := by
  intro ε h
  obtain ⟨δ, b, q⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous c)
    (ε/2) (half_pos h)
  obtain ⟨j, v, k⟩ := p δ b
  obtain ⟨m,w,f⟩ := a (ε/2) (half_pos h) -- shadows f binder! use i
  exact ⟨j.trans m, fun x hx => by rw [Homeomorph.trans_apply, show j x = x from v hx, w hx], fun x =>
    (dist_triangle _ _ _).trans_lt (lt_of_lt_of_le (add_lt_add (f (j x)) (q (k x)))
      (le_of_eq (add_halves ε)))⟩

/-- The stratum in X, and the larger set *in the quotient by that stratum*, may be dealt
with separately. Neither proof gets to ignore the null-collection control. Hypothesis `Y`
is any presented collapse of K (require vertex spaces compact metric). -/
theorem Collapsible.layer (i : K ⊆ E) (p : CollapsesExactly K r) (h : Collapsible K)
    (a : Collapsible (r '' E)) :
    Collapsible E := by
  intro C c U u ε hε
  obtain ⟨g, f, j, k, H⟩ := h C ⟨c.compact_sets, fun u m => (c.disjoint_target u m).mono_right i, c.null⟩ U (nhdsSet_mono i u) ε hε
  obtain ⟨e, d⟩ := homeomorph_of_same_fibers f.cont f.surjective p.cont p.surjective (fun x y => (f.fiber_eq_iff x y).trans (p.fiber_eq_iff x y).symm)
  obtain ⟨t, v, l⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
    e.symm.continuous) ε hε
  obtain ⟨F, v', t', r', R⟩ := a _ (p.transport c i) _ (p.neighborhood i u) t v
  have b (x) (hx : x ∉ U) : e x ∉ r '' U := by
    rw [← show g x = x from k hx, d]
    intro h; exact hx (subset_of_eq (p.image_comap (subset_trans i (subset_of_mem_nhdsSet u))) h)
  let G := e.symm ∘ F ∘ e
  have w (x) : e.symm (F (r x)) = (G ∘ g) x := by simp [G, d]
  refine ⟨G ∘ g, ⟨(e.symm.continuous.comp (v'.cont.comp e.continuous)).comp f.cont,
    (e.symm.surjective.comp (v'.surjective.comp e.surjective)).comp f.surjective,?_⟩,
    ApproximableRel.comp ?_ j (e.symm.continuous.comp (v'.cont.comp e.continuous)),?_,?_⟩
  · intro x y
    have H x : r x ∈ r '' E ↔ x ∈ E := by change x ∈ r ⁻¹' (r '' E) ↔ _; rw [p.image_comap i]
    rw [← w,← w, e.symm.injective.eq_iff, v'.fiber_eq_iff, p.fiber_eq_iff, H x, H y]
    grind
  · intro δ g
    obtain ⟨η, x, d⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
      e.symm.continuous) δ g
    obtain ⟨q, m, t⟩ := t' η x
    refine ⟨(e.trans q).trans e.symm, fun x hx => ?_, fun y => d (t (e y))⟩
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, show q (e x) = e x from m (b x hx), Homeomorph.symm_apply_apply]; rfl
  · intro x h
    change G (g x) = x
    change x ∉ U at h
    rw [show g x = x from k h]
    unfold G; simp_rw [Function.comp_apply, show F (e x) = e x from r' (b x h), Homeomorph.symm_apply_apply]
  intro x v
  rcases R _ (mem_image_of_mem (r '' ·) v) with S|S
  · refine Or.inl (fun y h z b => ?_); rw [← w,← w]
    exact l (S _ (mem_image_of_mem r h) _ (mem_image_of_mem r b))
  have z y (h : y ∈ x) : (G ∘ g) y = g y := by
    rw [← w, show F (r y) = r y from S (mem_image_of_mem r h)]; exact e.symm_apply_eq.mpr (d y).symm
  rcases H x v with v|v
  · exact Or.inl (fun y b a t => by rw [z y b, z a t]; exact v y b a t)
  exact Or.inr (fun y t => (z y t).trans (v t))

end
end GeometricTopology.Shrinking

end

end OAI
