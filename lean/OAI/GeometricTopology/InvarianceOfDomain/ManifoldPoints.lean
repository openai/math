module

public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings
public import OAI.GeometricTopology.BallPair.Basic

namespace OAI

@[expose] public section

/-!
Local Euclidean charts and invariance of domain for open manifold regions.
-/
namespace GeometricTopology.InvarianceOfDomain
open Set Function Topology TopologicalSpace Filter Metric
set_option autoImplicit false
noncomputable section
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Set X} {B : Set Y}

/-- Need the TOP category, not asking for smooth charts, or framing beyond these opens. -/
def EuclideanAt (n : ℕ) (x : X) := ∃ f : CoordinateSpace n → X, IsOpenEmbedding f ∧ x ∈ range f

theorem EuclideanAt.transport (f : X → Y) (h : IsOpenEmbedding f) {x : X} (c : EuclideanAt n x) :
    EuclideanAt n (f x) := by
  obtain ⟨g, t, v, rfl⟩ := c; exact ⟨_, h.comp t, v, rfl⟩

theorem EuclideanAt.of_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {f : E → X} (d : Module.finrank ℝ E = n) (h : IsOpenEmbedding f) (x : E) : EuclideanAt n (f x) := by
  let v := (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ (CoordinateSpace n) = Module.finrank ℝ E from by simp [CoordinateSpace, d])).toHomeomorph
  exact ⟨_, h.comp v.isOpenEmbedding, v.symm x, congrArg f (v.apply_symm_apply x)⟩

lemma image_mem_nhds_of_restriction {f : X → Y} (x : X) (c : EuclideanAt n x)
    (d : EuclideanAt n (f x))
    (h : ContinuousOn f A) (u : InjOn f A) (k : IsOpen A) (t : x ∈ A) : f '' A ∈ 𝓝 (f x) := by
  classical
  obtain ⟨g, b, v, rfl⟩ := c
  obtain ⟨e, w, m⟩ := d
  -- g⁻¹ chart, f, e⁻¹ chart near v
  let U := A ∩ f ⁻¹' (range e)
  let p := g ⁻¹' U
  have M : v ∈ p := ⟨t, m⟩
  let i : range e → CoordinateSpace n := w.toIsEmbedding.toHomeomorph.symm
  let j (y : CoordinateSpace n) := if h : f (g y) ∈ range e then i ⟨_, h⟩ else 0
  have W : ContinuousOn j p := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let k : p → range e := fun y => ⟨f (g y.val), y.prop.2⟩
    have c : Continuous k := Continuous.subtype_mk
      ((continuousOn_iff_continuous_domRestrict.mp ((h.mono inter_subset_left).comp b.continuous.continuousOn
        (mapsTo_preimage g U)) )) _
    refine (w.toIsEmbedding.toHomeomorph.symm.continuous.comp c).congr ?_; intro y
    dsimp [j, Set.domRestrict]; rw [dite_eq_left (show f (g y.val) ∈ range e from y.prop.2)]
  have l (x) (v : x ∈ p) : e (j x) = f (g x) := by
    unfold j; rw [dite_eq_left (show f (g x) ∈ range e from v.2)]; exact congrArg Subtype.val
      (w.toIsEmbedding.toHomeomorph.apply_symm_apply _)
  have K := open_eqdim (W := p) rfl W (fun x h y b' e' => b.injective (u h.1 b'.1
    (((l x h).symm.trans (congrArg _ e')).trans (l y b')))) ((h.isOpen_inter_preimage k w.isOpen_range).preimage b.continuous)
  rw [← l v M]; exact mem_of_superset ((w.isOpenMap _ K).mem_nhds
    (mem_image_of_mem _ (mem_image_of_mem j M))) (by rintro _ ⟨_, ⟨x, v, rfl⟩, rfl⟩; exact ⟨g x, v.1, (l _ v).symm⟩)

/-- In both TOP atlas interiors, an injection on an open neighborhood is locally open. -/
theorem image_mem_nhds {f : X → Y} {x : X} (c : EuclideanAt n x) (d : EuclideanAt n (f x))
    (h : ContinuousOn f A)
    (u : InjOn f A) (a : A ∈ 𝓝 x) : f '' A ∈ 𝓝 (f x) :=
  mem_of_superset (image_mem_nhds_of_restriction _ c d (h.mono interior_subset) (u.mono interior_subset) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr a)) (image_mono interior_subset)

/-- Pointwise with possible boundary in both ambient spaces: interior maps to interior of a
compact design domain when x and y are in the two **open** manifold parts. -/
theorem mem_interior_of_embedding [T2Space X] [T2Space Y] {x : X} {y : Y} (c : EuclideanAt n x)
    (d : EuclideanAt n y)
    (b : CompactGraph A B) (z : b.rel x y) (e : x ∈ interior A) : y ∈ interior B := by
  classical
  let f (v : X) := if h : v ∈ A then (b.map ⟨v, h⟩).val else y
  have F (v) (h : v ∈ A) : f v = (b.map ⟨v, h⟩).val := dite_eq_left h
  have h : ContinuousOn f A := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp b.map.continuous).congr (fun v => (F v v.prop).symm))
  have t : f x = y := (F x (b.mem_source z)).trans (b.map_eq z)
  apply mem_interior_iff_mem_nhds.mpr
  rw [← t]
  refine mem_of_superset (image_mem_nhds c (t.symm ▸ d) h ?_ (mem_interior_iff_mem_nhds.mp e)) ?_
  · intro x u y v k
    exact congrArg Subtype.val (b.map.injective (Subtype.ext (((F x u).symm.trans k).trans (F y v))))
  rintro _ ⟨y, h, rfl⟩
  rw [F y h]; exact (b.map _).prop

end
end GeometricTopology.InvarianceOfDomain

end

end OAI
