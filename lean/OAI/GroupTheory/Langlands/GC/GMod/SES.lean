module

public import OAI.GroupTheory.Langlands.GC.GMod.Tail
public import OAI.GroupTheory.Langlands.GC.Cx.Exact

/-!
# Short exact sequences with continuous lifts
-/

public section

namespace OAI.GroupTheory.Langlands.GC.GMod

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B D : GMod G}

/-- Short exact sequences give long exact sequences under a continuity condition:
`f` topologically induces on its image and `g` has a continuous (not necessarily additive)
section. -/
theorem exact_map (f : Hom A B) (g : Hom B D) (inj : Function.Injective f.f)
    (exact : Function.Exact f.f g.f)
    (reflect : ∀ {X : Type} [TopologicalSpace X] (u : X → A),
      Continuous (f.f ∘ u) → Continuous u)
    (section' : ∃ u : D → B, Continuous u ∧ ∀ x, g.f (u x) = x) :
    Cx.Exact f.map g.map := by
  constructor
  · intro i x y h
    apply ext_tail
    intro t
    exact inj (congrArg (fun z : B.C i ↦ z.1 (1,t)) h)
  · intro i x
    constructor
    · intro hx
      have hex (t) : ∃ a, f.f a = x.1 (1,t) :=
        (exact _).mp (congrArg (fun z : D.C i ↦ z.1 (1,t)) hx)
      choose u hu using hex
      have h : f.f ∘ u = (fun t ↦ x.1 (1,t)) := funext hu
      refine ⟨A.ofTail u (reflect _ (h.symm ▸ cont_tail x)), ext_tail (fun t ↦ ?_)⟩
      rw [Hom.map_val, ofTail_val, hu]
    · rintro ⟨y,rfl⟩
      exact ext_tail fun t ↦ exact.apply_apply_eq_zero _

  · intro i x
    obtain ⟨u,hu,h⟩ := section'
    refine ⟨B.ofTail _ (hu.comp (cont_tail x)), ext_tail (fun t ↦ ?_)⟩
    rw [Hom.map_val, ofTail_val, Function.comp_apply, h]

theorem exact_map_discrete (f : Hom A B) (g : Hom B D)
    [DiscreteTopology B] [DiscreteTopology D] (inj : Function.Injective f.f)
    (exact : Function.Exact f.f g.f) (surj : Function.Surjective g.f) :
    Cx.Exact f.map g.map := by
  apply exact_map f g inj exact
  · intro X _ u hu
    obtain ⟨v,h⟩ := inj.hasLeftInverse
    have he : v ∘ (f.f ∘ u) = u := funext fun x ↦ h (u x)
    rw [← he]
    exact continuous_of_discreteTopology.comp hu
  · obtain ⟨w,h⟩ := surj.hasRightInverse
    exact ⟨w,continuous_of_discreteTopology,h⟩

end OAI.GroupTheory.Langlands.GC.GMod
