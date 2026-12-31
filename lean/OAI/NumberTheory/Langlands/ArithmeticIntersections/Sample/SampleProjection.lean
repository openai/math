module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
public import OAI.NumberTheory.Langlands.TimeGroup.Skew

/-!
# Quotients of core families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample

open scoped Ac

open ArithmeticIntersections

open Function TimeGroup Topology

variable {R : Arith} {P : PrimePlaces R}
  {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {s : Sample P G} {t : Sample P H}
  {A : R.Bundle} {X : A.Cut}

/-- Correspondence of core families, over any transition. -/
structure FamilyQuotient (s : Sample P G) (t : Sample P H)
    (f : TimeGroup G →ₜ* TimeGroup H) : Prop where
  surjective : Surjective f
  family (A : R.Bundle) (F : TimeGroup H → A.Cut) :
    t.IsCoreFamily A F ↔ s.IsCoreFamily A (F ∘ f)

namespace FamilyQuotient

variable {f : TimeGroup G →ₜ* TimeGroup H} (h : s.FamilyQuotient t f)

include h

theorem core (hx : t.Core A X) : s.Core A X :=
  ⟨_, (h.family ..).mp hx.family, by dsimp only [comp_apply]; rw [map_one, hx.act_one]⟩

theorem act (hs : s.Action) (hx : t.Core A X) (z : TimeGroup G) :
    t.act A (f z) X = s.act A z X := by
  simpa only [comp_apply, map_one, hx.act_one] using hs.eq_act ((h.family ..).mp hx.family) z

theorem core_iff [IsTopologicalGroup G] (hs : s.Action) :
    t.Core A X ↔ s.Core A X ∧ ∀ z, f z = 1 → s.act A z X = X := by
  refine ⟨fun hx => ⟨h.core hx, fun z hz => ?_⟩, fun ⟨hx, he⟩ => ?_⟩
  · rw [← h.act hs hx, hz, hx.act_one]
  · choose g hg using h.surjective
    let F (y) := s.act A (g y) X
    have e : F ∘ f = fun z => s.act A z X := by
      funext z
      have := he (g (f z) / z) (by simp [hg])
      change s.act A (g (f z)) X = _
      exact (calc s.act A (g (f z)) X = s.act A (g (f z) / z * z) X := by rw [div_mul_cancel]
              _ = _ := by rw [hs.act_mul hx, this])
    refine ⟨F, (h.family ..).mpr (e.symm ▸ hx.family), ?_⟩
    simpa only [comp_apply, map_one, hx.act_one] using congrFun e 1

end FamilyQuotient

/-- Projection of germ displacements. -/
structure Projects (s : Sample P G) (t : Sample P H) (q : G →ₜ* H) : Prop where
  surjective : Surjective q
  selected (γ : ReturnGerm P) : γ.Selected s ↔ γ.Selected t
  theta (γ : ReturnGerm P) : TimeGroup.map q (γ.theta s) = γ.theta t

namespace Projects

variable {q : G →ₜ* H} (h : s.Projects t q)

private theorem back (q : G →ₜ* H) (n) : TimeGroup.map q (tauBack n) = tauBack n := by
  ext
  · rfl
  · exact map_one q

include h

theorem surjective_map : Surjective (TimeGroup.map q) :=
  (TimePreserving.map _).surjective h.surjective

theorem matching (F : TimeGroup H → A.Cut) :
    t.Matching A F ↔ s.Matching A (F ∘ TimeGroup.map q) := by
  simp only [Matching, comp_apply, map_mul, map_inv, back, h.theta, h.selected]
  simp only [h.surjective_map.forall]
  rfl

variable [CompactSpace G] [T2Space H]

theorem quotient : s.FamilyQuotient t (TimeGroup.map q) := by
  refine ⟨h.surjective_map, fun A F => ?_⟩
  constructor
  · exact fun k => {
      neutral := k.neutral
      visible _ := k.visible _
      continuous := k.continuous.comp (map_continuous _)
      cheap z := by simpa only [comp_apply, map_mul, back] using k.cheap (TimeGroup.map q z)
      matching := (h.matching _).mp k.matching
    }
  · intro k
    exact {
      neutral := k.neutral
      visible := fun y => by obtain ⟨z,rfl⟩ := h.surjective_map y; exact k.visible z
      continuous :=
        ((TimePreserving.map _).isQuotientMap h.surjective_map).continuous_iff.mpr k.continuous
      cheap := fun y => by
        obtain ⟨z,rfl⟩ := h.surjective_map y
        simpa only [comp_apply, map_mul, back] using k.cheap z
      matching := (h.matching _).mpr k.matching
    }

end Projects

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample
