module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Gluing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AcyclicProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.ShrinkProof


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

lemma Regular.epic_wide {X : Subtype p ⥤ C} (h : Regular X b) (E : Extension X h.domain.valid) :
    EpicShrink E.wide := by
  obtain ⟨H,e⟩ := h.exists_epic
  exact e.transport (Extension.mapIso h.domain H E (Iso.refl X))

variable [Abelian C] [LinearOrder ι]
variable {X : Subtype p ⥤ C} {ℓ : ℝ} {bw : ι → ℝ}

/-- Shrinking extends. -/
theorem AcyclicShrink.extend (h : AcyclicShrink X) (hp : Domain b p)
    (E : Extension X hp.valid) :
    AcyclicShrink E.wide ∧ EpicShrink E.wide := by
  exact Proof.shrink_extend h hp E

lemma AcyclicShrink.regular (h : AcyclicShrink X) (hp : Domain b p)
    (s : Subdivision X) : Regular X b :=
  ⟨hp, s.extension hp, (h.extend hp _).2⟩

lemma Tests12.stable (h : Tests12 X ℓ bw) (hp : Stage b ℓ p) : Stable X b ℓ bw :=
  ⟨hp, h.shrink.regular hp.domain h.toSubdivision, h.insert⟩

/-- Insertion extends. -/
theorem Stable.extend (h : Stable X b ℓ bw) (E : Extension X h.stage.valid) :
    Tests13 E.wide ℓ bw := by
  refine ⟨E.subdiv,h.regular.epic_wide E,?_⟩
  exact Proof.insert_extend h.stage E h.insert (h.regular.epic_wide E)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
