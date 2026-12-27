module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Extension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes

/-!
# Regularity: epic shrinking after extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace Extension

/-- Restrict the axes or change palette while keeping an extension. -/
def restrictBoth {q s : Aster ι G → Prop} {a : q ≤ s} {X : Subtype q ⥤ C}
    (E : Extension X a) {r} (h : p ≤ q) (k : r ≤ s) (l : p ≤ r) :
    Extension ((restrict h).obj X) l where
  wide := (restrict k).obj E.wide
  subdiv := E.subdiv.restrict k
  iso := (restrict h).mapIso E.iso

end Extension

lemma EpicShrink.transport {X Y : Subtype p ⥤ C}
    (h : EpicShrink X) (e : X ≅ Y) : EpicShrink Y := by
  intro A B f a r
  have := h f a r
  rw [← Iso.inv_hom_id_assoc (e.app A) (Y.map f), show (e.app A).hom ≫ Y.map f = X.map f ≫ (e.app B).hom
      from (e.hom.naturality f).symm]
  infer_instance

/-- Regularity: an extension with epic shrinking. -/
structure Regular (X : Subtype p ⥤ C) (b : Base ι G) : Prop where
  domain : Domain b p
  exists_epic : ∃ E : Extension X domain.valid, EpicShrink E.wide

namespace Regular

variable {X : Subtype p ⥤ C} (h : Regular X b)

lemma long {Y : Subtype b.Valid ⥤ C} (s : Subdivision Y) (e : EpicShrink Y) :
    Regular Y b :=
  ⟨.long b, .intro (.self s) e⟩

include h

lemma subdiv : Subdivision X := by
  obtain ⟨E,_⟩ := h.exists_epic; exact E.subdivision

lemma epic : EpicShrink X := by
  obtain ⟨E,e⟩ := h.exists_epic
  exact (e.restrict h.domain.valid).transport E.iso

lemma transport {Y : Subtype p ⥤ C} (f : X ≅ Y) : Regular Y b := by
  obtain ⟨E,e⟩ := h.exists_epic
  exact ⟨h.domain, E.transport f, e⟩

lemma restrict (hq : Domain b' q) (le : q ≤ p) (k : b'.Valid ≤ b.Valid) :
    Regular ((restrict le).obj X) b' := by
  obtain ⟨E,e⟩ := h.exists_epic
  exact ⟨hq, E.restrictBoth le k hq.valid, e.restrict k⟩

end Regular

variable [Abelian C] [LinearOrder ι]

/-- Hypotheses for stabilization. -/
structure Stable (X : Subtype p ⥤ C) (b : Base ι G) (ℓ : ℝ) (bw : ι → ℝ) : Prop where
  stage : Stage b ℓ p
  regular : Regular X b
  insert : AcyclicInsert X ℓ bw

variable {X Y : Subtype p ⥤ C} {ℓ : ℝ} {bw : ι → ℝ}

lemma AcyclicShrink.transport (h : AcyclicShrink X) (f : X ≅ Y) : AcyclicShrink Y :=
  fun J e n hn => (h e n hn).of_iso
    ((SharedCat.cubeFr J).cochainFunctor.mapIso (Functor.isoWhiskerLeft e.stars f))

lemma AcyclicInsert.transport (h : AcyclicInsert X ℓ bw) (f : X ≅ Y) : AcyclicInsert Y ℓ bw :=
  fun J e r n hn => (h e r n hn).of_iso
    ((SharedCat.cubeFr J).cochainFunctor.mapIso (Functor.isoWhiskerLeft e.stars f))

lemma Tests13.stable {X : Subtype b.Valid ⥤ C} (h : Tests13 X ℓ bw) (hℓ : 0 < ℓ) :
    Stable X b ℓ bw :=
  ⟨.long b hℓ, .long h.toSubdivision h.epic, h.insert⟩

namespace Stable

variable (h : Stable X b ℓ bw)
include h

lemma tests13 : Tests13 X ℓ bw :=
  ⟨h.regular.subdiv,h.regular.epic,h.insert⟩

lemma transport (f : X ≅ Y) : Stable Y b ℓ bw :=
  ⟨h.stage,h.regular.transport f,h.insert.transport f⟩

lemma weaken {ℓ' bw'} (hℓ : 0 < ℓ') (l : ℓ' ≤ ℓ) (w : bw ≤ bw') :
    Stable X b ℓ' bw' :=
  ⟨h.stage.lower hℓ l,h.regular,h.insert.weaken l w⟩

lemma restrict (hq : Stage b' ℓ q) (le : q ≤ p) (k : b'.Valid ≤ b.Valid) :
    Stable ((restrict le).obj X) b' ℓ bw :=
  ⟨hq,h.regular.restrict hq.domain le k,h.insert.restrict le⟩

end Stable
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
