module

public import OAI.NumberTheory.Langlands.DG.Db.Quotient
import OAI.NumberTheory.Langlands.Derived.EnhSync
import OAI.NumberTheory.Langlands.Derived.Localization

/-!
If the coefficient heart is split, then the quotient from bounded complexes to the bounded
derived category is already an equivalence.
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.CategoryTheory
open scoped Ac

variable {A : Ac.{0}} [Abel A]
variable (split : ∀ {X Y : A} (p : Mor X Y), p.Epic → ∃ s, s ≫ₐ p = aid Y)

include split

namespace Derived

variable {C D : TriCat.{0}} {i : A ⥤ C} [i.Additive] {F : C ⥤ D}

/-- Any synchronized derived localization of a split complex model is an equivalence.
Use lifting and reflection from the localization calculus, then dévissage. -/
private theorem equiv [F.Additive] (L : Localization i F) (k : Sync F) :
    F.IsEquivalence := by
  have base (X Y n) : BijHom F (i.obj X) (C.shift (i.obj Y) n) := by
    constructor
    · intro f g h
      obtain ⟨_, p, e, h⟩ := L.reflects f g h
      obtain ⟨s, r⟩ := split p e
      replace h := congrArg (arr i s ≫ ·) h
      rw [← Category.assoc, ← Category.assoc, ← arr_seq, r, arr_id, Category.id_comp,
        Category.id_comp] at h
      exact h
    · intro f
      obtain ⟨_, p, g, e, h⟩ := L.lift f
      obtain ⟨s, r⟩ := split p e
      refine ⟨arr i s ≫ g, ?_⟩
      rw [F.map_comp, ← h, ← Category.assoc, ← F.map_comp, ← arr_seq, r, arr_id,
        F.map_id, Category.id_comp]
  obtain ⟨a, b⟩ := k.devissage L.generates base
  exact ⟨b, a, L.essSurj⟩

end Derived

namespace DG.Db

attribute [local instance] linearA

variable [QLinear A] [RoofLaw] [Base]

theorem pi_equiv : (π A).h.IsEquivalence :=
  Derived.equiv split (localization A) (Derived.sync _)

theorem from_cpx {D : DGCat.{0}} (G : Enh (Db A) D) (h : G.h.IsEquivalence) :
    (G.comp (π A)).h.IsEquivalence ∧
      cpx.ι A ⋙ (G.comp (π A)).h = up A ⋙ G.h := by
  have := pi_equiv split
  rw [DGCat.Obj.comp_h, up_eq]
  exact ⟨inferInstance, rfl⟩

end DG.Db
end OAI.NumberTheory.Langlands
