module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Polarity

/-!
# More tags, isomorphisms

Preservation under extending tags (including all lattice expressions in
the given tags), discarding tags, or transporting by isos.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Subobject

namespace BSD.P2.Clone
open SharedCat Gauss

universe u

variable {C D : TensorCat.{u}}

namespace World

lemma enlarge (W : World C D) {a : Card C D} (h : W.keeps a) :
    ∃ R, W.keeps ⟨a.x,a.y,R⟩ ∧ RoomLink R ∧ R ⊤ ⊤ ∧ ∀ ⦃U V⦄, a.tag U V → R U V := by
  -- Interpolate the constraints of all polar tests.
  obtain ⟨R,link,top,tag⟩ := W.reads h
  let Tests := {z : Card C D // polar W.keeps z}
  choose S ok using show ∀ z : Tests, (a.tensor z.val).Reads from fun z => z.2.2 _ h
  refine ⟨fun U V => R U V ∧ ∀ z, S z (U.tensor (⊤ : Subobject z.1.x))
    (V.tensor (⊤ : Subobject z.1.y)), ?_, ?_, ⟨top,?_⟩, fun _ _ t => ⟨tag t, ?_⟩⟩
  · apply W.saturate
    intro t ht
    let z : Tests := ⟨t,ht⟩
    refine ⟨S z, (ok z).1, (ok z).2.1, ?_⟩
    rintro _ _ (⟨_,_,u,rfl,rfl⟩|⟨_,_,u,rfl,rfl⟩)
    · exact u.2 z
    · exact (ok z).2.2 (Card.tag_right _ u)
  · constructor
    · refine ⟨link.bot, fun z => ?_⟩
      rw [bot_tensor, bot_tensor]
      exact (ok z).1.bot
    · intro _ _ _ _ u v
      refine ⟨link.inf u.1 v.1, fun z => ?_⟩
      rw [inf_tensor, inf_tensor]
      exact (ok z).1.inf (u.2 z) (v.2 z)
    · intro _ _ _ _ u v
      refine ⟨link.sup u.1 v.1, fun z => ?_⟩
      rw [sup_tensor, sup_tensor]
      exact (ok z).1.sup (u.2 z) (v.2 z)
    · intro _ _ u
      exact link.size_eq u.1
  · intro z
    rw [tensor_top_top, tensor_top_top]
    exact (ok z).2.1
  · exact fun z => (ok z).2.2 (Card.tag_left _ t)

lemma fits (W : World C D) {a b : Card C D} (g : W.keeps b) (h : a.Fits b) : W.keeps a :=
  W.saturate fun z hz => (hz.2 _ g).fits (h.tensor_right z)

lemma sub (W : World C D) {x y} {T S : Subobject x → Subobject y → Prop}
    (g : W.keeps ⟨x,y,T⟩) (h : ∀ U V, S U V → T U V) :
    W.keeps ⟨x,y,S⟩ :=
  W.fits g ⟨Iso.refl _, Iso.refl _, fun U V t => by simpa using h U V t⟩

end World

namespace Desk.Covers

variable {d : Desk C} {x : C} {L : Subobject x → Prop}

lemma realize (h : d.Covers x L) :
    ∃ y R, d.world.keeps ⟨x,y,R⟩ ∧ RoomLink R ∧ R ⊤ ⊤ ∧ ∀ U, L U → ∃ V, R U V := by
  obtain ⟨y,T,k,t⟩ := h
  obtain ⟨R,k',r,top,s⟩ := d.world.enlarge k
  refine ⟨y,R,k',r,top,fun U u => ?_⟩
  obtain ⟨V,v⟩ := t U u
  exact ⟨V,s v⟩

lemma transport (h : d.Covers x L) {x' : C} (e : x' ≅ x) :
    d.Covers x' (fun U => L (U.push e.hom)) := by
  obtain ⟨y,T,k,t⟩ := h
  refine ⟨y,(fun U => T (U.push e.hom)), d.world.fits k ⟨e,Iso.refl y,?_⟩, fun U u => t _ u⟩
  intro U V tag
  simpa using tag

end Desk.Covers

end BSD.P2.Clone

end OAI.NumberTheory.BirchSwinnertonDyer
