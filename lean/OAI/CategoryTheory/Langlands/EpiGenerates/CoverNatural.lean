module

public import OAI.NumberTheory.Langlands.AFExact

/-!
# Epi generating families and testing natural transformations

If every object is a quotient of some generator, natural
transformations out of a right-exact functor need only be given
on generators (naturally for all arrows *between* generators).
-/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open Mor
open scoped Ac

variable {A B : Ac} [Abel A] [Abel B]
    {ι : Sort*} {P : ι → A} {X Y Z : A} {F G : AF A B}

/-- Cover by quotients. -/
@[expose] def EpiGenerates (P : ι → A) : Prop :=
  ∀ X : A, ∃ i, ∃ p : Mor (P i) X, p.Epic

namespace EpiGenerates

variable (h : EpiGenerates P)
include h

lemma rel (p : Mor X Y) : ∃ j, ∃ a : Mor (P j) X, ExactA a p := by
  obtain ⟨j, k, hk⟩ := h p.ker.obj
  exact ⟨j, k ≫ₐ p.ker.incl, ExactA.iff_range.mpr ((hk.range_seq _).trans (by simp))⟩

/-- Lift along an epi after refining by a generator cover. -/
lemma refine (f : Mor X Z) {p : Mor Y Z} (hp : p.Epic) :
    ∃ j, ∃ (s : Mor (P j) X) (g : Mor (P j) Y), s.Epic ∧ s ≫ₐ f = g ≫ₐ p := by
  let d := (bip.fst ≫ₐ f - bip.snd ≫ₐ p : Mor (bip X Y) Z)
  obtain ⟨j, k, hk⟩ := h.rel d
  refine ⟨j, k ≫ₐ bip.fst, k ≫ₐ bip.snd, ?_, ?_⟩
  · intro x
    obtain ⟨y, e⟩ := hp (f x)
    obtain ⟨z, hz⟩ := (hk (bip.pair x y)).mp (by simp [d, e])
    exact ⟨z, by simp [hz]⟩
  · rw [seq_assoc, seq_assoc, ← sub_eq_zero, ← seq_sub]
    exact hk.seq_eq_zero

lemma ext (hF : F.RightExact) {η θ : AT F G} (e : ∀ i, η.app (P i) = θ.app (P i)) :
    η = θ := by
  refine AT.ext ?_
  intro X
  obtain ⟨i,p,hp⟩ := h X
  rw [← (hF.map_epic hp).cancel, η.natural, θ.natural, e]

lemma extend (hF : F.RightExact) (u : ∀ i, Mor (F (P i)) (G (P i)))
    (hu : ∀ ⦃i j⦄ (f : Mor (P i) (P j)), F.map f ≫ₐ u j = u i ≫ₐ G.map f) :
    ∃ η : AT F G, ∀ i, η.app (P i) = u i := by
  have key (X : A) : ∃ v : Mor (F X) (G X), ∀ i (f : Mor (P i) X),
      F.map f ≫ₐ v = u i ≫ₐ G.map f := by
    obtain ⟨i,p,hp⟩ := h X
    obtain ⟨_,a,ha⟩ := h.rel p
    obtain ⟨ex, epi⟩ := hF ha hp
    have z : F.map a ≫ₐ u i ≫ₐ G.map p = 0 := by
      rw [← seq_assoc, hu, seq_assoc, ← G.map_seq, ha.seq_eq_zero, G.map_zero, seq_zero]
    refine ⟨ex.desc epi _ z, fun j f => ?_⟩
    obtain ⟨k,s,g,hs,e⟩ := h.refine f hp
    apply (hF.map_epic hs).cancel.mp
    rw [← seq_assoc, ← F.map_seq, e, F.map_seq, seq_assoc, ex.seq_desc]
    rw [← seq_assoc (F.map g), hu, ← seq_assoc (F.map s), hu]
    rw [seq_assoc, seq_assoc, ← G.map_seq, ← G.map_seq, e]
  choose v hv using key
  refine ⟨⟨v, ?_⟩, ?_⟩
  · intro X Y f
    obtain ⟨i,p,hp⟩ := h X
    apply (hF.map_epic hp).cancel.mp
    rw [← seq_assoc, ← F.map_seq, hv, ← seq_assoc (F.map p), hv, seq_assoc, G.map_seq]
  · intro i
    simpa using hv (P i) i (aid _)

lemma extend_iso (hF : F.RightExact) (hG : G.RightExact)
    (u : ∀ i, IsoA (F (P i)) (G (P i)))
    (hu : ∀ ⦃i j⦄ (f : Mor (P i) (P j)), F.map f ≫ₐ (u j).hom = (u i).hom ≫ₐ G.map f) :
    ∃ η : AI F G, ∀ i, η.app (P i) = u i := by
  obtain ⟨v,hv⟩ := h.extend hF (G := G) _ hu
  have hh : ∀ ⦃i j⦄ (f : Mor (P i) (P j)),
      G.map f ≫ₐ (u j).inv = (u i).inv ≫ₐ F.map f := by
    intro i j f
    apply (u i).hom_epic.cancel.mp
    rw [← seq_assoc, ← hu]
    simp
  obtain ⟨w,hw⟩ := h.extend hG (G := F) _ hh
  have l : v.seq w = .id _ := h.ext hF fun i => by simp [hv, hw]
  have r : w.seq v = .id _ := h.ext hG fun i => by simp [hv, hw]
  exact ⟨⟨fun X => ⟨v.app X, w.app X, congrArg (AT.app · X) l, congrArg (AT.app · X) r⟩,
    v.natural⟩, fun i => IsoA.ext (hv i)⟩

/-- Testing exactness of a right exact functor entirely on generators. -/
lemma exact_of_tests (hF : F.RightExact)
    (test : ∀ ⦃i j k⦄ (s : Mor (P i) (P j)) (t : Mor (P j) (P k)),
      ExactA s t → ExactA (F.map s) (F.map t)) : F.Exact := by
  intro X Y Z f g ses
  obtain ⟨ex,ep⟩ := hF ses.exact ses.epic
  refine ⟨?_, ex, ep⟩
  -- Free resolutions of X, Y over f with a surjective square.
  obtain ⟨i,q,hq⟩ := h Y
  obtain ⟨j,k,hk⟩ := h.rel (q ≫ₐ g)
  obtain ⟨p,sq⟩ : ∃ p : Mor (P j) X, p ≫ₐ f = k ≫ₐ q :=
    ⟨_, ses.exact.lift_seq ses.monic _ (by rw [seq_assoc, hk.seq_eq_zero])⟩
  have hp : p.Epic := by
    intro x
    obtain ⟨y,hx⟩ := hq (f x)
    obtain ⟨a,rfl⟩ := hk.exists_of_eq_zero (y := y)
      (by rw [seq_apply, hx, ses.exact.apply_eq_zero])
    exact ⟨a, ses.monic (by rwa [← seq_apply, sq, seq_apply])⟩
  obtain ⟨_,r,hr⟩ := h.rel p
  have hrk : ExactA (r ≫ₐ k) q := by
    intro y
    constructor
    · intro e
      obtain ⟨a,rfl⟩ := hk.exists_of_eq_zero (y := y) (by simp [e])
      obtain ⟨b,rfl⟩ := hr.exists_of_eq_zero (y := a)
        (ses.monic.eq_zero.mp (by rwa [← seq_apply, sq, seq_apply]))
      exact ⟨b, by simp⟩
    · rintro ⟨b,rfl⟩
      rw [seq_apply, ← seq_apply k, ← sq, seq_apply, hr.apply_eq_zero, Mor.map_zero]
  obtain ⟨_,s,hs⟩ := h.rel k
  have sp : s ≫ₐ p = 0 := by
    apply ses.monic.cancel.mp
    rw [Mor.seq_assoc, sq, ← Mor.seq_assoc, hs.seq_eq_zero, zero_seq, zero_seq]
  -- Chase.
  rw [monic_iff]
  intro x hx
  obtain ⟨a,rfl⟩ := hF.map_epic hp x
  rw [← seq_apply, ← F.map_seq, sq, F.map_seq, seq_apply] at hx
  obtain ⟨b,e⟩ := (hF hrk hq).1.exists_of_eq_zero hx
  rw [F.map_seq, seq_apply] at e
  obtain ⟨c,hc⟩ := (test _ _ hs).exists_of_eq_zero (y := a - F.map r b)
    (by rw [Mor.map_sub, e, sub_self])
  rw [← sub_add_cancel a (F.map r b), ← hc, Mor.map_add, ← seq_apply, ← seq_apply,
    ← F.map_seq, ← F.map_seq, sp, hr.seq_eq_zero]
  simp

end EpiGenerates
end OAI.CategoryTheory.Langlands
