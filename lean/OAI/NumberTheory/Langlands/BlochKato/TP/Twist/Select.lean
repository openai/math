module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Actor.SliceActor

/-!
# Unique splitting through two subgroups
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Grid
variable {C : Ac.{0}} [Abel C] {P : Type} [SemilatticeSup P] [Nonempty P] {g : Grid C P}

/-- Select the first component. -/
structure Picks (U V : AddSubgroup g.Space) (a s : g.Actor) : Prop where
  apart : Disjoint U V
  fst (x) : s x ∈ U
  snd (x) : a x - s x ∈ V

lemma picks {U V : AddSubgroup g.Space} {a : g.Actor} (hd : Disjoint U V)
    (hex : ∀ p, ∃ S T : g.Slice, S.sub ≤ U ∧ T.sub ≤ V ∧
      a.image (g.piece p) ≤ S ⊔ T) :
    ∃ s, Picks U V a s := by
  obtain ⟨b, h⟩ := Actor.split a U V hd hex
  exact ⟨b, hd, fun x => (h x).1, fun x => (h x).2⟩

namespace Picks
variable {U V : AddSubgroup g.Space} {a s : g.Actor} (h : Picks U V a s)
include h

lemma uniq {x y} (hy : y ∈ U) (k : a x - y ∈ V) : s x = y := by
  apply sub_eq_zero.mp
  apply AddSubgroup.disjoint_def.mp h.apart (U.sub_mem (h.fst _) hy)
  simpa only [sub_sub_sub_cancel_left] using V.sub_mem k (h.snd x)

lemma take {x} (k : a x ∈ U) : s x = a x := h.uniq k (by rw [sub_self]; exact V.zero_mem)
lemma kill {x} (k : a x ∈ V) : s x = 0 := h.uniq U.zero_mem (by rwa [sub_zero])

lemma flip : Picks V U a (a - s) where
  apart := h.apart.symm
  fst x := by rw [Actor.sub_apply]; exact h.snd x
  snd x := by rw [Actor.sub_apply, sub_sub_cancel]; exact h.fst x

lemma commute {z : g.Actor} (c : Commute a z)
    (u : ∀ ⦃x⦄, x ∈ U → z x ∈ U) (v : ∀ ⦃x⦄, x ∈ V → z x ∈ V) : Commute s z := by
  apply Actor.ext
  intro x
  rw [Actor.mul_apply, Actor.mul_apply]
  refine h.uniq (u (h.fst x)) ?_
  rw [← Actor.mul_apply, c.eq, Actor.mul_apply, ← map_sub]
  exact v (h.snd x)

lemma mem {x} {S T : g.Slice} (u : S.sub ≤ U) (v : T.sub ≤ V)
    (k : a x ∈ S ⊔ T) : s x ∈ S := by
  obtain ⟨y, hy, t, ht, he⟩ := k
  rw [h.uniq (u hy) (by rw [← he, add_sub_cancel_left]; exact v ht)]
  exact hy

lemma image {S T W : g.Slice} (u : S.sub ≤ U) (v : T.sub ≤ V)
    (k : a.image W ≤ S ⊔ T) : s.image W ≤ S :=
  Actor.image_le_iff.mpr fun _ hx => h.mem u v (k (a.image_mem hx))

lemma image_id {S : g.Slice} (k : ∀ ⦃x⦄, x ∈ S → a x ∈ U) :
    s.image S = a.image S :=
  le_antisymm
    (Actor.image_le_iff.mpr fun _ hx => by rw [h.take (k hx)]; exact a.image_mem hx)
    (Actor.image_le_iff.mpr fun _ hx => by rw [← h.take (k hx)]; exact s.image_mem hx)

end Picks
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
