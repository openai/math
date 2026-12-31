module

public import OAI.NumberTheory.Langlands.Ctx.ShapeSplit
import Mathlib.Data.Fintype.Card

/-!
# Bicolored contexts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ctx

variable {α : Type*} {c : α → Bool} {L R T X : Ctx α}

structure Part (c : α → Bool) (L R T : Ctx α) where
  e : Iso (L.pair R) T
  left (i) : c (L.lab i) = false
  right (i) : c (R.lab i) = true

namespace Part

private def shuffle (W X Y Z : Ctx α) :
    Iso ((W.pair X).pair (Y.pair Z)) ((W.pair Y).pair (X.pair Z)) :=
  (Iso.assoc ..).trans (((Iso.refl W).pair ((Iso.assoc ..).symm.trans
    (((Iso.braid ..).pair (.refl Z)).trans (.assoc ..)))).trans (Iso.assoc ..).symm)

theorem get (c : α → Bool) (T : Ctx α) : ∃ L R, Nonempty (Part c L R T) := by
  induction T using Ctx.induction with
  | one => exact ⟨_,_,⟨.lunit _,Empty.rec,Empty.rec⟩⟩
  | leaf a =>
    cases h : c a
    · exact ⟨_,_,⟨.runit _,fun _ => h, Empty.rec⟩⟩
    · exact ⟨_,_,⟨.lunit _,Empty.rec,fun _ => h⟩⟩
  | pair _ _ l r =>
    obtain ⟨_,_,⟨s⟩⟩ := l
    obtain ⟨_,_,⟨t⟩⟩ := r
    exact ⟨_,_,⟨(shuffle ..).trans (s.e.pair t.e), Sum.rec s.left t.left,Sum.rec s.right t.right⟩⟩

variable (p : Part c L R T)

abbrev red := (Emb.inl ..).trans p.e.emb
abbrev blue := (Emb.inr ..).trans p.e.emb

theorem red_only (d : Emb X T) (h : ∀ i, c (X.lab i) = false) :
    ∃ f : Emb X L, f.trans p.red = d := by
  refine ⟨_, d.factor_trans p.red ?_⟩
  intro i
  obtain ⟨j|j,r⟩ := p.e.equiv.surjective (d i)
  · exact ⟨j,r⟩
  have a := p.e.lab (.inr j)
  rw [r,d.lab] at a
  have b := (congrArg c a).symm.trans (h i)
  cases (p.right j).symm.trans b

theorem blue_only (d : Emb X T) (h : ∀ i, c (X.lab i) = true) :
    ∃ f : Emb X R, f.trans p.blue = d := by
  refine ⟨_, d.factor_trans p.blue ?_⟩
  intro i
  obtain ⟨j|j,r⟩ := p.e.equiv.surjective (d i)
  · have a := p.e.lab (.inl j)
    rw [r,d.lab] at a
    have b := (congrArg c a).symm.trans (h i)
    cases (p.left j).symm.trans b
  exact ⟨j,r⟩

private def perm (a : Emb X X) : Iso X X :=
  a.iso (Finite.surjective_of_injective a.injective)

theorem split (d : Iso T T) :
    ∃ f g, (Iso.pair f g).trans p.e = p.e.trans d := by
  obtain ⟨l,hl⟩ := p.red_only (p.red.trans d.emb) p.left
  obtain ⟨r,hr⟩ := p.blue_only (p.blue.trans d.emb) p.right
  refine ⟨perm l,perm r, Iso.ext ?_⟩
  rintro (i|i)
  · exact congrArg (fun z : Emb L T => z i) hl
  · exact congrArg (fun z : Emb R T => z i) hr

def pre {L' R' : Ctx α} (f : Iso L' L) (g : Iso R' R) : Part c L' R' T :=
  ⟨(f.pair g).trans p.e, fun i => by rw [← f.lab]; exact p.left _,
    fun i => by rw [← g.lab]; exact p.right _⟩

theorem fronts (c : α → Bool) {X Y T : Ctx α} (f : Emb X T) (g : Emb Y T)
    (h : ∀ i, c (X.lab i) = false) (k : ∀ i, c (Y.lab i) = true) :
    ∃ L R, ∃ (p : Part c (X.pair L) (Y.pair R) T),
      (Emb.inl ..).trans p.red = f ∧ (Emb.inl ..).trans p.blue = g := by
  obtain ⟨_,_,⟨p⟩⟩ := get c T
  obtain ⟨a,rfl⟩ := p.red_only f h
  obtain ⟨b,rfl⟩ := p.blue_only g k
  exact ⟨_,_,p.pre a.split.iso b.split.iso, Emb.ext fun i => congrArg p.red (a.split.spec i),
    Emb.ext fun i => congrArg p.blue (b.split.spec i)⟩

end Part
end OAI.NumberTheory.Langlands.Ctx

