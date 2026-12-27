module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Bar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes

/-!
# Cohomology exact sequence of the bar step
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
open CategoryTheory

open Dia Function

/-- Exact sequence of the bar recursion. Here maps are on
total cohomology, in the pullback direction.
Informally:
```
ker(g) --f--> W --i--> V --j--> ker(g) (shifted)
```
-/
structure BarLES {W V Z R : DG}
    (f : Z.Hom W) (g : Z.Hom R) (i : W.Hom V) (j : V.Hom Z 1) : Prop where
  surj : Surjective g
  i_zero (w) : i w = 0 ↔ ∃ z, g z = 0 ∧ f z = w
  exact : Exact i j
  range_j (z) : (∃ v, j v = z) ↔ g z = 0 ∧ f z = 0

lemma BarLES.of {W V Z R M : DG}
    {f : Z.Hom W} {g : Z.Hom R} {i : W.Hom V} {j : V.Hom Z 1}
    {o : R.Hom M 1} {q : M.Hom Z} {p : M.Hom W} {r : V.Hom M 1}
    (sur : Surjective g) (h : DG.LES g o q) (h' : DG.LES p i r)
    (hp : ∀ m, g (q m) = 0 → p m = -f (q m)) (hj : ∀ v, j v = q (r v)) :
    BarLES f g i j := by
  have inj : Injective q := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    obtain ⟨x, rfl⟩ := (h.right m).mp hm
    obtain ⟨z, rfl⟩ := sur x
    exact h.middle.apply_apply_eq_zero z
  have gq (m) := h.left.apply_apply_eq_zero m
  have pn (m) : p (-m) = f (q m) := by simp [hp m (gq m)]
  refine ⟨sur, ?_, ?_, ?_⟩
  · intro w
    rw [h'.middle]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨q (-m), gq _, by rw [← pn, neg_neg]⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨m, rfl⟩ := (h.left z).mp hz
      exact ⟨-m, pn m⟩
  · intro v
    rw [hj, ← map_zero q, inj.eq_iff]
    exact h'.right v
  · intro z
    constructor
    · rintro ⟨v, rfl⟩
      rw [hj]
      refine ⟨gq _, ?_⟩
      rw [← pn, map_neg, h'.left.apply_apply_eq_zero, neg_zero]
    · rintro ⟨hg, hf⟩
      obtain ⟨m, rfl⟩ := (h.left z).mp hg
      obtain ⟨v, rfl⟩ := (h'.left m).mp (by rw [hp _ hg, hf, neg_zero])
      exact ⟨v, hj v⟩

namespace Span

section Shift

variable {C : Type*} [Category C] {D M K : Dia C} {p : D ⟶ᵈ M} (b : ConeView p K)

def shiftInc : M.Hom (K.raise (-1)) 1 := (K.down (-1)).pre b.ι

variable (A : Theory C)

lemma up_down_ev (x) :
    (K.up (-1)).ev A ((K.down (-1)).ev A x) = x := by
  simpa only [Hom.ev_rez, Hom.ev_seq, Hom.ev_id] using! congrArg (fun f => f.ev A x) (K.up_down (-1))

lemma down_up_ev (x) :
    (K.down (-1)).ev A ((K.up (-1)).ev A x) = x := by
  simpa only [Hom.ev_rez, Hom.ev_seq, Hom.ev_id] using! congrArg (fun f => f.ev A x) (K.down_up (-1))

lemma shift_les :
    DG.LES (p.ev A) ((shiftPi b).ev A) ((shiftInc b).ev A) := by
  refine (DG.LES.equiv (M.ev A).id (D.ev A).id ((K.up (-1)).ev A) ?_ ?_ ?_
    bijective_id bijective_id ?_).mp (b.les A)
  · exact fun _ => rfl
  · intro x
    change ((K.up (-1)).seq b.π).ev A x = _
    rw [Hom.ev_seq]
    rfl
  · intro x
    change ((K.down (-1)).pre b.ι).ev A _ = _
    rw [Hom.ev_pre, DG.Hom.composeLeft_apply, down_up_ev]
    rfl
  · exact ⟨LeftInverse.injective (down_up_ev A), RightInverse.surjective (up_down_ev A)⟩

lemma shiftJ_ev {Z : Dia C} (ι : Z ⟶ᵈ M) (x) :
    (shiftJ b ι).ev A x = ι.ev A ((shiftInc b).ev A x) := by
  change ((K.down (-1)).pre (ι ≫ᵈ b.ι)).ev A x =
    ι.ev A (((K.down (-1)).pre b.ι).ev A x)
  simp only [Hom.ev_pre, Hom.ev_post]
  rfl

end Shift

variable (s : Span) (A : Theory Ar)

lemma nextJ_ev (x) :
    s.nextJ.ev A x = s.incl.ev A ((shiftInc s.arm.view).ev A x) := by
  exact shiftJ_ev s.arm.view A s.incl x

lemma arm_ev (x) (h : s.g.ev A (s.incl.ev A x) = 0) :
    s.arm.ev A x = -s.f.ev A (s.incl.ev A x) := by
  unfold arm
  rw [face_id, Hom.ev_neg, Hom.ev_post, Hom.ev_sub, Hom.ev_post]
  simp [h]

lemma step_les :
    BarLES (s.f.ev A) (s.g.ev A) (s.step.i.ev A) (s.step.j.ev A) := by
  rw [s.step_eq]
  change BarLES _ _ ((shiftPi s.arm.view).ev A) (s.nextJ.ev A)
  refine BarLES.of (q := s.incl.ev A) ?_ (s.g.les A) (shift_les s.arm.view A)
    (s.arm_ev A) (s.nextJ_ev A)
  intro x
  refine ⟨s.leav.ev A x, ?_⟩
  rw [← DG.Hom.composeRight_apply, ← Hom.ev_post, s.g_leav, Hom.ev_id]
  rfl

end Span

lemma Reader.les {C : Type*} [Category C] [ProdCat C] {B X : C}
    (S : Reader B X) (A : Theory C) (d : ℕ) :
    BarLES ((S.f d).ev A) ((S.g d).ev A) ((S.i d).ev A) ((S.j d).ev A) :=
  (spans d).step_les (A.pre S.read)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar
