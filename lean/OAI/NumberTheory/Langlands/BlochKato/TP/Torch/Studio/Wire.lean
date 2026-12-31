module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Ear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FirstTape

/-!
Tunes between replicas induce rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis ALab
open scoped Ac

abbrev Case (g : ℕ) := Replica (dialScale g).family

variable {g : ℕ}

abbrev keys (A : Case g) : ℕ → Type := fun n => A.seq n

abbrev band (A : Case g) := chorus g (keys A)

def chord (A : Case g) := (frame g).wire A.obj

abbrev post (A : Case g) := (chord A).row

def wire (A B : Case g) (t : Tune (band A) (band B)) : Mor (post B) (post A) :=
  (chord A).dual (chord B)
    (A.approx B t.sounded.choose ((Sounds.ok t.sounded.choose_spec).tiny))

variable {A B C : Case g}

lemma wire_rep {t : Tune (band A) (band B)}
    {φ : Approx (frame g).plan.N A.obj B.obj}
    {f : ∀ n, keys A n → keys B n}
    (h : Sounds f t) (hr : A.Reps B φ f) :
    wire A B t = (chord A).dual (chord B) φ :=
  (Plan.Wire.dual_eq ..).mpr
    (((A.reps_approx B _ _).sub hr).small_iff.mpr (Sounds.low t.sounded.choose_spec h))

lemma wire_rep_exists (t : Tune (band A) (band B)) :
    ∃ f, ∃ (φ : Approx (frame g).plan.N A.obj B.obj), Sounds f t ∧ A.Reps B φ f := by
  obtain ⟨f,h⟩ := t.sounded
  exact ⟨f,_,h,A.reps_approx B _ h.ok.tiny⟩

lemma wire_add (A B : Case g) (s t : Tune (band A) (band B)) :
    wire A B (s+t) = wire A B s + wire A B t := by
  obtain ⟨f,φ,h,r⟩ := wire_rep_exists s
  obtain ⟨f',φ',h',r'⟩ := wire_rep_exists t
  rw [wire_rep h r, wire_rep h' r', ← map_add]
  refine wire_rep (h.add h') ?_
  intro x
  change φ (A.cls x) + φ' (A.cls x) = _
  rw [r x,r' x, ← B.cls_add]
  rfl

lemma wire_zero (A B : Case g) : wire A B 0 = 0 :=
  by simpa using (wire_add A B 0 0).symm

lemma wire_id (A : Case g) : wire A A (.id _) = aid (post A) := by
  rw [← (chord A).dual_id]
  exact wire_rep (f := fun _ => id) (fun _ => rfl) (fun _ => rfl)

lemma wire_comp (A B C : Case g) (t : Tune (band B) (band C)) (s : Tune (band A) (band B)) :
    wire A C (t.comp s) = wire B C t ≫ₐ wire A B s := by
  obtain ⟨f,φ,h,r⟩ := wire_rep_exists s
  obtain ⟨f',φ',h',r'⟩ := wire_rep_exists t
  rw [wire_rep h r, wire_rep h' r', ← Plan.Wire.dual_comp]
  exact wire_rep (h'.comp h) (r'.comp r)

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
