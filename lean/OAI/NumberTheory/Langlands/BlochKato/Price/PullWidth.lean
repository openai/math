module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pull
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler

/-!
# Pulling ordinary prices and widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k I J : Type} [Field k]

namespace Plain

/-- Ordinary tensor, with legs regrouped as in `Pencil.push`. -/
def push (x : Plain k I) (f : I → J) : Plain k J :=
  Finsupp.mapDomain (Mark.group x.pencil.legs f) x

lemma pencil_push (x : Plain k I) (f : I → J) :
    (x.push f).pencil = x.pencil.push f :=
  (Finsupp.mapDomain_mapRange _ _ _ _ (Finsupp.single_add _)).symm

lemma pencil_on {x : Plain k I} {s} : x.pencil.On s ↔ x.On s := by
  simp [Pencil.On, Plain.On]

lemma push_on {x : Plain k I} {f : I → J} {s} :
    (x.push f).On s ↔ x.On (f ⁻¹' s) := by
  rw [← pencil_on, pencil_push, Pencil.push_on, pencil_on]

@[simp] lemma push_spot (f : I → J) : push (spot (k := k)) f = spot := by
  simp [push, spot, Mark.group_zero]

lemma push_test (x : Plain k I) (f : I → J) :
    x.test.push f = (x.push f).test := by
  simp [Test.push, test, versus, ← pencil_push]

lemma legs_two (p : Finset I) : (two (k := k) p).pencil.legs = p := by
  let x := two (k := k) p
  apply Finset.Subset.antisymm
  · exact Pencil.legs_subset.mpr (on_two (Set.Subset.refl _)).pencil
  · intro i hi
    have tag : (0 : Mark I) ≠ .tag p 1 := by
      intro h
      simpa [hi] using congr($(h) i)
    have mem : Mark.tag p 1 ∈ x.support := by simp [x, two, spot, tag]
    apply (pencil_on.mp x.pencil.on_legs) _ mem
    simp [hi]

lemma push_two (p : Finset I) (f : I → J) :
    (two (k := k) p).push f = two (p.image f) := by
  have e : (Mark.tag p 1).group p f = Mark.tag (p.image f) 1 := by
    ext j
    rw [Mark.tag_apply]
    split
    · exact Mark.group_one (fun i hi => by simp [hi]) ‹_›
    · exact Mark.group_vanish.mpr fun i hi h =>
        False.elim (‹j ∉ _› (Finset.mem_image.mpr ⟨i, hi, h⟩))
  rw [push, legs_two]
  simp [two, spot, Finsupp.mapDomain_add, Mark.group_zero, e]

end Plain

namespace Profile

theorem pull_width [inst : DecidableEq J] (φ : Profile k J) (f : I → J) (p : Finset I) :
    (φ.pull f).width p = φ.width (p.image f) := by
  obtain rfl : inst = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  rw [width, pull, Plain.push_test, Plain.push_two, width]

theorem cut_width (φ : Profile k I) {s : Set I} {p : Finset I}
    (h : (↑p : Set I) ⊆ s) :
    (φ.cut s).width p = φ.width p := by
  rw [width, cut_of (Plain.on_two h).test, width]

end Profile

end OAI.NumberTheory.Langlands.BlochKato.Price
