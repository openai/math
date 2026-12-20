module

public import OAI.NumberTheory.RankCircuits.Flow.TestLemmas

/-! A sublinear recoverability predicate on Flow.Test.
For price interpolation, it allows first combining depths additively row by row,
then recovering any readings from the combined rows. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Test
variable {P Q : Ports} {Ω X : Type}

/-- Stitch the two input tests `A` (possibly with probes) and `B` (used for
exact recovery only) to read the output test, adding depths of readings. -/
inductive Stitch (A : Test P Ω) (B : Test Q Ω) : Test P Ω → Prop
  | give {band : Band P} {f : Ω → band.Val} (d e) :
      A.Can ⟨d, band, f⟩ → Test.exact e f ≤ B → Stitch A B {⟨d+e, band, f⟩}
  | zero : Stitch A B 0
  | add {T U} : Stitch A B T → Stitch A B U → Stitch A B (T + U)
  | down {T U} : Stitch A B T → U ≤ T → Stitch A B U
namespace Stitch

variable {A : Test P Ω} {B : Test Q Ω} {T : Test P Ω}

theorem up {A' B'} (h : Stitch A B T) (a : A ≤ A') (b : B ≤ B') :
    Stitch A' B' T := by
  induction h with
  | give d e l r => exact .give d e (l.of_le a) (r.trans b)
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | down _ l i => exact i.down l

theorem pull (h : Stitch A B T) (f : X → Ω) :
    Stitch (A.pull f) (B.pull f) (T.pull f) := by
  induction h with
  | @give k g d e l r => exact give (band := k) (f := g ∘ f) d e (l.pull f) (pull_mono r f)
  | zero => exact .zero
  | add _ _ i j => rw [add_pull]; exact i.add j
  | down _ l i => exact i.down (pull_mono l _)

/-- Shift all depths. -/
theorem shift (h : Stitch A B T) (d e) :
    Stitch (A.shift d) (B.shift e) (T.shift (d + e)) := by
  induction h with
  | @give k g a b l r =>
    change Stitch _ _ {⟨a+b+(d+e), k, g⟩}
    rw [add_add_add_comm]
    exact give (a+d) (b+e) (l.retime (g := (·+d)) fun _ _ h ↦ add_le_add_left h _) (shift_mono r e)
  | zero => exact .zero
  | add _ _ i j => rw [add_shift]; exact i.add j
  | down _ l i => exact i.down (shift_mono l _)

theorem tap {f : Ω → X} (d e : ℝ) {s}
    (l : exact d f ≤ A) (r : exact e f ≤ B) (le : s ≤ d + e) :
    Stitch A B (exact s f) :=
  (give (band := .exact X) d e (singleton_le.mp l) r).down (exact_mono le)

theorem sum {ι : Type*} {F : ι → Test P Ω} {s : Finset ι}
    (h : ∀ i ∈ s, Stitch A B (F i)) : Stitch A B (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Stitch.add) zero h

theorem of_mem (h : ∀ r ∈ T, Stitch A B {r}) : Stitch A B T := by
  induction T using Test.induction with
  | zero => exact .zero
  | step r T ih => exact (h r (by simp)).add (ih fun _ m ↦ h _ (mem_add.mpr (.inr m)))

/-- Use left unchanged when exact row information available at 0 on right. -/
theorem left (l : T ≤ A) (r : ∀ t ∈ T, exact 0 t.fn ≤ B) : Stitch A B T := by
  refine of_mem fun t m ↦ ?_
  simpa only [add_zero] using give (band := t.band) t.depth 0 (l m) (r t m)

theorem carry (T : Test P X) (f : Ω → X) (d e : ℝ)
    (l : (T.pull f).shift d ≤ A) (r : exact e f ≤ B) :
    Stitch A B ((T.pull f).shift (d + e)) := by
  refine of_mem ?_
  intro _ m₀
  obtain ⟨_, m₁, rfl⟩ := mem_retime.mp m₀
  obtain ⟨t, m, rfl⟩ := mem_pull.mp m₁
  change Stitch _ _ {⟨t.depth+(d+e), t.band, t.fn ∘ f⟩}
  rw [← add_assoc]
  exact give _ _ (l (mem_retime.mpr ⟨_, mem_pull.mpr ⟨_, m, rfl⟩, rfl⟩))
    (exact_le.mpr fun _ _ h ↦ congrArg t.fn (h.eq r))

theorem keep (T : Test P X) (f : Ω → X) (l : T.pull f ≤ A) (r : exact 0 f ≤ B) :
    Stitch A B (T.pull f) := by
  simpa using carry T f 0 0 ((shift_zero _).le.trans l) r

end Stitch
end OAI.NumberTheory.RankCircuits.Flow.Test
