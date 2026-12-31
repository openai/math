module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tab
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stack.GermSG

/-!
# Size of sensor groupoids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Patchwork

namespace Tab

private def code : Abc → ℕ
 | .unit => 0
 | .fin n => 4*n+1
 | .prod a b => 4*Nat.pair (code a) (code b) + 2
 | .sum a b => 4*Nat.pair (code a) (code b) + 3

private lemma decode {a b : Abc} (h : code a = code b) : a = b := by
  induction a generalizing b <;> cases b <;>
    simp only [code, Nat.add_right_cancel_iff, Nat.mul_right_inj
      (by decide : 4 ≠ 0), Nat.pair_eq_pair] at h
  all_goals first | rfl | exact congrArg Abc.fin h | omega | skip
  all_goals
    congr 1
    · apply_assumption; exact h.1
    · apply_assumption; exact h.2

lemma abc : Tab 0 Abc :=
  countable.pull code (fun _ _ => decode)

lemma sensor : Tab 0 (Sensor ℕ) :=
  abc.copies.pull Sensor.abc (by rintro ⟨⟩ ⟨⟩ h; cases h; rfl)

variable {D : Type} [Finite D]

lemma decor (S : Sensor ℕ) : Tab 0 (Shelf.Decor D S) := by
  let Opening (d : D → Sensor ℕ) := ∀ s, S s ≃ ((i : D) → d i s)
  have h : Tab 0 (Σ d, Opening d) :=
    sensor.copies.sigma (fun _ => many fun _ => countable)
  exact h.pull (fun a => ⟨a.drawer,a.openAt⟩)
    (by rintro ⟨⟩ ⟨⟩ h; cases h; rfl)

lemma shelf : Tab 0 (Shelf D) :=
  (sensor.sigma (decor (D := D))).pull (fun s => ⟨s.flat,s.dec⟩)
    (by rintro ⟨⟩ ⟨⟩ h; cases h; rfl)

omit [Finite D] in
lemma gates (s t : Shelf D) : Tab 0 (GA s t) := by
  refine pull ?_ (fun a => a.rep) (fun _ _ h => Patchwork.Specs.Gate.ext
    (Filter.Eventually.of_forall fun _ => congrFun (congrFun h _)))
  exact many fun _ => countable

variable {I : Type} [Countable I] (U : UFrame I) {G : I → SG.{0,0}}

lemma stack (h : ∀ i, Tab 0 (G i)) : Tab 0 (Stack.sg U G) :=
  many h

lemma tickets (h : ∀ i (s t : G i), Tab 0 (GA s t))
    (s t : Stack.sg U G) : Tab 0 (GA s t) := by
  refine pull ?_ Stack.Ticket.run (fun _ _ h => Stack.Ticket.ext
    (Filter.Eventually.of_forall fun i => congrFun h i))
  exact many fun i => (h i _ _).option

end Tab
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
