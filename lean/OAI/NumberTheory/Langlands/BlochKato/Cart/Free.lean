module

public import OAI.NumberTheory.Langlands.BlochKato.Cart
public import OAI.NumberTheory.Langlands.EngineSide
public import OAI.NumberTheory.Langlands.DegreesRestrict
public import OAI.NumberTheory.Langlands.Concave.Pick

/-!
# Stabilized stage degrees

Paper 9: free degrees of a cart. For augmented degrees, a general
exact-preservation criterion for perturbations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cart

open Langlands

open Section Langlands.ArithmeticIntersections.Packet Langlands.Mark Langlands.Lab Langlands.EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F] (C : Cart F)
  {A : Lab finiteKit}

/-- Scalar perturbation on the raw generic ambient. -/
structure Correction (p : Place A) (w : Score2 F.Generic → ℝ) : Prop where
  continuous : Continuous w
  sym (g : Sym) : (∀ i ∈ p.wires, g • i = i) → ∀ x, w (g • x) = w x
  circuit (c : Circuit) : Moves p.wiresᶜ c → ∀ x, w (c • x) = w x
  constant (a) : w (Score2.constant a) = 0
  line (a) : w (C.amb.line p.wires a).val + w (C.amb.line p.wires (-a)).val = 0

namespace Correction

variable {C} {p : Place A} {u v : Score2 F.Generic → ℝ}

theorem zero (C : Cart F) (p : Place A) : C.Correction p 0 :=
  ⟨continuous_const, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => zero_add _⟩

theorem smul (h : C.Correction p u) (a : ℝ) : C.Correction p (a • u) where
  continuous := continuous_const.smul h.continuous
  sym g hg x := congrArg (a • ·) (h.sym g hg x)
  circuit c hc x := congrArg (a • ·) (h.circuit c hc x)
  constant _ := by rw [Pi.smul_apply, h.constant, smul_zero]
  line _ := by rw [Pi.smul_apply, Pi.smul_apply, ← smul_add, h.line, smul_zero]

theorem add (h : C.Correction p u) (k : C.Correction p v) : C.Correction p (u + v) where
  continuous := h.continuous.add k.continuous
  sym g hg x := congrArg₂ (·+·) (h.sym g hg x) (k.sym g hg x)
  circuit c hc x := congrArg₂ (·+·) (h.circuit c hc x) (k.circuit c hc x)
  constant _ := by rw [Pi.add_apply, h.constant, k.constant, add_zero]
  line _ := by rw [Pi.add_apply, Pi.add_apply, add_add_add_comm, h.line, k.line, add_zero]

theorem sum {ι : Type*} {s : Finset ι} {w : ι → Score2 F.Generic → ℝ}
    (h : ∀ i ∈ s, C.Correction p (w i)) :
    C.Correction p (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero ..
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Correction

structure Drawback (i : Bool) (f : Concave (State C.X A)) : Prop where
  mem (p : Place A) (x) : x ∈ f.dom ↔ C.draw p x ∈ (F.free.pot i).dom
  eq (p : Place A) (x) : f x = F.free.pot i (C.draw p x)

/-- Free degrees. -/
def free : Grades C.X where
  obj _ :=
    ⟨Concave.pickAt 0 (C.Drawback false), Concave.pickAt 0 (C.Drawback true),
      0, Concave.pickAt_mem .., Concave.pickAt_mem ..⟩

structure FreeFacts : Prop where
  draw (A i) : C.Drawback i (C.free.side i A)
  law : C.free.Law
  exactOn (i) {A : Lab finiteKit} (p : Place A) :
    (C.free.side i A).ExactOn (F.free.pot i) (C.draw p)
  perturb (i) {A : Lab finiteKit} {p : Place A} {w : Score2 F.Generic → ℝ}
      (hw : C.Correction p w)
      (h : GeoConcaveOn (F.free.pot i).dom (fun x => F.free.pot i x + w x)) :
    ((C.free.side i A).perturb (w ∘ C.draw p)).ExactOn ((F.free.pot i).perturb w) (C.draw p)

class FreeAPI : Prop where
  facts {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G}
    {F : Fam B.D} [Scene F] [Gates F] {C : Cart F}
    (h : C.Valid) : C.FreeFacts

variable {C}

theorem Valid.free [FreeAPI] (h : C.Valid) : C.FreeFacts := FreeAPI.facts h

theorem Drawback.concave {i : Bool} {f : Concave (State C.X A)}
    (h : C.Drawback i f) {p : Place A} (he : Isometry (C.draw p))
    {w : Score2 F.Generic → ℝ}
    (hc : GeoConcaveOn (F.free.pot i).dom (fun x => F.free.pot i x + w x)) :
    GeoConcaveOn f.dom (fun x => f x + w (C.draw p x)) := by
  refine ⟨f.concave.1, fun x hx y hy t h0 h1 => ?_⟩
  beta_reduce
  rw [h.eq p, h.eq p y, h.eq p (interp ..), he.interp]
  exact hc.2 ((h.mem ..).mp hx) ((h.mem ..).mp hy) h0 h1

end OAI.NumberTheory.Langlands.BlochKato.Cart
