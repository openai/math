module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Carrier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Bond
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart.Exists

/-!
# Interval-star exact sequences and guarded inversion

Putting the slot calculations into wide systems. We use temporary
good gauges for whole bounded-arity families, so the selected
splittings in these exact sequences have the joint estimates as well
as the support property.

The inverse-fee assertion in `fence` is critical: only pays guard,
so in particular there is no loss at places without a guard pole.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Ribbon.Basecamp

namespace Dart

variable {I : Type} {C : Context} {u : I → ℝ} {s : I → Set ℝ} {D E G : I → Dart}

/-- Availability of temporary carriers. -/
theorem exists_armed (b : Ribbon.Basecamp s)
    (ctrl : Ctrl C u D) (sub : ∀ i, (D i).Y.axes C ⊆ s i) :
    ∃ c : Carrier C I, Armed u s D c := by
  exact exists_armed_impl b ctrl sub

namespace Armed

/-- Availability with prescribed carrier at primal vertices. -/
theorem one {X : I → Ribbon} (b : Ribbon.Basecamp s)
    (hx : Ribbon.Camp C u s X) :
    Armed u s (fun i => .one (X i)) (Carrier.one C X) := by
  exact one_impl b hx

variable {c d k : Carrier C I}

/-- Arrows have the required estimates. -/
theorem travels (h : Armed u s D c) (h' : Armed u s E d)
    (r : ∀ i, (D i).Rel (E i)) :
    Travels C u s (c.arrow d) := by
  exact h.travels_impl h' r

/-- Three armed carriers along a line of dart intervals give a
(split-on-high-sections) short exact sequence. -/
theorem bond (h : Armed u s D c) (h' : Armed u s E d) (h'' : Armed u s G k)
    {x : I → ℝ} (l : ∀ i, Line (x i) (D i) (E i) (G i)) :
    Nonempty (Bond C u s (c.arrow d) (d.arrow k)) := by
  exact h.bond_impl h' h'' l

/-- On a guarded fork, the kernel-comparison arrow has inverse,
just paying the guard. -/
theorem fence {X L R M : I → Ribbon}
    {x : I → ℝ} {g : I → Wide.Pole (Place ℚ)}
    (h : Armed u s (fun i => Ribbon.segDart (X i) (R i) (x i)) c)
    (h' : Armed u s (fun i => Ribbon.segDart (L i) (M i) (x i)) d)
    (f : ∀ i, Ribbon.Fenced (X i) (L i) (R i) (M i) (x i) (g i))
    (ctrl : Wide.PoleCtrl u g) :
    ∃ z : ∀ i, d.wide i ⟶ c.wide i,
      (∀ i, c.arrow d i ≫ z i = 𝟙 _) ∧
      (∀ i, z i ≫ c.arrow d i = 𝟙 _) ∧
      Travels C u s z (fun i => Wide.Fee.shift (g i)) := by
  exact h.fence_impl h' f ctrl

end Armed
end Dart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
