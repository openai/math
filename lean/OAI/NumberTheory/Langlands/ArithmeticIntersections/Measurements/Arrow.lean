module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Token
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic

/-! Arrow probes. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open Tensor (Format)
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type}
variable {A B A' B' : Ports C} {I J L M : Type}

/-- Can be used in `Scene.arrow`. -/
structure Runnable (good : C → Prop) (A B : Ports C) (f : L → Mor A.obj B.obj) : Prop where
  source : A.Good good
  target : B.Good good
  runs : ∀ l, Runs A B (f l)

variable {f : L → Mor A.obj B.obj}

namespace Runnable

theorem legal (h : Runnable good A B f) :
    Legal good A B (S := H × ℝ) .triv 0 (fun l (_ : Unit) => f l) :=
  ⟨h.source, h.target, .const _, fun _ _ => h.runs _⟩

theorem scalar (good : C → Prop) (f : L → Mor (tUnit C) (tUnit C)) :
    Runnable good .one .one f :=
  ⟨fun i => i.elim, fun i => i.elim, fun _ => .forward fun i => i.elim⟩

theorem pull (h : Runnable good A B f) (r : M → L) :
    Runnable good A B (fun l => f (r l)) :=
  ⟨h.source, h.target, fun _ => h.runs _⟩

theorem push [Finite L] (h : Runnable good A B f) (r : L → M) :
    Runnable good A B (gather r f) :=
  ⟨h.source, h.target, fun _ => .finsum fun _ => h.runs _⟩

theorem seq (h : Runnable good A B f) {g} (k : Runnable good B A' g) :
    Runnable good A A' (fun l => f l ≫ₐ g l) :=
  ⟨h.source, k.target, fun _ => .seq (h.runs _) (k.runs _)⟩

theorem tensor (h : Runnable good A B f) {g} (k : Runnable good A' B' g) :
    Runnable good (A ⊗ₚ A') (B ⊗ₚ B') (fun l => f l ⊗ₐ g l) :=
  ⟨h.source.pair k.source, h.target.pair k.target, fun _ => .tensor (h.runs _) (k.runs _)⟩

end Runnable

namespace Scene

open Analysis.Langlands

variable [Zero H] (p : Scene C H good) [Finite L] [Finite M]

/-- Arrow probe. -/
def arrow (A B : Ports C) (f : L → Mor A.obj B.obj) : Probe p.data L :=
  p.token A B .triv 0 (fun l (_ : Unit) => f l)

theorem price_arrow (h : Runnable good A B f) :
    (p.arrow A B f).price = wExtend (p.cost A B (∑ᶠ l, f l)) :=
  p.price_token h.legal

theorem point_arrow (h : Runnable good A B f) (l) :
    (p.arrow A B f).point l = wExtend (p.cost A B (f l)) :=
  p.point_token h.legal l

theorem pull_arrow (h : Runnable good A B f) (r : M → L) :
    (p.arrow A B f).pull r = p.arrow A B (fun l => f (r l)) :=
  p.pull_token h.legal r

theorem push_arrow (h : Runnable good A B f) (r : L → M) :
    (p.arrow A B f).push r = p.arrow A B (gather r f) :=
  p.push_token h.legal r

@[simp] theorem arrow_zero : p.arrow (L := L) A B 0 = ⊥ :=
  p.token_zero A B (I := Unit) _ _

@[simp] theorem arrow_one : p.arrow .one .one (fun _ : L => aid _) = 1 :=
  p.token_one

theorem arrow_rewire (h : Runnable good A B f)
    {a b} (ha : Rewire A' A a) (hb : Rewire B B' b) :
    p.arrow A' B' (fun l => a.hom ≫ₐ f l ≫ₐ b.hom) = p.arrow A B f :=
  p.token_rewire h.legal ha hb

theorem arrow_token [Finite I] (h : Runnable good A B f)
    {F : Format (H × ℝ) I} {s g} (k : Legal good A' B' F s g) :
    p.arrow A B f * p.token A' B' F s g =
      p.token (A ⊗ₚ A') (B ⊗ₚ B') F s (fun l i => f l ⊗ₐ g l i) := by
  rw [arrow, ← p.token_tensor h.legal k]
  symm
  exact p.token_reindex (h.legal.tensor k) (Equiv.uniqueProd I Unit)
    (fun _ _ _ => ⟨fun a => ⟨trivial, a⟩, And.right⟩)
    (fun _ => (zero_add _).symm) (fun _ _ => rfl)

theorem arrow_tensor (h : Runnable good A B f) {g} (k : Runnable good A' B' g) :
    p.arrow (A ⊗ₚ A') (B ⊗ₚ B') (fun l => f l ⊗ₐ g l) =
      p.arrow A B f * p.arrow A' B' g :=
  (p.arrow_token h k.legal).symm

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
