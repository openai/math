module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Arrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Feedback
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic

/-!
# Sequential composition and connections of probes

To compare probes by feedback, we must permit the feedback *with*
a tensor background selected on the same external labels. This follows
from the stability of feedback under tensoring and sums.

This module uses `Directed.Feedback`; import that module too if you need
to construct feedback witnesses.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
open scoped Ac
open Tensor (Format)
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

variable {C : Ac.{0}} [Tensor C] {good : C → Prop}
variable {A B A' B' Z : Ports C} {I J L : Type}

namespace Legal

variable {S : Type} {F : Format S I} {G : Format S J} {s : I → ℝ} {t : J → ℝ}

theorem seq {f g} (h : Legal (L := L) good A Z F s f) (k : Legal good Z B G t g) :
    Legal good A B (F.prod G) (fun i => s i.1 + t i.2) (fun l i => f l i.1 ≫ₐ g l i.2) :=
  ⟨h.source, k.target, h.scores.prod k.scores, fun _ _ => .seq (h.runs ..) (k.runs ..)⟩

theorem rewire {f a b} (h : Legal (L := L) good A B F s f) (ha : Rewire A' A a)
    (hb : Rewire B B' b) :
    Legal good A' B' F s (fun l i => a.hom ≫ₐ f l i ≫ₐ b.hom) :=
  ⟨(ha.good_iff good).mpr h.source, (hb.good_iff good).mp h.target, h.scores,
   fun _ _ => .seq (.rewire ha) (.seq (h.runs ..) (.rewire hb))⟩

end Legal

namespace Scene

open Analysis.Langlands

variable {H : Type} [Zero H] (p : Scene C H good) [Finite I] [Finite J] [Finite L]
variable {F : Format (H × ℝ) I} {G : Format (H × ℝ) J} {s : I → ℝ} {t : J → ℝ}

/-- Connection inequality in any background. Both circuits must be legal. -/
theorem token_feedback {f g}
    (h : Legal (L := L) good (A ⊗ₚ Z) (B ⊗ₚ Z) F s f) (k : Legal good A B F s g)
    (w : ∀ l i, Feedback Z.obj (f l i) (g l i)) :
    p.token A B F s g ≤ p.token (A ⊗ₚ Z) (B ⊗ₚ Z) F s f := by
  refine p.le_iff.mpr fun x => ?_
  rw [ofTrial_eq, mul_comm, mul_comm (p.token (A ⊗ₚ Z) ..),
    ← p.token_tensor x.legal k, ← p.token_tensor x.legal h]
  have a := (x.legal.tensor h).rewire (.assoc x.A A Z) (.symm (.assoc x.B B Z))
  rw [← p.token_rewire (x.legal.tensor h) (.assoc ..) (.symm (.assoc ..)),
    p.price_token a, p.price_token (x.legal.tensor k), wExtend_le]
  refine p.law.feedback a.total (x.legal.tensor k).total.runs (fun i => Feedback.finsum ?_)
  exact fun l => (w l _).tensorLeft _

theorem arrow_feedback {f g} (h : Runnable (L := L) good (A ⊗ₚ Z) (B ⊗ₚ Z) f)
    (k : Runnable good A B g) (w : ∀ l, Feedback Z.obj (f l) (g l)) :
    p.arrow A B g ≤ p.arrow (A ⊗ₚ Z) (B ⊗ₚ Z) f :=
  p.token_feedback h.legal k.legal fun l _ => w l

theorem token_seq {f g} (h : Legal (L := L) good A Z F s f) (k : Legal good Z B G t g) :
    p.token A B (F.prod G) (fun i => s i.1 + t i.2) (fun l i => f l i.1 ≫ₐ g l i.2) ≤
      p.token A Z F s f * p.token Z B G t g := by
  rw [← p.token_tensor h k, ← p.token_rewire (h.tensor k) (.refl _) (.braid Z B)]
  refine p.token_feedback ((h.tensor k).rewire (.refl _) (.braid Z B)) (h.seq k) ?_
  intro l i
  simpa only [IsoA.refl, Mor.aid_seq] using Feedback.seq (f l i.1) (g l i.2)

theorem arrow_token_seq {f g}
    (h : Runnable (L := L) good A Z f) (k : Legal good Z B F s g) :
    p.token A B F s (fun l i => f l ≫ₐ g l i) ≤ p.arrow A Z f * p.token Z B F s g :=
  le_of_eq_of_le
    (p.token_reindex (h.legal.seq k) (Equiv.uniqueProd I Unit)
      (fun _ _ _ => ⟨fun a => ⟨trivial, a⟩, And.right⟩)
      (fun _ => (zero_add _).symm) (fun _ _ => rfl))
    (p.token_seq h.legal k)

theorem token_arrow_seq {f g}
    (h : Legal (L := L) good A Z F s f) (k : Runnable good Z B g) :
    p.token A B F s (fun l i => f l i ≫ₐ g l) ≤ p.token A Z F s f * p.arrow Z B g :=
  le_of_eq_of_le
    (p.token_reindex (h.seq k.legal) (Equiv.prodUnique I Unit)
      (fun _ _ _ => ⟨fun a => ⟨a, trivial⟩, And.left⟩)
      (fun _ => (add_zero _).symm) (fun _ _ => rfl))
    (p.token_seq h k.legal)

theorem arrow_seq {f g} (h : Runnable (L := L) good A Z f) (k : Runnable good Z B g) :
    p.arrow A B (fun l => f l ≫ₐ g l) ≤ p.arrow A Z f * p.arrow Z B g :=
  p.arrow_token_seq h k.legal

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
