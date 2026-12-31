module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Arrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic

/-!
# Port fusion for token and arrow probes

Unifying all input ports into a single port (when at the same time and
color) does not affect a token, and similarly for output ports.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac NNReal
open Tensor (Format)
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type} [Zero H]
variable (p : Scene C H good) {A B : Ports C} {L I : Type}
variable {t : ℝ} {c : ℝ≥0}

include p

namespace Runnable

variable {f : L → Mor A.obj B.obj}

lemma fuse_input (h : Runnable good A B f) (ha : A.At t c) :
    Runnable good (.leaf A.obj t c) B f := by
  have r : Runs (.leaf A.obj t c) A (aid _) :=
    .forward fun _ i => (ha i).1.ge
  exact ⟨fun _ => p.law.good_obj h.source, h.target,
    fun l => by simpa using r.seq (h.runs l)⟩

lemma fuse_output (h : Runnable good A B f) (hb : B.At t c) :
    Runnable good A (.leaf B.obj t c) f := by
  have r : Runs B (.leaf B.obj t c) (aid _) :=
    .forward fun i _ => (hb i).1.le
  exact ⟨h.source, fun _ => p.law.good_obj h.target,
    fun l => by simpa using (h.runs l).seq r⟩

end Runnable

variable {F : Format (H × ℝ) I} {s : I → ℝ} {f : L → I → Mor A.obj B.obj}

namespace Legal

omit p [Zero H] in
lemma runnable_prod (h : Legal good A B F s f) : Runnable good A B (Function.uncurry f) :=
  ⟨h.source, h.target, fun _ => h.runs ..⟩

lemma fuse_input (h : Legal good A B F s f) (ha : A.At t c) :
    Legal good (.leaf A.obj t c) B F s f :=
  let k := h.runnable_prod.fuse_input p ha
  ⟨k.source, k.target, h.scores, fun l i => k.runs (l,i)⟩

lemma fuse_output (h : Legal good A B F s f) (hb : B.At t c) :
    Legal good A (.leaf B.obj t c) F s f :=
  let k := h.runnable_prod.fuse_output p hb
  ⟨k.source, k.target, h.scores, fun l i => k.runs (l,i)⟩

end Legal

namespace Scene

open Analysis.Langlands

variable [Finite I] [Finite L]

private theorem price_bg_token (x : Trial H good L) (h : Legal good A B F s f) :
    (p.ofTrial x * p.token A B F s f).price =
      wExtend (p.val (x.A ⊗ₚ A) (x.B ⊗ₚ B) (x.F.prod F)
        (fun i => x.s i.1 + s i.2) (fun i => ∑ᶠ l, x.f l i.1 ⊗ₐ f l i.2)) := by
  rw [p.token_eq h, ← ofTrial_mul]
  exact p.price_ofTrial _

lemma token_fuse_input (h : Legal good A B F s f) (ha : A.At t c) :
    p.token (.leaf A.obj t c) B F s f = p.token A B F s f := by
  refine p.probe_ext fun x => ?_
  rw [mul_comm, mul_comm (p.token A ..), price_bg_token _ x (h.fuse_input p ha),
    price_bg_token _ x h]
  exact congrArg wExtend (p.law.fuse_input (x.legal.tensor h).total ha)

lemma arrow_fuse_input {g : L → Mor A.obj B.obj}
    (h : Runnable good A B g) (ha : A.At t c) :
    p.arrow (.leaf A.obj t c) B g = p.arrow A B g :=
  p.token_fuse_input h.legal ha

lemma token_fuse_output (h : Legal good A B F s f) (hb : B.At t c) :
    p.token A (.leaf B.obj t c) F s f = p.token A B F s f := by
  refine p.probe_ext fun x => ?_
  rw [mul_comm, mul_comm (p.token A ..), price_bg_token _ x (h.fuse_output p hb),
    price_bg_token _ x h]
  exact congrArg wExtend (p.law.fuse_output (x.legal.tensor h).total hb)

lemma arrow_fuse_output {g : L → Mor A.obj B.obj}
    (h : Runnable good A B g) (hb : B.At t c) :
    p.arrow A (.leaf B.obj t c) g = p.arrow A B g :=
  p.token_fuse_output h.legal hb

lemma arrow_fuse {s : ℝ} {d : ℝ≥0} {g : L → Mor A.obj B.obj}
    (h : Runnable good A B g) (ha : A.At s d) (hb : B.At t c) :
    p.arrow (.leaf A.obj s d) (.leaf B.obj t c) g = p.arrow A B g :=
  (p.arrow_fuse_input (h.fuse_output p hb) ha).trans (p.arrow_fuse_output h hb)

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
