module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps

/-!
# Passive bound calculus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L M : Type}

variable [Finite L] [Finite M]
variable {c : LocalScene p N} {K J : Kit c.s p N L}
variable {P : Probe c.D.data L} {d d' t : ℝ}
variable {x y : Probe c.D.data L}

lemma through_one : Through c P K 1 0 := by
  intro M _ g H hg hs T ht
  simp

namespace Through

lemma apply (h : Through c P K x d) (hk : K.Good) {T} (ht : T.Legal K.osc) :
    total c P K T * x ≤ (total c P K T).shift d := by
  simpa using h id hk (by simp) ht

lemma extend (h : Through c P K x d) (hK : K.Sub J) :
    Through c P J x d := by
  intro M _ g H hg hs T ht
  exact h g hg ((hK.pull _).trans hs) ht

lemma mono (h : Through c P K x d) (hy : y ≤ x) (hd : d ≤ d') :
    Through c P K y d' := by
  intro M _ g H hg hs T ht
  exact (mul_le_mul_right (Probe.pull_mono _ hy) _).trans
    ((h g hg hs ht).trans (Probe.shift_mono le_rfl (by exact_mod_cast hd)))

lemma shift (h : Through c P K x d) (e : ℝ) :
    Through c P K (x.shift e) (d + e) := by
  intro M _ g H hg hs T ht
  rw [Probe.pull_shift,Probe.mul_shift,EReal.coe_add,← Probe.shift_shift]
  exact Probe.shift_mono (h g hg hs ht) le_rfl

lemma mul (h : Through c P K x d) (k : Through c P K y d') :
    Through c P K (x*y) (d+d') := by
  intro M _ g H hg hs T ht
  rw [Probe.pull_mul, ← mul_assoc]
  refine (mul_le_mul_left (h g hg hs ht) _).trans ?_
  rw [Probe.shift_mul,add_comm,EReal.coe_add,← Probe.shift_shift]
  exact Probe.shift_mono (k g hg hs ht) le_rfl

lemma pull (h : Through c P K x d) (f : M → L) :
    Through c (P.pull f) (K.pull f) (x.pull f) d := by
  intro _ _ g H hg hs T ht
  rw [← Kit.pull_comp] at hs
  rw [← Probe.pull_comp, ← Probe.pull_comp]
  exact h _ hg hs ht

variable [Process] [Helpers]

lemma rename (h : Through c P K x d) (e : Equiv.Perm Var) :
    Through c P (K.rename e) x d := by
  intro M _ g H hg hs T ht
  rw [← total_rename hg ht e.symm]
  have s := hs.rename e.symm
  rw [Kit.pull_rename,Kit.rename_symm] at s
  exact h g (hg.rename _) s (ht.rename hg.toValid _)

lemma vert (h : Through c P K x d) (e : ℝ) :
    Through c (c.D.vert e P) (K.shift e) (c.D.vert e x) d := by
  intro M _ g H hg hs T ht
  apply (c.D.vert_le_vert (-e)).mp
  rw [Scene.vert_mul,Scene.vert_shift,← total_vertical hg ht]
  simp only [Scene.vert_pull,Scene.vert_vert,add_neg_cancel,Scene.vert_zero]
  have s := hs.shift (-e)
  rw [Kit.pull_shift,← Kit.shift_add,add_neg_cancel,Kit.shift_zero] at s
  exact h g (hg.shift _) s (ht.vertical _)

end Through

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
