module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.CutFam.Invariant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.StructureAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.OnCuts

/-!
## Rate of cost on invariant cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

variable {B C : Box L} {c d : t.CutFam B}

namespace CutFam

lemma Rational.d_eq (rc : c.Rational) (w) :
    (t.S B w).d (c w) = (c.deg w : EReal) := by
  rw [deg, (rc w).d_eq]
  rfl

@[simp] lemma deg_bot (w) : deg (⊥ : t.CutFam B) w = 0 := by simp [deg]

@[simp] lemma deg_top (w) : deg (⊤ : t.CutFam B) w = (t.S B w).deg := by simp [deg]

@[simp] lemma rate_bot : rate (⊥ : t.CutFam B) = 0 := by simp [rate]

end CutFam

namespace Valid

open CutFam

variable (ht : t.Valid)
include ht

lemma rate_top (B) : rate (⊤ : t.CutFam B) = t.mult * B.moment := by
  simpa [rate] using (ht.runsAt_deg B).diff 0 1

lemma runs (hc : c.Invariant) (rc : c.Rational) : RunsAt c.deg (-c.rate) := by
  let p : Nat.Primes := default
  obtain ⟨q,ne⟩ := exists_ne p
  let sub w := (rc w).subbundle
  let r (l) (u w) : Mor (sub w).obj (sub u).obj :=
    (rc w).subLift (rc u) (t.radS l B u w)
  have sharp (l u w) (h : u ≤ w) : (P.place l).Sharp (r l u w) :=
    ((rc w).tailLE_sub (rc u) _ (ht.sharp l B h).generic (hc.pull ht.toLaws l h)).sharp
      (ht.sharp l B h)
  have sq (a b d) (h : a ≤ b) (hd : 0 ≤ d) :
      r p b (b+d) ≫ₐ r q a b = r q (a+d) (b+d) ≫ₐ r p a (a+d) := by
    have e := ht.radS_comm q p B h (le_add_of_nonneg_right hd)
      (show b - a = b + d - (a + d) by ring)
    have le (l) {u w} (h : u ≤ w) := (hc.pull ht.toLaws l h).ge
    unfold r
    rw [← Bundle.Rational.subLift_seq _ _ _ (le _ (le_add_of_nonneg_right hd)) (le _ h),
      ← Bundle.Rational.subLift_seq _ _ _ (le _ (add_le_add_left h _)) (le _ (le_add_of_nonneg_right hd)), e]
  intro w
  have v := Place.runsAt_deg_rev (ht.coprime ne) (fun w => (sub w).obj)
    (r p) (r q) (sharp p) (sharp q) sq w
  have e (u) : R.deg (sub u).obj = c.deg u := (rc u).deg_sub
  simp only [e] at v
  rw [rate]
  linarith only [v]

lemma rate_extend (hc : c.Invariant) (rc : c.Rational) (h : B ≤ C) :
    (c.extend C).rate = c.rate := by
  refine (neg_inj.mp ((ht.runs hc rc).rate_eq
    (ht.runs (hc.extend ht.toLaws h) (rc.extend C)) ?_)).symm
  exact fun w => (rc w).deg_sub_le (rc.extend C w) (ht.resG_monic h w) rfl

/-- Modularity. The supermodular inequality on all widths forces equality of slopes. -/
lemma rate_sup_add_rate_inf (hc : c.Invariant) (rc : c.Rational)
    (hd : d.Invariant) (rd : d.Rational) :
    rate (c ⊔ d) + rate (c ⊓ d) = c.rate + d.rate := by
  apply neg_inj.mp
  rw [neg_add, neg_add]
  refine (((ht.runs hc rc).add (ht.runs hd rd)).rate_eq
    ((ht.runs (hc.sup hd) (rc.sup rd)).add
     (ht.runs (hc.inf ht.toLaws hd) (rc.inf rd))) ?_).symm
  intro w
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, ← rc.d_eq, ← rd.d_eq,
    ← (rc.sup rd).d_eq, ← (rc.inf rd).d_eq]
  exact Bundle.d_add_d_le ..

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
