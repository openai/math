module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Rift.Parse

/-!
# Whorl: generators for a vertical differentiation relation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

namespace Rift

/-- Integral series fixed by specified symmetries. -/
def rim (J : Set (Gp p)) : Subring (Rift p) where
  carrier := {x | ‖x‖ ≤ 1 ∧ ∀ g ∈ J, g • x = x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' hx hy := ⟨(IsUltrametricDist.norm_add_le_max ..).trans (max_le hx.1 hy.1), by
    intro g hg; rw [smul_add,hx.2 _ hg,hy.2 _ hg]⟩
  neg_mem' hx := ⟨(norm_neg _).trans_le hx.1, by intro g hg; rw [smul_neg,hx.2 _ hg]⟩
  mul_mem' hx hy := ⟨(norm_mul ..).trans_le
    ((mul_le_of_le_one_left (norm_nonneg _) hx.1).trans hy.1), by
    intro g hg; rw [smul_mul',hx.2 _ hg,hy.2 _ hg]⟩

variable {J : Set (Gp p)}

def calm (p : Nat.Primes) : Subring (Rift p) := rim Set.univ

lemma X_rim : X ∈ rim J := ⟨norm_X.le,fun _ _ => smul_X _⟩

lemma calm_le : calm p ≤ rim J :=
  fun _ hx => ⟨hx.1, fun _ _ => hx.2 _ trivial⟩

lemma rim_pull {a : Rift p} (ha : a ∈ rim J) {L : ℕ} (h : 0 < L) :
    pull h a ∈ rim J := ⟨(norm_pull ..).trans_le ha.1,fun _ hg => by rw [← pull_smul, ha.2 _ hg]⟩

lemma rim_cancel {a b : Rift p} (ha : a ∈ rim J) (hna : ‖a‖ = 1)
    (h : b*a ∈ rim J) : b ∈ rim J := by
  refine ⟨by simpa [norm_mul,hna] using h.1, ?_⟩
  intro g hg
  apply mul_right_cancel₀ (show a ≠ 0 from norm_ne_zero_iff.mp (hna ▸ one_ne_zero))
  simpa only [smul_mul',ha.2 _ hg] using h.2 _ hg

end Rift

open Rift

/-- Certificate saying that `d` is a valid logarithmic-variable
derivative of `a` at precision dividing `L`, with vertical parameter `x`.
Thus the derivative in this sense of x is x itself. -/
inductive Whorl (L : ℕ) (x : Rift p) : Rift p → Rift p → Prop where
  | pulse : Whorl L x x x
  | quiet (hL : 0 < L) {a b} (ha : a ∈ calm p) (hb : b ∈ calm p) :
      Whorl L x (pull hL a) (L * pull hL b)
  | add {a b d e} : Whorl L x a d → Whorl L x b e → Whorl L x (a+b) (d+e)
  | mul {a b d e} : Whorl L x a d → Whorl L x b e → Whorl L x (a*b) (d*b + a*e)
  | cancel {a b d e} : Whorl L x b e → ‖b‖ = 1 → Whorl L x (a*b) (d*b + a*e) → Whorl L x a d

namespace Whorl

variable {L : ℕ} {x a b d e : Rift p}

lemma mem {J : Set (Gp p)} (hx : x ∈ rim J) (h : Whorl L x a d) :
    a ∈ rim J ∧ d ∈ rim J := by
  induction h with
  | pulse => exact ⟨hx,hx⟩
  | quiet hL ha hb =>
    exact ⟨rim_pull (calm_le ha) _,mul_mem (natCast_mem ..) (rim_pull (calm_le hb) _)⟩
  | add _ _ i j => exact ⟨add_mem i.1 j.1,add_mem i.2 j.2⟩
  | mul _ _ i j => exact ⟨mul_mem i.1 j.1, add_mem (mul_mem i.2 j.1) (mul_mem i.1 j.2)⟩
  | cancel _ hn _ i j =>
    have u := rim_cancel i.1 hn j.1
    exact ⟨u,rim_cancel i.1 hn (by simpa using sub_mem j.2 (mul_mem u i.2))⟩

lemma bounds (h : Whorl L x a d) (hx : ‖x‖ ≤ 1) : ‖a‖ ≤ 1 ∧ ‖d‖ ≤ 1 := by
  have f := h.mem (J := ∅) ⟨hx,by simp⟩
  exact ⟨f.1.1,f.2.1⟩

lemma dlog_bound (h : Whorl L x a (a*d)) (hx : ‖x‖ ≤ 1) (ha : ‖a‖ = 1) : ‖d‖ ≤ 1 := by
  simpa [norm_mul,ha] using (h.bounds hx).2

end Whorl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
