module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw

/-!
# Uniform ratio of durations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

variable {I J : Type}

/-- Positive durations in a uniform ratio at most one. -/
structure WidthRatio (d e : I → Multiplier) (r : ℝ) : Prop where
  pos : 0 < r
  le_one : r ≤ 1
  eq (i : I) : (d i).val = r * (e i).val

namespace WidthRatio

variable {d e : I → Multiplier} {r : ℝ} (h : WidthRatio d e r)
include h

lemma le : d ≤ e := fun i =>
  (h.eq i).le.trans (mul_le_of_le_one_left (e i).2.le h.le_one)

lemma div (i : I) : (d i).val / (e i).val = r :=
  (div_eq_iff (e i).2.ne').2 (h.eq i)

lemma comp (f : J → I) : WidthRatio (d ∘ f) (e ∘ f) r :=
  ⟨h.pos,h.le_one,fun j => h.eq (f j)⟩

omit h in
lemma const {a b : Multiplier} (h : a ≤ b) :
    WidthRatio (fun _ : I => a) (fun _ => b) (a.val / b.val) :=
  ⟨div_pos a.2 b.2,(div_le_one b.2).2 h,fun _ => (div_mul_cancel₀ _ b.2.ne').symm⟩

end WidthRatio

end OAI.NumberTheory.Langlands.ArithmeticShtukas
