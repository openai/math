module

public import OAI.NumberTheory.Langlands.Subrank.Corridor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# Evaluation gap operations and specialization
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} {v : R.Place} (e : v.Eval)

section
variable {X Y : R.C} (hx : v.IsLocal X) (hy : v.IsLocal Y)

include hx hy

theorem gap_corridor (f : Mor X Y) (u w : Sb X) (a b : Sb Y) :
    e.gap (u ⊓ f.pull b) (w ⊔ f.pull a) =
      e.gap (f.push u ⊓ b) (f.push w ⊔ a) := by
  rw [← Mor.pull_sup_push, ← e.gap_gc hx hy, Mor.push_inf_pull]

theorem corridor (f : Mor X Y) (u w : Sb X) (a b : Sb Y) :
    (e.subrank hx).corridor u w (f.pull a) (f.pull b) =
      (e.subrank hy).corridor (f.push u) (f.push w) a b :=
  congrArg₂ (· + ·) (e.gap_corridor hx hy f u w a b) (e.gap_corridor hx hy f w u a b)

theorem gap_epic {f : Mor X Y} (hf : f.Epic) (a b : Sb Y) :
    e.gap (f.pull a) (f.pull b) = e.gap a b := by
  rw [← e.gap_gc hx hy,hf.push_pull]

theorem sub_epic {f : Mor X Y} (hf : f.Epic) (a b : Sb Y) :
    e.subrank hx (f.pull a) - e.subrank hx (f.pull b) =
      e.subrank hy a - e.subrank hy b := by
  simp only [Subrank.sub_eq_gap_sub,e.subrank_gap,e.gap_epic hx hy hf]

theorem gap_monic {f : Mor X Y} (hf : f.Monic) (a b : Sb X) :
    e.gap (f.push a) (f.push b) = e.gap a b := by
  rw [e.gap_gc hx hy,hf.pull_push]

theorem dx_monic {f : Mor X Y} (hf : f.Monic) (a b : Sb X) :
    e.dx (f.push a) (f.push b) = e.dx a b :=
  congrArg₂ _ (e.gap_monic hx hy hf a b) (e.gap_monic hx hy hf b a)

end

variable [EvalRank] (s : Specialization v) [s.Good]
variable (x y : ℝ) (A : R.Bundle)
local notation "sp₀" => s.sp x y A

theorem gap_reduce_le (X Y) :
    e.gap (sp₀ X) (sp₀ Y) ≤ width x y * Langlands.gap X Y :=
  (Ranked.subrank _).gap_map_le (e.subrank (v.isLocal_reduce x y A.obj)) sp₀
    (s.sp_mono x y A) _ (by
      intro a b _
      rw [e.subrank_apply,e.subrank_apply,e.len_sp,e.len_sp,mul_sub]
      exact le_rfl) X Y

theorem dx_reduce_le (X Y) :
    e.dx (sp₀ X) (sp₀ Y) ≤ width x y * dist X Y := by
  rw [dist_eq_rdist, rdist, mul_add]
  exact add_le_add (e.gap_reduce_le ..) (e.gap_reduce_le ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
