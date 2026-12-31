module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Exchange identities across an arrow
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
variable {R : Arith}

variable (R) in
theorem deg_exchange {S T : R.C} (f : Mor S T) (U : Sb S) (V : Sb T) :
    R.deg (f.push U ⊔ V).obj + R.deg (U ⊓ f.pull V).obj =
    R.deg U.obj + R.deg V.obj := by
  have h := R.deg_pull_of_epic V.proj_epic ((f ≫ₐ V.proj).push U)
  rw [R.deg_push, Mor.ker_seq, Mor.seq_push, Mor.pull_push, Sb.ker_proj] at h
  rw [h, add_assoc, sub_add_cancel, add_comm]

variable (R) in
theorem rank_exchange {S T : R.G} (f : Mor S T) (U : Sb S) (V : Sb T) :
    R.rank (f.push U ⊔ V).obj + R.rank (U ⊓ f.pull V).obj =
    R.rank U.obj + R.rank V.obj := by
  let l := len R.G
  change l.sb (f.push U ⊔ V) + l.sb (U ⊓ f.pull V) = l.sb U + l.sb V
  have h := l.sb_pull V.proj (V.proj.push (f.push U))
  rw [Mor.pull_push, V.proj_epic.range, inf_top_eq, ← Mor.seq_push, Sb.ker_proj] at h
  have h' := l.sb_push_add (f ≫ₐ V.proj) U
  rw [Mor.ker_seq, Sb.ker_proj] at h'
  rw [h, add_right_comm, h']

theorem Bundle.Integral.exchange {A B : R.Bundle} {f : Mor A.gen B.gen}
    (hf : A.Integral B f) (X : A.Cut) (Y : B.Cut) :
    A.d X + B.d Y ≤ B.d (f.push X ⊔ Y) + A.d (X ⊓ f.pull Y) := by
  obtain ⟨f,rfl⟩ := hf
  refine A.d_add_le fun U h => ?_
  rw [add_comm]
  refine B.d_add_le fun V k => ?_
  rw [add_comm, ← EReal.coe_add, ← R.deg_exchange f, EReal.coe_add, ← h, ← k,
    ← Bundle.fiber_push, ← Bundle.fiber_sup, ← Bundle.fiber_pull, ← Bundle.fiber_inf]
  exact add_le_add (B.deg_le_d_fiber _) (A.deg_le_d_fiber _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
