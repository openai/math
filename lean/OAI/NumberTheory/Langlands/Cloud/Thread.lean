module

public import OAI.NumberTheory.Langlands.Cloud.CloudScalar
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Scalar slits in a cloud
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}] [A.Central]
variable {d e : {x : ℝ // 0 < x}} (h : d ≤ e)
variable {X Y : A.armor.B.N}


def thread (X : A.armor.B.N) :
    Mor (A.broaden h ((A.armor.eye d).eval X)) ((A.armor.eye e).eval X) :=
  (A.reduce_epic h X).desc ((A.scalar e ((e : ℝ) - d)).app ((A.armor.eye e).eval X))
    (by rw [A.ker_scalar h, A.ker_reduce])

theorem thread_after (X) :
    A.reduce h X ≫ₐ A.thread h X = (A.scalar e ((e : ℝ) - d)).app ((A.armor.eye e).eval X) :=
  (A.reduce_epic h X).seq_desc ..

theorem thread_monic (X) : (A.thread h X).Monic := by
  rw [Mor.monic_iff_ker, ← Mor.pull_bot, ← (A.reduce_epic h X).push_pull ((A.thread h X).pull ⊥), ← Mor.seq_pull,
    A.thread_after, Mor.pull_bot, A.ker_scalar h, ← A.ker_reduce h]
  simp

def wind (P : Sb ((A.armor.eye d).eval X)) : Sb ((A.armor.eye e).eval X) :=
  (A.thread h X).push ((A.broaden h).sub P)




theorem wind_rk (P : Sb ((A.armor.eye d).eval X)) :
    (len _).sb (A.wind h P) = (d : ℝ) / e * (len _).sb P := by
  refine ((len _).sb_push_monic (A.thread_monic h _) _).trans ?_
  refine ((len _).rk_monic ((A.broaden_exact h).map_monic P.incl_monic)).trans ?_
  change _ = _ * len _ P.obj
  rw [← A.broaden_len h, ← mul_assoc, div_mul_div_cancel₀ e.property.ne',
    div_self d.property.ne', one_mul]

theorem wind_range (f : Mor X Y) :
    ((A.scalar e ((e : ℝ) - d)).app ((A.armor.eye e).eval Y)).push ((A.armor.eye e).eval.map f).range =
      A.wind h ((A.armor.eye d).eval.map f).range := by
  rw [← A.thread_after h, Mor.seq_push, ← Mor.range_seq]
  erw [A.reduce_natural h (A.armor.B.F.map f), (A.reduce_epic h _).range_seq,
       ← (A.broaden_exact h).sub_range]
  rfl


theorem wind_top (X) :
    ((A.scalar e ((e : ℝ) - d)).app ((A.armor.eye e).eval X)).push ⊤ =
      A.wind h ⊤ := by
  simpa using A.wind_range h (aid X)

end OAI.NumberTheory.Langlands.Cloud
