module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HodgePeriod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PolarisSail

/-!
# Specialization of the Hodge chart theorem
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.CRImpl

open _root_.CategoryTheory CategoryTheory Log Common Module
variable {C : Context} (P : Pool C)
  {Y : GS ℚ} [Y.IsSplitSemiAV]
  {a : Shape} (M : OneMotive Y a)

lemma projJ_period (l : Dual ℚ Y.Lie) :
    (P.projJ M.primary).real ≫ (P.incJ M.primary).real ≫ P.period M l =
      P.period M l := by
  refine P.arch_through M.primary (r := fun i => Y.lieDualOver ℂ l (M.perCol i)) ?_
  rw [Primary.motive_in C M]
  exact Bead.period_vanishes M _

lemma period_span {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ Y.Lie) :
    ∑ i, ((P.incJ M.primary).real ≫ P.period M (b.coord i)) ≫
      (P.liftCol M (b i) ≫ (P.projJ M.primary).real) = 𝟙 _ := by
  let u : Matrix M.shape ι ℂ := Matrix.of fun i j =>
    (M.per_surjective (Y.lieExtend ℂ (b j))).choose i
  have hu (j) : M.per (u.col j) = (Y.lieBasisOver ℂ b) j := by
    rw [GS.lieBasisOver_apply]
    exact (M.per_surjective _).choose_spec
  have c : M.primary.ArchChart M.primary.obj.archFil (M.perMatrix b) u := by
    constructor
    · intro x
      rw [Primary.motive_in C, LinearMap.mem_ker, OneMotive.perMatrix_ker]
      rfl
    · ext i j
      rw [M.perMatrix_mul_apply, hu]
      simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  simp only [period_coord]
  exact P.arch_total M.primary c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.CRImpl
