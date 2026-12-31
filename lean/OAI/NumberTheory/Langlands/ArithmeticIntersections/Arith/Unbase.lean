module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichSlice
public import OAI.NumberTheory.Langlands.Law.Port
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-! # Ports descend from the based subsystem -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Law
open scoped Ac

variable {R : Arith} [NeutralTensor R] {ι : Type}

@[expose] public def liftPort (q : Fmt R.N ι) : Fmt R.based.N ι :=
  ⟨toBasedN q.src, toBasedN q.tgt, q.arr⟩

private def down (X : R.based.N) : R.N :=
  ⟨R.unbase.bundle (R.based.ofN X), (unbase_slice.neutral _).mpr (R.based.neutral_ofN X)⟩

private def lower (p : Fmt R.based.N ι) : Fmt R.N ι :=
  ⟨down p.src,down p.tgt,p.arr⟩

variable [Fintype ι]

private theorem test_lower (p : Fmt R.based.N ι) (q : Fmt R.N ι) :
    (port (lower p) (AF.id R.N)).2.2 q =
    (port p (AF.id R.based.N)).2.2 (liftPort q) := by
  have a : (len R.G).precomp (R.exact_nObj.seq R.exact) = len R.N := by
    ext X
    exact R.rank_iso ((R.ofN X).iso)
  have b : (len R.G).precomp ((R.based.exact_nObj.seq R.based.exact).seq
      R.basedG.incl_exact) = len R.based.N := by
    ext X
    exact R.based.rank_iso (R.based.ofN X).iso
  unfold port
  dsimp only
  rw [← a,← b,Length.precomp_rk,Length.precomp_rk]
  rfl

public theorem lower_port {x y : ℝ} {f : Fmt R.based.N ι → ℝ}
    (h : AdmissiblePort R.based.N x y f) :
    AdmissiblePort R.N x y (fun q => f (liftPort q)) := by
  have c : Continuous fun z : ℝ × ℝ × (Fmt R.based.N ι → ℝ) =>
      (z.1,z.2.1,fun q => z.2.2 (liftPort q)) := by fun_prop
  refine Set.MapsTo.closure ?_ c h
  rintro _ ⟨p,rfl⟩
  exact ⟨lower p, Prod.ext rfl (Prod.ext rfl (funext (test_lower p)))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
