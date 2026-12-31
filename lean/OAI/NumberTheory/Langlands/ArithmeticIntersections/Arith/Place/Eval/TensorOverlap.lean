module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Record
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.RankHomLimit
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.Sb.SbPair

/-!
# Tensoring the overlap reading

On rational cuts by tensor saturation, then continuity.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

/-- Tensor-cylinder form of overlap. -/
lemma Place.Eval.overlap_tensor_top [IsDense R] [TraceKit R]
    [RankQuotients.{0}] [EvalRank]
    {v : R.Place} (e : v.Eval) {s : Specialization v} [s.Good] (hs : s.Rat)
    (d : ℝ) (A V : R.Bundle) (X Y : A.Cut) :
    e.overlap s d (A.tensor V) (X.tensor ⊤) (Y.tensor ⊤) =
      V.rank * e.overlap s d A X Y := by
  let τ (X : A.Cut) : (A.tensor V).Cut := X.tensor ⊤
  have ct : Continuous τ := by
    simp only [τ, Sb.tensor_top]
    exact ((Sb.pair A.gen V.gen).leftHom' (R.rank_nonneg _)).continuous
  let f (p : A.Cut × A.Cut) := e.overlap s d (A.tensor V) (τ p.1) (τ p.2)
  let g (p : A.Cut × A.Cut) := V.rank * e.overlap s d A p.1 p.2
  suffices (X, Y) ∈ {p | f p = g p} from this
  have cf : Continuous f := (e.continuous_overlap ..).comp
    ((ct.comp continuous_fst).prodMk (ct.comp continuous_snd))
  have cg : Continuous g := continuous_const.mul (e.continuous_overlap ..)
  refine closure_minimal ?_ (isClosed_eq cf cg) ((A.dense.prod A.dense) (X, Y))
  rintro ⟨x, y⟩ ⟨hx : A.Rational x, hy : A.Rational y⟩
  let Q := A.sat x ⊔ A.sat y
  have h : OverlapRecord A x y Q.quot := ⟨hx, hy, ⟨IsoA.refl _⟩⟩
  have h' : OverlapRecord (A.tensor V) (τ x) (τ y) (V.obj ⊗ₒ Q.quot) := by
    refine ⟨hx.tensor V.rational_top, hy.tensor V.rational_top, ?_⟩
    unfold τ
    rw [hx.sat_tensor V.rational_top, hy.sat_tensor V.rational_top,
      Bundle.sat_top, Sb.tensor_top, Sb.tensor_top]
    have r := (R.exact_right V.obj).rightExact
    rw [← r.sub_sup]
    exact ⟨(tBraid ..).trans (r.quotComp_isIso Q).iso.symm⟩
  simp only [Set.mem_ofPred_eq, f, g]
  rw [← h'.trace e hs, ← h.trace e hs, e.trace_tensor_bundle]
