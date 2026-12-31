module

public import OAI.NumberTheory.Langlands.FundamentalCurve.TensorDerivative
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-! # A gauge reads the sector event up to its error -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith _root_.MeasureTheory
open scoped Ac

variable {R S : Arith} [SlopeKit S] [GroupingEval S]
    {i : TMap R S} {g : Gauge R} {ε : ℝ} {v w : S.Place}

omit [SlopeKit S] [GroupingEval S] in
private theorem itrace (w : S.Place) (Y : S.C) :
    Integrable (fun e => e.trace Y 1) w.law :=
  (Place.Eval.continuous_trace ..).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [GroupingEval S] in
private theorem treduce (v : S.Place) (Y : S.C) (e : w.Eval) :
    e.trace (v.reduce 0 1 Y) 1 ≤ e.trace Y 1 := by
  apply (e.trace_le_of_epic (v.proj_epic 0 1 Y) 1).trans
  rw [v.shift_obj, e.trace_iso (tBraid ..)]
  simpa [Bundle.rank, Place.lineBundle] using (e.trace_tensor_bundle (v.lineBundle 1) Y 1).le

public theorem Approx.sector
    (hr : ∀ A, S.rank (i.g A) = R.rank A)
    (hw : w.weight = 1)
    (hv : v.SectorOf w) (gapp : g.Approx i v 1 ε) :
    ∫ e, |e.trace (i.c g.U.quot) 1 -
      {e : w.Eval | e.Picks v}.indicator (fun _ => g.B.rank) e| ∂w.law ≤
      ε * g.B.rank := by
  let X := i.c g.U.quot
  have : IsTorsion X := image_torsion hr g
  let Y := v.reduce 0 1 X
  have ky : w.Killed 1 Y := hv.under.killed (by
    simpa [width] using v.killed_reduce 0 1 X)
  let A := {e : w.Eval | e.Picks v}
  let f := A.indicator (fun _ => g.B.rank)
  have ma : MeasurableSet A := hv.eval.clopen.isOpen.measurableSet
  have integrable : Integrable f w.law := (integrable_const _).indicator ma
  have it : (∫ e, e.trace Y 1 ∂w.law) = S.deg Y := by
    simp_rw [Place.Eval.trace_eq_len _ ky, w.integral_len ⟨_,ky⟩, Place.len, hw, div_one]
  calc
    _ ≤ ∫ e, e.trace X 1 + f e - 2 * e.trace Y 1 ∂w.law := by
      refine integral_mono ((itrace w X).sub integrable).abs
        (((itrace w X).add integrable).sub ((itrace w Y).const_mul _)) fun e => ?_
      have h₁ : e.trace Y 1 ≤ e.trace X 1 := treduce v X e
      have h₂ : e.trace Y 1 ≤ f e := by
        by_cases he : e ∈ A
        · refine h₁.trans ?_
          rw [show f e = g.B.rank by exact Set.indicator_of_mem he _]
          calc
            _ ≤ e.trace (i.c g.B.obj) 1 :=
              e.trace_le_of_epic (i.exactC.map_epic g.U.proj_epic) _
            _ = _ := by
              apply (e.trace_bundle (i.bundle g.B) 1).trans
              simpa using! hr g.B.gen
        · rw [e.trace_eq_len ky, hv.eval.len_eq_zero he (v.isLocal_reduce ..)]
          exact (Set.indicator_of_notMem he _).ge
      change |e.trace X 1 - f e| ≤ e.trace X 1 + f e - 2 * e.trace Y 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := by
      have ix : Integrable (fun e => e.trace X 1 + f e) w.law :=
        (itrace w X).add integrable
      rw [integral_sub ix ((itrace w Y).const_mul 2),
        integral_const_mul, it, integral_add (itrace w X) integrable]
      have fee : (∫ e, f e ∂w.law) = v.weight * 1 * g.B.rank := by
        unfold f
        rw [integral_indicator ma, setIntegral_const, smul_eq_mul]
        dsimp [A]
        rw [hv.eval.prob, hw, div_one, mul_one]
      rw [fee]
      have h := w.deg_reduce_le_deg 0 1 X
      rw [deg_reduce_trace, sub_zero, hw, one_mul] at h
      exact (sub_le_sub (add_le_add h (le_refl _)) (le_refl _)).trans gapp

public theorem picks_match {j : TMap R S} {v' : S.Place}
    (hi : ∀ A, S.rank (i.g A) = R.rank A)
    (hj : ∀ A, S.rank (j.g A) = R.rank A)
    (hw : w.weight = 1)
    (hv : v.SectorOf w) (hv' : v'.SectorOf w)
    (approx : ∀ ε > 0, ∃ k : Gauge R, k.Approx i v 1 ε ∧ k.Approx j v' 1 ε)
    {e : w.Eval} (hp : e.Picks v)
    {U : Set w.Eval} (hu : IsOpen U) (he : e ∈ U)
    (agree : ∀ f ∈ U, ∀ X, f.trace (i.c X) 1 = f.trace (j.c X) 1) :
    e.Picks v' := by
  by_contra hp'
  let A := {f : w.Eval | f.Picks v}
  let B := {f : w.Eval | f.Picks v'}
  have ha : IsClopen A := hv.eval.clopen
  have hb : IsClopen B := hv'.eval.clopen
  let D := U ∩ A ∩ Bᶜ
  have hd : IsOpen D := (hu.inter ha.isOpen).inter hb.isClosed.isOpen_compl
  have pos : 0 < w.law.real D := ENNReal.toReal_pos
    (hd.measure_pos w.law ⟨_,⟨he,hp⟩,hp'⟩).ne' (measure_ne_top _ _)
  obtain ⟨ε, hε, small⟩ := exists_between (half_pos pos)
  obtain ⟨k, h₁, h₂⟩ := approx ε hε
  let r (_ : w.Eval) := k.B.rank
  let a (f : w.Eval) := |f.trace (i.c k.U.quot) 1 - A.indicator r f|
  let b (f : w.Eval) := |f.trace (j.c k.U.quot) 1 - B.indicator r f|
  have ia : Integrable a w.law :=
    ((itrace w _).sub ((integrable_const _).indicator ha.isOpen.measurableSet)).abs
  have ib : Integrable b w.law :=
    ((itrace w _).sub ((integrable_const _).indicator hb.isOpen.measurableSet)).abs
  have bad : w.law.real D * k.B.rank ≤ ε * k.B.rank + ε * k.B.rank := calc
    _ = ∫ f, D.indicator r f ∂w.law := by
      unfold r
      rw [integral_indicator hd.measurableSet, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ f, a f + b f ∂w.law := by
      refine integral_mono ((integrable_const _).indicator hd.measurableSet) (ia.add ib) ?_
      intro f
      change D.indicator r f ≤ a f + b f
      by_cases hf : f ∈ D
      · unfold a b
        rw [Set.indicator_of_mem hf, Set.indicator_of_mem hf.1.2, Set.indicator_of_notMem hf.2,
          agree f hf.1.1]
        exact (le_abs_self _).trans (by
          conv_lhs => rw [← sub_zero (r f)]
          rw [abs_sub_comm (f.trace _ 1) _]
          exact abs_sub_le ..)
      · rw [Set.indicator_of_notMem hf]
        exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_add ia ib]
      exact add_le_add (h₁.sector hi hw hv) (h₂.sector hj hw hv')
  linarith [mul_lt_mul_of_pos_right small k.pos]

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
