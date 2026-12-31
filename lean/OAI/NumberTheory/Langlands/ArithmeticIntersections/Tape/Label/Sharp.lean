module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Track.StackProof

/-!
# Sharp lag in the stack calculation

Amplification towards the local `transfer:row` lemma. We descend the
overlap term in the inductive step of `StackProof`: at an arbitrarily
long duration, the overlap of the head with the tail is contained in
a short prefix, and hence already lives at a specific finite duration,
using that the tail itself has already entered its affine regime.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open RowGeometry
open Arith Profile Set
open scoped Ac

variable {p : Nat.Primes}

namespace Stride

/-- Pay the pitch times all remaining thickness when there is a head;
we need not even pay for the final column. Use with all pitches in
units of the initial tile's `H`. -/
def delay (s : Stride p) (a : Ages) : ℕ → ℝ
  | 0 => 0
  | N+1 => (if a.col 0 = 0 then 0 else a.total (N+1)) + s.ratio * s.delay a.tail N

lemma delay_nn (s : Stride p) (a : Ages) (N : ℕ) : 0 ≤ s.delay a N := by
  induction N generalizing a with
  | zero => exact le_refl _
  | succ N ih =>
    rw [delay]
    exact add_nonneg (ite_nonneg le_rfl (a.total_nn _)) (mul_nonneg s.ratio_pos.le (ih _))

end Stride

namespace Track

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G} {e : P.Eval p}
variable [LengthComplete R.G] [EvalRank] (r : Track l h e)

variable (s : Stride p) (U : Tile G L) (a : Ages) (N : ℕ)

/-- In affine regime at sharp lag. -/
def OnTime : Prop :=
  ∀ d, U.H p * s.delay a N ≤ d →
    rk (r.block s U a N d) = (r.tile U).rate * a.total N * d -
      t.mult * s.cost a N * U.load p

variable {r s U a N}

lemma OnTime.front (ok : OnTime r s U a N)
    {w d D : ℝ} (w0 : 0 ≤ w) (long : w + U.H p * s.delay a N ≤ d) (longer : d ≤ D) :
    front w (r.block s U a N D) = front w (r.block s U a N d) := by
  have wd := (le_add_of_nonneg_right
    (mul_nonneg U.Hpos.le (s.delay_nn a N))).trans long
  symm
  refine eq_of_le_of_rk_ge (front_mono w0 le_rfl (r.panel_duration (w0.trans wd) longer _)) ?_
  have skip : ∀ z, w ≤ z → skip w (r.block s U a N z) = r.block s U a N (z-w) :=
    fun z wz => r.skip_panel w0 wz _
  rw [rk_front w0,rk_front w0,skip _ wd,skip _ (wd.trans longer),
      ok _ (by linarith), ok _ (by linarith), ok _ (by linarith), ok _ (by linarith)]
  exact le_of_eq (by ring)

variable [HaveTapeDepth]

lemma onTime_step
    (ok : OnTime r s (U.forward s (h e)) a.tail N) : OnTime r s U a (N+1) := by
  intro d long
  have d0 := (mul_nonneg U.Hpos.le (s.delay_nn _ _)).trans long
  let V := U.forward s (h e)
  have earlier : V.H p * s.delay a.tail N ≤ d := by
    rw [U.H_forward,mul_assoc]
    rw [Stride.delay,mul_add] at long
    exact (le_add_of_nonneg_left
      (mul_nonneg U.Hpos.le (ite_nonneg le_rfl (a.total_nn _)))).trans long
  suffices overlap :
      rk ((r.tile U).rect (a.col 0) d ⊓ r.block s V a.tail N d) =
        t.mult * a.col 0 * a.tail.total N * U.load p by
    have sum := rk_sup_add_rk_inf ((r.tile U).rect (a.col 0) d)
      (r.block s (U.forward s (h e)) a.tail N d)
    rw [overlap,(r.tile U).rank (a.nn _) d0,
        ok d earlier,U.load_forward,← (r.forward_share U s).rate] at sum
    rw [block_succ,Ages.total,Stride.cost]
    linarith
  by_cases zero : a.col 0 = 0
  · rw [zero,(r.tile U).age_zero d0,bot_inf_eq,Flow.rk_bot,mul_zero,zero_mul,zero_mul]
  let w := U.H p * a.total (N+1)
  have w0 : 0 ≤ w := mul_nonneg U.Hpos.le (a.total_nn _)
  have spare : w + V.H p * s.delay a.tail N ≤ d := by
    rw [Stride.delay,ite_eq_right zero,mul_add] at long
    rw [U.H_forward,mul_assoc (U.H p) s.ratio]
    exact long
  have wd : w ≤ d := (le_add_of_nonneg_right
    (mul_nonneg V.Hpos.le (s.delay_nn _ _))).trans spare
  obtain ⟨D,dD,big⟩ := exists_ge_ge d
    (w + U.H p * s.ratio * s.span N * a.tail.total N)
  obtain ⟨rank,_,contained⟩ := (r.paid s N).exact_overlap U (a.nn 0) a.tail (d0.trans dD) big
  refine (congrArg rk ?_).trans rank
  refine le_antisymm (inf_le_inf ((r.tile U).mono (a.nn _) d0 le_rfl dD)
    (r.panel_duration d0 dD _)) ?_
  have killed := killed_of_le w0 contained
    ((r.tile U).killed_cap U.Hpos _ (a.total_nn (N+1)))
  refine le_inf ?_ ?_
  · rw [← (r.tile U).front_short (a.nn _) d0 dD]
    exact le_front d0 inf_le_left (killed_mono w0 wd killed)
  · refine le_trans ?_ (front_le w0 _)
    rw [← ok.front w0 spare dD]
    exact le_front w0 inf_le_right killed

theorem onTime : OnTime r s U a N := by
  induction N generalizing U a with
  | zero =>
    intro d long
    rw [Stride.delay,mul_zero] at long
    rw [Stride.cost,mul_zero,zero_mul,sub_zero]
    exact (r.tile U).rank (a.nn 0) long
  | succ N ih => exact onTime_step ih

end Track

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
