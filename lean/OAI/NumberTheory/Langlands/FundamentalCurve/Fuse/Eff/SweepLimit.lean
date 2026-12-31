module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Eff.Sweep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalCorridor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic

/-!
# Crossing efficiency via backward sweep
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p q : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {t : Tape P L} (ht : t.Valid)
include ht

namespace Eff

variable {j : ℤ} {a b c d : ℝ}
variable (hp : p ∈ t.uses) (h : Cross p j X Y a b) (e : (P.place p).Eval)
include hp h

local notation:max "g" u:arg v:arg => t.radSG p X u v
local notation:max "W" u:arg v:arg => t.radSR p p X u v c b
local notation:max "N" u:arg => t.crossed p X Y u a b
local notation:max "s" => P.spec p
local notation:max "V₀" => P.place p
local notation:max "L₀" => Place.isLocal_reduce (P.place p) _ _ _


variable [Ambient R] [HaveTapeDepth]
variable {z : ℝ} (hz : 0 ≤ z) (hl : b-a ≤ Y.lowerDepth p z)
variable {U V} (hU : t.Fixed X u U) (hV : t.Fixed X u V)
include hz hl hU hV

private lemma iter (hd : X.upperDepth p (w-u) ≤ d)
    (hc : c+d = a) (n : ℕ) {v : ℝ} (hu : u ≤ v) (hw : w = v + n*z) :
    let M := P.sp p c b (t.S X w) ((g u w).push U)
    let H := P.sp p c b (t.S X w) ((g u w).push V)
    n * e.gap (N u U) (N u V) ≤ e.gap M ((W v w).range ⊔ H) := by
  intro M H
  induction n generalizing v with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact e.gap_nonneg L₀ ..
  | succ n ih =>
    let r := v + z
    have hr : v ≤ r := le_add_of_nonneg_right hz
    have hrw : w = r + n*z := by rw [hw]; dsimp [r]; push_cast; ring
    have le : r ≤ w := hrw ▸ le_add_of_nonneg_right (by positivity)
    rw [Nat.cast_succ, add_comm (n:ℝ), add_mul, one_mul]
    refine (add_le_add le_rfl (ih (hu.trans hr) hrw)).trans ?_
    dsimp only [M, H]
    rw [N_change ht hp h e (hu.trans hr) hU hV, ← chain ht hp X (hu.trans hr) le,
      ← chain ht hp X (hu.trans hr) le V]
    apply step ht hp h e hr le _ _ hc
    · rwa [show r-v=z by dsimp [r]; ring]
    · refine le_trans ?_ hd
      exact mul_le_mul_of_nonneg_right
        (add_le_add (sub_le_sub le_rfl (hu.trans hr)) le_rfl) X.band.upper_pos.le

variable [EvalRank]

private lemma iter_le (n : ℕ) :
    n * e.gap (N u U) (N u V) ≤ (b-a + X.upperDepth p (n*z)) * gap U V := by
  let w := u + n*z
  let d := X.upperDepth p (n*z)
  let c := a-d
  have le : u ≤ w := le_add_of_nonneg_right (by positivity)
  have hd : X.upperDepth p (w-u) ≤ d := by simp [d,w]
  have nd := (X.upperDepth_nonneg p (sub_nonneg.mpr le)).trans hd
  have := ht.places.spec hp
  refine (iter ht hp h e hz hl hU hV hd (sub_add_cancel ..) n le_rfl rfl).trans
    ((e.gap_mono L₀ le_rfl le_sup_right).trans ?_)
  obtain ⟨q,hq,ne⟩ := ht.exists_other p
  have mo := (ht.radSR_iso hp hq ne X le c b).monic
  rw [hU hp hq le, hV hp hq le]
  unfold Tape.radSG PrimePlaces.sp
  rw [← Specialization.push_sp_monic _ _ _ _ _ mo U, ← Specialization.push_sp_monic _ _ _ _ _ mo V,
    e.gap_monic L₀ L₀ mo, ← show width c b = b-a+d by unfold width c; rw [max_eq_left] <;> linarith [h.le]]
  exact e.gap_reduce_le ..

private lemma bound_eval : e.gap (N u U) (N u V) ≤ z * X.band.upper * gap U V := by
  by_contra! hi
  obtain ⟨n,hn⟩ := exists_nat_gt
    ((b-a + X.upperDepth p 0) * gap U V /
      (e.gap (N u U) (N u V) - z * X.band.upper * gap U V))
  have hi' := (div_lt_iff₀ (sub_pos.mpr hi)).mp hn
  have hle := iter_le ht hp h e hz hl hU hV n
  unfold Box.upperDepth at hi' hle
  linarith only [hi', hle]

open _root_.MeasureTheory

omit hU hV in
lemma bound : CrossingBound t p X Y a b z where
  eval _ e _ _ hu hv := bound_eval ht hp h e hz hl hu hv
  len w U V hu hv := by
    rw [← (P.place p).integral_len ((L₀).of_monic (Sb.incl_monic _)),
      ← (P.place p).integral_len ((L₀).of_monic (Sb.incl_monic _)),
      ← integral_sub ((P.place p).integrable_len _) ((P.place p).integrable_len _)]
    refine (integral_mono (((P.place p).integrable_len _).sub ((P.place p).integrable_len _))
      (integrable_const _) (fun e => bound_eval ht hp h e hz hl hu hv)).trans ?_
    simp

omit hU hV hz hl hp h in
lemma fixed : FixedLaws t where
  bot := bot t
  top := top ht
  inf := inf ht
  sup := sup
  radix hp X _ _ hu := radix ht hp X hu
  res_push hy _ _ := res_push ht hy
  res_pull hy _ _ := res_pull ht hy
  bound hp h _ hz hl := bound ht hp h hz hl

end Eff

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
