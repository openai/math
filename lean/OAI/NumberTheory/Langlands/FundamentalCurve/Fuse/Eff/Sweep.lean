module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Eff.Fixed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpTail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalCorridor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp

/-!
# One crossing step

On a deep target window, vary the source width. For a pair of fixed cuts
`U,V`, consider the gap from `U` to `V ⊔ range rad` there. Show each backwards step
increases this gap by at least the crossed gap.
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


lemma N_change (hu : u ≤ v) {U V} (hU : t.Fixed X u U) (hV : t.Fixed X u V) :
    e.gap (N u U) (N u V) =
      e.gap (N v ((g u v).push U)) (N v ((g u v).push V)) := by
  obtain ⟨q,hq,ne⟩ := ht.exists_other p
  have := ht.places.spec hp
  have k A (hA : t.Fixed X u A) :
      N v ((g u v).push A) = (t.radSR p q Y u v a b).push (N u A) := by
    rw [hA hp hq hu]
    unfold Tape.crossed PrimePlaces.sp Tape.radSG Tape.radSR
    rw [← Specialization.push_sp_monic _ _ _ _ _ (ht.radSR_iso hp hq ne X hu a b).monic,
      ← Mor.seq_push, ht.radS_cross hp hq h hu, Mor.seq_push]
  rw [k U hU, k V hV, e.gap_monic L₀ L₀ (ht.radSR_iso hp hq ne Y hu a b).monic]

omit ht hp h in
private lemma shrink {A : R.C} (hA : (P.place p).IsLocal A) (U : Sb A)
    {T T' C : Sb A} (le : T' ≤ T) (hc : C ≤ U ⊓ T) :
    e.gap C T' + e.gap U T ≤ e.gap U T' := by
  refine (add_le_add (e.gap_mono hA hc le_rfl) le_rfl).trans ?_
  unfold Place.Eval.gap
  rw [inf_assoc, inf_eq_right.mpr le]
  linarith

variable [Ambient R] [HaveTapeDepth]

lemma step (hu : u ≤ v) (hv : v ≤ w)
    (hl : b-a ≤ Y.lowerDepth p (v-u)) (hd : X.upperDepth p (w-v) ≤ d)
    (hc : c+d = a) (U V : (t.S X v).Cut) :
    let M := P.sp p c b (t.S X w) ((g v w).push U)
    let H := P.sp p c b (t.S X w) ((g v w).push V)
    e.gap (N v U) (N v V) + e.gap M ((W v w).range ⊔ H) ≤
      e.gap M ((W u w).range ⊔ H) := by
  intro M H
  have := ht.places.spec hp
  have nd := X.upperDepth_nonneg p (sub_nonneg.mpr hv)
  have le : c ≤ a := hc ▸ le_add_of_nonneg_right (nd.trans hd)
  let m := (P.place p).slide c b a b (t.S X v).obj ≫ₐ t.cross p X Y v a b
  let K := (s).sp c b (t.S X v) U
  have km : m.push K = N v U := by
    rw [Mor.seq_push, (s).slide_suffix_push_sp le h.le]
  have cmp : W u w = W u v ≫ₐ W v w := by
    unfold Tape.radSR
    rw [← AF.map_seq, ht.radS_trans X hp hu hv]
  rw [cmp]
  have hC : (W v w).push K ≤ M ⊓ ((W v w).range ⊔ H) :=
    le_inf ((s).push_sp_le c b _ (t.S X w) _ le_rfl)
      ((Mor.push_le_range ..).trans le_sup_left)
  refine (add_le_add ?_ le_rfl).trans
    (shrink e L₀ M (sup_le_sup (Mor.range_seq_le ..) le_rfl) hC)
  rw [← km, e.gap_gc L₀ L₀ m, e.gap_gc L₀ L₀ (W v w), Mor.range_seq, Mor.pull_sup_push]
  apply e.gap_mono L₀ le_rfl
  apply sup_le
  · rw [← Mor.push_le_iff, ← Mor.range_seq]
    unfold m Tape.radSR
    rw [← Mor.seq_assoc, Place.slide_nat, Mor.seq_assoc, ht.radS_cross hp hp h hu,
      ht.lower Y hp hu h.le hl, Mor.seq_zero, Mor.seq_zero, Mor.range_zero]
    exact bot_le
  · have iso := (ht.sharp X hp hv).generic
    refine ((s).pull_sp_sharp (B := t.S X w) (nd.trans hd) hc h.le V _ iso
      ((ht.depth.capture hp X hv).mono iso nd hd)).trans ?_
    rw [Mor.seq_pull]
    exact Mor.pull_mono _ (Mor.push_le_iff.mp le_rfl)

end Eff

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
