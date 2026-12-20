module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Readout
public import OAI.NumberTheory.EllipticRank.FQ.Voice
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Pays

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NumberField WPrism DeskTheory
open Flow (Test)

namespace Production
variable (P : Production) {R : P.Shape} {p : Nat.Primes}

abbrev dialFee (p : Nat.Primes) (a : FinEmb P.K p → ℝ) :=
  (∑ v, wt P.K * a v) / P.stage.Z P.shard

variable (x : P.Ore R) {r : FQ.Voice R}

open Classical in
/-- The sheet heard at a physical place after shift, time conversion and decoded input. -/
def earshot (t : P.frame.Cmd r) (v : FinEmb P.K p) :
    Sheet P.scene p (P.floor x).Ω :=
  if h : p ∈ P.primes then
    (((t (P.emb h v)).shift P.frame.depth).retime (P.n * ·)).pull (r.code ∘ P.call x)
  else 0

lemma earshot_add (t u : P.frame.Cmd r) (v : FinEmb P.K p) :
    P.earshot x (t+u) v = P.earshot x t v + P.earshot x u v := by
  unfold earshot
  by_cases h : p ∈ P.primes
  · simp [h]; rfl
  · simp [h]

def fee (p : Nat.Primes) (t : P.frame.Cmd r) :=
  P.dialFee p fun v => rate (P.floor x) v (P.earshot x t v)

variable {x}

lemma heard_once (hp : p ∈ P.primes) (h : P.Plain x) {w} (hw : P.frame.Good w)
    (t : P.frame.Cmd r) (v : FinEmb P.K p) :
    P.reader.fresh (P.frame.beam x t (P.emb hp v)) w =
      rate (P.floor x) v (P.earshot x t v) / P.stage.Z P.shard := by
  rw [Frame.beam, P.fresh h hw]
  simp [earshot, hp]
  simp only [Cast.physical,Pi.zero_apply,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]
  let T := (t (P.emb hp v)).shift P.frame.depth
  change rate (P.floor x) v (((T.pull r.code).retime (P.n * ·)).pull (P.call x)) /
    P.stage.Z P.shard = _
  rw [Test.pull_retime,Test.pull_pull]

lemma meter (hp : p ∈ P.primes) (h : P.Plain x) {w} (hw : P.frame.Good w)
    (t : P.frame.Cmd r) : P.frame.meter p x t w = P.fee x p t := by
  change ∑ v ∈ P.group p, wt P.K * P.reader.fresh _ w = _
  rw [P.group_eq hp,Finset.sum_map]
  rw [fee,dialFee,Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [P.heard_once hp h hw, ← mul_div_assoc]

lemma dial_mono {a b} (h : ∀ v, a v ≤ b v) : P.dialFee p a ≤ P.dialFee p b := by
  apply div_le_div_of_nonneg_right _ (P.stage.Z_pos _).le
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h v) (by unfold wt; positivity)

/-- Making a second command free after one. -/
def Bonus (x : P.Ore R) (p : Nat.Primes) (t u : P.frame.Cmd r) :=
  ∀ v : FinEmb P.K p,
    Pays (P.floor x) v (P.earshot x t v) (P.earshot x u v) 0

lemma bonus_le {t u : P.frame.Cmd r} (h : P.Bonus x p t u) :
    P.fee x p (t+u) ≤ P.fee x p t := by
  refine P.dial_mono fun v => ?_
  simpa only [add_zero,earshot_add] using h v 0

end Production

end OAI.NumberTheory.EllipticRank.Casting
