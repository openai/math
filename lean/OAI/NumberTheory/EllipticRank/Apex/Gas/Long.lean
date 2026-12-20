module
public import OAI.NumberTheory.RankCircuits.ScoreSector.Product

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector Trial

variable {S X K : Type} [Field K] {L : Layout S X}
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

/-- As in `Trial.comp`, here without finiteness of the intermediate alphabet. -/
private def unfoldTrial {n : ℕ} [NeZero n] (t : Trial (L.pow n)) : Trial L where
  I := t.I × Fin n
  A := t.A
  M := t.M
  word a i := t.word a i.1 i.2
  loc i s _ _ h := t.loc i.1 s h i.2

/-- Long histogram trial beating any strict lower bound on sector
price. Test on a high power then unfold. -/
lemma long (P : Price W v) {T : X → K} {w : X → ℝ} (score : L.IsScore w)
    {x : ℝ} (hx : (x : EReal) < P.sector L w T) (N : ℕ) :
    ∃ (t : Trial L), N ≤ t.len ∧ t.Hist ∧
      ∃ a, t.read T a ≠ 0 ∧ x < t.payoff P w T a := by
  obtain ⟨y,lo,hi⟩ := EReal.exists_between_coe_real hx
  by_contra! short
  let n := N+1
  have gap : ((x*n : ℝ) : EReal) < n • P.sector L w T :=
    lt_of_lt_of_le (by
      rw [← EReal.coe_nsmul,nsmul_eq_mul,mul_comm (n:ℝ),EReal.coe_lt_coe_iff]
      exact mul_lt_mul_of_pos_right (EReal.coe_lt_coe_iff.mp lo) (by unfold n; positivity))
      (nsmul_le_nsmul_right hi.le n)
  rw [← P.sector_tpow score] at gap
  refine gap.not_ge (P.sector_le_of_hist fun t hist a nz => EReal.coe_le_coe ?_)
  have read_eq : (unfoldTrial t).read T = t.read (tpow T n) :=
    funext fun _ => Fintype.prod_prod_type _
  have score_eq : (unfoldTrial t).score w a = t.score (fun z => ∑ i, w (z i)) a :=
    Fintype.sum_prod_type _
  have len_eq : (unfoldTrial t).len = t.len * n :=
    (Fintype.card_prod _ _).trans (congrArg (t.len * ·) (Fintype.card_fin n))
  have bound := short (unfoldTrial t)
    (by rw [len_eq]
        exact (Nat.le_succ N).trans (Nat.le_mul_of_pos_left n t.len_pos))
    (fun i j s => by
      obtain ⟨e,he⟩ := hist i j s
      exact ⟨e.prodCongr (.refl _), fun k => he k.1 k.2⟩)
    a (by rwa [read_eq])
  unfold payoff at bound
  erw [read_eq,score_eq,div_le_iff₀ (unfoldTrial t).cast_len_pos,
    len_eq, Nat.cast_mul, mul_comm (t.len : ℝ), ← mul_assoc] at bound
  exact (div_le_iff₀ t.cast_len_pos).mpr bound

end OAI.NumberTheory.EllipticRank.Apex
