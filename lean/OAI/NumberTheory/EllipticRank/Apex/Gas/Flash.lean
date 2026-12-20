module
public import OAI.NumberTheory.EllipticRank.Apex.Gas.Batch
public import OAI.NumberTheory.EllipticRank.Apex.Rotate

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas

variable (g : Gas S σ) (P : Price W v) (a : I → σ →₀ ℕ)

lemma steam_mono {b q : I → ℝ} (le : b ≤ q) :
    (g.steam K a b).price P ≤ (g.steam K a q).price P :=
  P.sector_score_mono (g.steam K a q).isScore
    (fun _ _ => add_le_add le_rfl (add_le_add le_rfl (le _)))

lemma steam_closed (x : ℝ) :
    IsClosed {b | (g.steam K a b).price P ≤ x} := by
  refine isClosed_iff_frequently.mpr fun q h => ?_
  refine P.sector_le_of_hist fun t ht i hi => ?_
  have paid (b) (h : (g.steam K a b).price P ≤ x) :
      t.payoff P (g.steam K a b).w (g.steam K a q).val i ≤ x :=
    EReal.coe_le_coe_iff.mp ((P.payoff_le_sector (ht.flat (g.steam K a b).isScore) hi).trans h)
  have cont : Continuous (fun b =>
      t.payoff P (g.steam K a b).w (g.steam K a q).val i) := by
    unfold Trial.payoff Trial.score
    refine (continuous_const.add (continuous_finsetSum _ fun _ _ =>
      ?_)).div_const _
    rename_i j _
    let z := t.word i j
    exact (continuous_const (y := (g.out K).w z.1)).add
      ((continuous_const (y := (g.facet K).w z.2.1)).add (continuous_apply z.2.2))
  exact EReal.coe_le_coe (le_of_tendsto_of_tendsto_of_frequently
    (cont.tendsto q) tendsto_const_nhds (h.mono paid))

lemma steam_mid (x : ℝ) (p q : I → ℝ)
    (hp : (g.steam K a p).price P ≤ x)
    (hq : (g.steam K a q).price P ≤ x) :
    (g.steam K a (fun i => (p i + q i)/2)).price P ≤ x := by
  let m i := (p i + q i)/2
  refine P.sector_le_of_hist fun t ht i hi => EReal.coe_le_coe ?_
  have paid (b) (h : (g.steam K a b).price P ≤ x) :
      t.payoff P (g.steam K a b).w (g.steam K a m).val i ≤ x :=
    EReal.coe_le_coe_iff.mp ((P.payoff_le_sector (ht.flat (g.steam K a b).isScore) hi).trans h)
  have mid : t.score (g.steam K a m).w i =
      (t.score (g.steam K a p).w i + t.score (g.steam K a q).w i)/2 := by
    unfold Trial.score
    rw [←Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp [steam,scene,m]; ring
  have h1 := paid p hp
  have h2 := paid q hq
  unfold Trial.payoff at *
  rw [mid]
  rw [div_le_iff₀ t.cast_len_pos] at h1 h2 ⊢
  linarith only [h1,h2]

variable [Fintype I] {D : σ → ℕ}

/-- Register gas device: batch of copies, one column per monomial
with given totals (`Reg`). -/
abbrev reg (K : Type) [Field K] (p : Reg I D → ℝ) :=
  (g.batch I).steam K Reg.expo p

/-- Paying for register gas covers paying with constant score
(average less loss from multinomial valuations). Use `Reg.rotate`:
tilting, combination and lead terms don't increase price. -/
theorem flash [Nonempty I] (p : Reg I D → ℝ) (x : ℝ)
    (paid : (g.reg K p).price P ≤ x)
    {e b : ℝ} (loss : ∀ m : Reg I D, Real.exp (-e) ≤ v (m.mult : K))
    (avg : b+e ≤ (∑ m, p m) / Fintype.card (Reg I D)) :
    (g.reg K (fun _ : Reg I D => b)).price P ≤ x := by
  let u := {p : Reg I D → ℝ | (g.reg K p).price P ≤ x}
  obtain ⟨q,hq,high⟩ := Reg.rotate v P.ultra u
    ((g.batch I).steam_closed P _ x)
    (fun p hp q hq => (g.batch I).steam_mid P _ x p q hp hq)
    (fun p hp q t _ _ bound h =>
      le_trans ((g.batch I).lead P _ _ _ _ h)
        (le_trans ((g.batch I).combine P _ _ _ _ bound)
          (le_trans (g.batch_turn P t Reg.mon p) hp))) paid loss
  exact le_trans ((g.batch I).steam_mono P _ fun i =>
    (le_sub_iff_add_le.mpr avg).trans (high i)) hq

end Gas
end OAI.NumberTheory.EllipticRank.Apex
