module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Narrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReplicaBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-! Normalize targets to rank one and asymptotically neutral. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith}

lemma spectate (g f : Gauge R) (A : R.Bundle) (p : 0 < A.rank) :
    ∃ w : Gauge R, w.B = A.tensor g.B ∧ w.delta f = g.delta f := by
  have u := g.good.lift p
  let w : Gauge R := ⟨A.tensor g.B, (tLeft A.obj).sub g.U, u.1.1, u.1.2⟩
  have m : w.mass = g.mass := u.2
  let iso : IsoA w.U.quot (A.obj ⊗ₒ g.U.quot) :=
    ((R.rightExact_left _).quotComp_isIso _).iso
  have r : w.B.rank = A.rank * g.B.rank := R.rank_tensor ..
  have e : w.pair f = g.pair f := by
    rw [pair_bill, pair_bill, bill_iso f iso, r, bill, bill, R.deg_iso (tAssoc ..),
      (deg_size R).tensor]
    have := f.pos
    have := g.pos
    field_simp
  exact ⟨w,rfl,by rw [delta_mass, delta_mass, m, e]⟩

structure Slim (f : ℕ → Gauge R) : Prop where
  effective : Effective f
  rank (n) : (f n).B.rank = 1
  thin : Tendsto (fun n => (f n).B.dAbs 0) atTop (𝓝 0)

theorem slim [Compatible R] [DeviationAPI] (v : R.Place)
    (rich : ∀ r : ℝ, 0 < r → ∃ A : R.Bundle, A.Neutral ∧ A.rank = r)
    {f : ℕ → Gauge R} (h : Effective f) :
    ∃ g, Slim g ∧ Equivalent f g := by
  obtain ⟨ε,_,ep,et⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have make (n : ℕ) : ∃ w : Gauge R, w.B.rank = 1 ∧ w.B.dAbs 0 ≤ ε n ∧
      w.delta (f n) ≤ (f n).delta (f n) + ε n := by
    obtain ⟨g,k,x,hx⟩ := (f n).narrow (ep n)
    -- spectator shift as in ArithmeticIntersections.Arith.Replica.ReplicaUI
    obtain ⟨B,t,b⟩ := rich _ (inv_pos.mpr g.pos)
    let A := B.shift v (-x / v.weight)
    have a : A.rank = g.B.rank⁻¹ := b
    have d : A.dAbs (-x) = 0 := by
      rw [Bundle.dAbs_shift, mul_div_cancel₀ _ v.weight_pos.ne', sub_self]
      exact B.neutral_iff_dAbs.mp t
    have p : 0 < A.rank := a.symm ▸ inv_pos.mpr g.pos
    obtain ⟨w,r,l⟩ := spectate g (f n) A p
    refine ⟨w,?_,?_,l.trans_le k⟩
    · rw [r]
      exact (show (A.tensor g.B).rank = A.rank * g.B.rank from R.rank_tensor ..).trans
        (by rw [a, inv_mul_cancel₀ g.pos.ne'])
    · have i := A.dAbs_tensor_le g.B (-x) x
      rw [neg_add_cancel, d, mul_zero, zero_add, ← r] at i
      exact (i.trans (mul_le_mul_of_nonneg_left hx p.le)).trans_eq
        (by rw [a, mul_left_comm, inv_mul_cancel₀ g.pos.ne', mul_one])
  choose g r p q using make
  have e : Equivalent g f :=
    squeeze_zero (fun n => delta_nonneg (g n) (f n)) q
      (by simpa using Tendsto.add h.self et)
  exact ⟨g, ⟨h.congr e.symm,r,squeeze_zero (fun n => (g n).B.dAbs_nonneg _) p et⟩, e.symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
