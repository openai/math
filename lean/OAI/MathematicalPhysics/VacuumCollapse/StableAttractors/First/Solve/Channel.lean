module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Galerkin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Frequency tests from symbols

Admissibility of scalar test operators in `Galerkin`, for sequences.
We have bounds at any pair of levels adding up to the symbol order;
use this at `(m, m)` and `(m+1, m-1)`. We allow the constant a cost
controlled by the regime of the symbol estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

public section
noncomputable section

open scoped FastGear

variable {k : ℋ ℕ} {m : ℝ} {r : DSS.Regime} {b : ℋ (PDO.Symb 4)}

private lemma op_test (hb : r.S m 1 b) (hbs : Ev (DSS.realSym b ∧ DSS.echoSym k b))
    {f : ℋ Met} (hf : Ev (Test k f)) (t u : ℝ) (e : u = t - m) :
    Ev (Gear.Has k u (DSS.op b f)) ∧
    r.g.Dom (Mn k u (DSS.op b f)) (Mn k t f) := by
  subst u
  have h (s : ℝ) : Ev (DSS.Has k s f) := hf.mono fun hf => (hf s).2.2
  obtain ⟨a, d⟩ := hb.bound (hbs.mono And.left) (hbs.mono And.right) le_rfl (h _) (h t)
  exact ⟨a.mono fun a => ⟨DSS.op_zero .., a⟩, d.congr_right (Ev.all (one_mul _))⟩

lemma op_channel (hb : r.S m 1 b) (hbs : Ev (DSS.realSym b ∧ DSS.echoSym k b)) :
    Ev (Channel k (DSS.op b)) := by
  have h : Ev (∀ f, Test k f → Gear.Has k 0 (DSS.op b f)) :=
    Ev.forall_imp.mpr fun _ hf => (op_test hb hbs hf m 0 (sub_self m).symm).1
  obtain ⟨_, _, p⟩ := hb.temper
  obtain ⟨s, hs⟩ : ∃ s, DSS.Ready 4 m s := ⟨_, le_rfl⟩
  evt [h, p]
  exact ⟨h _, fun hf hg => p.op_add hs (hf s).2.2 (hg s).2.2,
    fun _ _ => DSS.op_smul_right ..⟩

private lemma op_read (hb : r.S m 1 b) (hbs : Ev (DSS.realSym b ∧ DSS.echoSym k b))
    (s t : ℝ) (e : -s = t - m) :
    ∃ C : ℋ ℝ, r.g.Dom C 1 ∧ Ev (PairBd k t s (DSS.op b) C) := by
  obtain ⟨A, p, hp⟩ := pair_bound (-s)
  rw [neg_neg] at hp
  obtain ⟨D, d, hD⟩ := Gauge.Dom.uniform (G := r.g)
    (x := fun f => Mn k (-s) (DSS.op b f))
    (a := fun f => Mn k t f) (p := Test k)
    (fun _ hf => (op_test hb hbs hf t _ e).2)
  have h : Ev (∀ f, Test k f → Gear.Has k (-s) (DSS.op b f)) :=
    Ev.forall_imp.mpr fun _ hf => (op_test hb hbs hf t _ e).1
  refine ⟨A * D, d.const_mul A, ?_⟩
  evt [hD, h]
  refine ⟨mul_pos p (one_pos.trans_le hD.1), fun {f w u} hf hw => ?_⟩
  rw [pairLin_eq (h _ hf) hw.has, mul_assoc A]
  have z := hD.2 _ hf
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Mn k t f from Gear.norm_nonneg ..)] at z
  have l := le_of_abs_le z
  exact (le_of_abs_le (hp (h _ hf) hw.has)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left l p.le) hw.le (Gear.norm_nonneg ..)
      (mul_nonneg p.le ((Gear.norm_nonneg ..).trans l)))

lemma op_clear (hb : r.S (2 * m) 1 b) (hbs : Ev (DSS.realSym b ∧ DSS.echoSym k b)) :
    ∃ C : ℋ ℝ, r.g.Dom C 1 ∧ Ev (Clear k m (DSS.op b) C) := by
  obtain ⟨A, a, h⟩ := op_read hb hbs m m (by ring)
  obtain ⟨D, _, l⟩ := op_read hb hbs (m - 1) (m + 1) (by ring)
  refine ⟨A, a, ?_⟩
  have c := op_channel hb hbs
  evt [h, l, c]
  exact ⟨c, h, D, l⟩

/-- For sequences of the `Loud.solve`, `Loud.prior` estimates. -/
lemma dom_of_bound {s : ℝ} {f y : ℋ Met} {C D : ℋ ℝ} {g : Gauge}
    (hc : g.Dom C 1) (hd : g.Dom D 1)
    (h : Ev (Mn k s f ≤ C * D * Mn k s y)) :
    g.Dom (Mn k s f) (Mn k s y) := by
  have a : g.Dom (C * D) 1 := (hc.mul_real hd).congr_right (Ev.all (one_mul _))
  apply a.apply
  evt [h]
  unfold Mn
  rw [Real.norm_eq_abs, abs_of_nonneg (Gear.norm_nonneg ..),
    abs_of_nonneg (Gear.norm_nonneg ..)]
  exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
