module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorStep -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Conormal bound on the Taylor remainder

Reformulate `Calc.TaylorSym` bound for `Tay.E`. The perturbation (second input) has
size `ε`, the remainder `ε^4`; differentiate either input on its respective scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

@[expose] public def remainder (g h : Jt ℝ) : Mat 4 :=
  E (g+h) - E g - dE g h - quad g h h - cub g h h h

public lemma remainder_scale {g : Jt ℝ} (hg : (met g).det ≠ 0) (r : ℝ) (h : Jt ℝ) :
    remainder (scale r g) (scale r h) = (r^2) • remainder g h := /-impl-/ by
  unfold remainder
  rw [← (scale_linear _).map_add, E_scale, E_scale,
    dE_scale hg, quad_scale hg, cub_scale hg]
  simp only [smul_sub]

open Gauge

-- begin internal

private lemma sum_slots {n : ℕ} (f : (Fin (n+1) → Slot) → Mat 4) :
    (∑ i, f i) = ∑ j, ∑ k, f (Fin.cons j k) := by
  rw [← (Fin.consEquiv (fun _ => Slot)).sum_comp f, Fintype.sum_prod_type]; rfl

private lemma tape_eq (g h : Jt ℝ) :
    (tape 3 E g).evalAt g (g+h) = E g + dE g h + quad g h h + cub g h h h := by
  rw [Tape.evalAt, Tape.eval, add_sub_cancel_left, Fin.sum_univ_four]
  let p (n : ℕ) : Mat 4 := (n.factorial : ℝ)⁻¹ • ∑ a : Fin n → Slot,
      (∏ j, h (a j)) • pds (List.ofFn a) E g
  change p 0 + p 1 + p 2 + p 3 = _
  simp only [p, sum_slots, Fin.prod_univ_succ, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    List.ofFn_zero, Fin.prod_univ_zero, Fintype.sum_unique, mul_one, one_smul]
  norm_num only [Nat.factorial, inv_one, one_smul]
  simp only [Finset.smul_sum, smul_comm (2⁻¹ : ℝ), smul_comm (6⁻¹ : ℝ),
    quad, q, cub, t, one_div, mul_assoc]
  rfl

-- end internal

public lemma remainder_tape (g h : Jt ℝ) :
    remainder g h = E (g+h) - (tape 3 E g).evalAt g (g+h) := /-impl-/ by
  rw [tape_eq, remainder]
  abel

public lemma remainder_est {G : Gauge} {g h : ℋ (Jt ℝ)} {ε : ℋ ℝ}
    (hε : Ev (ε ≠ 0)) (bε : G.Dom ε 1)
    (bg : G.Dom g 1) (bh : G.Dom h ε)
    (lower : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc (0 : ℝ) 1) →
      G.Dom (fun [Cur] => (1 : ℝ)) (met (g + t • h)).det) :
    G.Sym ⊤ (Function.uncurry remainder) (g, h)
      (Sum.elim (fun _ => 1) (fun _ => ε⁻¹)) (ε ^ 4) := /-impl-/ by
  let c : ℋ (Slot ⊕ Slot → ℝ) := Sum.elim (fun _ => 1) (fun _ => ε⁻¹)
  have hs : G.Drift ⊤ Prod.fst (g, h) c 1 :=
    Drift.of_coord fun i => Drift.coord_self (Sum.inl i) (by
      simp only [c, Sum.elim_inl, mul_one]
      exact Dom.refl)
  have hv : G.Sym ⊤ Prod.snd (g, h) c ε :=
    (Drift.of_coord fun i => Drift.coord_self (Sum.inr i)
      (Dom.refl.congr_right (hε.mono fun h => (mul_inv_cancel₀ h).symm))).sym bh
  have e : Function.uncurry remainder =
      fun p => E (p.1+p.2) - (tape 3 E p.1).evalAt p.1 (p.1+p.2) :=
    funext fun _ => remainder_tape ..
  rw [e]
  apply taylor_step 3 hs hv (hv.mono bε).drift
  intro t ht
  have bt : G.Dom t 1 :=
    Dom.of_le (ht.mono fun ⟨h₁, h₂⟩ => by simpa [abs_of_nonneg h₁] using h₂)
  exact E_est (bg.add (by simpa using bt.smul (bh.trans bε))) (lower t ht)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay
