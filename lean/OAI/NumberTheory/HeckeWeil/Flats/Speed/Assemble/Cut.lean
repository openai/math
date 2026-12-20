module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Report
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Finish

/-!
# Numeric errors of the global substitution
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

namespace Spliced
variable {c : Scale} {π : c.Partition} {s : Stage c} {r : Rep s.src}
  (g : Spliced π s r) (p : Ticket s.src r.key)

/-- Guess bits pay for unscaled coefficient size -/
lemma product_coeff (a : s.Report) (x : Tape c) :
    Coeff s.totalMass (g.product p a x) := by
  have n : Nat.clog 2 (Nat.card g.bank.α) + 0 ≤ s.gridMass := by
    rw [add_zero]
    oom [Bus.card g.bank.α]
  have h (d : s.Descriptor) (y : s.GridInput r) : Coeff s.gridMass (g.coeff d y) := by
    rw [g.spec]
    exact Coeff.sum (fun _ => weight_coeff _) n
  refine (Coeff.prod (fun i => h (a i) (fun j => (p.cmd (s.cell (i, j))).frame x))).mono ?_
  simp [Stage.totalMass, Nat.card_eq_fintype_card]

lemma product_contract (x : Tape c) :
    Contract c s.totalMass s.total (fun a => g.product p a x)
      (∏ b, r.block ((p.cmd b).frame x)) := by
  rw [← s.cell.prod_comp (fun b => r.block ((p.cmd b).frame x)), Fintype.prod_prod_type]
  exact Contract.pi (fun i => g.contract (fun j => (p.cmd (s.cell (i, j))).frame x))

/-- Cut meters by `Twin`, then independently drop terms with extreme exponent
(`Near.far`). -/
lemma safe_cut (x : Tape c) :
    Near (16 * s.src.cap)
      (∏ b, r.block ((p.cmd b).frame x))
      (∑ a, if s.Safe (s.total a) then 2 ^ (s.total a).exp.val * g.product p a x else 0) := by
  let z := 32 * s.src.cap
  let z' := 128 * s.src.cap
  have con := g.product_contract p x
  rw [← con.total]
  refine (con.balance.cut (z := z) s.cutLine (by oom)).trans (n := z) ?_ (lt_min (by oom) (by oom))
  refine Near.sum (m := z') (fun a => ?_) (by oom [Bus.card s.Report])
  split
  next pass =>
    by_cases safe : s.Safe (s.total a)
    · rw [ite_eq_left safe]
    · rw [ite_eq_right safe]
      have h : s.clipLine ≤ (s.total a).exp.val.natAbs :=
        (lt_of_not_ge (fun e => safe ⟨pass, e⟩)).le
      exact Near.far _ (g.product_coeff p a x) (by oom)
  next pass => rw [ite_eq_right (show ¬ s.Safe (s.total a) from fun h => pass h.1)]

lemma ticket_cut (x : Tape c) :
    Near (4 * s.src.cap)
      (r.term p x)
      (∑ a, if s.Safe (s.total a) then g.term p a x else 0) := by
  unfold term Rep.term
  split
  next ok =>
    simp only [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_assoc]
    simp_rw [← mul_ite_zero (a := (2 : ℚ) ^ p.exp.val), ← Finset.mul_sum]
    exact (g.safe_cut p x).shift _ (by oom)
  next ok =>
    simp only [ite_self, Finset.sum_const_zero]
    exact Near.refl _

/-- Summing over the public, safe terms approximate old evaluation -/
lemma near (x : Tape c) :
    Near s.src.U (r.eval x) (g.part s.Keep x + g.part s.Waste x) := by
  rw [← g.splitSafe, part, Fintype.sum_prod_type]
  exact Near.sum (fun i => g.ticket_cut (r.issue i) x) (by oom [Bus.card r.index.α])

end Spliced
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
