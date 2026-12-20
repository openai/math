module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Cut

/-!
# Price and size of the discarded contributions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

variable {c : Scale} {π : c.Partition} {s : Stage c} {r : Rep s.src}

/-- Pay at far terminals in L-scaled units -/
lemma pay_far {f : (c.Tick → c.Socket) → ℚ} {a b : ℝ}
    (h : Paid (s.farView π) f a) (le : a ≤ s.L * b) :
    Paid (c.socketView π) f b := by
  have pos : (0 : ℝ) < s.L := by norm_cast; oom
  have h' := h.place 0 _ (inv_pos.mpr pos)
  refine (h'.weaker ?_).mono ((inv_mul_le_iff₀ pos).mpr le)
  rintro _ _ _ rel _ rfl _ rfl
  simpa [inv_smul_smul₀ pos.ne'] using rel

@[oom_hint] def discount (c : Scale) := c.E / c.r ^ ⌜40⌝

lemma tick_bound {k : s.Total} (pass : s.Pass k) : ticks k.meter ≤ 4 * s.cutLine := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => pass i j
  refine h.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul]
  omega

/-- Discount for waste: summed grid quotes save enough because the heavy room term
dominates capped meter contribution and base overhead -/
lemma waste_bound {k : s.Total} (waste : s.Waste k) :
    ↑(Nat.card s.Grid * s.gridBase) + fee c s.dst.hop k ≤
      s.L * (c.fullPrice - (discount c : ℝ)) := by
  have e : Nat.card s.Grid * s.gridBase =
      s.L * c.fullPrice + (512 * radixExtra * s.src.U) := by
    rw [Stage.gridBase, mul_add]
    exact congrArg₂ Nat.add (by oom) (by oom)
  have heavy : s.roomLine < k.room.val * s.dst.hop := lt_of_not_ge waste.2
  have h : 512 * radixExtra * s.src.U + toll c * ticks k.meter + s.L * discount c
      ≤ k.room.val * s.dst.hop := by
    refine le_trans ?_ heavy.le
    oom [tick_bound waste.1.1]
  rw [e, Nat.cast_add, Nat.cast_mul, add_assoc, mul_sub, sub_eq_add_neg]
  apply add_le_add le_rfl
  rw [fee, ← add_sub_assoc, sub_le_iff_le_add, neg_add_eq_sub, le_sub_iff_add_le]
  exact_mod_cast h

lemma shifted_size {x : ℚ} {i : ℤ} {a b : ℕ} (h : Coeff a x) (le : i.natAbs ≤ b) :
    |2 ^ i * x| ≤ 2 ^ (b + a) := by
  have pow : (2 : ℚ) ^ i ≤ 2 ^ b := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ i), pow_add]
  exact mul_le_mul pow h.bound (abs_nonneg _) (by positivity)

namespace Spliced

variable (g : Spliced π s r)

lemma save (p : Ticket s.src r.key) (a : s.Report) (hw : s.Waste (s.total a)) :
    Saving π (s.dst.cap + s.totalMass) (discount c) (g.term p a) := by
  unfold term
  by_cases ok : p.ok
  · simp only [ite_eq_left ok]
    refine ⟨fun x =>
        shifted_size (g.product_coeff p a x) (total_exp_safe p _ hw.1),
      fun z => Paid.mul_left ?_ _⟩
    refine pay_far ?_ (waste_bound hw)
    rw [Stage.total, ← sum_quote]
    exact Paid.prod (fun i => g.price (a i) (fun j => p.cmd (s.cell (i, j))) z)
  · simp only [ite_eq_right ok]
    exact Saving.zero

/-- Combine the waste terms paying public mixing tax -/
lemma saving : Saving π (savingBits c) (savingGap c) (g.part s.Waste) := by
  have bits : Nat.clog 2 (Nat.card (s.Index r)) ≤ s.dst.bits := by
    oom [Bus.card (s.Index r), s.index_small r]
  unfold part
  apply Saving.sum (a := s.dst.cap + s.totalMass) (save := discount c)
  · intro i
    by_cases hw : s.Waste (s.total i.2)
    · simp only [ite_eq_left hw]
      exact g.save _ _ hw
    · simp only [ite_eq_right hw]
      exact Saving.zero
  · oom
  · oom

end Spliced
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
