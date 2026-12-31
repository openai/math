module

public import OAI.NumberTheory.Langlands.CutObs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
import OAI.NumberTheory.Langlands.CutPays
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank

/-!
# Paying budgets of windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Space.Gauge

open scoped ENNReal

variable {S : Space}

/-- A finite family of windows, each satisfying `P`, with their bonuses jointly
paid and total scale at least r. -/
def Budget (h : S.Gauge) (r : ℝ) (P : S.Window → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (W : ι → S.Window), h.Pays (fun _ => 1) W ∧
    r ≤ ∑ i, (W i).scale ∧ ∀ i, P (W i)

variable {h : S.Gauge} {r : ℝ} {P Q : S.Window → Prop}

namespace Budget

theorem mono (b : h.Budget r P) (pq : ∀ W, P W → Q W) : h.Budget r Q := by
  obtain ⟨ι, f, W, pay, e, p⟩ := b
  exact ⟨ι, f, W, pay, e, fun i => pq _ (p i)⟩

theorem of_le (b : h.Budget r P) {s : ℝ} (e : s ≤ r) : h.Budget s P := by
  obtain ⟨ι, f, W, pay, k, p⟩ := b
  exact ⟨ι, f, W, pay, e.trans k, p⟩

theorem of_nonpos (e : r ≤ 0) : h.Budget r P :=
  ⟨Empty, inferInstance, Empty.elim, fun p q => by simpa using h.submod p q,
    by simpa, fun i => i.elim⟩

variable {X Y Z V : Cut S}

private theorem total {ι : Type} [Fintype ι] {v c : ι → ℝ} {m : ℝ}
    (hr : 0 ≤ r) (e : r ≤ ∑ i, v i) (k : ∀ i, v i * m ≤ c i) :
    ENNReal.ofReal (r * m) ≤ ENNReal.ofReal (∑ i, c i) := by
  rcases le_total 0 m with hm|hm
  · apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_right e hm).trans
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => k i
  · exact (ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr hm)).le.trans bot_le

theorem pay (b : h.Budget r P) (hr : 0 ≤ r) {m : ℝ}
    (k : ∀ W, P W → W.scale * m ≤ W.cutBonus X Y) :
    h.cut (X ⊔ Y) + h.cut (X ⊓ Y) + ENNReal.ofReal (r * m) ≤ h.cut X + h.cut Y := by
  obtain ⟨ι, f, W, pay, e, p⟩ := b
  exact (add_le_add le_rfl (total hr e fun i => by simpa using k _ (p i))).trans (pay.pay_cut X Y)

theorem pair (b : h.Budget r P) (hr : 0 ≤ r)
    (k : ∀ W, P W → W.cut V ≤ W.cut X ∧ W.cut V ≤ W.cut Y) :
    h.cut (X ⊔ Y) + h.cut (X ⊓ Y) + ENNReal.ofReal (r * (V.rk - (X ⊓ Y).rk)) ≤
      h.cut X + h.cut Y := by
  apply b.pay hr
  intro W p
  rw [mul_sub, ← W.rk_cut, ← W.rk_cut]
  exact sub_le_sub (Cut.rk_mono (le_inf (k W p).1 (k W p).2)) le_rfl

theorem absorbs (b : h.Budget r P) (hr : 0 ≤ r) (y : h.Flat Y)
    (k : ∀ W, P W → W.cut Y ≤ W.cut X) :
    h.cut (X ⊔ Y) + ENNReal.ofReal (r * Y.gap X) ≤ h.cut X := by
  have e := b.pair hr (X := X) (Y := Y) fun W p => ⟨k W p, le_rfl⟩
  rw [show h.cut Y = 0 from y, add_zero, inf_comm] at e
  exact (add_le_add le_self_add le_rfl).trans e

variable {M : Cut S}

private theorem loss (W : S.Window) (k : W.cut V ≤ W.cut M) (X) :
    W.scale * (V.rk - M.gap X) ≤ (W.cut V ⊓ W.cut X).rk := by
  rw [mul_sub, ← W.rk_cut, sub_le_comm, ← Cut.gap_def]
  refine (Cut.gap_mono_left k _).trans ?_
  rw [Cut.gap_def, Cut.gap_def, mul_sub, ← W.rk_cut, ← W.rk_cut]
  exact sub_le_sub le_rfl (Cut.rk_mono (le_inf (W.cut_mono inf_le_left)
    (W.cut_mono inf_le_right)))

theorem pair_loss (b : h.Budget r P) (hr : 0 ≤ r)
    (k : ∀ W, P W → W.cut V ≤ W.cut M ∧ W.cut V ≤ W.cut Y) (X) :
    h.cut (X ⊔ Y) + h.cut (X ⊓ Y) +
        ENNReal.ofReal (r * (V.rk - M.gap X - (X ⊓ Y).rk)) ≤
      h.cut X + h.cut Y := by
  apply b.pay hr
  intro W p
  rw [mul_sub, ← W.rk_cut]
  exact sub_le_sub ((loss W (k W p).1 X).trans
    (Cut.rk_mono (le_inf inf_le_right (inf_le_left.trans (k W p).2)))) le_rfl

private theorem bonus_three (W : S.Window)
    (k : W.cut V ≤ W.cut M ∧ W.cut V ≤ W.cut Y ∧ W.cut V ≤ W.cut Z) :
    W.scale * (V.rk - M.gap X - (X ⊓ Y ⊓ Z).rk) ≤ W.cutBonus X Y + W.cutBonus (X ⊓ Y) Z := by
  let U := W.cut V ⊓ W.cut X
  have l : W.scale * (V.rk - M.gap X) ≤ U.rk := loss W k.1 X
  have f := Cut.rk_mono (sup_le
    (le_inf (show U ≤ W.cut X from inf_le_right) (inf_le_left.trans k.2.1))
    (le_inf (W.cut_mono (inf_le_left (b := Y))) (W.cut_mono inf_le_right)))
  rw [Cut.rk_sup] at f
  have g := Cut.rk_mono (le_inf (inf_le_right (a := U) (b := W.cut (X ⊓ Y)))
    (inf_le_left.trans (inf_le_left.trans k.2.2)))
  rw [mul_sub, ← W.rk_cut, Obs.cutBonus, Obs.cutBonus]
  linarith only [l, f, g]

private theorem join_three {a b c x y z t p q r : ℝ≥0∞}
    (e : x + t + p ≤ a + b) (f : y + z + q ≤ t + c) (k : r ≤ p + q) :
    x + y + r ≤ a + b + c := calc
  _ ≤ x + y + (p + q) := add_le_add le_rfl k
  _ = x + p + (y + q) := add_add_add_comm ..
  _ ≤ x + p + (t + c) := add_le_add le_rfl ((add_le_add le_self_add le_rfl).trans f)
  _ = x + t + p + c := by ac_rfl
  _ ≤ _ := add_le_add e le_rfl

theorem triple_loss (b : h.Budget r P) (hr : 0 ≤ r)
    (k : ∀ W, P W → W.cut V ≤ W.cut M ∧ W.cut V ≤ W.cut Y ∧ W.cut V ≤ W.cut Z) :
    h.cut (X ⊔ Y) + h.cut ((X ⊓ Y) ⊔ Z) +
        ENNReal.ofReal (r * (V.rk - M.gap X - (X ⊓ Y ⊓ Z).rk)) ≤
      h.cut X + h.cut Y + h.cut Z := by
  obtain ⟨ι, f, W, pay, e, p⟩ := b
  refine join_three (pay.pay_cut X Y) (pay.pay_cut (X ⊓ Y) Z) (le_trans ?_ ENNReal.ofReal_add_le)
  rw [← Finset.sum_add_distrib]
  apply total hr e
  intro i
  rw [one_mul, one_mul]
  exact bonus_three _ (k _ (p i))

theorem triple (b : h.Budget r P) (hr : 0 ≤ r)
    (k : ∀ W, P W → W.cut V ≤ W.cut X ∧ W.cut V ≤ W.cut Y ∧ W.cut V ≤ W.cut Z) :
    h.cut (X ⊔ Y) + h.cut ((X ⊓ Y) ⊔ Z) + ENNReal.ofReal (r * (V.rk - (X ⊓ Y ⊓ Z).rk)) ≤
      h.cut X + h.cut Y + h.cut Z := by
  simpa only [Cut.gap_self, sub_zero] using b.triple_loss (X := X) hr k

end Budget
end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
