module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Step
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board

/-!
# Board frequency panel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local ENV Filter

variable {p : ℕ} [Fact p.Prime]

structure Panel.Placed (d : Panel p) (b : Board) : Prop where
  low (r) : ix p b.a r = d.l r
  mid (r) : ix p b.C r = d.u r
  high (r) : ix p b.B r = d.b r

variable (p)

instance : Nonempty (Panel p) :=
  ⟨Steps.const 0,Steps.const 2,Steps.const 2,fun _ => le_rfl,fun _ => le_rfl,
    fun _ => Int.zero_le_ofNat 2,fun _ => le_rfl⟩

def panel (b : Board) : Panel p := Classical.epsilon fun d => d.Placed b

def cursor (a : ℝ) : IndexFn p := (ix p a).map (WithBot.unbotD 0)

variable {p}

lemma ix_eq {a : ℝ} (ha : 0 < a) (r : Ray p) : ix p a r = cursor p a r := by
  change ix p a r = (((ix p a r).unbotD 0 : ℤ) : BKF.Cut)
  obtain ⟨k,h⟩ := ix_coe r ha
  rw [h]; rfl

lemma cursor_mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (r : Ray p) :
    cursor p a r ≤ cursor p b r := by
  have := ix_mono r h
  rwa [ix_eq ha, ix_eq (ha.trans_le h), WithBot.coe_le_coe] at this

lemma cursor_bound {a : ℝ} (ha : p ≤ a) (r : Ray p) : 2 ≤ cursor p a r := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have : (↑(1 : ℤ) : BKF.Cut) < ix p a r := lt_ix.mpr (by
    rw [zpow_one]
    exact (mul_le_of_le_one_right pp.le r.h_le_one).trans ha)
  rw [ix_eq (pp.trans_le ha), WithBot.coe_lt_coe] at this
  omega

lemma panel_placed (p : ℕ) [Fact p.Prime] :
    ∀ᶠ b in boards, (panel p b).Placed b := by
  filter_upwards [boards_a (fun _ _ => p), boards_C (fun _ _ a _ => a),
    boards_B (fun _ _ _ _ c => c)] with b ha hc hb
  have a : 0 < b.a := lt_of_le_of_lt (Nat.cast_nonneg p) ha
  have c := a.trans hc
  exact Classical.epsilon_spec (show ∃ d : Panel p, d.Placed b from
    ⟨⟨cursor p b.a,cursor p b.C,cursor p b.B,
      fun r => (Int.zero_le_ofNat 2).trans (cursor_bound ha.le r),
      cursor_bound (ha.trans hc).le,cursor_mono a hc.le,cursor_mono c hb.le⟩,
     ix_eq a,ix_eq c,ix_eq (c.trans hb)⟩)

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
