module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Memory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Record
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Supply

/-!
Tools for closing up supply estimates and copying stock.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}
variable [Finite L] {c : LocalScene p N} {K : Kit c.s p N L}
  {T : Stamp c.s p N L}
variable [Process] [Helpers] {P : Probe c.D.data L} {x : Book N} {b : ℝ}

theorem Available.of_all_lt {v} (h : ∀ d < b, Available c P K ⟨x,d,v⟩) :
    Available c P K ⟨x,b,v⟩ := by
  obtain ⟨a,ha⟩ := exists_lt b
  refine .of_token (h a ha).good (h a ha).proper ?_
  intro M _ g H hg hs T ht
  apply Probe.le_of_le_shift
  intro ε hε
  have h' := (h (b - ε) (sub_lt_self b hε)).context g hg hs
  refine le_trans ?_ (Probe.shift_mono (h'.token_le ht) le_rfl)
  refine total_thin hg (h'.paid.legal.pair ht) (.pair ?_ ht) (.pair_right ?_ _)
  · exact (Offer.token_legal _ _).mpr h'.proper
  · refine .equiv (.refl _) (.refl Bool) (fun _ _ _ => id) ?_
      (fun _ _ => Eventually.of_forall fun _ => rfl)
    rintro (_|_)
    · exact le_add_of_nonneg_right hε.le
    · exact (sub_add_cancel b ε).symm.le

theorem Supply.of_all_lt {Z} (h : ∀ d < b, Supply c P K x Z d) :
    Supply c P K x Z b := by
  refine .of_pos fun q hq => ?_
  unfold Offer.step
  apply Available.of_all_lt
  intro d hd
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  have h' := (h (d/q) ((div_lt_iff₀' hp).mpr hd)).step q
  rw [Offer.step, mul_div_cancel₀ d hp.ne'] at h'
  exact h'

theorem Charge.copy_slate (hK : K.Good) {t : ℝ} {k : L → L}
    (hk : K.Control (0,t) k) (u : ℝ) :
    Charge c P K (slate (0,u) k) (|t-u| * Glass.height L) where
  good := hK
  legal := Kit.legal_slate
  bound g _ hg hs T ht := by
    rw [pull_slate,total_add_slate hg ht]
    have h := Probe.pull_mono g (Glass.copy c k t u)
    rw [Probe.pull_shift, ← State.val_pull, ← State.val_pull, c.D.pull_record, c.D.pull_record] at h
    refine (mul_le_mul_left h _).trans ?_
    rw [Probe.shift_mul]
    exact Probe.shift_mono (record_mul_total hg ht ((hk.pull g).extend hs)).le le_rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
