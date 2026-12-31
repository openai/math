module

public import OAI.NumberTheory.Langlands.Cyc.Action
public import OAI.NumberTheory.Langlands.Cyc.Evaluate
import OAI.NumberTheory.Langlands.Cyc.Near
import OAI.NumberTheory.Langlands.Witt.FrameZPow
import Mathlib.RingTheory.WittVector.Domain

/-!
The branches of a divisor: unit powers preserve the divisor itself,
permuting primitive roots through all finite conductors in its fiber.
-/

public section
namespace OAI.NumberTheory.Langlands.Cyc

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {z a : K p}

lemma step_nat (z : K p) (n : ℕ) : step n z = z ^ (p^n) := by
  rw [step, zpow_natCast, Witt.pfrobEquiv_pow_apply]

lemma E_step_nat (hz : Disk z) (n : ℕ) : E (step n z) = E z ^ (p^n) := by
  have h : 1 + clip (step n z) = (1 + clip z) ^ (p^n) := by
    apply Subtype.ext
    change 1 + (clip (step n z)).val = (1 + (clip z).val) ^ _
    rw [(hz.step _).clip_val, hz.clip_val, ← step_nat, map_add, map_one]
  rw [E, h, map_pow, E]

lemma E_action_nat (hz : Disk z) (n : ℕ) : E (action (n : ℤ_[p]) z) = E z ^ n := by
  have h : 1 + clip (action (n : ℤ_[p]) z) = (1 + clip z) ^ n := by
    apply Subtype.ext
    change 1 + (clip _).val = (1 + (clip z).val) ^ _
    rw [(hz.action _).clip_val, hz.clip_val, action_nat _ hz, add_sub_cancel]
  rw [E, h, map_pow, E]

lemma primitive_ev_step (ha : Good a) (n : ℕ) :
    IsPrimitiveRoot (ev ha.disk (E (step (-n) a))) (p^(n+1)) := by
  let x := ev ha.disk (E (step (-n) a))
  have hx : x^(p^n) = ev ha.disk (E a) := by
    rw [show x = _ from rfl, ← map_pow, ← E_step_nat (ha.disk.step _), ← step_add,
      add_neg_cancel, step_zero]
  have h := primitive_ev_E ha
  have ho : orderOf x = p^(n+1) := orderOf_eq_prime_pow
    (by rw [hx]; exact h.ne_one (Fact.out : p.Prime).one_lt)
    (by rw [pow_succ, pow_mul, hx, h.pow_eq_one])
  rw [← ho]
  exact IsPrimitiveRoot.orderOf _

lemma ev_E_action (ha : Good a) (hz : Disk z) (n : ℕ)
    (h : ev ha.disk (E z) ^ (p^n) = 1) (b : ℤ_[p]) :
    ev ha.disk (E (action b z)) =
      ev ha.disk (E z) ^ (PadicInt.toZModPow n b).val := by
  apply tendsto_nhds_unique
    ((continuousAt_eval_E ha (hz.action _)).tendsto.comp (tendsto_action b hz))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  have he := apprmod b hm
  rw [map_natCast] at he
  rw [Function.comp_apply, ← action_nat _ hz, E_action_nat hz, map_pow, ← he,
    ZMod.val_natCast]
  exact (pow_eq_pow_mod _ h).symm

lemma ev_step_pow (ha : Good a) (n : ℕ) (b : ℤ_[p]ˣ) :
    ev ha.disk (E (step (-n) (pow b a))) =
      ev ha.disk (E (step (-n) a)) ^ (PadicInt.toZModPow (n+1) b.val).val := by
  rw [← pow_step]
  exact ev_E_action ha (ha.disk.step _) _ (primitive_ev_step ha n).pow_eq_one _

lemma ev_pow_B (ha : Disk a) (b : ℤ_[p]ˣ) : ev ha (B (pow b a)) = 0 := by
  by_cases h : a = 0
  · subst a; rw [pow_at_zero, ev_B]
  have g : Good a := ⟨ha, h⟩
  have hr : IsPrimitiveRoot (ev ha (E (pow b a))) p := by
    have hp := primitive_ev_step g 0
    have hm := ev_step_pow g 0 b
    have hc := ZMod.val_coe_unit_coprime (Units.map (PadicInt.toZModPow 1).toMonoidHom b)
    simp only [Nat.cast_zero, neg_zero, step_zero] at hm
    rw [hm]
    simpa using hp.pow_of_coprime _ hc
  rw [← norm_eq_zero, ← norm_ev_geom, norm_eq_zero, geom, map_sum]
  simp_rw [map_pow]
  exact hr.geom_sum_eq_zero (Fact.out : p.Prime).one_lt

lemma Disk.pow (ha : Disk a) (b : ℤ_[p]ˣ) : Disk (pow b a) := ha.action b.val

lemma B_pow_assoc (ha : Disk a) (b : ℤ_[p]ˣ) : Associated (B a) (B (pow b a)) :=
  associated_of_dvd_dvd ((ev_eq_zero ..).mp (ev_pow_B ha b)) (by
    simpa using (ev_eq_zero ..).mp (ev_pow_B (ha.pow b) b⁻¹))

lemma contact_pow (ha : Disk a) (b : ℤ_[p]ˣ) (q : ℝ) : Contact q (pow b a) a :=
  (contact_iff_norm (ha.pow b) ha).mpr (by
    rw [ev_pow_B, norm_zero]
    exact (Real.exp_pos _).le)

lemma frob_mem_ideal (n : ℤ) {x : AinfC p} {q : ℝ} :
    (Witt.frob ^ n) x ∈ ideal p ((p : ℝ)^n * q) ↔ x ∈ ideal p q := by
  rw [ideal, mul_div_assoc, Witt.frob_zpow_mem_bracket]

lemma Contact.step {q : ℝ} (h : Contact q z a) (hz : Disk z) (ha : Disk a) (n : ℤ) :
    Contact ((p : ℝ)^n * q) (step n z) (step n a) := by
  obtain ⟨u, hu⟩ := h
  rw [← frob_mem_ideal n, map_sub, map_mul] at hu
  refine ⟨Units.map (Witt.frob ^ n).toMulEquiv.toMonoidHom u, ?_⟩
  rw [hz.B_step, ha.B_step]
  exact hu

end OAI.NumberTheory.Langlands.Cyc
