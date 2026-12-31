module

public import OAI.NumberTheory.Langlands.Cyc.Contact
public import OAI.ArithmeticGeometry.Langlands.SharpChart.Sharp
public import OAI.NumberTheory.Langlands.Witt.Untilt
import OAI.NumberTheory.Langlands.Witt.Untilt.UntiltDepth
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-! Evaluating at a point of the cyclotomic disk. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Cyc

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {z a : K p}

abbrev Fiber (ha : Disk a) := Witt.Untilt ha.primitive

abbrev chart (ha : Disk a) : SharpChart p (Fiber ha) :=
  ⟨Witt.Untilt.eval ha.primitive, Witt.Untilt.norm_eval_teichmuller ha.primitive⟩

@[expose] def ev (ha : Disk a) : AinfC p →+* Fiber ha :=
  (unitBall _).subtype.comp (chart ha).eval

lemma ev_eq_zero (ha : Disk a) (x : AinfC p) : ev ha x = 0 ↔ B a ∣ x :=
  (Subtype.ext_iff (a1 := (chart ha).eval x) (a2 := 0)).symm.trans
    (Witt.Untilt.eval_eq_zero ..)

lemma ev_B (ha : Disk a) : ev ha (B a) = 0 := (ev_eq_zero ..).mpr dvd_rfl

lemma fiber_norm_p (ha : Good a) :
    ‖(p : Fiber ha.1)‖ = Real.exp (-v a) := by
  rw [Witt.Untilt.norm_p, ha.1.coeff_norm]
  exact ha.exp.symm

lemma norm_ev_teich (ha : Disk a) (x : O p) :
    ‖ev ha (WittVector.teichmuller p x)‖ = ‖x‖ := (chart ha).norm_teich x

lemma norm_ev_unit (ha : Disk a) (x : (AinfC p)ˣ) :
    ‖ev ha x.val‖ = 1 := unitBall.isUnit_iff.mp (x.isUnit.map (chart ha).eval)

lemma norm_ev_geom (ha : Disk a) (z : K p) :
    ‖ev ha (geom z)‖ = ‖ev ha (B z)‖ := by
  rw [← B_mul, map_mul, norm_mul, norm_ev_unit, mul_one]

lemma contact_iff_norm (hz : Disk z) (ha : Disk a) {q : ℝ} :
    Contact q z a ↔ ‖ev ha (B z)‖ ≤ Real.exp (-q) := by
  rw [← pRad_log (p := p)]
  change _ ↔ Deep p (Witt.Untilt.eval ha.primitive (B z)) _
  rw [Witt.Untilt.deep_eval_iff]
  exact ⟨fun ⟨u, hu⟩ => ⟨u.val, hu⟩, fun ⟨_, hu⟩ => Contact.of_mod hz ha hu⟩

lemma ev_E (ha : Disk a) (z : K p) :
    ev ha (E z) = (chart ha).sharp (1 + clip z) := rfl

lemma primitive_ev_E (ha : Good a) : IsPrimitiveRoot (ev ha.1 (E a)) p := by
  have h : ∑ i ∈ Finset.range p, ev ha.1 (E a) ^ i = 0 := by
    simp_rw [← map_pow, ← map_sum]
    rw [← geom, ← B_mul, map_mul, ev_B, zero_mul]
  have hg := geom_sum_mul (ev ha.1 (E a)) p
  rw [h, zero_mul, eq_comm, sub_eq_zero] at hg
  have hn : ev ha.1 (E a) ≠ 1 := by
    intro he
    simp only [he, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    rw [← norm_eq_zero, fiber_norm_p ha] at h
    exact Real.exp_ne_zero _ h
  simpa only [orderOf_eq_prime hg hn] using (IsPrimitiveRoot.orderOf (ev ha.1 (E a)))

lemma epsilon (ha : Good a) : (chart ha.1).Epsilon ((1 + clip a) ^ p) := by
  have h := primitive_ev_E ha
  rw [ev_E] at h
  unfold SharpChart.Epsilon
  rw [map_pow, SharpChart.root, pow_one]
  change _ ∧ (chart ha.1).sharp ((AG.pfrobEquiv _ p).symm (AG.pfrobEquiv _ p (1 + clip a))) ≠ 1
  rw [RingEquiv.symm_apply_apply]
  exact ⟨h.pow_eq_one, h.ne_one (Fact.out : p.Prime).one_lt⟩

open Polynomial

private lemma geom_prod {U : Type*} [Field U] {ζ : U}
    {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (x : U) :
    ∑ i ∈ Finset.range n, x ^ i =
      ∏ j : Fin (n-1), (x - ζ ^ (j.val + 1)) := by
  cases n with
  | zero => cases hn
  | succ n =>
    rw [Fin.prod_univ_eq_prod_range (fun i => x - ζ ^ (i+1)), Nat.add_sub_cancel]
    by_cases hx : x = 1
    · rw [hx, hζ.prod_one_sub_pow_eq_order]
      simp
    rw [geom_sum_eq hx, div_eq_iff (sub_ne_zero.mpr hx)]
    have h := congrArg (eval x) (X_pow_sub_C_eq_prod hζ hn (one_pow _))
    simpa [eval_prod, Finset.prod_range_succ'] using h

lemma norm_ev_B (ha : Good a) (z : K p) :
    ‖ev ha.1 (B z)‖ =
      ∏ j : Fin (p-1), ‖ev ha.1 (E z) - ev ha.1 (E a) ^ (j.val + 1)‖ := by
  rw [← norm_ev_geom, geom, map_sum]
  simp_rw [map_pow]
  rw [geom_prod (Fact.out : p.Prime).pos (primitive_ev_E ha), norm_prod]

end OAI.NumberTheory.Langlands.Cyc
