module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Kiosk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Installing stations and scheduling ties

The discrete layout of stop depths with reserves, installing
the circuit with its frequency ratios.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide J RoadRates
open scoped ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [Zoom]

namespace Circuit.Ok
variable {V Stop : Tablet} {C : Circuit V Stop} {G : K} {q : V → K} {H H' p : ℝ}

omit [Request] [Design] [Forecast] in
theorem lower_ratio (h : C.Ok G q H p) (g : 0 < G) (le : H' ≤ H) :
    C.Ok G q H' p :=
  { h with ratios := fun s =>
      (mul_le_mul_of_nonneg_right (K.real_strictMono.monotone le)
        (h.near.pos g _).le).trans (h.ratios s) }

end Circuit.Ok

theorem Kiosk.Good.lower_ratio {k : Kiosk} {H H' : ℝ} (h : k.Good H)
    (v : k.c.Valid) (le : H' ≤ H) : k.Good H' :=
  { h with ok := h.ok.lower_ratio v.G_pos le }

/-! ## Kiosk construction -/

namespace Layout

variable {c : Chance} {s : Choir}

theorem assemble [CircuitTheory] (v : c.Valid) (e : s.External c) (H : ℝ) :
    ∃ T, ∃ C : Circuit s.Voice T,
      C.Ok c.G (fun i => (s.front i).freq / c.mz) H c.circuitFee := by
  obtain ⟨a, b, ha, hb, r⟩ := e.ratios
  have fs : Lifts fun i => (s.front i).freq / c.mz := by
    simp only [div_eq_mul_inv]
    exact e.freq.mul (.const _)
  have fee : -(c.circuitFee / 1000) ≤ -c.η := by eprice [c.y.pos]
  refine CircuitTheory.make (by eprice [c.y.pos]) (v.G_low.mono (by eprice [c.y.pos]))
    v.G_pos v.G_int ?_ fs (fun i => (e.valid i).freq_int) b a hb ha ?_ (e.card.mono fee) H
  · refine ⟨10, by norm_num, fun i => ?_⟩
    obtain ⟨l, u⟩ := e.comparable i
    rw [map_ofNat]
    exact ⟨(div_le_iff₀' (by norm_num : 0 < (10 : K))).mp
      (by simpa [div_eq_mul_inv, mul_comm] using (le_div_iff₀ v.G_pos).mp l),
        (div_le_iff₀ v.G_pos).mp u⟩
  · exact fun i => ⟨(r i).int_b, (r i).int_a, (r i).pos_b.ne',
      (r i).height_b.mono fee, (r i).height_a.mono fee, (r i).approx.mono fee⟩

omit [Request] [Design] [Forecast] in
theorem integer_gap {x : K} (i : IntK x) (n : x ≠ 0) : Low 0 x := by
  refine ExactPrice.one.low.of_abs_le ?_
  rw [abs_one]
  rcases lt_or_gt_of_ne n with h | h
  · rw [abs_of_neg h]
    simpa using IntK.add_one_le .zero i.neg (neg_pos.mpr h)
  · rw [abs_of_pos h]
    simpa using IntK.add_one_le .zero i h

omit [Request] [Design] [Forecast] in
theorem spine {T : Tablet} {color : T → Bool} (h : Lifts color) :
    ∃ z : T → K, Lifts z ∧
      (∀ i, Low 0 (z i)) ∧ (∀ i, |z i| ≤ tabCard T) ∧
      (∀ i, if color i then z i < 0 else 0 < z i) ∧
      ∀ i j, i ≠ j → Low 0 (z i - z j) := by
  obtain ⟨e, he, hi, hr⟩ := TableTheory.enumerate (A := T)
  have bound (i) : IntK (e i) ∧ 0 ≤ e i ∧ e i < tabCard T :=
    (Set.ext_iff.mp hr _).mp ⟨i, rfl⟩
  let z i := if color i then -(e i + 1) else e i + 1
  have lift : Lifts z :=
    (h.eq (.const true)).if_then_else (he.add (.const 1)).neg (he.add (.const 1))
  have pos i : 0 < e i + 1 := add_pos_of_nonneg_of_pos (bound i).2.1 zero_lt_one
  have zz i : |z i| = e i + 1 := by
    dsimp only [z]
    split <;> simp only [abs_neg, abs_of_pos (pos i)]
  have int i : IntK (z i) := by
    dsimp only [z]
    split
    · exact ((bound i).1.add .one).neg
    · exact (bound i).1.add .one
  refine ⟨z, lift, fun i => integer_gap (int i)
    (abs_pos.mp (by rw [zz]; exact pos i)), ?_, ?_, ?_⟩
  · intro i
    rw [zz]
    exact (bound i).1.add_one_le int_tabCard (bound i).2.2
  · intro i
    dsimp only [z]
    split
    · exact neg_neg_of_pos (pos i)
    · exact pos i
  · intro i j n
    refine integer_gap ((int i).sub (int j)) (sub_ne_zero.mpr fun heq => n (hi ?_))
    exact add_right_cancel (b := 1) (by rw [← zz, ← zz, heq])

theorem install_kiosk [CircuitTheory] (v : c.Valid) (e : s.External c) (H : ℝ) :
    ∃ k : Kiosk, k.c = c ∧ k.outside = s ∧ k.Good H ∧ k.Good 0 := by
  obtain ⟨T, C, h⟩ := assemble v e (max H 0)
  obtain ⟨z, lift, lo, hi, sign, sep⟩ := spine h.lift_color
  let u := mon (c.ω * 0.275)
  let p := c.ω * (0.4 - κ)
  let k : Kiosk := ⟨c, s, T, C, fun i => u + mon p * z i⟩
  suffices g : k.Good (max H 0) from
    ⟨k, rfl, rfl, g.lower_ratio v (le_max_left ..), g.lower_ratio v (le_max_right ..)⟩
  refine ⟨h, (LiftsOn.const _).add ((LiftsOn.const _).mul lift), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change Price (c.ω * _) (u + _ - u)
    rw [add_sub_cancel_left]
    have zc := h.stations.of_abs_le ((hi i).trans (le_abs_self _))
    exact ((Price.mon p).mul zc).mono (by dsimp only [p]; eprice [c.y.pos])
  · intro i
    change Low p (u + _ - u)
    rw [add_sub_cancel_left]
    simpa only [add_zero] using (ExactPrice.mon p).low.mul (lo i)
  · intro i j n
    change Low p (u + _ - (u + _))
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    simpa only [add_zero] using (ExactPrice.mon p).low.mul (sep i j n)
  · intro i s
    change (if C.color i then HalfBelt.gate else .wire) = .wire at s
    have b := sign i
    split at b <;> simp_all only [ite_true, ite_false, reduceCtorEq]
    exact lt_add_of_pos_right u (mul_pos (mon_pos _) b)
  · intro i s
    change (if C.color i then HalfBelt.gate else .wire) = .gate at s
    have b := sign i
    split at b <;> simp_all only [ite_true, ite_false, reduceCtorEq]
    exact add_lt_of_neg_right u (mul_neg_of_pos_of_neg (mon_pos _) b)

end Layout

/-! ## Keys and integrality -/

namespace Gateway
variable {f : Gateway}

private theorem apart (e : f.outside.External f.c) :
    f.road.freqS.Apart f.pay f.c.wall := by
  constructor
  · rintro (i | _) h
    · exact (e.valid i).freq_pos.ne'
    · exact (h trivial).elim
  · intro i j a b hi hj ha hb na eq
    rcases i with i | _
    case inr => exact (hi trivial).elim
    rcases j with j | _
    case inr => exact (hj trivial).elim
    have le : f.c.wall ≤ f.c.m.v 241.5 := by eprice []
    rw [zsmul_eq_mul, zsmul_eq_mul] at eq
    exact congrArg Sum.inl (e.unique (ha.trans le) (hb.trans le) na eq)

section
omit [Request] [Design] [Forecast]

theorem sum_int {A : Type} (s : Finset A) {x : A → K} (h : ∀ i, IntK (x i)) :
    IntK (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem word_int {A : Type} (w : Word A) {x : A → K} (h : ∀ i, IntK (x i)) :
    IntK (w.dot x) :=
  sum_int _ fun i => by
    simpa only [zsmul_eq_mul] using (IntK.intCast (w i)).mul (h i)

end

theorem keyed (v : f.c.Valid) (e : f.outside.External f.c)
    (k : f.key.Good f.c.wall) (n : f.Nails f.g) (p : f.Pins)
    (s : f.road.orchestra.Sound f.c) (d : ∀ i, (f.arrow i).chirp.freq = 0) :
    f.road.Keyed := by
  refine ⟨k, ?_, apart e, ?_⟩
  · intro τ
    rw [f.read_cost, f.bill_zero]
    · change 0 - ∑ i, (f.arrow (τ, i)).chirp.freq = 0
      simp [d]
    · intro i
      change (f.front (f.carrier i)).freq = _
      exact (p.freq i).trans (n.freq_crew _).symm
  · have pay {x : K} (h : IntK (x / f.c.mz)) : IntK x := by
      simpa only [div_mul_cancel₀ _ v.mz_pos.ne'] using h.mul v.mz_int
    intro ℓ
    rw [Road.freq, Score.read]
    refine ((word_int _ ?_).add (word_int _ fun i => pay (s.valid i).freq_int)).add
      (word_int _ fun i => pay (n.mesh i))
    intro i
    change IntK (f.arrow i).chirp.freq
    rw [d]
    exact .zero

end Gateway

theorem Kiosk.Nails.sum_coarse {k : Kiosk} {g : k.Needles} (n : k.Nails g) (p : k.Port) :
    IntK ((k.crew p).dot (fun i => (g i).tone) / k.c.y.time.coarse) := by
  rw [k.crew_dot]
  let x := fun b => ∑ i : Fin k.c.singers, (g (p.1, b, i)).tone
  have u (b) : IntK (x b / k.c.y.time.coarse) := n.coarse _ b
  unfold tap
  split
  · exact u 0
  split
  · exact u 1
  · rw [add_div]; exact (u 0).add (u 1)

theorem Press.bill_coarse {p : Press} {g : p.Needles} {t : p.Carrier → K} (v : p.c.Valid)
    (s : ∀ i, IntK (t i / p.c.y.time.inherited)) (n : p.Nails g) (τ : p.Txn) :
    IntK (p.bill t (fun i => (g i).tone) τ / p.c.y.time.coarse) := by
  obtain ⟨_, time⟩ := v.time
  have u (i) : IntK (t i / p.c.y.time.coarse) := by
    simpa only [← mul_div_assoc, div_mul_cancel₀ _ time.inherited_pos.ne'] using
      (s i).mul time.coarse_div
  rcases τ with i | a
  · rw [bill_inl, zero_div]; exact .zero
  · rw [bill_inr, nsmul_eq_mul, mul_div_assoc, sub_div]
    exact (.mul (.natCast _) ((u _).sub (n.sum_coarse _)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
