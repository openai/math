module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Eval

/-!
# Soundness of the polynomial arithmetic

`Encl v p x` is our workhorse relation for enclosures. It refers to
a particular evaluation point `v`, and absorbs box validity, argument
validity, and arithmetic success as hypotheses. As a result it is
easy to apply compositionally. Only when *using* an enclosure (say, to
get a final error estimate) do we have to know that `p.ok` passed,
that `v` really is valid and so on.

This file covers the ring operations and linear transformations.
For the more specialized residual tests (reciprocal and square root)
see `Evaluator`. See `Poly` for algorithm definitions and `Eval` for
packed polynomial evaluation and raw estimates.

In addition to enclosing the true value at `v`, we maintain some
internal validity: e.g. the `bound` field implies a bound on the
sum of (absolute values of) coefficients. This is a very coarse
bound, mainly to ensure additions don't cause coefficient
overflows; for multiplication we use tighter checks.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

open Kronecker Finset

variable {a b : Box} {v : Vars} {p q : Poly b} {x y : Jet}

namespace Kronecker

/-- Internal invariant for an enclosure. -/
structure Sound (v : Vars) (p : Poly b) (x : Jet) : Prop where
  ok : p.ok
  weight_le : weight b.size p.bits ≤ p.bound
  near : Near ((scale : ℝ) • x) (raw b p.bits v) p.err

end Kronecker

/-- Polynomial enclosure at the given arguments. -/
structure Encl (v : Vars) (p : Poly b) (x : Jet) : Prop where
  sound : b.Good → v.Valid → p.ok → Sound v p x

theorem Poly.ok_iff : p.ok ↔ p.bound ≤ productLimit := Iff.of_eq Nat.ble_eq

namespace Kronecker

theorem Sound.small (h : Sound v p x) : weight b.size p.bits ≤ productLimit :=
  h.weight_le.trans (Poly.ok_iff.mp h.ok)

theorem Sound.mag_eq (h : Sound v p x) : p.mag = weight b.size p.bits + p.err := by
  rw [Poly.mag, normSlots_eq h.small]; rfl

theorem Sound.mag_le (h : Sound v p x) (hv : v.Valid) : ‖(scale : ℝ) • x‖ ≤ p.mag := by
  rw [h.mag_eq]
  exact h.near.norm_left (norm_raw hv ..)

theorem Sound.center (h : Sound v p x) : ‖x - p.center.eval v‖ ≤ units p.err := by
  rw [← Near.units_iff, Packed.scale_eval]
  exact h.near

theorem guard_pass {s : Bool} {n} (h : guarded s n ≤ productLimit) :
    s ∧ guarded s n = n := by
  cases s
  · exact (Nat.not_succ_le_self _ h).elim
  · exact ⟨rfl, rfl⟩

end Kronecker

/-- Bound jet norm by enclosure magnitude, if all checks pass. -/
theorem Encl.mag (h : Encl v p x) (hb : b.Good) (hv : v.Valid) (ok : p.ok) :
    ‖x‖ ≤ units p.mag := by
  rw [units.le_units, ← norm_scaled]
  exact (h.sound hb hv ok).mag_le hv

theorem Encl.congr (h : Encl v p x) (eq : x = y) : Encl v p y := eq ▸ h

theorem Kronecker.Sound.pad (h : Sound v p x) {e} (he : ‖y - x‖ ≤ units e) :
    Sound v (p.pad e) y := by
  refine ⟨h.ok, h.weight_le, ?_⟩
  change Near _ _ (p.err + e)
  rw [Nat.add_comm]
  exact (Near.units_iff.mpr he).trans h.near

theorem Encl.pad (h : Encl v p x) {e} (he : ‖y - x‖ ≤ units e) :
    Encl v (p.pad e) y :=
  ⟨fun hb hv ok ↦ (h.sound hb hv ok).pad he⟩

theorem Encl.pad_self (h : Encl v p x) (e) : Encl v (p.pad e) x :=
  h.pad (by rw [sub_self, norm_zero]; exact units.nonneg _)

theorem Encl.pad_add (h : Encl v p x) {e} (he : ‖y‖ ≤ units e) :
    Encl v (p.pad e) (x + y) :=
  h.pad (by rwa [add_sub_cancel_left])

/-! ### Inputs -/

namespace Kronecker

theorem Sound.shift (hv : v.Valid) {k : Jet} (hk : ‖k - v.h‖ ≤ driftLimit)
    (h : Sound { v with h := k } p x) : Sound v (p.pad 1) x :=
  ⟨h.ok, h.weight_le, h.near.trans (near_shift_h hv hk h.small)⟩

theorem Sound.exact (h : Sound v p x) (he : p.err = 0) : p.center.eval v = x := by
  have h' := h.center
  rw [he, units.zero] at h'
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h')).symm

variable {r : Packed b}

theorem input_weight (ok : r.poly.ok) :
    weight b.size r.bits ≤ r.poly.bound := by
  obtain ⟨ht, eq⟩ : tinySlots b.size r.bits ∧ r.poly.bound = b.size * tiny :=
    guard_pass (Poly.ok_iff.mp ok)
  rw [eq]
  calc
    _ ≤ ∑ _i ∈ range b.size, tiny := sum_le_sum fun _ hi ↦ tinySlots_bound ht (mem_range.mp hi)
    _ = b.size * tiny := by rw [sum_const, card_range]; rfl

theorem sound_input (ok : r.poly.ok) : Sound v r.poly (r.eval v) := by
  refine ⟨ok, input_weight ok, ?_⟩
  rw [Packed.scale_eval]
  exact Near.refl _

/-- Differentiating input data is exact if the checks pass. -/
theorem sound_dt (hb : b.Good) (ok : r.dt.ok) : Sound v r.dt (r.evalDt v) := by
  have ok' : r.poly.ok := Poly.ok_iff.mpr
    ((Nat.le_mul_of_pos_left _ hb.t.1).trans (Poly.ok_iff.mp ok))
  have h : b.t * weight b.size r.bits ≤ r.dt.bound :=
    Nat.mul_le_mul_left b.t (input_weight ok')
  have store := dOuter_spec hb (h.trans (Poly.ok_iff.mp ok))
  have he : raw b r.dt.bits v = rawDt b r.bits v :=
    dot_idx (D := Deg.lowerT) store _ (fun _ hd _ ↦ fits_lowerT (mem_terms.mp hd))
  refine ⟨ok, store.weight_le.trans ((mass_dcoef ..).trans h), ?_⟩
  rw [he, Packed.scale_evalDt]
  exact Near.refl _

end Kronecker

namespace Packed

theorem encl (r : Packed b) : Encl v r.poly (r.eval v) :=
  ⟨fun _ _ ↦ sound_input⟩

theorem encl_dt (r : Packed b) : Encl v r.dt (r.evalDt v) :=
  ⟨fun hb _ ↦ sound_dt hb⟩

/-- Input data, allowing a tiny drift in `h`. -/
theorem encl_shift (r : Packed b) {h : Jet} (hh : ‖h - v.h‖ ≤ driftLimit) :
    Encl v (r.poly.pad 1) (r.eval { v with h }) :=
  ⟨fun _ hv ok ↦ (sound_input ok).shift hv hh⟩

theorem encl_dt_shift (r : Packed b) {h : Jet} (hh : ‖h - v.h‖ ≤ driftLimit) :
    Encl v (r.dt.pad 1) (r.evalDt { v with h }) :=
  ⟨fun hb hv ok ↦ (sound_dt hb ok).shift hv hh⟩

/-- Using input data for masses only. -/
theorem encl_mass (r : Packed b) {m y : ℝ}
    (hm : v.m = Jet.ofReal m) (hy : v.y = Jet.ofReal y)
    (hs : b.s = 1) (ht : b.t = 1) :
    Encl v (r.poly.slice false) (Jet.ofReal (r.evalMass m y)) := by
  refine ⟨fun _ _ ok ↦ ?_⟩
  have hw := input_weight (r := r) ok
  obtain ⟨hw', he⟩ := slice_spec (x := r.poly) (hw.trans (Poly.ok_iff.mp ok)) false v
  refine ⟨ok, hw'.trans hw, ?_⟩
  rw [he, layer_mass _ _ hm hy hs ht, evalMass, evalReal,
    Algebra.smul_def, ← map_mul, mul_inv_cancel_left₀ scale_pos'.ne']
  exact Near.refl _

end Packed

/-! ### Atoms -/

namespace Kronecker

private theorem atom (ok : p.ok) (d : Deg) (hd : fits b d)
    (bits : p.bits = p.bound * base (idx b d)) (err : p.err = 0)
    (he : (scale : ℝ) • x = (p.bound : ℝ) • mon v d) :
    Sound v p x := by
  let c : Deg → ℤ := fun _ ↦ p.bound
  have hw : mass {d} c ≤ p.bound := by
    rw [mass, sum_singleton, show c d = ↑p.bound from rfl, Int.natAbs_natCast]
  have hs : Stores b.size p.bits {d} c (idx b) :=
    ⟨by rw [serial, sum_singleton, bits, Nat.cast_mul], hw.trans (Poly.ok_iff.mp ok)⟩
  have ev : raw b p.bits v = ∑ i ∈ ({d} : Finset Deg), c i • mon v i :=
    dot_idx (D := id) hs _ fun i hi _ ↦ (mem_singleton.mp hi).symm ▸ hd
  refine ⟨ok, hs.weight_le.trans hw, ?_⟩
  rw [he, ev, sum_singleton, ← Int.cast_smul_eq_zsmul ℝ, show c d = ↑p.bound from rfl,
    Int.cast_natCast, err]
  exact Near.refl _

end Kronecker

namespace Encl

theorem lit (n : ℕ) : Encl v (Poly.lit (b := b) n) (Jet.ofReal (units n)) := by
  refine ⟨fun hb _ ok ↦ atom ok 0 (fits_zero hb)
    (by rw [idx_zero, base_zero, mul_one]; rfl) rfl ?_⟩
  rw [mon_zero, Algebra.smul_def, ← map_mul, units.cancel,
    Algebra.smul_def, mul_one]
  rfl

theorem zero : Encl v (0 : Poly b) 0 :=
  (lit 0).congr (by rw [units.zero, map_zero])

theorem one : Encl v (1 : Poly b) 1 :=
  (lit scale).congr (by rw [units.scale, map_one])

private theorem indet {len i : ℕ} (d : Deg)
    (fit : b.Good → 2 ≤ len → fits b d)
    (hi : idx b d = i) (he : mon v d = x) :
    Encl v (Poly.indet (b := b) len i) x := by
  refine ⟨fun hb _ ok ↦ ?_⟩
  obtain ⟨h, eq⟩ : Nat.ble 2 len ∧ (Poly.indet (b := b) len i).bound = scale :=
    guard_pass (Poly.ok_iff.mp ok)
  rw [Nat.ble_eq] at h
  exact atom ok d (fit hb h) (by rw [hi, eq]; rfl) rfl (by rw [he, eq])

private theorem step_eq (n : ℕ) : 0 + n * 1 = n := by rw [zero_add, mul_one]

theorem varM : Encl v (Poly.varM (b := b)) v.m :=
  indet ⟨1, 0, 0, 0, 0⟩ (fun hb h ↦ ⟨⟨⟨⟨h, hb.y.1⟩, hb.s.1⟩, hb.t.1⟩, by decide⟩)
    rfl (by simp [mon, mon₄])

theorem varY : Encl v (Poly.varY (b := b)) v.y :=
  indet ⟨0, 1, 0, 0, 0⟩ (fun hb h ↦ ⟨⟨⟨⟨hb.m.1, h⟩, hb.s.1⟩, hb.t.1⟩, by decide⟩)
    (step_eq _) (by simp [mon, mon₄])

theorem varS : Encl v (Poly.varS (b := b)) v.s :=
  indet ⟨0, 0, 1, 0, 0⟩ (fun hb h ↦ ⟨⟨⟨⟨hb.m.1, hb.y.1⟩, h⟩, hb.t.1⟩, by decide⟩)
    (step_eq _) (by simp [mon, mon₄])

theorem varT : Encl v (Poly.varT (b := b)) v.t :=
  indet ⟨0, 0, 0, 1, 0⟩ (fun hb h ↦ ⟨⟨⟨⟨hb.m.1, hb.y.1⟩, hb.s.1⟩, h⟩, by decide⟩)
    (step_eq _) (by simp [mon, mon₄])

theorem varH : Encl v (Poly.varH (b := b)) v.h :=
  indet ⟨0, 0, 0, 0, 1⟩ (fun hb h ↦ ⟨⟨⟨⟨hb.m.1, hb.y.1⟩, hb.s.1⟩, hb.t.1⟩, h⟩)
    (step_eq _) (by simp [mon, mon₄])

end Encl

/-! ### Addition and subtraction -/

theorem Poly.add_ok (ok : (p + q).ok) : p.ok ∧ q.ok :=
  have h : p.bound + q.bound ≤ productLimit := Poly.ok_iff.mp ok
  ⟨Poly.ok_iff.mpr ((Nat.le_add_right ..).trans h),
   Poly.ok_iff.mpr ((Nat.le_add_left ..).trans h)⟩

theorem Poly.sub_ok (ok : (p - q).ok) : p.ok ∧ q.ok := Poly.add_ok ok

namespace Kronecker

private theorem add_mass (b : Box) (r s : ℕ) :
    mass (terms b) (fun d ↦ entry b r d + entry b s d) ≤
      weight b.size r + weight b.size s := by
  rw [← mass_entry, ← mass_entry, mass, mass, mass, ← sum_add_distrib]
  exact sum_le_sum fun _ _ ↦ Int.natAbs_add_le ..

theorem Sound.add (h : Sound v p x) (k : Sound v q y) (ok : (p + q).ok) :
    Sound v (p + q) (x + y) := by
  let c d := entry b p.bits d + entry b q.bits d
  have hw : mass (terms b) c ≤ (p + q).bound :=
    (add_mass ..).trans (Nat.add_le_add h.weight_le k.weight_le)
  have hs : Stores b.size (p + q).bits (terms b) c (idx b) := by
    change Stores _ (p.bits + q.bits) _ _ _
    refine ⟨?_, hw.trans (Poly.ok_iff.mp ok)⟩
    dsimp only [c]
    rw [Nat.cast_add, serial_add]
    exact (rep_terms ..).add (rep_terms ..)
  have ev : raw b (p + q).bits v = raw b p.bits v + raw b q.bits v := by
    refine (dot_idx (D := id) hs _ (fun _ hd _ ↦ mem_terms.mp hd)).trans ?_
    simp only [c, add_smul, id_eq, raw, dot, sum_add_distrib]
  refine ⟨ok, hs.weight_le.trans hw, ?_⟩
  rw [smul_add, ev]
  exact h.near.add k.near

theorem Sound.neg (h : Sound v p x) : Sound v (-p) (-x) := by
  have hs := (stores_terms h.small).neg
  have hw : mass (terms b) (fun d ↦ -entry b p.bits d) = weight b.size p.bits := by
    simp only [← mass_entry (b := b), mass, Int.natAbs_neg]
  have ev : raw b (-p).bits v = -raw b p.bits v := by
    refine (dot_idx (D := id) hs _ (fun _ hd _ ↦ mem_terms.mp hd)).trans ?_
    simp only [id_eq, neg_smul, sum_neg_distrib, raw, dot]
  refine ⟨h.ok, hs.weight_le.trans (hw.trans_le h.weight_le), ?_⟩
  rw [smul_neg, ev]
  exact h.near.neg

end Kronecker

theorem Encl.add (h : Encl v p x) (k : Encl v q y) :
    Encl v (p + q) (x + y) :=
  ⟨fun hb hv ok ↦
    (h.sound hb hv (Poly.add_ok ok).1).add (k.sound hb hv (Poly.add_ok ok).2) ok⟩

theorem Encl.neg (h : Encl v p x) : Encl v (-p) (-x) :=
  ⟨fun hb hv ok ↦ (h.sound hb hv ok).neg⟩

theorem Encl.sub (h : Encl v p x) (k : Encl v q y) :
    Encl v (p - q) (x - y) :=
  (h.add k.neg).congr (sub_eq_add_neg ..).symm

/-! ### Halving and multiplication -/

namespace Kronecker

/-- Common part of a rounding operation. `budget` asks for a status
bound, taking into account possible doubling of coefficient magnitude due
to rounding. `err` charges half a unit per coefficient to the error budget. -/
private theorem round_sound {k r e : ℕ} (hv : v.Valid)
    (ok : p.ok) (bits : p.bits = roundSlots b.size k r)
    (hk : 0 < k) (hk' : k ≤ prec)
    (hw : weight b.size r ≤ productLimit)
    (budget : 2 * weight b.size r ≤ 2 ^ k * p.bound)
    (h : Near ((↑(2 ^ k : ℕ) : ℝ) • ((scale : ℝ) • x)) (raw b r v) e)
    (err : e + 2 ^ k * b.n₄ ≤ 2 ^ k * p.err) :
    Sound v p x := by
  have hk2 : 0 < 2 ^ k := Nat.two_pow_pos _
  refine ⟨ok, ?_, ?_⟩
  · rw [bits]
    exact Nat.le_of_mul_le_mul_left ((roundSlots_weight hk hk' hw).trans budget) hk2
  · rw [bits]
    exact Near.unscale hk2 ((h.trans (near_round hv hk hk' hw)).mono err)

private theorem half_cost (e n : ℕ) :
    e + 2 * n ≤ 2 * ((e + 1) / 2 + n) := by omega

end Kronecker

theorem Encl.half (h : Encl v p x) : Encl v p.half (Ops.half x) := by
  refine ⟨fun hb hv ok ↦ ?_⟩
  have hs := h.sound hb hv ok
  refine round_sound hv ok rfl (by decide) (by decide) hs.small
    (Nat.mul_le_mul_left 2 hs.weight_le) ?_ (half_cost p.err b.n₄)
  rw [Jet.ops_half, pow_one, Nat.cast_ofNat, smul_comm (scale : ℝ), smul_inv_smul₀ two_ne_zero]
  exact hs.near

namespace Kronecker

private theorem mul_flags (ok : (p * q).ok) :
    ((p.ok ∧ q.ok) ∧
      total (margins b p.bits) * total (margins b q.bits) ≤ productLimit) ∧
    (p * q).bound = tiny := by
  rw [← Nat.ble_eq, ← Bool.and_eq_true, ← Bool.and_eq_true]
  exact guard_pass (Poly.ok_iff.mp ok)

theorem div_succ_cover (e : ℕ) {n : ℕ} (hn : 0 < n) : e ≤ n * (e / n + 1) := by
  rw [Nat.mul_comm]
  exact ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)).le

private theorem mul_cost (e n : ℕ) :
    e + scale * n ≤ scale * ((e >>> prec) + 1 + n) := by
  rw [mul_add, Nat.shiftRight_eq_div_pow]
  exact Nat.add_le_add_right (div_succ_cover e scale_pos) _

end Kronecker

theorem Poly.mul_ok (ok : (p * q).ok) : p.ok ∧ q.ok :=
  (mul_flags ok).1.1

theorem Encl.mul (h : Encl v p x) (k : Encl v q y) :
    Encl v (p * q) (x * y) := by
  refine ⟨fun hb hv ok ↦ ?_⟩
  obtain ⟨⟨⟨hp, hq⟩, hw⟩, he⟩ := mul_flags ok
  have hs := h.sound hb hv hp
  have ks := k.sound hb hv hq
  have ep := total_eq hb hs.small
  have eq := total_eq hb ks.small
  rw [ep, eq] at hw
  have ws := (stores_mul hw).weight_le.trans ((mass_cross ..).trans_le hw)
  have hn := (hs.near.mul ks.near (norm_raw hv ..) (norm_raw hv ..)).trans
    (near_raw_mul hb hv hs.small ks.small hw)
  rw [← ep, ← eq, smul_mul_assoc, mul_smul_comm] at hn
  refine round_sound hv ok rfl (by decide) le_rfl ws ?_ hn (mul_cost ..)
  rw [he]
  exact (Nat.mul_le_mul_left 2 ws).trans (by decide)

/-! ### Flipping and endpoints -/

theorem Encl.flipH (h : Encl v.flip p x) : Encl v p.flipH x := by
  refine ⟨fun hb hv ok ↦ ?_⟩
  have hs := h.sound hb hv.flip ok
  obtain ⟨hw, he⟩ := flip_spec hs.small v
  refine ⟨ok, hw.trans hs.weight_le, ?_⟩
  rw [he]
  exact hs.near

def Vars.edge (v : Vars) (right : Bool) : Vars :=
  { v with t := Jet.ofReal (cond right 1 (-1)) }

theorem Vars.Valid.edge (hv : v.Valid) (right) : (v.edge right).Valid := by
  refine hv.setT ?_
  cases right <;> simp only [Bool.cond_false, Bool.cond_true, map_neg, map_one,
    norm_neg, norm_one, le_refl]

theorem Box.Good.edge (hb : b.Good) : b.edge.Good :=
  ⟨hb.m, hb.y, hb.s, (show Len 1 from ⟨by decide, by decide⟩)⟩

namespace Kronecker

private theorem mon_edge (v : Vars) (d : Deg) (right) :
    (endpoint right ^ d.t) • mon v d.edge = mon (v.edge right) d := by
  have e : (endpoint right : Jet) = Jet.ofReal (cond right 1 (-1)) := by
    cases right <;> simp only [endpoint, Bool.cond_false, Bool.cond_true, Int.cast_neg,
      Int.cast_one, map_neg, map_one]
  rw [zsmul_eq_mul, Int.cast_pow, e]
  dsimp only [mon, mon₄, Deg.edge, Vars.edge]
  rw [pow_zero, mul_one, ← mul_assoc, mul_comm (_ ^ d.t)]

end Kronecker

theorem Encl.edge {right : Bool} (h : Encl (v.edge right) p x) (hb : b.Good) :
    Encl v (p.edge right) x := by
  refine ⟨fun _ hv ok ↦ ?_⟩
  have hs := h.sound hb (hv.edge right) ok
  have store := atOuter_spec right hb hs.small
  have e : raw b.edge (p.edge right).bits v = raw b p.bits (v.edge right) := by
    refine (dot_idx (D := Deg.edge) store _
      (fun _ hd _ ↦ fits_edge (mem_terms.mp hd))).trans ?_
    exact sum_congr rfl fun d _ ↦ by rw [edgeCoef, mul_comm, mul_smul, mon_edge]
  refine ⟨ok, store.weight_le.trans ((mass_edgeCoef ..).trans_le hs.weight_le), ?_⟩
  rw [e]
  exact hs.near

/-! ### Resize -/

namespace Kronecker

private theorem larger_fits (h : a.fitsIn b) {d : Deg} (hd : fits a d) : fits b d := by
  simp only [Box.fitsIn, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨hm, hy⟩, hs⟩, ht⟩ := h
  obtain ⟨⟨⟨⟨m, y⟩, s⟩, t⟩, h⟩ := hd
  exact ⟨⟨⟨⟨m.trans_le hm, y.trans_le hy⟩, s.trans_le hs⟩, t.trans_le ht⟩, h⟩

end Kronecker

theorem Encl.resize {r : Poly a} (h : Encl v r x) (ha : a.Good) :
    Encl v (r.resize b) x := by
  refine ⟨fun hb hv ok ↦ ?_⟩
  have hs := h.sound ha hv ok
  let keep := {d ∈ terms a | fits b d}
  let drop := {d ∈ terms a | ¬fits b d}
  let c := entry a r.bits
  let q := (r.resize b).bits
  have store : Stores b.size q keep c (idx b) :=
    resizeBits_spec ha hb hs.small
  have e : mass keep c + mass drop c = weight a.size r.bits :=
    (sum_filter_add_sum_filter_not ..).trans (mass_entry ..)
  have w := store.weight_le.trans ((Nat.le_add_right ..).trans_eq e)
  refine ⟨ok, w.trans hs.weight_le, ?_⟩
  have n : Near (raw a r.bits v) (raw b q v) (mass drop c) := by
    have eq : raw b q v = ∑ d ∈ keep, c d • mon v d :=
      dot_idx (D := id) store _ (fun _ hd _ ↦ (mem_filter.mp hd).2)
    have sum : (∑ d ∈ keep, c d • mon v d) + ∑ d ∈ drop, c d • mon v d = raw a r.bits v :=
      sum_filter_add_sum_filter_not ..
    rw [Near, eq, ← sum, add_sub_cancel_left]
    exact norm_terms hv ..
  refine (hs.near.trans n).mono ?_
  change _ ≤ cond (a.fitsIn b) r.err (r.mag - normSlots b.size q)
  cases hl : a.fitsIn b
  · rw [Bool.cond_false, hs.mag_eq, ← e, normSlots_eq (w.trans hs.small)]
    apply Nat.le_sub_of_add_le
    exact (Nat.add_le_add_left store.weight_le _).trans_eq (by ac_rfl)
  · have em : drop = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun d hd ↦
        (mem_filter.mp hd).2 (larger_fits hl (mem_terms.mp (mem_filter.mp hd).1))
    rw [Bool.cond_true, em, mass, sum_empty, add_zero]

/-! ### Positivity test

A positive lower bound also controls inverse norm: the check means
the enclosure is contained in a sufficiently small ball around a
positive real constant (not just that its first component is in the
right half-plane).
-/

theorem Jet.fst_re_le (x : Jet) : x.fst.re ≤ ‖x‖ :=
  (Complex.re_le_norm _).trans x.norm_fst_le

theorem Jet.Pos.of_scale {x : Jet} {r : ℝ} (hr : 0 < r) (hx : (r • x).Pos) : x.Pos := by
  rw [Jet.Pos, Jet.fst_rmul, Complex.real_smul, Complex.re_ofReal_mul] at hx
  exact pos_of_mul_pos_right hx hr.le

namespace Kronecker

structure Lower (x : Jet) (z : ℝ) : Prop where
  re : z ≤ x.fst.re
  mul : ∀ y : Jet, z * ‖y‖ ≤ ‖x * y‖

theorem Lower.pos {z : ℝ} (h : Lower x z) (hz : 0 < z) : x.Pos :=
  hz.trans_le h.re

private theorem lower_of_ball {c r : ℝ}
    (h : ‖Jet.ofReal c - x‖ ≤ r) : Lower x (c - r) where
  re := sub_le_comm.mp ((Jet.fst_re_le _).trans h)
  mul y := by
    have a := norm_sub_norm_le (Jet.ofReal c * y) (x * y)
    rw [← sub_mul] at a
    have b := a.trans ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    rw [← Algebra.smul_def, norm_smul, Real.norm_eq_abs] at b
    rw [sub_mul]
    exact sub_le_comm.mp ((sub_le_sub (mul_le_mul_of_nonneg_right
      (le_abs_self _) (norm_nonneg _)) le_rfl).trans b)

private theorem lower_id {z t e m a r : ℕ} {c : ℤ}
    (hz : 0 < z) (h : z = 2 * (a - r) - m) (hm : c.natAbs + t + e = m) (ha : c + r = a) :
    (z : ℝ) = (c : ℝ) - (↑(e + t) : ℝ) := by
  have hz' : (z : ℤ) = c - (↑(e + t) : ℤ) := by omega
  rw [← Int.cast_natCast (R := ℝ) z, hz', Int.cast_sub, Int.cast_natCast]

theorem Sound.lower (h : Sound v p x) (hb : b.Good) (hv : v.Valid) (hz : 0 < p.lower) :
    Lower ((scale : ℝ) • x) p.lower := by
  let c := entry b p.bits 0
  let t := mass ((terms b).erase 0) (entry b p.bits)
  have h0 := mem_terms.mpr (fits_zero hb)
  have hm : c.natAbs + t + p.err = p.mag := by
    rw [h.mag_eq, ← mass_entry]
    exact congrArg (· + p.err) ((terms b).add_sum_erase (fun d ↦ (entry b p.bits d).natAbs) h0)
  rw [lower_id hz rfl hm (coeff_low p.bits (size_pos hb))]
  apply lower_of_ball
  refine Near.symm (h.near.trans ?_)
  rw [Near, raw, dot, ← add_sum_erase _ _ h0, mon_zero]
  have e : c • (1 : Jet) = Jet.ofReal c := by
    rw [← Int.cast_smul_eq_zsmul ℝ, Algebra.smul_def, mul_one]
  rw [e, add_sub_cancel_left]
  exact norm_terms hv ..

end Kronecker

theorem Encl.pos (h : Encl v p x) (hb : b.Good) (hv : v.Valid) (hp : p.pos) : x.Pos := by
  rw [Poly.pos, Bool.and_eq_true, Nat.ble_eq] at hp
  have l := (h.sound hb hv hp.1).lower hb hv hp.2
  exact Jet.Pos.of_scale scale_pos' (l.pos (Nat.cast_pos.mpr hp.2))

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
