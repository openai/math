module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Enclosure
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Enclosure evaluation and secants

We finish the soundness proof for the polynomial arithmetic, and
prove compositional correctness for the systems used in the BVP.

The main results (bottom of file):

* `encl_rhs` etc.: propagate enclosures up to the outputs.
* `regular_rhs` etc.: if the evaluation succeeds, the formula is
  regular at the given values (so we can apply the composition
  results for analyticity etc.).
* `secant_rhs`, `secant_seam`: also provide a secant matrix for
  two states in a common enclosure.

## Residual checks

First we prove soundness for inverse and square root. Each uses a hint, itself
a polynomial, and just checks a residual and derives an error bound.
The estimates below are arranged to work at the raw scales used by
the checker. The square root argument includes existence on the
right branch via contraction in the jet algebra.

The magnitude and positivity bounds used here, in particular the
quantitative invertibility estimate, are in `Enclosure`.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

open Kronecker

variable {b : Box} {v : Vars} {x : Jet} {p : Poly b} {q : Packed b}

namespace Kronecker

private theorem cost {a d : ℕ} (hd : 0 < d) {x : ℝ} (h : d * x ≤ (a : ℝ)) :
    x ≤ (↑(a / d + 1) : ℝ) := by
  have h' := Nat.cast_le (α := ℝ) |>.mpr (div_succ_cover a hd)
  rw [Nat.cast_mul] at h'
  exact le_of_mul_le_mul_left (h.trans h') (Nat.cast_pos.mpr hd)

/-! ### Inverse -/

/-- Residual estimate. For hint `c`, write `r = 1 - x*c`, with
`‖r‖ ≤ a/S < 1`. Then x is a unit, and `d = S • (x⁻¹ - c)`
satisfies `d = (d + S • c) * r`. -/
private theorem inverse_estimate {c : Jet} {S a m : ℝ} (h : a < S)
    (ha : ‖S • ((1 : Jet) - x * c)‖ ≤ a) (hm : ‖S • c‖ ≤ m) :
    x.fst ≠ 0 ∧ (S - a) * ‖S • x⁻¹ - S • c‖ ≤ m * a := by
  have ha0 := (norm_nonneg _).trans ha
  have hx : x.fst ≠ 0 := by
    intro he
    have h' := ((Jet.fst_re_le _).trans ha).trans_lt h
    rw [Jet.fst_rmul, Jet.fst_sub, Jet.fst_one, Jet.fst_mul, he, zero_mul, sub_zero,
      Complex.real_smul, mul_one, Complex.ofReal_re] at h'
    exact (lt_irrefl _ h')
  refine ⟨hx, ?_⟩
  let d := S • x⁻¹ - S • c
  have e : S • d = (d + S • c) * (S • (1 - x * c)) := by
    dsimp only [d]
    rw [sub_add_cancel, mul_smul_comm, smul_mul_assoc, mul_sub, mul_one, ← mul_assoc,
      mul_comm x⁻¹ x, Jet.mul_inv_cancel hx, one_mul, ← smul_sub]
  change _ * ‖d‖ ≤ _
  rw [sub_mul, sub_le_iff_le_add]
  calc
    S * ‖d‖ = ‖S • d‖ := by rw [norm_smul, Real.norm_of_nonneg (ha0.trans h.le)]
    _ ≤ ‖d + S • c‖ * a := by
      rw [e]; exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
    _ ≤ (‖d‖ + m) * a := mul_le_mul_of_nonneg_right
      ((norm_add_le ..).trans (add_le_add le_rfl hm)) ha0
    _ = _ := by rw [add_mul, mul_comm _ a, add_comm]

private theorem inverse_bound {c : Jet} {a m : ℕ} (h : a < scale)
    (ha : ‖(scale : ℝ) • ((1 : Jet) - x * c)‖ ≤ a)
    (hm : ‖(scale : ℝ) • c‖ ≤ m) :
    x.fst ≠ 0 ∧ Near ((scale : ℝ) • x⁻¹) ((scale : ℝ) • c)
      (m * a / (scale - a) + 1) := by
  obtain ⟨hx, he⟩ := inverse_estimate (Nat.cast_lt.mpr h) ha hm
  refine ⟨hx, cost (Nat.sub_pos_of_lt h) ?_⟩
  rwa [Nat.cast_sub h.le, Nat.cast_mul]

private theorem inv_flags (ok : (p.inv q).ok) :
    (1 - p * q.poly).ok ∧ 0 < scale - (1 - p * q.poly).mag ∧ (p.inv q).bound = q.poly.bound := by
  change _ ∧ 1 ≤ _ ∧ _
  rw [← and_assoc, ← Nat.ble_eq, ← Bool.and_eq_true]
  exact guard_pass (Poly.ok_iff.mp ok)

private theorem inv_sound (h : Encl v p x) (hb : b.Good) (hv : v.Valid) (ok : (p.inv q).ok) :
    x.fst ≠ 0 ∧ Sound v (p.inv q) x⁻¹ := by
  obtain ⟨hr, hd, he⟩ := inv_flags ok
  have hq := (Poly.mul_ok (Poly.sub_ok hr).2).2
  obtain ⟨hne, hn⟩ := inverse_bound (Nat.sub_pos_iff_lt.mp hd)
    (((Encl.one.sub (h.mul q.encl)).sound hb hv hr).mag_le hv)
    ((sound_input hq).mag_le hv)
  rw [Packed.scale_eval] at hn
  exact ⟨hne, ok, (input_weight hq).trans_eq he.symm, hn⟩

end Kronecker

theorem Poly.inv_ok (ok : (p.inv q).ok) : p.ok :=
  (Poly.mul_ok (Poly.sub_ok (inv_flags ok).1).2).1

theorem Encl.inv (h : Encl v p x) (q : Packed b) : Encl v (p.inv q) x⁻¹ :=
  ⟨fun hb hv ok ↦ (inv_sound h hb hv ok).2⟩

theorem Encl.inv_ne (h : Encl v p x) (hb : b.Good) (hv : v.Valid) (ok : (p.inv q).ok) :
    x.fst ≠ 0 :=
  (inv_sound h hb hv ok).1

/-! ### Square root

For residual `r = x - c*c`, an error `e` should satisfy
`2*c*e = r - e*e`. The flag gives strictly positive `z` with
`z * ‖v‖ ≤ ‖c*v‖` (and real part bound), and `‖r‖ ≤ a < z²`.
We contract on a ball of radius `t = a/z`. Then `‖e‖` actually
satisfies `(2*z - t)*‖e‖ ≤ a`, giving the sharper error bound
used by the checker.
-/

namespace Kronecker

variable {c r : Jet} {z a t : ℝ}

private theorem lower_double (hc : Lower c z) (e : Jet) :
    2 * z * ‖e‖ ≤ ‖(2 : ℝ) • (c * e)‖ := by
  rw [mul_assoc, norm_smul, Real.norm_of_nonneg zero_le_two]
  exact mul_le_mul_of_nonneg_left (hc.mul _) zero_le_two

private theorem sqrt_contraction (hc : Lower c z)
    (ht : 0 ≤ t) (htz : t < z) (hr : ‖r‖ ≤ z * t) :
    ∃ e : Jet, ‖e‖ ≤ t ∧ (2 : ℝ) • (c * e) = r - e * e := by
  have hz := ht.trans_lt htz
  let s := {e : Jet | ‖e‖ ≤ t}
  let f e := (2 : ℝ)⁻¹ • (c⁻¹ * (r - e * e))
  have eq (e) : (2 : ℝ) • (c * f e) = r - e * e := by
    dsimp only [f]
    rw [mul_smul_comm, smul_inv_smul₀ two_ne_zero, ← mul_assoc,
      Jet.mul_inv_cancel (hc.pos hz).ne, one_mul]
  have hz' := mul_pos zero_lt_two hz
  have complete : IsComplete s := (isClosed_le continuous_norm continuous_const).isComplete
  have map : Set.MapsTo f s s := by
    intro e he
    change ‖e‖ ≤ t at he
    refine le_of_mul_le_mul_left ((lower_double hc (f e)).trans ?_) hz'
    rw [eq, mul_assoc, two_mul]
    exact (norm_sub_le ..).trans (add_le_add hr ((norm_mul_le ..).trans
      (mul_le_mul (he.trans htz.le) he (norm_nonneg _) hz.le)))
  let K : NNReal := ⟨t / z, div_nonneg ht hz.le⟩
  have contr : ContractingWith K (Set.MapsTo.restrict f s s map) := by
    refine ⟨show t / z < 1 from (div_lt_one hz).mpr htz,
      LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    change dist (f u) (f v) ≤ (t / z) * dist u v
    rw [dist_eq_norm, dist_eq_norm]
    refine le_of_mul_le_mul_left ((lower_double hc _).trans ?_) hz'
    rw [mul_sub, smul_sub, eq, eq, sub_sub_sub_cancel_left,
      norm_sub_rev (v * v), mul_self_sub_mul_self,
      ← mul_assoc, mul_assoc 2 z, mul_div_cancel₀ _ hz.ne', two_mul]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
      ((norm_add_le ..).trans (add_le_add hu hv)) (norm_nonneg _))
  have start : 0 ∈ s := (norm_zero.trans_le ht)
  obtain ⟨e, he, hfix, _⟩ := contr.exists_fixedPoint' complete map start (edist_ne_top _ _)
  exact ⟨e, he, by simpa only [show f e = e from hfix] using eq e⟩

private theorem sqrt_exists (hc : Lower c z) (hz : 0 < z)
    (hr : ‖x - c * c‖ ≤ a) (ha : a < z * z) :
    ∃ y : Jet, y.Pos ∧ y * y = x ∧ (2 * (z * z) - a) * ‖y - c‖ ≤ z * a := by
  let t := a / z
  have ht : 0 ≤ t := div_nonneg ((norm_nonneg _).trans hr) hz.le
  have htz : t < z := (div_lt_iff₀ hz).mpr ha
  have ht' : z * t = a := mul_div_cancel₀ _ hz.ne'
  obtain ⟨e, he, eq⟩ := sqrt_contraction hc ht htz (hr.trans_eq ht'.symm)
  refine ⟨c + e, ?_, ?_, ?_⟩
  · have h : -e.fst.re ≤ ‖e‖ := by
      rw [← Complex.neg_re, ← Jet.fst_neg, ← norm_neg e]
      exact Jet.fst_re_le _
    exact neg_lt_iff_pos_add.mp (((h.trans he).trans_lt htz).trans_le hc.re)
  · rw [two_smul ℝ] at eq
    rw [add_mul, mul_add, mul_add, mul_comm e c, add_assoc, ← add_assoc (c * e), eq,
      sub_add_cancel, add_sub_cancel]
  · have eq' : 2 * (z * z) - a = z * (2 * z - t) := by
      rw [mul_sub, ht', mul_left_comm]
    rw [add_sub_cancel_left, eq', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hz.le
    rw [sub_mul, sub_le_iff_le_add]
    refine (lower_double hc _).trans ?_
    rw [eq]
    exact (norm_sub_le ..).trans (add_le_add hr ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right he (norm_nonneg _))))

private theorem root_of_scaled {S : ℝ} (hS : 0 < S)
    {y : Jet} (hy : y.Pos) (h : y * y = S • S • x) :
    x.fst ∈ Complex.slitPlane ∧ x.sqrt.Pos ∧ S • x.sqrt = y := by
  let w := S⁻¹ • y
  have hw : S • w = y := smul_inv_smul₀ hS.ne' _
  have hp : w.Pos := Jet.Pos.of_scale hS (hw.symm ▸ hy)
  have e : w * w = x := by
    dsimp only [w]
    rw [smul_mul_assoc, mul_smul_comm, h, inv_smul_smul₀ hS.ne', inv_smul_smul₀ hS.ne']
  rw [← e, hp.sqrt_mul_self.2]
  exact ⟨hp.sqrt_mul_self.1, hp, hw⟩

private theorem z_pos {a z : ℕ} (h : a < z * z) : 0 < z :=
  Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt h)

private theorem sqrt_bound {a z : ℕ}
    (hc : Lower ((scale : ℝ) • c) z)
    (hr : ‖(scale : ℝ) • (scale : ℝ) • (x - c * c)‖ ≤ a)
    (ha : a < z * z) :
    x.fst ∈ Complex.slitPlane ∧ x.sqrt.Pos ∧
    Near ((scale : ℝ) • x.sqrt) ((scale : ℝ) • c) (z * a / (2 * (z * z) - a) + 1) := by
  rw [smul_sub, smul_sub, ← mul_smul_comm _ c, ← smul_mul_assoc] at hr
  obtain ⟨y, hp, eq, he⟩ := sqrt_exists hc (Nat.cast_pos.mpr (z_pos ha)) hr
    (by rw [← Nat.cast_mul]; exact Nat.cast_lt.mpr ha)
  obtain ⟨hs, hp', e⟩ := root_of_scaled scale_pos' hp eq
  have hd : a < 2 * (z * z) := ha.trans_le (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨hs, hp', cost (Nat.sub_pos_of_lt hd) ?_⟩
  rwa [e, Nat.cast_sub hd.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]

private theorem sqrt_flags (ok : (p.sqrt q).ok) :
    (p - q.poly * q.poly).ok ∧
    scale * (p - q.poly * q.poly).mag < q.poly.lower * q.poly.lower ∧
    (p.sqrt q).bound = q.poly.bound := by
  rw [← and_assoc, ← Nat.add_one_le_iff, ← Nat.ble_eq, ← Bool.and_eq_true]
  exact guard_pass (Poly.ok_iff.mp ok)

private theorem sqrt_sound (h : Encl v p x) (hb : b.Good) (hv : v.Valid) (ok : (p.sqrt q).ok) :
    x.fst ∈ Complex.slitPlane ∧ x.sqrt.Pos ∧ Sound v (p.sqrt q) x.sqrt := by
  obtain ⟨hr, ha, he⟩ := sqrt_flags ok
  have hq := (Poly.mul_ok (Poly.sub_ok hr).2).1
  have mag := ((h.sub (q.encl.mul q.encl)).sound hb hv hr).mag_le hv
  have low := (sound_input hq).lower hb hv (z_pos ha)
  obtain ⟨hs, hp, hn⟩ := sqrt_bound (x := x) low
    (by rw [norm_scaled, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left mag scale_pos'.le) ha
  rw [Packed.scale_eval] at hn
  exact ⟨hs, hp, ok, (input_weight hq).trans_eq he.symm, hn⟩

end Kronecker

theorem Poly.sqrt_ok (ok : (p.sqrt q).ok) : p.ok :=
  (Poly.sub_ok (sqrt_flags ok).1).1

theorem Encl.sqrt (h : Encl v p x) (q : Packed b) : Encl v (p.sqrt q) x.sqrt :=
  ⟨fun hb hv ok ↦ (sqrt_sound h hb hv ok).2.2⟩

theorem Encl.sqrt_pos (h : Encl v p x) (hb : b.Good) (hv : v.Valid) (ok : (p.sqrt q).ok) :
    x.fst ∈ Complex.slitPlane ∧ x.sqrt.Pos :=
  ⟨(sqrt_sound h hb hv ok).1, (sqrt_sound h hb hv ok).2.1⟩

/-! ### Composition -/

namespace Code

variable {ι : Type} {f : Code ι} {xj : ι → Jet} {xp : ι → Poly b}

/-- Evaluation preserves the enclosure relation. -/
theorem Valid.encl (hf : f.Valid) (hints : ℕ → Packed b)
    (hx : ∀ i, Encl v (xp i) (xj i)) :
    Encl v (@Code.ev ι f _ (Poly.ops hints) xp) (f.ev xj) := by
  induction hf with
  | var i => exact hx i
  | zero => exact .zero
  | one => exact .one
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k
  | half _ h => exact h.half
  | inv i _ _ h => exact h.inv (hints i)
  | sqrt i _ _ h => exact h.sqrt (hints i)

/-- Successful evaluation implies regularity. -/
theorem Valid.regular (hf : f.Valid) (hints : ℕ → Packed b) (hb : b.Good) (hv : v.Valid)
    (hx : ∀ i, Encl v (xp i) (xj i)) (ok : (@Code.ev ι f _ (Poly.ops hints) xp).ok) :
    f.Regular xj := by
  induction hf with
  | var i => exact .var i
  | zero => exact .zero
  | one => exact .one
  | add _ _ h k => exact .add (h (Poly.add_ok ok).1) (k (Poly.add_ok ok).2)
  | sub _ _ h k => exact .sub (h (Poly.sub_ok ok).1) (k (Poly.sub_ok ok).2)
  | mul _ _ h k => exact .mul (h (Poly.mul_ok ok).1) (k (Poly.mul_ok ok).2)
  | half _ h => exact .half (h ok)
  | inv i hf _ h =>
    exact .inv i (h (Poly.inv_ok ok)) ((Valid.encl hf hints hx).inv_ne hb hv ok)
  | sqrt i hf _ h =>
    exact .sqrt i (h (Poly.sqrt_ok ok)) ((Valid.encl hf hints hx).sqrt_pos hb hv ok).1

theorem Valid.encl_real (hf : f.Valid) (hints : ℕ → Packed b) {x : ι → ℝ}
    (hx : ∀ i, Encl v (xp i) (Jet.ofReal (x i))) :
    Encl v (@Code.ev ι f _ (Poly.ops hints) xp) (Jet.ofReal (f.ev x)) := by
  refine ⟨fun hb hv ok ↦ ?_⟩
  have hr := hf.regular hints hb hv (xj := fun i ↦ Jet.ofReal (x i)) hx ok
  rw [← hr.ofReal (w := x) (fun _ ↦ rfl)]
  exact (hf.encl hints hx).sound hb hv ok

end Code

/-! ## Secants

We evaluate as for forward automatic differentiation, except we
are actually taking secants. For example with reciprocal, the
secant multiplier is `-1 / (x * y)` where `x,y` are the two arguments,
so we need to reason about a multiplication of two values, not
a squaring (as we'd have for the derivative). With square root the
multiplier is the reciprocal of the sum of square roots; we use
convexity of the enclosure ball for the *mean* of the square roots.
-/

theorem Encl.average {y : Jet} (h : Encl v p x) (k : Encl v p y) :
    Encl v p (Ops.half (x + y)) := by
  refine ⟨fun hb hv ok ↦ ?_⟩
  have hs := h.sound hb hv ok
  have ks := k.sound hb hv ok
  refine ⟨ok, hs.weight_le, Near.unscale (show 0 < 2 from Nat.zero_lt_succ _) ?_⟩
  rw [Jet.ops_half, Nat.cast_ofNat, smul_comm (scale : ℝ), smul_inv_smul₀ two_ne_zero,
    smul_add, two_smul ℝ, two_mul]
  exact hs.near.add ks.near

namespace Jet

variable {y : Jet}

theorem inv_sub (hx : x.fst ≠ 0) (hy : y.fst ≠ 0) :
    x⁻¹ - y⁻¹ = -(x⁻¹ * y⁻¹) * (x - y) := by
  rw [neg_mul, mul_sub, mul_comm _ x, ← mul_assoc, Jet.mul_inv_cancel hx, one_mul,
    mul_assoc, mul_comm y⁻¹, Jet.mul_inv_cancel hy, mul_one, neg_sub]

theorem sqrt_sub (hx : x.fst ∈ Complex.slitPlane) (hy : y.fst ∈ Complex.slitPlane)
    (px : x.sqrt.Pos) (py : y.sqrt.Pos) :
    x.sqrt - y.sqrt = Ops.half ((Ops.half (x.sqrt + y.sqrt))⁻¹) * (x - y) := by
  let a := Ops.half (x.sqrt + y.sqrt)
  have e : (2 : ℝ) • a = x.sqrt + y.sqrt := smul_inv_smul₀ two_ne_zero _
  have hp : a.Pos := Pos.of_scale zero_lt_two (by rw [e]; exact add_pos px py)
  have d : x - y = ((2 : ℝ) • a) * (x.sqrt - y.sqrt) := by
    rw [e, ← mul_self_sub_mul_self, sqrt_mul_self hx, sqrt_mul_self hy]
  change _ = (2 : ℝ)⁻¹ • a⁻¹ * _
  rw [d, ← mul_assoc, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ two_ne_zero,
    mul_comm a⁻¹, Jet.mul_inv_cancel hp.ne, one_mul]

end Jet

namespace AD

/-- Sparse form: a missing enclosure means exact zero. -/
def Holds (v : Vars) : Option (Poly b) → Jet → Prop
  | none, x => x = 0
  | some p, x => Encl v p x

namespace Holds

variable {y : Jet} {t u : Option (Poly b)}

theorem get (h : Holds v t x) : Encl v (t.getD 0) x := by
  cases t with
  | none =>
    have e : x = 0 := h
    exact Encl.zero.congr e.symm
  | some _ => exact h

theorem plus (h : Holds v t x) (k : Holds v u y) :
    Holds v (plus t u) (x + y) := by
  cases t with
  | none =>
    rw [show x = 0 from h, zero_add]
    exact k
  | some _ =>
    cases u with
    | none =>
      rw [show y = 0 from k, add_zero]
      exact h
    | some _ => exact Encl.add h k

private theorem transform (h : Holds v t x) {g : Jet → Jet} {f : Poly b → Poly b}
    (zero : g 0 = 0) (step : ∀ r, Encl v r x → Encl v (f r) (g x)) :
    Holds v (t.map f) (g x) := by
  cases t with
  | none =>
    rw [show x = 0 from h]
    exact zero
  | some _ => exact step _ h

theorem neg (h : Holds v t x) : Holds v (t.map (- ·)) (-x) :=
  transform h neg_zero (fun _ h ↦ h.neg)

theorem half (h : Holds v t x) : Holds v (t.map Poly.half) (Ops.half x) :=
  transform h (by rw [Jet.ops_half, smul_zero]) (fun _ h ↦ h.half)

theorem mul (h : Holds v t x) (k : Encl v p y) : Holds v (t.map (p * ·)) (y * x) :=
  transform h (mul_zero _) (fun _ h ↦ k.mul h)

end Holds

variable {ι : Type} [Fintype ι]

/-- Two values enclosed by the primal; also, their difference is
represented by a dot product with the vector of input differences.
The coefficients in this dot product are enclosed by the slope. -/
structure Secant (v : Vars) (δ : ι → Jet) (r : AD ι b) (x x' : Jet) : Prop where
  left : Encl v r.val x
  right : Encl v r.val x'
  diff : ∃ c : ι → Jet, (∀ i, Holds v (r.slope i) (c i)) ∧ x - x' = c ⬝ᵥ δ

namespace Secant

variable {δ : ι → Jet} {r s : AD ι b} {x' y y' : Jet}

theorem const (h : Encl v p x) : Secant v δ (const p) x x :=
  ⟨h, h, 0, fun _ ↦ rfl, by rw [sub_self, zero_dotProduct]⟩

theorem seed [DecidableEq ι] (h : Encl v p x) (k : Encl v p x') (i : ι)
    (e : x - x' = δ i) : Secant v δ (seed p i) x x' := by
  refine ⟨h, k, Pi.single i 1, fun j ↦ ?_, by rw [e, single_dotProduct, one_mul]⟩
  change Holds v (if j = i then some 1 else none) _
  split
  · subst j
    rw [Pi.single_eq_same]
    exact Encl.one
  · rename_i ne
    exact Pi.single_eq_of_ne ne _

theorem add (h : Secant v δ r x x') (k : Secant v δ s y y') :
    Secant v δ (r.add s) (x + y) (x' + y') := by
  obtain ⟨a, ha, e⟩ := h.diff
  obtain ⟨c, hc, f⟩ := k.diff
  refine ⟨h.left.add k.left, h.right.add k.right, a + c, fun i ↦ (ha i).plus (hc i), ?_⟩
  rw [add_dotProduct, add_sub_add_comm, e, f]

theorem sub (h : Secant v δ r x x') (k : Secant v δ s y y') :
    Secant v δ (r.sub s) (x - y) (x' - y') := by
  obtain ⟨a, ha, e⟩ := h.diff
  obtain ⟨c, hc, f⟩ := k.diff
  refine ⟨h.left.sub k.left, h.right.sub k.right, a - c, fun i ↦ ?_, ?_⟩
  · rw [sub_eq_add_neg a c]
    exact (ha i).plus (hc i).neg
  · rw [sub_dotProduct, sub_sub_sub_comm, e, f]

theorem mul (h : Secant v δ r x x') (k : Secant v δ s y y') :
    Secant v δ (r.mul s) (x * y) (x' * y') := by
  obtain ⟨a, ha, e⟩ := h.diff
  obtain ⟨c, hc, f⟩ := k.diff
  refine ⟨h.left.mul k.left, h.right.mul k.right, y • a + x' • c,
    fun i ↦ ((ha i).mul k.left).plus ((hc i).mul h.right), ?_⟩
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, ← e, ← f,
    smul_eq_mul, smul_eq_mul, mul_comm y, sub_mul, mul_sub, sub_add_sub_cancel]

theorem half (h : Secant v δ r x x') :
    Secant v δ r.half (Ops.half x) (Ops.half x') := by
  obtain ⟨a, ha, e⟩ := h.diff
  refine ⟨h.left.half, h.right.half, (2 : ℝ)⁻¹ • a, fun i ↦ (ha i).half, ?_⟩
  rw [smul_dotProduct, ← e, smul_sub]
  rfl

theorem inv (h : Secant v δ r x x') (hb : b.Good) (hv : v.Valid) (ok : (r.val.inv q).ok) :
    Secant v δ (r.inv q) x⁻¹ x'⁻¹ := by
  obtain ⟨a, ha, e⟩ := h.diff
  have l := h.left.inv q
  have u := h.right.inv q
  refine ⟨l, u, (-(x⁻¹ * x'⁻¹)) • a, fun i ↦ (ha i).mul (l.mul u).neg, ?_⟩
  rw [smul_dotProduct, ← e]
  exact Jet.inv_sub (h.left.inv_ne hb hv ok) (h.right.inv_ne hb hv ok)

theorem sqrt (h : Secant v δ r x x') (hb : b.Good) (hv : v.Valid) (ok : (r.val.sqrt q).ok)
    (aux : Packed b) : Secant v δ (r.sqrt q aux) x.sqrt x'.sqrt := by
  obtain ⟨a, ha, e⟩ := h.diff
  have l := h.left.sqrt q
  have u := h.right.sqrt q
  refine ⟨l, u, Ops.half ((Ops.half (x.sqrt + x'.sqrt))⁻¹) • a,
    fun i ↦ (ha i).mul ((l.average u).inv aux).half, ?_⟩
  obtain ⟨hl, pl⟩ := h.left.sqrt_pos hb hv ok
  obtain ⟨hu, pu⟩ := h.right.sqrt_pos hb hv ok
  rw [smul_dotProduct, ← e]
  exact Jet.sqrt_sub hl hu pl pu

end Secant
end AD

namespace Code

variable {ι σ : Type} {f : Code σ}

/-- The primal part just computes the usual enclosures. -/
theorem Valid.primal (hf : f.Valid) (hints aux : ℕ → Packed b) (r : σ → AD ι b) :
    (@Code.ev σ f _ (AD.ops hints aux) r).val =
      @Code.ev σ f _ (Poly.ops hints) (fun i ↦ (r i).val) := by
  induction hf with
  | var | zero | one => rfl
  | add _ _ h k => exact congrArg₂ (· + ·) h k
  | sub _ _ h k => exact congrArg₂ (· - ·) h k
  | mul _ _ h k => exact congrArg₂ (· * ·) h k
  | half _ h => exact congrArg Poly.half h
  | inv i _ _ h => exact congrArg (fun r ↦ r.inv (hints i)) h
  | sqrt i _ _ h => exact congrArg (fun r ↦ r.sqrt (hints i)) h

variable [Fintype ι] {δ : ι → Jet} {r : σ → AD ι b} {l u : σ → Jet}

/-- Given primal success, `Secant` propagates through a formula. -/
theorem Valid.secant (hf : f.Valid) (hints aux : ℕ → Packed b)
    (hb : b.Good) (hv : v.Valid)
    (hr : ∀ i, AD.Secant v δ (r i) (l i) (u i))
    (ok : (@Code.ev σ f _ (AD.ops hints aux) r).val.ok) :
    AD.Secant v δ (@Code.ev σ f _ (AD.ops hints aux) r) (f.ev l) (f.ev u) := by
  induction hf with
  | var i => exact hr i
  | zero => exact .const .zero
  | one => exact .const .one
  | add _ _ h k => exact (h (Poly.add_ok ok).1).add (k (Poly.add_ok ok).2)
  | sub _ _ h k => exact (h (Poly.sub_ok ok).1).sub (k (Poly.sub_ok ok).2)
  | mul _ _ h k => exact (h (Poly.mul_ok ok).1).mul (k (Poly.mul_ok ok).2)
  | half _ h => exact (h ok).half
  | inv _ _ _ h => exact (h (Poly.inv_ok ok)).inv hb hv ok
  | sqrt i _ _ h => exact (h (Poly.sqrt_ok ok)).sqrt hb hv ok (aux i)

open Matrix

/-- Extract the regularity assertions and secant matrix for a system
of elementary formulas. We need to know success on the primal, but
the matrix enclosure comes with its own flags. -/
theorem secant_matrix {κ : Type} {g : κ → Code σ} (hg : ∀ i, (g i).Valid)
    (hints aux : ℕ → Packed b)
    (hb : b.Good) (hv : v.Valid)
    (hr : ∀ i, AD.Secant v δ (r i) (l i) (u i)) :
    let a i := @Code.ev σ (g i) _ (AD.ops hints aux) r
    (∀ i, (a i).val.ok = true) →
    (∀ i, (g i).Regular l) ∧ (∀ i, (g i).Regular u) ∧
    ∃ A : Matrix κ ι Jet, (∀ i j, Encl v ((a i).d j) (A i j)) ∧
      (fun i ↦ (g i).ev l - (g i).ev u) = A *ᵥ δ := by
  intro a ok
  have primal i : (@Code.ev σ (g i) _ (Poly.ops hints) (fun j ↦ (r j).val)).ok := by
    rw [← (hg i).primal hints aux r]; exact ok i
  refine ⟨fun i ↦ (hg i).regular hints hb hv (fun j ↦ (hr j).left) (primal i),
    fun i ↦ (hg i).regular hints hb hv (fun j ↦ (hr j).right) (primal i), ?_⟩
  have h i := ((hg i).secant hints aux hb hv hr (ok i)).diff
  let A : Matrix κ ι Jet := Matrix.of (fun i ↦ (h i).choose)
  exact ⟨A, fun i j ↦ ((h i).choose_spec.1 j).get, funext fun i ↦ (h i).choose_spec.2⟩

end Code
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

/-! ## System API -/

open Code Matrix

variable {b : Box} {v : Vars}
variable {q : Model Jet} {x y : State Jet} {u H : Jet}
variable {Q : Model (Poly b)} {X : State (Poly b)} {U W : Poly b}

theorem encl_model (hints : ℕ → Packed b) {M Y : Poly b} {m z : ℝ}
    (hm : Encl v M (Jet.ofReal m)) (hy : Encl v Y (Jet.ofReal z)) (i) :
    Encl v (@model _ (Poly.ops hints) M Y i) (Jet.ofReal (model m z i)) :=
  (valid_model i).encl_real hints (xp := fun k ↦ cond k Y M)
    (x := fun k ↦ cond k z m) (Bool.rec hm hy)

theorem encl_equilibrium (hints : ℕ → Packed b)
    (hq : ∀ j, Encl v (Q j) (q j)) (i) :
    Encl v (@equilibrium _ (Poly.ops hints) Q i) (equilibrium q i) :=
  (valid_eqC i).encl hints hq

theorem encl_rhs (hints : ℕ → Packed b)
    (hq : ∀ j, Encl v (Q j) (q j)) (hx : ∀ j, Encl v (X j) (x j)) (i) :
    Encl v (@rhs _ (Poly.ops hints) Q X i) (rhs q x i) :=
  (valid_rhs i).encl hints (xp := Sum.elim Q X) (xj := Sum.elim q x) (Sum.rec hq hx)

theorem encl_data (hints : ℕ → Packed b)
    (hq : ∀ j, Encl v (Q j) (q j)) (hx : ∀ j, Encl v (X j) (x j)) (i) :
    Encl v (@seamData _ (Poly.ops hints) Q X i) (seamData q x i) :=
  (valid_data i).encl hints (xp := Sum.elim Q X) (xj := Sum.elim q x) (Sum.rec hq hx)

theorem encl_seam (hints : ℕ → Packed b)
    (hq : ∀ j, Encl v (Q j) (q j)) (hu : Encl v U u) (hH : Encl v W H)
    (hx : ∀ j, Encl v (X j) (x j)) (i) :
    Encl v (@seam _ (Poly.ops hints) Q U W X i) (seam q u H x i) :=
  (valid_seam i).encl hints (xp := seamArgs Q U W X) (xj := seamArgs q u H x)
    (Sum.rec (Bool.rec hu hH) (Sum.rec hq hx))

theorem regular_rhs (hints : ℕ → Packed b) (hb : b.Good) (hv : v.Valid)
    (hq : ∀ j, Encl v (Q j) (q j)) (hx : ∀ j, Encl v (X j) (x j))
    (ok : ∀ i, (@rhs _ (Poly.ops hints) Q X i).ok = true) :
    RHSRegular q x :=
  fun i ↦ (valid_rhs i).regular hints hb hv (xp := Sum.elim Q X) (Sum.rec hq hx) (ok i)

theorem regular_data (hints : ℕ → Packed b) (hb : b.Good) (hv : v.Valid)
    (hq : ∀ j, Encl v (Q j) (q j)) (hx : ∀ j, Encl v (X j) (x j))
    (ok : ∀ i, (@seamData _ (Poly.ops hints) Q X i).ok = true) :
    DataRegular q x :=
  fun i ↦ (valid_data i).regular hints hb hv (xp := Sum.elim Q X) (Sum.rec hq hx) (ok i)

/-- Secant matrix enclosure for the RHS. -/
theorem secant_rhs (hints aux : ℕ → Packed b) (hb : b.Good) (hv : v.Valid)
    (hq : ∀ j, Encl v (Q j) (q j))
    (hx : ∀ j, Encl v (X j) (x j))
    (hy : ∀ j, Encl v (X j) (y j)) :
    let a := @rhs _ (AD.ops hints aux) (fun j ↦ .const (Q j)) (fun j ↦ .seed (X j) j)
    (∀ i, (a i).val.ok = true) →
    RHSRegular q x ∧ RHSRegular q y ∧
      ∃ A : Matrix (Fin 7) (Fin 7) Jet,
        (∀ i j, Encl v ((a i).d j) (A i j)) ∧ rhs q x - rhs q y = A *ᵥ (x - y) :=
  secant_matrix valid_rhs hints aux hb hv
    (r := Sum.elim (fun j ↦ .const (Q j)) (fun j ↦ .seed (X j) j))
    (l := Sum.elim q x) (u := Sum.elim q y) (δ := x - y)
    (Sum.rec (fun j ↦ .const (hq j)) (fun j ↦ .seed (hx j) (hy j) j rfl))

/-- Secant matrix enclosure for the seam conditions. -/
theorem secant_seam (hints aux : ℕ → Packed b) (hb : b.Good) (hv : v.Valid)
    (hq : ∀ j, Encl v (Q j) (q j)) (hu : Encl v U u) (hH : Encl v W H)
    (hx : ∀ j, Encl v (X j) (x j))
    (hy : ∀ j, Encl v (X j) (y j)) :
    let a := @seam _ (AD.ops hints aux) (fun j ↦ .const (Q j)) (.const U) (.const W)
      (fun j ↦ .seed (X j) j)
    (∀ i, (a i).val.ok = true) →
    SeamRegular q u H x ∧ SeamRegular q u H y ∧
      ∃ A : Matrix (Fin 5) (Fin 7) Jet,
        (∀ i j, Encl v ((a i).d j) (A i j)) ∧ seam q u H x - seam q u H y = A *ᵥ (x - y) :=
  secant_matrix valid_seam hints aux hb hv
    (r := seamArgs (fun j ↦ .const (Q j)) (.const U) (.const W) (fun j ↦ .seed (X j) j))
    (l := seamArgs q u H x) (u := seamArgs q u H y) (δ := x - y)
    (Sum.rec (Bool.rec (.const hu) (.const hH))
      (Sum.rec (fun j ↦ .const (hq j)) (fun j ↦ .seed (hx j) (hy j) j rfl)))

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
