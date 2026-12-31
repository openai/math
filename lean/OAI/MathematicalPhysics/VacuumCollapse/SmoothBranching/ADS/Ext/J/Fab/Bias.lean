module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Desk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rattle.Rattle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJFabLoomRound

/-!
# Tuning bias by integral lifting

The `BiasTheory` implementation. Cf. "Integral lifting" of `jfabric` in
the auxiliary reflecting-space construction.

### Setting

* `Session`: after the gap-opening perturbation; geometric data chart
  `y`; want keyboard biases `z`, one per leg, to high accuracy. At the
  same time the whole book must obey all lattice and demand constraints.
  `m.rig` is the incidence device from `Fab.Shop` (demands are tested
  by "readout").
* Work **directly in key-zero coordinates** (reed). `vertical`,
  `intercept`: second frequency and key-zero first frequency.
  `pinned` says a reed can be used, i.e., both vertical mesh
  and twist integrality. This is additive and stable under Integer
  (`IntK`) multiples. We can round to pinned relatively easily
  (`round_chart`), because both alignment parameters are insensitive
  in the forward direction. This leaves one, much finer, mesh.
* `bill`, `goal`: the demand totals we want in key and reed, chosen
  using the geometric base keys at `y`. Compatible with all mesh
  and integrality constraints thanks to `Paid`. We can restore
  totals exactly at pivots (`restore`).
* `wish`: desired key given reed; `line` is the desired first
  frequency. We seek a pinned chart near `y` with exact reed totals,
  such that the readout of `wish` matches `bill` to the tuners'
  high accuracy. This suffices: round `line` on the finest mesh,
  then fix up the totals, at pivots (which are tuners). See
  `frequency`, `finish`.

### Two passes

* Start with a pinned chart rounded from `y` and with totals restored.
* Work on early bays, then on late bays. (Think Tanner: port locks or
  probes vs node locks.) Tunes within a bay preserve reed total there.
  Early pass may disrupt unprocessed late bays; between passes restore
  their totals (pivots!). Late pass doesn't disrupt early bays. The
  bookkeeping uses `Rig.Valid` (`settlement`, etc.).
  See `Session.pass`, `Session.complete`.
* Use wider displacement range on second pass so still starting from
  key bill errors small compared with the displacement.
* In each bay use `strings` disjoint pairs of tuners (legs in that bay
  with equal valuation of charge and exact-price-0 pitch difference).
  Displace in opposite directions; the change of total `wish` is the
  sum of individual `response`s.

### Response tuning within a bay

* The key is the *geometric series* (`pair_cone`), giving a robust
  tuning curve with arbitrary orders available in the Weyl argument.
  The ideal direction of displacement is along the first ray and
  at scale of second charge. The actual direction has to give
  pinned displacements when stepping on a mesh.
* `response_curve`: use polynomial root approximations. On the
  open unit ball of the valuation, the resulting regular (rational)
  curve approximates the actual pair response very closely, and
  is dominated by the geometric term, which forces all the Taylor
  coefficient valuations of positive order. This is a qualitative
  argument, not requiring polynomial size bounds. See
  `polynomial_coefficients` (elimination and test points of arbitrarily
  small positive valuation), `Regular.step`, `Regular.jet`, `curve`.
* So we can tune the required key total displacement to high
  precision by `Rattle.Law`. We don't need to make Taylor coefficients
  liftable: argmin on a table of candidate steps makes liftable choices
  from pointwise existence (`tune`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Bias

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

section
open scoped DPrice KArith RealArith

open ZoomCalc

variable [Zoom]

open Polynomial

variable {p : ℝ}

private theorem coefficients (n : ℕ) (c : ℕ → K)
    (h : ∀ t, High 0 t → Price p (∑ i ∈ Finset.range n, c i * t ^ i)) :
    ∀ i < n, Price p (c i) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have lt := ih (fun i => c i * (2^i - 2^n)) (by
      intro t ht
      have h₂ : Price 0 ((2:K)^n) := by simpa using Price.ofNat (n := 2) (A := K) |>.pow n
      have H := (h (2*t) (by simpa using (Price.ofNat 2).mul_high ht)).sub
        (by simpa using h₂.mul (h t ht))
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at H
      simp_rw [mul_pow, show ∀ i, c i * (2^i * t^i) - 2^n * (c i * t^i) =
        c i * (2^i - 2^n) * t^i by intros; ring] at H
      simpa [Finset.sum_range_succ] using H)
    have small i (hi : i < n) : Price p (c i) := by
      have E : ExactPrice 0 ((2:K)^i - 2^n) := by
        simpa [map_ofNat] using ExactPrice.real (show (2:ℝ)^i - 2^n ≠ 0 from sub_ne_zero.mpr
          (pow_right_strictMono₀ (by norm_num) hi).ne)
      simpa [mul_div_cancel_right₀ _ E.ne_zero] using (lt i hi).div E.low
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with lt | rfl
    · exact small i lt
    · apply Price.close
      intro q hq
      let ε := (p-q)/(i+1)
      have pe : 0 < ε := div_pos (sub_pos.mpr hq) (by positivity)
      have me : ExactPrice ε (mon ε) := .mon _
      have V := h (mon ε) (me.price.high pe)
      rw [Finset.sum_range_succ] at V
      have W := V.sub (Price.sum (s := Finset.range i) (f := fun j => c j * (mon ε)^j)
        fun j hj => by
          simpa using (small j (Finset.mem_range.mp hj)).mul
            ((me.price.mono pe.le).pow j))
      rw [add_sub_cancel_left] at W
      have R := W.div (me.pow i).low
      rw [mul_div_cancel_right₀ _ (me.pow i).ne_zero] at R
      exact R.mono (by rarith [pe, show ε*(i+1) = p-q from div_mul_cancel₀ _ (by positivity)])

theorem polynomial_coefficients (P : K[X])
    (h : ∀ t, High 0 t → Price p (P.eval t)) (i : ℕ) : Price p (P.coeff i) := by
  rcases lt_or_ge P.natDegree i with gt | le
  · rw [coeff_eq_zero_of_natDegree_lt gt]
    exact .zero
  exact coefficients _ P.coeff (by simpa only [← eval_eq_sum_range] using h)
    i (Nat.lt_succ_iff.mpr le)

def Regular (f : K → K) : Prop :=
  ∃ P Q : K[X], ∀ t, High 0 t →
    P.eval t = f t * Q.eval t ∧ ExactPrice 0 (Q.eval t)

namespace Regular

variable {f g : K → K}

theorem const (a : K) : Regular (fun _ => a) :=
  ⟨C a, 1, by simpa using fun _ _ => ExactPrice.one⟩

theorem id : Regular (fun t => t) :=
  ⟨X, 1, by simpa using fun _ _ => ExactPrice.one⟩

theorem add (hf : Regular f) (hg : Regular g) : Regular (fun t => f t + g t) := by
  obtain ⟨P, Q, h⟩ := hf
  obtain ⟨R, S, k⟩ := hg
  refine ⟨P*S + R*Q, Q*S, fun t ht => ?_⟩
  rw [eval_add, eval_mul, eval_mul, eval_mul, (h t ht).1, (k t ht).1]
  exact ⟨by ring, by simpa using (h t ht).2.mul (k t ht).2⟩

theorem mul (hf : Regular f) (hg : Regular g) : Regular (fun t => f t * g t) := by
  obtain ⟨P, Q, h⟩ := hf
  obtain ⟨R, S, k⟩ := hg
  refine ⟨P*R, Q*S, fun t ht => ?_⟩
  rw [eval_mul, eval_mul, (h t ht).1, (k t ht).1]
  exact ⟨by ring, by simpa using (h t ht).2.mul (k t ht).2⟩

theorem sub (hf : Regular f) (hg : Regular g) : Regular (fun t => f t - g t) := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem eval {σ : Type} (P : MvPolynomial σ K) {x : K → σ → K}
    (hx : ∀ i, Regular (fun t => x t i)) : Regular (fun t => P.eval (x t)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using const a
  | add _ _ i j => simpa using i.add j
  | mul_X _ k i => simpa using i.mul (hx k)

theorem inv (hf : Regular f) (hp : ∀ t, High 0 t → ExactPrice p (f t)) :
    Regular (fun t => (f t)⁻¹) := by
  obtain ⟨P, Q, h⟩ := hf
  refine ⟨Q*C (mon (-p)), P*C (mon (-p)), fun t ht => ?_⟩
  rw [eval_mul, eval_mul, eval_C, (h t ht).1, mul_assoc (f t),
    inv_mul_cancel_left₀ (hp t ht).ne_zero]
  exact ⟨rfl, by simpa using (hp t ht).mul ((h t ht).2.mul (ExactPrice.mon (-p)))⟩

theorem step (hf : Regular f) (hp : ∀ t, High 0 t → Price p (f t)) :
    ∃ g, Regular g ∧ (∀ t, High 0 t → Price p (g t)) ∧
      ∀ t, High 0 t → f t = f 0 + g t * t := by
  obtain ⟨P, Q, h⟩ := hf.sub (const (f 0))
  have z : P.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, (h 0 .zero).1]; simp
  have c := polynomial_coefficients P (p := p) fun t ht => by
    rw [(h t ht).1]
    simpa using ((hp t ht).sub (hp 0 .zero)).mul (h t ht).2.price
  refine ⟨fun t => P.divX.eval t / Q.eval t,
    ⟨P.divX, Q, fun t ht => ⟨(div_mul_cancel₀ _ (h t ht).2.ne_zero).symm, (h t ht).2⟩⟩,
    fun t ht => ?_, fun t ht => ?_⟩
  · have d : Price p (P.divX.eval t) := by
      rw [eval_eq_sum_range]
      exact .sum fun i _ => by
        rw [coeff_divX]
        simpa using (c (i+1)).mul (ht.price.pow i)
    simpa using d.div (h t ht).2.low
  · rw [div_mul_eq_mul_div]
    have E := congrArg (Polynomial.eval t) P.divX_mul_X_add
    rw [eval_add, eval_mul, eval_X, z, eval_C, add_zero, (h t ht).1] at E
    rw [E, mul_div_cancel_right₀ _ (h t ht).2.ne_zero]
    ring

theorem jet (hf : Regular f) (hp : ∀ t, High 0 t → Price p (f t)) (n : ℕ) :
    ∃ c : ℕ → K, c 0 = f 0 ∧ (∀ i, Price p (c i)) ∧
      ∀ {t d}, 0 < d → Price d t →
        Price (p + n*d) (f t - ∑ i ∈ Finset.range n, c i * t^i) := by
  induction n generalizing f with
  | zero =>
    exact ⟨fun _ => f 0, rfl, fun _ => hp _ .zero,
      fun h k => by simpa using hp _ (k.high h)⟩
  | succ n ih =>
    obtain ⟨g, r, k, e⟩ := hf.step hp
    obtain ⟨c, -, pc, ec⟩ := ih r k
    refine ⟨fun | 0 => f 0 | i+1 => c i, rfl,
      fun | 0 => hp 0 .zero | i+1 => pc i, fun {t d} h v => ?_⟩
    rw [e t (v.high h), Finset.sum_range_succ', pow_zero, mul_one, add_comm _ (f 0),
      add_sub_add_left_eq_sub]
    simpa [pow_succ, ← mul_assoc, ← Finset.sum_mul, sub_mul, add_mul, ← add_assoc,
      add_comm] using (ec h v).mul v

end Regular

theorem unit {t : K} (h : High 0 t) : ExactPrice 0 (1-t) := ExactPrice.one.sub h

abbrev radius (w : ℝ) := w * 0.1
def Curve (w : ℝ) (b : ℕ) (f : K → K) : Prop :=
  ∃ c, Rattle.Window b 1 w c ∧ ∀ t, Price (radius w) t →
    Price (w*b) (f t - Rattle.value b c t)

/-- A geometric series plus a strictly smaller regular perturbation. -/
theorem curve {w : ℝ} (hw : 0 < w) (b : ℕ) {A : K}
    (pa : Price (-w/1000000) A) (la : Low 0 A)
    {F : K → K} (r : Regular F)
    (h : ∀ t, High 0 t → Price (radius w) (F t - A/(1-t))) :
    Curve w b (fun t => F t - F 0) := by
  have d : 0 < radius w := mul_pos hw (by norm_num)
  let n := Rattle.degree b + 1
  have rat : Regular (fun t => A/(1-t)) := by
    simp_rw [div_eq_mul_inv]
    exact .mul (.const _) (Regular.inv (.sub (.const _) .id) (fun _ => unit))
  obtain ⟨c, c0, pc, ec⟩ := (r.sub rat).jet h n
  have P i : Price (-w/1000000) (A + c i) := pa.add ((pc i).mono (by rarith [d, hw]))
  have L i : Low 0 (A + c i) := la.add ((pc i).high d)
  refine ⟨fun i => A + c i, ⟨?_, ?_, ?_⟩, fun t v => ?_⟩
  · intro i hi _
    have h' : (1:ℝ) ≤ i := by exact_mod_cast hi
    exact (P i).mono (by rarith [mul_le_mul_of_nonneg_left h' hw.le])
  · exact fun i _ _ => (L i).mono (by positivity)
  · exact fun i _ _ => ((P _).div (L i)).mono (by rarith [hw])
  · have we : w*b ≤ -w/1000000 + n*radius w := by
      simp [n, Rattle.degree, radius]
      linarith only [hw, mul_nonneg hw.le (Nat.cast_nonneg b)]
    have U := unit (v.high d)
    have ge : Price (w*b) (A/(1-t) - ∑ i ∈ Finset.range n, A*t^i) := by
      rw [← Finset.mul_sum, div_sub' U.ne_zero, mul_comm (1-t), mul_assoc, geom_sum_mul_neg,
        mul_sub, mul_one, sub_sub_cancel]
      exact ((pa.mul (v.pow n)).div U.low).mono (by simpa)
    have E := ((ec d v).mono (show w*b ≤ _ by rarith [we, hw, d])).add ge
    rw [sub_add_sub_comm, sub_add_cancel, add_comm, ← Finset.sum_add_distrib] at E
    simp_rw [← add_mul] at E
    rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ n from Nat.succ_pos _),
        Finset.sum_range_one, pow_zero, mul_one, c0, sub_zero, div_one,
        add_sub_cancel, ← sub_sub] at E
    exact E

/-! ## Curves from a pair of tuner legs -/

def idealDir (a b : Coord) : Coord := (a.pitch*b.q, b.q)

private theorem pair_cone (a b : Coord) (t : K)
    (ha : a.q ≠ 0) (hb : b.q ≠ 0) (ht : 1-t ≠ 0)
    (h : (a+t • idealDir a b).q ≠ 0) :
    (a+t • idealDir a b).cone + (b+t • -idealDir a b).cone =
      a.cone + b.cone + b.q * (a.pitch-b.pitch)^2 * t / (1-t) := by
  have left : (a+t • idealDir a b).cone = a.cone + t*b.q*a.pitch^2 := by
    rw [Coord.cone, div_eq_iff h, Coord.cone_eq]
    change (a.b + t*(a.pitch*b.q))^2 = (_ + _) * (a.q + t*b.q)
    rw [← Coord.pitch_mul ha]
    karith
  rw [left, Coord.cone_eq b]
  change _ + (b.b + t*(-(a.pitch*b.q)))^2 / (b.q + t*(-b.q)) = _
  rw [← Coord.pitch_mul hb, show b.q+t*(-b.q)=(1-t)*b.q by karith]
  rw [add_div' _ _ _ (mul_ne_zero ht hb), div_eq_iff (mul_ne_zero ht hb),
    add_mul _ (_/(1-t)), ← mul_assoc (_/(1-t)), div_mul_cancel₀ _ ht]
  karith

def reed (m : Shop) (i : m.Wave) (a : Coord) : Reed :=
  (a, (m.voice i).spin, (m.voice i).level)

variable [Request] [Design] [Forecast] {m : Shop} {s : Stage} {x : m.Chart}
theorem idealDir_price (hx : m.Shelf s x) (i j) :
    Price (-s.pitchR) (idealDir (x i) (x j)) := by
  unfold idealDir
  dprice s.weight_pos [hx.pitch i, (hx.q_cost j).1]

structure Direction (m : Shop) (s : Stage) (i : m.Wave) (d : Coord) : Prop where
  price : Price (-s.pitchR) d
  q : Price (toll s (m.weight i)) d.q

structure OK (m : Shop) (s : Stage) (i : m.Wave) (a : Coord) : Prop where
  positive : 0 < a.q
  exact : ExactPrice (toll s (m.weight i)) a.q
  bounded : a.Bounded s.pitchR
  test : s.TestReed (reed m i a)

variable {d e : Coord} {i j : m.Wave}

theorem Direction.neg (h : Direction m s i d) : Direction m s i (-d) :=
  ⟨h.price.neg, h.q.neg⟩

theorem Direction.near (h : Direction m s i d) (he : Price (s.fy 0.13) (e-d)) :
    Direction m s i e where
  price := by dprice s.weight_pos [he, h.price]
  q := by
    rw [← sub_add_cancel e.q d.q]
    apply Price.add _ h.q
    exact he.snd.mono (by unfold toll; split <;> eprice [s.weight_pos])

theorem Direction.ok (h : Direction m s i d) (hx : m.Shelf s x) {t : K} (ht : High 0 t) :
    OK m s i (x i + t • d) := by
  let a := x i + t • d
  have step := ht.mul_price h.q
  rw [zero_add] at step
  have eq : ExactPrice _ a.q := (hx.q_price i).add step
  obtain ⟨P, L⟩ := Shop.cost_band (Shop.toll_band eq)
  have pr : Price (-s.pitchR) a := by
    exact (hx.bench.leg i).price.add (by simpa using ht.price.smul h.price)
  refine ⟨pos_near (hx.q_pos i) (hx.q_price i).low ?_, eq,
    ⟨pr, L.mono (by eprice [s.weight_pos])⟩,
    ⟨?_, ⟨P, L, ?_⟩, hx.level i, ?_⟩⟩
  · change High _ ((x i).q + t*d.q - (x i).q)
    simpa using step
  · exact ⟨(hx.valid i).spin, (hx.valid i).int, (hx.valid i).nonneg⟩
  · exact (pr.fst.div L).mono (by simp)
  · change Price _ (s.baseKey (reed m i a)-s.baseKey (reed m i a))
    rw [sub_self]
    exact .zero

def root (m : Shop) (k : Keyboard) (i : m.Wave) (a : Coord) :=
  k.root (reed m i a)

abbrev precision (s : Stage) := s.fy (s.v 230.071)

variable {k : Keyboard}
private theorem Direction.arc (h : Direction m s i d)
    (hx : m.Shelf s x) (hb : s.toPlane.Bounds) (hk : Mode.Board s k)
    (ne : Price (s.fy 0.13) (e-d)) :
    ∃ f, Regular f ∧ ∀ t, High 0 t →
      Price (precision s) (root m k i (x i + t • e) - f t) ∧
      Price (radius s.weight) (f t - (-s.c * (x i + t • d).cone - m.spinTax s i)) := by
  obtain ⟨P, -, pol⟩ := hk.polynomial.root (m.voice i).spin
  have ok {t} (ht : High 0 t) := (h.near ne).ok hx ht
  refine ⟨fun t => P.eval (reed m i (x i + t • e)).args, ?_, fun t ht => ?_⟩
  · apply Regular.eval
    have q : Regular (fun t => (x i + t • e).q) :=
      (Regular.const (x i).q).add (Regular.id.mul (Regular.const e.q))
    intro j
    fin_cases j
    · exact q
    · exact q.inv (fun _ ht => (ok ht).exact)
    · exact (Regular.const (x i).b).add (Regular.id.mul (Regular.const e.b))
    · exact .const (m.voice i).level
  · have pc := pol _ (ok ht).test rfl (ok ht).positive
    refine ⟨pc, Price.sub_trans (pc.sub_symm.mono (by eprice [s.weight_pos])) ?_⟩
    have rt := (hk.calibration (ok ht).test).root
    have base := Shop.baseKey_eq (x := fun _ => x i + t • e) (s := s)
      (m := m) (i := i) (ok ht).positive
    apply Price.sub_trans (rt.mono (by eprice [s.weight_pos]))
    change s.baseKey (reed m i (x i + t • e)) = _ at base
    rw [base, sub_sub_sub_cancel_right, ← mul_sub]
    have cost : Price (s.fy 0.13) ((x i+t • e)-(x i+t • d)) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
      simpa using ht.price.smul ne
    exact (hb.c.price.neg.mul
      ((ok ht).bounded.cone_lip (h.ok hx ht).bounded cost)).mono (by eprice [s.weight_pos])

def response (m : Shop) (x : m.Chart) (k : Keyboard) (i : m.Wave) (d : Coord) : K :=
  root m k i (x i + d) - root m k i (x i)

theorem response_curve (hx : m.Shelf s x) (hb : s.toPlane.Bounds) (hk : Mode.Board s k)
    (ch : toll s (m.weight i) = toll s (m.weight j))
    (gap : ExactPrice 0 ((x i).pitch - (x j).pitch))
    (near : Price (s.fy 0.13) (e - idealDir (x i) (x j))) :
    Curve s.weight (dosage s m.crew) (fun t =>
      response m x k i (t • e) + response m x k j (-(t • e))) := by
  let d := idealDir (x i) (x j)
  have h : Direction m s j d := ⟨idealDir_price hx i j, (hx.q_price j).price⟩
  have h' : Direction m s i d := ⟨h.price, ch.symm ▸ h.q⟩
  obtain ⟨f, r, cf⟩ := h'.arc hx hb hk near
  obtain ⟨g, r', cg⟩ := h.neg.arc hx hb hk (e := -e) (by rw [← neg_sub']; exact near.neg)
  let D := (x j).q * ((x i).pitch-(x j).pitch)^2
  let A := -s.c * D
  have costs : Price (-s.weight/1000000) A ∧ Low 0 A := by
    unfold A D
    dprice s.weight_pos [hb.c.exactPrice, gap, hx.q_cost j]
  let C := -s.c*((x i).cone + (x j).cone - D) - m.spinTax s i - m.spinTax s j
  have est t (ht : High 0 t) :
      Price (radius s.weight) ((f t + g t - C) - A/(1-t)) := by
    have eq := pair_cone (x i) (x j) t (hx.q_pos i).ne' (hx.q_pos j).ne'
      (unit ht).ne_zero (h'.ok hx ht).positive.ne'
    change (x i+t • d).cone + (x j+t • -d).cone =
      (x i).cone + (x j).cone + D*t/(1-t) at eq
    rw [show D*t/(1-t) = D/(1-t) - D by
      rw [div_sub' (unit ht).ne_zero, show D-(1-t)*D=D*t by karith]] at eq
    unfold A C
    rw [mul_div_assoc]
    convert (cf t ht).2.add (cg t ht).2 using 1
    karith [eq * s.c]
  obtain ⟨c, w, step⟩ := curve s.weight_pos (dosage s m.crew) costs.1 costs.2
    ((r.add r').sub (.const C)) est
  refine ⟨c, w, fun t p => Price.sub_trans ?_ (step t p)⟩
  have hp : High 0 t := p.high (by eprice [s.weight_pos])
  have E := ((cf t hp).1.add (cg t hp).1).sub ((cf 0 .zero).1.add (cg 0 .zero).1)
  simp only [zero_smul, add_zero, smul_neg, neg_zero] at E
  unfold response
  apply Price.mono (p := precision s)
  · convert E using 1; karith
  · unfold dosage
    split <;> eprice [s.weight_pos]

/-! ## The two levels of mesh rounding -/

variable {A R : Type} [Reps A R]

omit [Request] [Design] [Forecast] in
theorem round_to [Tabular A] {z : K} (hz : z ≠ 0) (pz : Price p z)
    {f : A → K} (hf : Lifts f) :
    ∃ g, Lifts g ∧ (∀ i, IntK (g i/z)) ∧ ∀ i, Price p (g i-f i) := by
  obtain ⟨d, l, r, t⟩ := round_table (hf.div (.const z) fun _ _ => hz)
  refine ⟨fun i => K.floor (f i/z+d)*z, (Zed.lifts_val_iff.mpr t).mul (.const _),
    fun i => ?_, fun i => ?_⟩
  · rw [mul_div_cancel_right₀ _ hz]
    exact .floor _
  · have a : Price 0 (K.floor (f i/z+d)-f i/z) := by
      apply Price.one.of_abs_le
      rw [abs_one, abs_le]
      constructor
      · karith [l, K.lt_floor_add_one (f i/z+d)]
      · karith [r, K.floor_le (f i/z+d)]
    simpa [sub_mul, div_mul_cancel₀ _ hz] using a.mul pz

omit [Request] [Design] [Forecast] in
def grid (z : K) : AddSubgroup K where
  carrier := {x | IntK (x/z)}
  zero_mem' := by change IntK _; rw [zero_div]; exact .zero
  add_mem' := by intro x y h k; change IntK _; rw [add_div]; exact IntK.add h k
  neg_mem' := by intro x h; change IntK _; rw [neg_div]; exact IntK.neg h

section
variable (s : Stage)

/-- Vertical frequency at reed coordinate. -/
def vertical : Coord →ₗ[K] K where
  toFun a := a.q / (s.α^2*s.cu)
  map_add' _ _ := add_div ..
  map_smul' _ _ := mul_div_assoc ..

/-- Time frequency at key zero. -/
def intercept : Coord →ₗ[K] K where
  toFun a := (a.b/s.α-s.cz*vertical s a)/s.ct
  map_add' a b := by
    rw [map_add, show (a+b).b=a.b+b.b from rfl]
    karith
  map_smul' k a := by
    rw [map_smul, show (k • a).b=k*a.b from rfl]
    simp only [smul_eq_mul, RingHom.id_apply]
    karith

/-- Fractional twist at key zero; required to be integral. -/
def twist : Coord →ₗ[K] K :=
  s.τ • intercept s + s.dz • vertical s

def pinned : AddSubgroup Coord :=
  (grid s.axial).comap (vertical s).toAddMonoidHom ⊓ (grid 1).comap (twist s).toAddMonoidHom

theorem pinned_iff (a : Coord) :
    a ∈ pinned s ↔ IntK (vertical s a / s.axial) ∧ IntK (twist s a) := by
  conv_rhs => rw [← div_one (twist s a)]
  rfl

theorem pinned_smul {a : Coord} (ha : a ∈ pinned s) {k : K} (hk : IntK k) :
    k • a ∈ pinned s := by
  rw [pinned_iff] at *
  rw [map_smul, map_smul, smul_eq_mul, mul_div_assoc]
  exact ⟨hk.mul ha.1, hk.mul ha.2⟩

def encode (l q : K) : Coord :=
  (s.α*(s.ct*l+s.cz*q), s.α^2*s.cu*q)

variable {s} (hs : s.Valid)
include hs

theorem drift : s.toDrift.Valid (s.fy s.geom) := hs.frame.drift

theorem α_ne : s.α ≠ 0 := hs.frame.α_pos.ne'

theorem αcu : s.α^2*s.cu ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (α_ne hs)) (drift hs).cu_ne

theorem vertical_encode (l q : K) : vertical s (encode s l q) = q :=
  mul_div_cancel_left₀ _ (αcu hs)

theorem intercept_encode (l q : K) : intercept s (encode s l q) = l := by
  change ((s.α*_)/s.α-s.cz*vertical s (encode s l q))/s.ct=l
  rw [vertical_encode hs, mul_div_cancel_left₀ _ (α_ne hs), add_sub_cancel_right,
    mul_div_cancel_left₀ _ (drift hs).ct_ne]

theorem encode_id (a : Coord) : encode s (intercept s a) (vertical s a) = a := by
  apply Prod.ext
  · change s.α*(s.ct*((a.b/s.α-s.cz*_)/s.ct)+_) = _
    rw [mul_div_cancel₀ _ (drift hs).ct_ne, sub_add_cancel,
      mul_div_cancel₀ _ (α_ne hs)]
  · exact mul_div_cancel₀ _ (αcu hs)

theorem lifts_vertical : Lifts (vertical s) :=
  LiftsOn.id.snd.div (.const _) (fun _ _ => αcu hs)

theorem lifts_intercept : Lifts (intercept s) :=
  (((LiftsOn.id.fst.div (.const _) (fun _ _ => (α_ne hs))).sub
    (.mul (.const _) (lifts_vertical hs))).div (.const _) (fun _ _ => (drift hs).ct_ne))

theorem round_chart [Tabular A] {f : A → Coord} (hf : Lifts f) :
    ∃ g : A → Coord, Lifts g ∧ (∀ i, g i ∈ pinned s) ∧ ∀ i, Price (s.fy 0.49) (g i-f i) := by
  obtain ⟨q, lq, iq, pq⟩ := round_to hs.clk.axial_pos.ne' hs.clk.axial_price
    (hf.post (lifts_vertical hs))
  have h : Lifts (fun i => twist s (f i)) :=
    (LiftsOn.mul (.const s.τ) (hf.post (lifts_intercept hs))).add
      (.mul (.const s.dz) (hf.post (lifts_vertical hs)))
  obtain ⟨j, lj, ij, pj⟩ := round_to one_ne_zero Price.one h
  have d := drift hs
  let l i := (j i-s.dz*q i)/s.τ
  have ll : Lifts l := (lj.sub (.mul (.const _) lq)).div (.const _) fun _ _ => d.τ_pos.ne'
  refine ⟨fun i => encode s (l i) (q i),
    .pair (.mul (.const _) (.add (.mul (.const _) ll) (.mul (.const _) lq)))
      (.mul (.const _) lq),
    fun i => ?_, fun i => ?_⟩
  · rw [pinned_iff, vertical_encode hs]
    refine ⟨iq _, ?_⟩
    change IntK (s.τ*intercept s _+s.dz*vertical s _)
    rw [vertical_encode hs, intercept_encode hs, mul_div_cancel₀ _ d.τ_pos.ne', sub_add_cancel]
    simpa using ij i
  · have pt := pq i
    change Price (s.fy (-s.geom)) (q i - vertical s (f i)) at pt
    have pe : Price (s.fy (-3*s.geom)) (l i - intercept s (f i)) := by
      rw [show intercept s (f i) = (twist s (f i)-s.dz*vertical s (f i))/s.τ by
        change _ = (s.τ*_+_*_-_)/_
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ d.τ_pos.ne']]
      unfold l
      have jt : Price 0 (j i - twist s (f i)) := pj i
      rw [← sub_div, sub_sub_sub_comm, ← mul_sub, div_eq_mul_inv]
      dprice s.weight_pos [jt, pt, d.dz_price, d.τ_inv_price, d.τ_pos.ne']
    rw [← encode_id hs (f i)]
    change Price _ (encode s (l i) (q i) - encode s _ _)
    unfold encode
    rw [Prod.mk_sub_mk, ← mul_sub, add_sub_add_comm, ← mul_sub, ← mul_sub, ← mul_sub]
    dprice s.weight_pos [pe, pt, d.ct_price, d.cu_price, d.cz_price, α_price s]

end

/-! ## Choosing shifts to pay off the target residual -/

open Ultra in
omit [Request] [Design] [Forecast] in
theorem argmin {B S : Type} [Reps B S] [Tabular B] [DiscreteZ A] (b : B)
    {F : A × B → K} (h : Lifts F) :
    ∃ g : A → B, Lifts g ∧ ∀ a x, F (a, g a) ≤ F (a, x) := by
  have ex : Ev (∀ r : R, ∃ s ∈ tableZ B, ∀ t ∈ tableZ B, h.model (r, s) ≤ h.model (r, t)) := by
    filter_upwards [(Reads.rep b).mem_tableZ] with i hi r
    exact Finset.exists_min_image _ (fun s => h.model (r, s)) ⟨_, hi⟩
  have ex' := ev_exists.mp (ex.mono fun hi => Classical.skolem.mp hi)
  obtain ⟨w, hw⟩ := ex'
  have hr (a : A) := ev_forall.mp hw (rep a)
  choose g hg using fun a => (tabulates B).sound (hr a).left
  refine ⟨g, ⟨w, fun a _ _ v => (hg a).congr (((Reads.rep a).ev_eq v).mono (congrArg w))⟩,
    fun a x => ?_⟩
  exact (h.models trivial ((Reads.rep a).pair (hg a))).le
    (h.models trivial ((Reads.rep a).pair (.rep x)))
    ((ev_imp.mp (ev_forall.mp (hr a).right _)) (Reads.rep x).mem_tableZ)

def GoodWidth (r : ℝ) := r = 0.1 ∨ r = 0.15

abbrev rad (s : Stage) := s.fy 0.35
open scoped ZoomCalc.Tablet

abbrev Shift (s : Stage) (r : ℝ) := ↥(Zed.floor (mon (s.fy (r-0.35)))).set

variable {r : ℝ}

def step (l : Shift s r) := mon (rad s)*l.1.val

theorem step_lifts : Lifts (@step _ _ _ _ s r) :=
  .mul (.const _) (Zed.lifts_val_iff.mpr LiftsOn.id.val)

theorem step_price (l : Shift s r) : Price (s.fy r) (step l) := by
  have e := Zed.le_floor.mp (Zed.mem_set.mp l.2)
  rw [Zed.val_abs] at e
  exact ((Price.mon _).mul (Price.of_mon e)).mono (by unfold rad Params.fy; rarith)

def zeroShift (s : Stage) (r : ℝ) : Shift s r :=
  ⟨0, Zed.mem_set.mpr (Zed.le_floor.mpr (by rw [abs_zero, Zed.val_zero]; exact (mon_pos _).le))⟩

theorem tune [DiscreteZ A] [Rattle.Law] {b n : ℕ}
    (hb : 10000 ≤ b) (hn : 2^(1000*b) ≤ n) (hr : GoodWidth r)
    {f : A → Fin n → K → K}
    (c : ∀ a i, Curve s.weight b (f a i))
    (lf : ∀ i, Lifts (fun p : A × Shift s r => f p.1 i (step p.2)))
    {z : A → K} (lz : Lifts z) :
    ∃ l : A → Fin n → Shift s r, Lifts l ∧ ∀ a, Price (s.fy (r+0.02)) (z a) →
      Price (s.fy b) ((∑ i, f a i (step (l a i))) - z a) := by
  let F (a : A) (x : Fin n → Shift s r) := (∑ i, f a i (step (x i))) - z a
  have lifts : Lifts (Function.uncurry F) :=
    (LiftsOn.sum (fun i _ => (LiftsOn.id.fst.pair (LiftsOn.id.snd.apply i)).post (lf i))).sub
      (LiftsOn.id.fst.post lz)
  obtain ⟨l, ll, h⟩ := argmin (fun _ => zeroShift s r) lifts.abs
  refine ⟨l, ll, fun a p => ?_⟩
  choose poly hw he using c a
  obtain ⟨y, adm, cost⟩ := Rattle.Law.tune s.weight_pos hb hn hr poly hw (z a) p
  let x (i) : Shift s r := ⟨⟨y i, (adm i).1⟩, Zed.mem_set.mpr (Zed.le_floor.mpr (by
    rw [Zed.val_abs]; exact (adm i).2))⟩
  apply Price.of_abs_le _ (h a x)
  apply Price.sub_trans _ cost
  rw [← Finset.sum_sub_distrib]
  exact .sum fun i _ => he i _ ((step_price (x i)).mono (by
    rcases hr with rfl|rfl <;> eprice [s.weight_pos]))

abbrev fee (s : Stage) (m : Shop) := s.fy (dosage s m.crew)
abbrev roomTo (s : Stage) (r : ℝ) := s.fy (r - 0.005)

theorem equal_toll (h : m.Static s) (a : m.rig.Bay) (i j : m.rig.Knob) :
    toll s (m.weight (m.rig.tuner a i)) = toll s (m.weight (m.rig.tuner a j)) := by
  by_cases c : m.crew = .tanner
  · have ht i : (m.weight i).team = .tanner := (h.only i).trans c
    simp [toll, Weight.high, ht]
  · rw [h.tuner_weight _ _ c, h.tuner_weight _ _ c]

theorem response_lifts (hx : m.Shelf s x) (hk : Mode.Board s k)
    {i : A → m.Wave} {d : A → Coord} (li : Lifts i) (ld : Lifts d)
    (ok : ∀ a, OK m s (i a) (x (i a) + d a)) :
    Lifts (fun a => response m x k (i a) (d a)) :=
  (hk.liftable.root.comp (((li.post hx.bench.lifts).add ld).pair
    (li.post hx.pipe_lifts).snd) (fun a _ => (ok a).test)).sub
    (hk.liftable.root.comp (li.post hx.pipe_lifts) (fun _ _ => hx.testReed _))

theorem pair (hs : s.Valid) (hb : s.toPlane.Bounds) (hk : Mode.Board s k)
    (hx : m.Shelf s x) (hr : GoodWidth r)
    (u v : m.rig.Knob) (ne : u ≠ v) :
    let F (a : m.rig.Bay) (d : Coord) :=
      response m x k (m.rig.tuner a u) d + response m x k (m.rig.tuner a v) (-d)
    ∃ V : m.rig.Bay → Coord, Lifts V ∧
      (∀ a (l : Shift s r), step l • V a ∈ pinned s ∧ Price (roomTo s r) (step l • V a)) ∧
      (∀ a, Curve s.weight (dosage s m.crew) (fun t => F a (t • V a))) ∧
      Lifts (fun p : m.rig.Bay × Shift s r => F p.1 (step p.2 • V p.1)) := by
  intro F
  let i a := m.rig.tuner a u
  let j a := m.rig.tuner a v
  let d a := idealDir (x (i a)) (x (j a))
  let w := mon (rad s)
  have nw : w ≠ 0 := (mon_pos _).ne'
  have li : Lifts i := (LiftsOn.id.pair (.const u)).post hx.static.rig.tuner_lifts
  have lj : Lifts j := (LiftsOn.id.pair (.const v)).post hx.static.rig.tuner_lifts
  have q := (lj.post hx.bench.lifts).snd
  have ld : Lifts d := ((li.post hx.pitch_lifts).mul q).pair q
  obtain ⟨e, le, pin, err⟩ := round_chart hs (LiftsOn.smul (.const w) ld)
  let V a := w⁻¹ • e a
  have lv : Lifts V := .smul (.const _) le
  have near a : Price (s.fy 0.13) (V a - d a) := by
    have h := (ExactPrice.mon (rad s)).inv.price.smul (err a)
    rw [smul_sub, inv_smul_smul₀ nw] at h
    exact h.mono (by eprice [s.weight_pos])
  have toll := fun a => equal_toll hx.static a u v
  have dj a : Direction m s (j a) (V a) :=
    Direction.near ⟨idealDir_price hx (i a) (j a), (hx.q_price (j a)).price⟩ (near a)
  have di a : Direction m s (i a) (V a) := ⟨(dj a).price, (toll a).symm ▸ (dj a).q⟩
  have st (l : Shift s r) : High 0 (step l) :=
    (step_price l).high (by rcases hr with rfl|rfl <;> eprice [s.weight_pos])
  refine ⟨V, lv, fun a l => ⟨?_, ((step_price l).smul (di a).price).mono ?_⟩,
    fun a => response_curve hx hb hk (toll a) (hx.bench.spaced a u v ne) (near a), ?_⟩
  · change (w*l.1.val) • w⁻¹ • e a ∈ _
    rw [mul_comm, mul_smul, smul_inv_smul₀ nw]
    exact pinned_smul _ (pin a) l.1.int
  · rcases hr with rfl|rfl <;> eprice [s.weight_pos]
  · have ls : Lifts (fun p : m.rig.Bay × Shift s r => step p.2 • V p.1) :=
      (LiftsOn.id.snd.post step_lifts).smul (LiftsOn.id.fst.post lv)
    exact (response_lifts hx hk (LiftsOn.id.fst.post li) ls (fun p => (di _).ok hx (st _))).add
      (response_lifts hx hk (LiftsOn.id.fst.post lj) ls.neg (fun p => by
        rw [← smul_neg]; exact (dj _).neg.ok hx (st _)))

theorem size (s : Stage) (t : Team) :
    10000 ≤ dosage s t ∧ 2^(1000*dosage s t) ≤ strings s t := by
  unfold dosage strings
  split <;> constructor <;> eprice []

omit [Request] [Design] [Forecast] in
@[simp] theorem response_zero (m : Shop) (x : m.Chart) (k : Keyboard) (i : m.Wave) :
    response m x k i 0 = 0 := by simp [response]

section
variable [Rattle.Law]

theorem strings_play (hs : s.Valid) (hb : s.toPlane.Bounds) (hk : Mode.Board s k)
    (hx : m.Shelf s x) (hr : GoodWidth r)
    {z : m.rig.Bay → K} (lz : Lifts z) :
    ∃ d : m.rig.Bay → m.rig.Knob → Coord, Lifts (Function.uncurry d) ∧
      (∀ a i, d a i ∈ pinned s ∧ Price (roomTo s r) (d a i)) ∧
      (∀ a, ∑ i, d a i = 0) ∧
      ∀ a, Price (s.fy (r+0.02)) (z a) →
        Price (fee s m) ((∑ i, response m x k (m.rig.tuner a i) (d a i)) - z a) := by
  let N := Fin (strings s m.crew)
  obtain ⟨w⟩ : Nonempty (N × Bool ↪ m.rig.Knob) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa [Rig.Knob, N, Nat.mul_comm] using hx.static.knobs)
  choose V lv cost poly lifts using fun n => pair hs hb hk hx hr
    (w (n, true)) (w (n, false)) (w.injective.ne (by simp))
  obtain ⟨l, ll, pay⟩ := tune (size s m.crew).1 (size s m.crew).2 hr
    (fun a n => poly n a) lifts lz
  let D n a := step (l a n) • V n a
  let d a := Function.extend w (fun p => if p.2 then D p.1 a else -D p.1 a) 0
  have on a p : d a (w p) = if p.2 then D p.1 a else -D p.1 a := w.injective.extend_apply ..
  have off a i (h : i ∉ Set.range w) : d a i = 0 := Function.extend_apply' _ _ _ h
  have ld (i) : Lifts (fun a => d a i) := by
    by_cases h : i ∈ Set.range w
    · obtain ⟨⟨n, b⟩, rfl⟩ := h
      have j : Lifts (D n) := ((ll.apply n).post step_lifts).smul (lv n)
      simp_rw [on]
      cases b
      · exact j.neg
      · exact j
    · simp_rw [off _ i h]
      exact .const _
  refine ⟨d, LiftsOn.split_standard LiftsOn.id.snd ?_, fun a i => ?_, fun a => ?_,
    fun a za => ?_⟩
  · exact fun i => (LiftsOn.id.fst.post (ld i)).congr
      fun p hp => congrArg (d p.1) hp.2.symm
  · by_cases h : i ∈ Set.range w
    · obtain ⟨⟨n, b⟩, rfl⟩ := h
      rw [on]
      have c := cost n a (l a n)
      cases b
      · exact ⟨neg_mem c.1, c.2.neg⟩
      · exact c
    · rw [off _ _ h]; exact ⟨zero_mem _, .zero⟩
  · rw [← Fintype.sum_of_injective w w.injective _ _ (off a) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp [on]
  · rw [← Fintype.sum_of_injective w w.injective _ _ _ (fun _ => rfl),
      Fintype.sum_prod_type]
    · simp [on]
      exact pay a za
    · intro i hi
      rw [off _ _ hi, response_zero]

/-- Apply all strings in one phase. -/
theorem pass_base (hs : s.Valid) (hb : s.toPlane.Bounds) (hk : Mode.Board s k)
    (hx : m.Shelf s x) (hr : GoodWidth r) (b : Bool)
    {z : m.rig.Bay → K} (lz : Lifts z) (pz : ∀ a, Price (s.fy (r+0.02)) (z a)) :
    ∃ d : m.Chart, Lifts d ∧ (∀ i, d i ∈ pinned s ∧ Price (roomTo s r) (d i)) ∧
      ∀ a, (m.rig.early a = true ∨ b = false) →
        m.rig.readout d a = 0 ∧
        Price (fee s m) (m.rig.readout (fun i => response m x k i (d i)) a -
          if m.rig.early a = b then z a else 0) := by
  obtain ⟨e, le, cost, zero, pay⟩ := strings_play hs hb hk hx hr lz
  have h := hx.static.rig
  let f a i := if m.rig.early a = b then e a i else 0
  have lf : Lifts (Function.uncurry f) :=
    ((LiftsOn.id.fst.post h.early_lifts).eq (.const b)).if_then_else le (.const _)
  refine ⟨m.rig.paint f, h.paint_lifts lf, fun i => ?_, fun a ha => ?_⟩
  · by_cases hi : i ∈ Set.range (Function.uncurry m.rig.tuner)
    · obtain ⟨⟨a, j⟩, rfl⟩ := hi
      dsimp
      rw [h.paint_tuner]
      unfold f
      split
      · exact cost a j
      · exact ⟨zero_mem _, .zero⟩
    · rw [m.rig.paint_out f hi]
      exact ⟨zero_mem _, .zero⟩
  · rw [h.settlement_paint f a b ha (by intros; exact ite_eq_right ‹_›), h.settlement _ a b ha]
    · simp_rw [h.paint_tuner]
      split
      · rename_i ok
        simp only [f, ok, ite_true]
        exact ⟨zero _, pay a (pz a)⟩
      · rename_i no
        simp [f, no, Price.zero]
    · intro i _ ne
      by_cases hi : i ∈ Set.range (Function.uncurry m.rig.tuner)
      · obtain ⟨⟨u, j⟩, rfl⟩ := hi
        refine ⟨u, ?_, j, rfl⟩
        by_contra nope
        exact ne (by simp [h.paint_tuner, f, nope])
      · exact (ne (by rw [m.rig.paint_out f hi, response_zero])).elim

end

/-! ## Restoring exact totals at pivots -/

section

omit [Request] [Design] [Forecast]

variable {T U : Type} [AddCommGroup T] [Prices T] [PriceGroup T]

theorem read_cost {f : m.Wave → T}
    (h : ∀ i, Price p (f i)) (a) : Price p (m.rig.readout f a) :=
  price_dot _ (fun i _ => h i)

theorem read_close {f g : m.Wave → T}
    (h : ∀ i, Price p (f i - g i)) (a) :
    Price p (m.rig.readout f a - m.rig.readout g a) := by
  rw [← Pi.sub_apply, ← Rig.readout_sub]
  exact read_cost (f := f-g) h a

variable [Reps T U] [AddCommGroup U] [RepsGroup T U]

theorem restore {B : ℕ} (h : m.rig.Valid B) (S : AddSubgroup T)
    {y : m.rig.Bay → T} (ly : Lifts y) (my : ∀ a, y a ∈ S)
    {x : m.Wave → T} (lx : Lifts x) (mx : ∀ i, x i ∈ S)
    (close : ∀ a, Price p (m.rig.readout x a - y a)) :
    ∃ z, Lifts z ∧ (∀ i, z i ∈ S) ∧ m.rig.readout z = y ∧
      (∀ i, Price p (z i - x i)) ∧
      (∀ i, i ∉ Set.range m.rig.pivot → z i = x i) ∧
      (∀ a, m.rig.readout x a = y a → ∀ i ∈ (m.rig.demand a).support, z i = x i) := by
  let e := y - m.rig.readout x
  let d := m.rig.post e
  have ld : Lifts d := h.post_lifts (ly.sub (h.readout_lifts lx))
  have cost i : d i ∈ S ∧ Price p (d i) := by
    by_cases hi : i ∈ Set.range m.rig.pivot
    · obtain ⟨a, rfl⟩ := hi
      unfold d
      rw [h.post_pivot]
      refine ⟨S.sub_mem (my a) ?_, (close a).sub_symm⟩
      rw [Rig.readout, Word.dot_def]
      exact S.sum_mem (fun i _ => S.zsmul_mem (mx i) _)
    · unfold d
      rw [m.rig.post_out _ hi]
      exact ⟨S.zero_mem, .zero⟩
  have off i (hi : i ∉ Set.range m.rig.pivot) : (d+x) i = x i := by
    simp [d, m.rig.post_out _ hi]
  refine ⟨d+x, ld.add lx, fun i => S.add_mem (cost i).1 (mx i),
    ?_, fun i => by simpa using (cost i).2, off, fun a eq i hi => ?_⟩
  · simp [Rig.readout_add, d, h.readout_post, e]
  · by_cases pi : i ∈ Set.range m.rig.pivot
    · obtain ⟨b, rfl⟩ := pi
      have : a = b := by
        by_contra n
        exact Finsupp.mem_support_iff.mp hi (h.away _ _ _ n (.inr (.inr rfl)))
      subst b
      simp [d, h.post_pivot, e, eq]
    · exact off i pi

end

/-! ## The two passes -/

structure Session (s : Stage) (m : Shop) where
  valid : s.Valid
  bounds : s.toPlane.Bounds
  G : Rest
  board : Mode.Board s (s.keys G)
  y : m.Chart
  shelf : m.Shelf s y
  near {x : m.Chart} : Lifts x → m.Nearby s x y → m.Shelf s x
  paid : m.Paid s y
  z : m.Wave → K
  lifts : Lifts z
  price i : Price (s.fy 1) (z i)

def base (s : Stage) (m : Shop) (x : m.Chart) (i : m.Wave) :=
  s.baseKey (m.pipe x i)

theorem base_lip (hb : s.toPlane.Bounds) {y : m.Chart}
    (hx : m.Shelf s x) (hy : m.Shelf s y) {i}
    (d : Price p (x i-y i)) :
    Price (p - 4*s.pitchR) (base s m x i - base s m y i) := by
  rw [base, base, Shop.baseKey_eq (hx.q_pos i), Shop.baseKey_eq (hy.q_pos i),
    sub_sub_sub_cancel_right, ← mul_sub]
  simpa using hb.c.price.neg.mul ((hx.bench.leg i).cone_lip (hy.bench.leg i) d)

namespace Session
variable (o : Session s m)

/-- Demand totals in key. -/
def bill := m.rig.readout (base s m o.y)

/-- Demand totals in reed coordinates. -/
def goal (a : m.rig.Bay) :=
  encode s ((m.target a).1 - o.bill a / s.τ) (m.target a).2

def wish (x : m.Chart) (i : m.Wave) :=
  root m (s.keys o.G) i (x i) + s.τ*o.z i

def residual (x : m.Chart) :=
  o.bill - m.rig.readout (o.wish x)

theorem bill_lifts : Lifts o.bill :=
  o.shelf.static.rig.readout_lifts o.shelf.key_lifts

theorem goal_lifts : Lifts o.goal := by
  have l := o.shelf.static.target_lifts
  have k := l.fst.sub (o.bill_lifts.div (.const _) (fun _ _ => (drift o.valid).τ_pos.ne'))
  exact .pair (.mul (.const _) (.add (.mul (.const _) k) (.mul (.const _) l.snd)))
    (.mul (.const _) l.snd)

theorem goal_mem (a) : o.goal a ∈ pinned s := by
  rw [pinned_iff, goal, vertical_encode o.valid]
  refine ⟨(o.shelf.static.mesh a).2, ?_⟩
  change IntK (s.τ*intercept s _ + s.dz*vertical s _)
  rw [vertical_encode o.valid, intercept_encode o.valid, mul_sub,
    mul_div_cancel₀ _ (drift o.valid).τ_pos.ne', sub_add_eq_add_sub, ← neg_sub]
  exact (o.paid.twist a).neg

theorem goal_close (a) :
    Price (s.fy 0.4) (m.rig.readout o.y a - o.goal a) := by
  have pc : Price (-3*s.pitchR) (o.bill a) :=
    read_cost (o.shelf.key_price o.bounds) a
  rw [o.paid.coord]
  change Price _ (encode s (m.target a).1 (m.target a).2 - encode s _ _)
  unfold encode
  rw [Prod.mk_sub_mk, sub_self, ← mul_sub, add_sub_add_right_eq_sub, ← mul_sub, sub_sub_cancel,
    div_eq_mul_inv]
  have d := drift o.valid
  dprice s.weight_pos [α_price s, d.ct_price, d.τ_inv_price, pc]

theorem wish_lifts (hx : m.Shelf s x) : Lifts (o.wish x) :=
  (o.board.liftable.root.comp hx.pipe_lifts (fun _ _ => hx.testReed _)).add
    (.mul (.const _) o.lifts)

theorem wish_price (hx : m.Shelf s x) (i) :
    Price (s.fy 0.46) (o.wish x i - base s m x i) := by
  rw [wish, add_sub_right_comm]
  exact (o.board.calibration (hx.testReed i)).root.add
    (((drift o.valid).τ_price.mul (o.price i)).mono (by eprice [s.weight_pos]))

structure Ready (p : ℝ) (x : m.Chart) : Prop where
  shelf : m.Shelf s x
  mem (i : m.Wave) : x i ∈ pinned s
  close (i : m.Wave) : Price p (x i - o.y i)
  exact : m.rig.readout x = o.goal

theorem start : ∃ x, o.Ready (s.fy 0.4) x := by
  obtain ⟨x, lx, xm, xc⟩ := round_chart o.valid o.shelf.bench.lifts
  have d i : Price (s.fy 0.4) (x i - o.y i) := (xc i).mono (by eprice [s.weight_pos])
  obtain ⟨v, lv, vm, ve, close, -⟩ := restore o.shelf.static.rig _ o.goal_lifts o.goal_mem lx xm
    (fun a => (read_close d a).sub_trans (o.goal_close a))
  have vc i := (close i).sub_trans (d i)
  exact ⟨v, o.near lv (fun i => (vc i).mono (by eprice [s.weight_pos])), vm, vc, ve⟩

section
variable [Rattle.Law]
theorem pass (hr : GoodWidth r) (b : Bool)
    (hx : o.Ready p x) (hp : s.fy (r+0.02) ≤ p - 4*s.pitchR) :
    ∃ v, o.Ready (roomTo s r) v ∧ ∀ a, (m.rig.early a = true ∨ b = false) →
      (m.rig.early a = b ∨ Price (fee s m) (o.residual x a)) →
      Price (fee s m) (o.residual v a) := by
  have le : roomTo s r ≤ p :=
    (le_trans (by rcases hr with rfl|rfl <;> eprice [s.weight_pos]) hp).trans
      (sub_le_self _ (by eprice [s.weight_pos]))
  have h := o.shelf.static.rig
  have l : Lifts (o.residual x) :=
    o.bill_lifts.sub (h.readout_lifts (o.wish_lifts hx.shelf))
  have cost a : Price (s.fy (r+0.02)) (o.residual x a) :=
    (read_close (f := o.wish x) (g := base s m o.y) (fun i =>
      ((o.wish_price hx.shelf i).mono (show s.fy (r+0.02) ≤ _ by
          rcases hr with rfl|rfl <;> eprice [s.weight_pos])).sub_trans
        ((base_lip o.bounds hx.shelf o.shelf (hx.close i)).mono hp)) a).sub_symm
  obtain ⟨d, ld, cd, win⟩ := pass_base o.valid o.bounds o.board hx.shelf hr b l cost
  have xe a : m.rig.readout (x+d) a = o.goal a + m.rig.readout d a := by
    rw [Rig.readout_add, hx.exact, Pi.add_apply]
  have ec a : Price (roomTo s r) (m.rig.readout (x+d) a - o.goal a) := by
    rw [xe, add_sub_cancel_left]
    exact read_cost (fun i => (cd i).2) a
  obtain ⟨v, lv, vm, ve, vc, -, exact⟩ := restore h _ o.goal_lifts o.goal_mem
    (x := x+d) (hx.shelf.bench.lifts.add ld)
    (fun i => add_mem (hx.mem i) (cd i).1) ec
  have close i : Price (roomTo s r) (v i - o.y i) := by
    apply (vc i).sub_trans
    rw [Pi.add_apply, add_sub_right_comm]
    exact ((hx.close i).mono le).add (cd i).2
  have sh := o.near lv (fun i => (close i).mono (by
    rcases hr with rfl|rfl <;> eprice [s.weight_pos]))
  refine ⟨v, ⟨sh, vm, close, ve⟩, fun a ha owe => ?_⟩
  obtain ⟨exact_d, pay⟩ := win a ha
  have paid : m.rig.readout (x+d) a = o.goal a := by rw [xe, exact_d, add_zero]
  have E : m.rig.readout (fun i => response m x (s.keys o.G) i (d i)) a =
      o.residual x a - o.residual v a := by
    rw [residual, residual, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_left,
      ← Pi.sub_apply, ← Rig.readout_sub]
    exact (m.rig.demand a).dot_congr fun i hi => by
      rw [Pi.sub_apply, wish, wish, exact a paid i hi, Pi.add_apply, add_sub_add_right_eq_sub]
      rfl
  rw [E] at pay
  split at pay
  · simpa using pay.neg
  · rename_i no
    simpa using (owe.resolve_left no).sub pay

theorem complete :
    ∃ v, o.Ready (roomTo s 0.1) v ∧ ∀ a, Price (fee s m) (o.residual v a) := by
  obtain ⟨_, hx⟩ := o.start
  obtain ⟨_, hy, e⟩ := o.pass (.inr rfl) true hx (by eprice [s.weight_pos])
  obtain ⟨v, hv, l⟩ := o.pass (.inl rfl) false hy (by eprice [s.weight_pos])
  refine ⟨v, hv, fun a => l a (.inr rfl) ?_⟩
  cases c : m.rig.early a
  · exact .inl rfl
  · exact .inr (e a (.inl c) (.inl c))

end

/-! ## Final frequency rounding -/

def line (x : m.Chart) (i : m.Wave) :=
  intercept s (x i) + o.wish x i / s.τ

theorem line_lifts (hx : m.Shelf s x) : Lifts (o.line x) :=
  (hx.bench.lifts.post (lifts_intercept o.valid)).add
    ((o.wish_lifts hx).div (.const _) (fun _ _ => (drift o.valid).τ_pos.ne'))

theorem line_error (hx : o.Ready p x) (a) :
    (m.target a).1 - m.rig.readout (o.line x) a = o.residual x a / s.τ := by
  let divτ : K →+ K :=
    { toFun := fun b => b/s.τ
      map_zero' := zero_div _
      map_add' := fun _ _ => add_div .. }
  change _ - (m.rig.demand a).dot ((fun i => (intercept s).toAddMonoidHom (x i)) +
     fun i => divτ (o.wish x i)) = _
  rw [Word.dot_add, ← Word.map_dot, ← Word.map_dot]
  change _ - (intercept s (m.rig.readout x a) + m.rig.readout (o.wish x) a / s.τ) = _
  rw [hx.exact, goal, intercept_encode o.valid, residual, Pi.sub_apply, sub_div]
  abel

abbrev residue (s : Stage) (m : Shop) := fee s m + -s.fy s.geom

theorem accuracy_range (s : Stage) (m : Shop) (i) :
    s.fy 1 ≤ m.accuracy s i ∧ m.accuracy s i ≤ s.fy s.meshCost := by
  unfold Shop.accuracy
  split <;> constructor <;> eprice [s.weight_pos]

theorem pivot_accuracy (h : m.Static s) (a) :
    m.accuracy s (m.rig.pivot a) ≤ residue s m := by
  unfold residue fee dosage
  split
  · unfold Shop.accuracy; split <;> eprice [s.weight_pos]
  · rename_i no
    unfold Shop.accuracy Rig.pivot
    rw [h.tuner_weight _ _ no, ite_eq_left rfl]
    eprice [s.weight_pos]

theorem frequency (hx : o.Ready p x)
    (err : ∀ a, Price (fee s m) (o.residual x a)) :
    ∃ L, Lifts L ∧ (∀ i, IntK (L i / s.mesh)) ∧
      (m.rig.readout L = fun a => (m.target a).1) ∧
      ∀ i, Price (m.accuracy s i) (L i - o.line x i) := by
  obtain ⟨g, lg, ig, close⟩ := round_to o.valid.clk.mesh_pos.ne' o.valid.clk.mesh_price
    (o.line_lifts hx.shelf)
  have cost a : Price (residue s m) (m.rig.readout g a - (m.target a).1) := by
    have le : residue s m ≤ s.fy s.meshCost := by
      unfold residue fee dosage
      split <;> eprice [s.weight_pos]
    apply ((read_close close a).mono le).sub_trans
    apply Price.sub_symm
    rw [o.line_error hx, div_eq_mul_inv]
    exact (err a).mul (drift o.valid).τ_inv_price
  have h := o.shelf.static
  obtain ⟨L, lL, iL, eL, cL, off, -⟩ := restore h.rig (grid s.mesh)
    h.target_lifts.fst (fun a => (h.mesh a).1) lg ig cost
  refine ⟨L, lL, iL, eL, fun i => ?_⟩
  refine Price.sub_trans ?_ ((close i).mono (accuracy_range s m i).2)
  by_cases hi : i ∈ Set.range m.rig.pivot
  · obtain ⟨a, rfl⟩ := hi
    exact (cL _).mono (pivot_accuracy h a)
  · rw [off i hi, sub_self]
    exact .zero

theorem bend (hs : s.Valid) (a : Coord) (l : K) :
    encode s l (vertical s a) =
      a + (s.α*s.ct/s.τ * (s.τ*(l-intercept s a)), 0) := by
  rw [← mul_assoc, div_mul_corner]
  calc
    _ = encode s (intercept s a) (vertical s a) + (s.α*s.ct*(l-intercept s a), 0) := by
      simp only [encode, Prod.mk_add_mk, add_zero, Prod.mk.injEq]
      exact ⟨by karith, trivial⟩
    _ = _ := by rw [encode_id hs]

where
  div_mul_corner := div_mul_cancel₀ (s.α*s.ct) (drift hs).τ_pos.ne'

theorem finish [Rattle.Law] :
    ∃ f, m.Job s o.y f ∧ m.Hits s o.G f o.z := by
  obtain ⟨x, hx, ok⟩ := o.complete
  obtain ⟨L, ll, il, el, cl⟩ := o.frequency hx ok
  let q i := vertical s (x i)
  let key i := s.τ*(L i - intercept s (x i))
  let f i := ((L i, q i), key i)
  have lx := hx.shelf.bench.lifts
  have lq : Lifts q := lx.post (lifts_vertical o.valid)
  have lk : Lifts key := .mul (.const _) (ll.sub (lx.post (lifts_intercept o.valid)))
  have ba i : m.chart s f i = x i + (s.α*s.ct/s.τ * key i, 0) :=
    bend o.valid (x i) _
  have dr := drift o.valid
  have E i : key i - o.wish x i = s.τ*(L i - o.line x i) := by
    rw [line, ← sub_sub, mul_sub _ (_-_) (_/_), mul_div_cancel₀ _ dr.τ_pos.ne']
  have bp i : Price (s.fy 0.46) (key i - base s m x i) := by
    refine Price.sub_trans ?_ (o.wish_price hx.shelf i)
    rw [E]
    dprice s.weight_pos [dr.τ_price, (cl i).mono (accuracy_range s m i).1]
  have near i : Price (s.fy 0.4) (m.chart s f i - x i) := by
    have pc : Price (-3*s.pitchR) (base s m x i) := hx.shelf.key_price o.bounds i
    rw [ba, add_sub_cancel_left, div_eq_mul_inv]
    dprice s.weight_pos [pc, bp i, dr.ct_price, α_price s, dr.τ_inv_price]
  have ny i : Price (s.fy 0.06) (m.chart s f i - o.y i) :=
    ((near i).mono (by eprice [s.weight_pos])).sub_trans
      ((hx.close i).mono (by eprice [s.weight_pos]))
  have lifts : Lifts (m.chart s f) := by
    simp_rw [show m.chart s f = _ from funext ba]
    exact lx.add (.pair (.mul (.const _) lk) (.const 0))
  have sh := o.near lifts (fun i => (ny i).mono (by eprice [s.weight_pos]))
  have pin i := (pinned_iff _ _).mp (hx.mem i)
  refine ⟨f, ⟨(ll.pair lq).pair lk, ny, ?_, fun i => ⟨il i, (pin i).1⟩, ?_, ?_⟩, ?_⟩
  · funext a
    apply Prod.ext
    · exact ((m.rig.demand a).map_dot (AddMonoidHom.fst K K)
        (fun i => (f i).1)).trans (congrFun el a)
    · refine ((m.rig.demand a).map_dot (AddMonoidHom.snd K K) (fun i => (f i).1)).trans
        (((m.rig.demand a).map_dot (vertical s).toAddMonoidHom x).symm.trans ?_)
      change vertical s (m.rig.readout x a) = _
      rw [hx.exact, goal, vertical_encode o.valid]
  · intro i
    change IntK (s.τ*(L i-_) - (s.τ*L i+s.dz*q i))
    convert (pin i).2.neg using 1
    change _ = -(s.τ*intercept s (x i)+s.dz*q i)
    karith
  · intro i
    exact ((bp i).mono (by eprice [s.weight_pos])).sub_trans
      ((base_lip o.bounds sh hx.shelf (near i)).sub_symm.mono (by eprice [s.weight_pos]))
  · intro i
    have er : (s.keys o.G).reed ((m.album f).note s i) = reed m i (x i) := by
      refine Prod.ext ?_ rfl
      change ((m.chart s f i).1 - s.α*s.ct/s.τ*key i, (m.chart s f i).2) = x i
      simp [ba]
    rw [Keyboard.bias, er]
    change Price _ ((key i-root m (s.keys o.G) i (x i))/s.τ-o.z i)
    rw [div_sub' dr.τ_pos.ne', sub_sub]
    change Price _ ((key i-o.wish x i)/s.τ)
    rw [E, mul_div_cancel_left₀ _ dr.τ_pos.ne']
    exact cl i

end Session

omit [Zoom] in
public theorem theory [PlaneTheory] [ModeTheory] [Rattle.Law] : BiasTheory where
  tune {_ _ _ _ _ y G} z hs _ hG seed ledger l p :=
    Session.finish
      { valid := hs
        bounds := hs.frame.plane.bounds
        G := G
        board := (ModeTheory.ensemble hs).keys hG
        y := y
        shelf := seed.current hs ledger
        near := fun ly e => seed.shelf_near hs ly (e.trans ledger.near)
        paid := ledger.paid
        z := z
        lifts := l
        price := p }

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Fab.Bias.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Bias
