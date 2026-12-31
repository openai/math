module

public import OAI.MathematicalPhysics.NewtonianGravity.UltraJets
public import OAI.MathematicalPhysics.NewtonianGravity.UCont
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Gauge.Scale.CoarseScale
import OAI.MathematicalPhysics.NewtonianGravity.Taylor
import OAI.MathematicalPhysics.NewtonianGravity.Ul.Vector

/-!
# Interpolation and Taylor estimates for coarse jets

`Good.improve`: at the gauge of an infinitesimal exponential scale,
subexponential factors ignored, a sharp function bound and a fixed
(exponentially) lossy bound for all derivatives imply the sharp bound
for all derivatives. We zoom to balls with arbitrarily small positive
radius exponent. On such a ball, sufficiently high derivatives satisfy
a sharp bound after rescaling; then apply classical interpolation.

We also give the hyper Taylor polynomial `utaylor` and remainder estimate in any gauge,
for functions with good jets. We give explicit estimates in orders one
through three, including a sparse cubic expansion along a distinguished
direction. Also iterated directional derivatives.
-/

public section
noncomputable section

/-! ## Interpolation -/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Ul
open scoped Gauge

namespace Gauge

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {g : Gauge K} {a b c : K}

/-- To prove a gauge estimate on a nonnegative quantity, test with arbitrary
positive bounds strictly above target in the gauge. -/
theorem le_of_test (ha : 0 ≤ a) (hc : 0 ≤ c) (hc' : c ≼⟦g⟧ 1)
    (h : ∀ M : K, 0 < M → b ≺⟦g⟧ M → a ≤ c*M) :
    a ≼⟦g⟧ b := by
  apply not_lt.mp
  intro hb
  let M := a / (c+1)
  have hp := add_pos_of_nonneg_of_pos hc zero_lt_one
  have hM : 0 < M := div_pos (lt_of_le_of_ne ha (Ne.symm hb.ne_zero)) hp
  have he : (c+1)*M = a := mul_div_cancel₀ _ hp.ne'
  have hm : a ≼⟦g⟧ M := by
    simpa only [he, one_mul] using (hc'.add (.refl ..)).mul (.refl _ M)
  have hl := h M hM (hb.trans_le hm)
  rw [← he] at hl
  exact (mul_lt_mul_of_pos_right (lt_add_one c) hM).not_ge hl

lemma LT.le_of_nonneg (h : a ≺⟦g⟧ b) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self _).trans (h.abs_lt.le.trans_eq (abs_of_nonneg hb))

end Gauge

variable [World] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Gauge.Scale (Ul ℝ)} {f : Ul E → Ul F}
  {x y : Ul E} {w d : Ul ℝ}

variable {g : Gauge (Ul ℝ)}

namespace Interpolation

private lemma cost_le (n : ℕ) : 0 ≤ std (cost n) ∧ std (cost n) ≼⟦g⟧ 1 := by
  have hp : 0 ≤ std (cost n) := by
    transfer
    exact zero_le_one.trans (one_le_cost n)
  obtain ⟨m, hm⟩ := exists_nat_gt (cost n)
  have hl : std (cost n) ≤ ↑m := by
    transfer
    exact hm.le
  exact ⟨hp, (g.of_le hp hl).trans (Gauge.le_one.mpr (g.natCast_mem _))⟩

private lemma internal_deriv_le {n : ℕ} {r M : Ul ℝ} (hf : Internal f) (hr : 0 < r)
    (hb : ∀ y, un (y - x) ≤ r →
      ucont n f y ∧ un (f y) ≤ M ∧ un (uiterated n f y) * r^n ≤ M)
    {j : ℕ} (hj : j ≤ n) :
    un (uiterated j f x) * r^j ≤ std (cost n) * M := by
  obtain ⟨f, rfl⟩ := hf
  transfer [hr,hb]
  intro hr' hb'
  simp only [← dist_eq_norm, ← Metric.mem_closedBall] at hb'
  exact deriv_le hr' (fun y hy => (hb' y hy).1) (fun y hy => (hb' y hy).2.1)
    (fun y hy => (hb' y hy).2.2) hj

/-- Coarse interpolation on an internal ball. Only the zeroth and highest
derivatives need to be estimated. -/
theorem uiterated_le {n : ℕ} {r : Ul ℝ} (hf : Internal f) (hr : 0 < r)
    (hc : ∀ y, un (y - x) ≤ r → ucont n f y)
    (hv : ∀ y, un (y - x) ≤ r → un (f y) ≼⟦g⟧ d)
    (hn : ∀ y, un (y - x) ≤ r → un (uiterated n f y) * r^n ≼⟦g⟧ d)
    {j : ℕ} (hj : j ≤ n) :
    un (uiterated j f x) * r^j ≼⟦g⟧ d := by
  obtain ⟨hp,hb⟩ := cost_le (g := g) n
  refine Gauge.le_of_test (mul_nonneg (un_nonneg _) (pow_nonneg hr.le _)) hp hb (fun M hM hd => ?_)
  exact internal_deriv_le hf hr (fun y hy =>
    ⟨hc y hy, ((hv y hy).trans_lt hd).le_of_nonneg hM.le,
      ((hn y hy).trans_lt hd).le_of_nonneg hM.le⟩) hj

omit [NormedSpace ℝ E] in
private lemma small_ball {r : Ul ℝ} (hr : r ≺⟦g⟧ 1) (hy : un (y - x) ≺⟦g⟧ 1)
    {z} (hz : un (z - y) ≤ r) : un (z - x) ≺⟦g⟧ 1 := by
  have ht : un (z - x) ≤ un (z - y) + un (y - x) := by
    transfer
    exact norm_sub_le_norm_sub_add_norm_sub ..
  exact (g.of_le (un_nonneg _) ht).trans_lt (((g.of_le (un_nonneg _) hz).trans_lt hr).add hy)

end Interpolation

open Interpolation

namespace Good

/-- Finite-order interpolation. Choose an infinitesimal radius r small
enough that `w * r^n ≼ d`: the sharper value bound d propagates through
order j with cost `r^(-j)`. -/
theorem interpolate {k : ℕ∞} (h : Good g k f x w) {n : ℕ} (hk : n ≤ k)
    {r : Ul ℝ} (hp : 0 < r) (hr : r ≺⟦g⟧ 1) (hn : w * r^n ≼⟦g⟧ d)
    (hv : ∀ y, un (y - x) ≺⟦g⟧ 1 → un (f y) ≼⟦g⟧ d)
    {j : ℕ} (hj : j ≤ n) :
    Good g j f x (d / r^j) := by
  intro y hy
  have hkj := (Nat.cast_le (α := ℕ∞) |>.mpr hj).trans hk
  refine ⟨⟨(h hy).internal, fun i hi => (h hy).cont i (hi.trans hkj)⟩, fun i hi => ?_⟩
  have hij := Nat.cast_le.mp hi
  have hne := (pow_pos hp j).ne'
  rw [← Gauge.mul_le_mul_iff_left hne, div_mul_cancel₀ _ hne]
  have hpow : r^j ≼⟦g⟧ r^i := g.of_le (pow_nonneg hp.le _)
    (pow_le_pow_of_le_one hp.le (hr.le_of_nonneg zero_le_one) hij)
  refine ((Gauge.LE.refl ..).mul hpow).trans
    (uiterated_le (h hy).internal hp ?_ ?_ ?_ (hij.trans hj))
  · exact fun z hz => (h (small_ball hr hy hz)).cont n hk
  · exact fun z hz => hv z (small_ball hr hy hz)
  · exact fun z hz => (((h (small_ball hr hy hz)).bound n hk).mul (.refl ..)).trans hn

/-- Upgrade a rough all-orders estimate to a sharp one using only the
sharp bound on values. The rough estimate may lose the same fixed power
of the scale at all derivative orders. -/
theorem improve (h : Good s.gauge ⊤ f x w) (hs : s.Small) (q : ℚ)
    (hw : w ≼⟦s.gauge⟧ s q * d)
    (hv : ∀ y, un (y - x) ≺⟦s.gauge⟧ 1 → un (f y) ≼⟦s.gauge⟧ d) :
    Good s.gauge ⊤ f x d := by
  intro y hy
  refine ⟨(h hy).toUCont, fun j _ => hs.of_slack (fun ε hε => ?_)⟩
  let p : ℚ := ε / (j + 1)
  have hjp := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℚ) j) zero_lt_one
  have hp := div_pos hε hjp
  have hpay : (j : ℚ)*p ≤ ε := by
    dsimp only [p]
    rw [← mul_div_assoc, div_le_iff₀ hjp, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
  obtain ⟨m, hm⟩ := exists_nat_gt (-q / p)
  let n := max m j
  have hn : 0 ≤ q + n*p :=
    neg_le_iff_add_nonneg'.mp ((div_le_iff₀ hp).mp (hm.le.trans
      (Nat.cast_le.mpr (le_max_left m j))))
  have hr : w * (s p)^n ≼⟦s.gauge⟧ d := by
    refine (hw.mul (.refl ..)).trans ?_
    rw [mul_right_comm, ← s.nat_mul, ← s.add]
    simpa only [s.zero, one_mul] using (hs.le hn).mul (.refl _ d)
  have h' := h.interpolate le_top (s.pos p) (hs.lt_one hp) hr hv (le_max_right m j)
  refine ((h' hy).bound j le_rfl).trans ?_
  rw [div_eq_mul_inv, ← s.nat_mul, ← s.neg, mul_comm d]
  exact (hs.le (neg_le_neg hpay)).mul (.refl ..)

/-- Upgrade a rough all-orders power bound to a sharp one. -/
theorem improve_scale {p q : ℚ} (h : Good s.gauge ⊤ f x (s q)) (hs : s.Small)
    (hv : ∀ y, un (y - x) ≺⟦s.gauge⟧ 1 → un (f y) ≼⟦s.gauge⟧ s p) :
    Good s.gauge ⊤ f x (s p) :=
  h.improve hs (q - p) (by rw [← s.add, sub_add_cancel]) hv

end Good
end OAI.MathematicalPhysics.NewtonianGravity

/-! ## Taylor -/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Ul
open scoped Gauge FastNormed

variable [World] {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : Gauge (Ul ℝ)} {k m : ℕ∞}
  {f : Ul E → Ul F} {x y v : Ul E} {t w : Ul ℝ}

/-! ### Repeated directional derivatives -/

/-- Second directional derivative, first in `u`, then in `v`. -/
@[expose, ultra] def ud2 (f : Ul E → Ul F) (x u v : Ul E) : Ul F :=
  ud (fun y => ud f y u) x v

/-- Third directional derivative. -/
@[expose, ultra] def ud3 (f : Ul E → Ul F) (x u v w : Ul E) : Ul F :=
  ud (fun y => ud2 f y u v) x w

theorem ud2_eq (hf : UCont 2 f x) (u v : Ul E) :
    ud2 f x u v = uclm (ud (ufderiv f) x v) u := by
  have hd : UCont 1 (ufderiv f) x := hf.fderiv le_rfl
  simpa only [ud_const, uclm_zero_input, add_zero] using! ud_uclm hd (UCont.const u) v

theorem ud2_symm (hf : UCont 2 f x) (u v : Ul E) : ud2 f x u v = ud2 f x v u := by
  rw [ud2_eq hf, ud2_eq hf]
  exact ud_symm hf v u

protected theorem UCont.ud (hf : UCont k f x) (hm : m + 1 ≤ k) (v : Ul E) :
    UCont m (fun y => ud f y v) x :=
  (hf.fderiv hm).uclm (.const v)

protected theorem Jets.ud (hf : Jets g k f x w) (hm : m + 1 ≤ k) (v : Ul E) :
    Jets g m (fun y => ud f y v) x (w * un v) :=
  (hf.fderiv hm).uclm (.const v)

protected theorem Good.ud (hf : Good g k f x w) (hm : m + 1 ≤ k) (v : Ul E) :
    Good g m (fun y => ud f y v) x (w * un v) :=
  fun _ hy => (hf hy).ud hm v

/-! ### Taylor polynomial -/

/-- Taylor polynomial through order `k`, evaluated on the offset `v` from `x`. -/
@[expose, ultra] def utaylor (k : ℕ) (f : Ul E → Ul F) (x v : Ul E) : Ul F :=
  std (taylor k : (E → F) → E → E → F) (pack f) x v

theorem utaylor_zero (hf : Internal f) (x v : Ul E) :
    utaylor 0 f x v = f x := by
  obtain ⟨f, rfl⟩ := hf
  transfer
  exact taylor_zero ..

theorem utaylor_one (hf : Internal f) (x v : Ul E) :
    utaylor 1 f x v = f x + ud f x v := by
  obtain ⟨f, rfl⟩ := hf
  transfer
  exact taylor_one ..

theorem utaylor_two (hf : UCont 2 f x) (t : Ul ℝ) (v : Ul E) :
    utaylor 2 f x (t • v) =
      f x + t • ud f x v + (t ^ 2 / 2) • ud2 f x v v := by
  obtain ⟨f, rfl⟩ := hf.internal
  transfer [hf.cont 2 le_rfl]
  exact fun h => taylor_two h ..

theorem utaylor_three (hf : UCont 3 f x) (t : Ul ℝ) (v : Ul E) :
    utaylor 3 f x (t • v) =
      f x + t • ud f x v + (t ^ 2 / 2) • ud2 f x v v + (t ^ 3 / 6) • ud3 f x v v v := by
  obtain ⟨f, rfl⟩ := hf.internal
  transfer [hf.cont 3 le_rfl]
  exact fun h => taylor_three h ..

/-! ### Remainder estimates -/

omit [World] in
private theorem rem_witness {j : ℕ} {f : E → F} {x v : E}
    (h : ∀ y, ‖y - x‖ ≤ ‖v‖ → ContDiffAt ℝ ↑(j + 1) f y) :
    ∃ y, ‖y - x‖ ≤ ‖v‖ ∧
      ‖f (x + v) - taylor j f x v‖ ≤ ‖iteratedFDeriv ℝ (j + 1) f y‖ * ‖v‖ ^ (j + 1) := by
  have hs : IsCompact (segment ℝ x (x + v)) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hb (y) (hy : y ∈ segment ℝ x (x + v)) : ‖y - x‖ ≤ ‖v‖ := by
    rw [← dist_eq_norm, ← Metric.mem_closedBall]
    exact (convex_closedBall ..).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]) hy
  obtain ⟨y, hy, hm⟩ := hs.exists_isMaxOn ⟨x, left_mem_segment ..⟩
    (f := fun y => ‖iteratedFDeriv ℝ (j + 1) f y‖) fun z hz =>
      ((h z (hb z hz)).continuousAt_iteratedFDeriv le_rfl).norm.continuousWithinAt
  exact ⟨y, hb y hy, norm_sub_taylor_le (fun z hz => h z (hb z hz)) (fun _ hz => hm hz)⟩

private theorem internal_rem_witness {j : ℕ} (hf : Internal f)
    (h : ∀ y, un (y - x) ≤ un v → ucont (j + 1) f y) :
    ∃ y, un (y - x) ≤ un v ∧
      un (f (x + v) - utaylor j f x v) ≤ un (uiterated (j + 1) f y) * un v ^ (j + 1) := by
  obtain ⟨f, rfl⟩ := hf
  transfer [h]
  exact rem_witness

theorem Good.taylor (h : Good g k f x w) (j : ℕ) (hk : j + 1 ≤ k) (hv : un v ≺⟦g⟧ 1) :
    un (f (x + v) - utaylor j f x v) ≼⟦g⟧ w * un v ^ (j + 1) := by
  have hj : (↑(j + 1) : ℕ∞) ≤ k := by rwa [Nat.cast_succ]
  have ht (y : Ul E) (hy : un (y - x) ≤ un v) : Jets g k f y w :=
    h ((g.of_le (un_nonneg _) hy).trans_lt hv)
  obtain ⟨y, hy, he⟩ := internal_rem_witness h.internal (fun y hy => (ht y hy).cont _ hj)
  exact (g.of_le (un_nonneg _) he).trans (((ht y hy).bound _ hj).mul (.refl ..))

theorem Good.taylor_one (h : Good g k f x w) (hk : 2 ≤ k) (hv : un v ≺⟦g⟧ 1) :
    un (f (x + v) - (f x + ud f x v)) ≼⟦g⟧ w * un v ^ 2 := by
  rw [← utaylor_one h.internal]
  exact h.taylor 1 hk hv

theorem Good.taylor_one_sub (h : Good g k f x w) (hk : 2 ≤ k) (hy : un (y - x) ≺⟦g⟧ 1) :
    un (f y - (f x + ud f x (y - x))) ≼⟦g⟧ w * un (y - x) ^ 2 := by
  simpa only [add_sub_cancel] using h.taylor_one hk hy

private theorem step (hv : un v ≼⟦g⟧ 1) (t : Ul ℝ) : un (t • v) ≼⟦g⟧ t := by
  rw [un_smul]
  simpa only [mul_one] using (g.of_abs_le (abs_abs t).le).mul hv

private theorem step_pow (hv : un v ≼⟦g⟧ 1) (j : ℕ) :
    un (t • v) ^ j ≼⟦g⟧ t ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero]
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul (step hv t)

theorem Good.taylor_two (h : Good g k f x w) (hk : 3 ≤ k)
    (hv : un v ≼⟦g⟧ 1) (ht : t ≺⟦g⟧ 1) :
    un (f (x + t • v) - (f x + t • ud f x v + (t ^ 2 / 2) • ud2 f x v v))
      ≼⟦g⟧ w * t ^ 3 := by
  rw [← utaylor_two (h.ucont.of_le ((show 2 ≤ (3 : ℕ∞) by decide).trans hk))]
  exact (h.taylor 2 hk ((step hv t).trans_lt ht)).trans
    ((Gauge.LE.refl ..).mul (step_pow hv _))

theorem Good.taylor_three (h : Good g k f x w) (hk : 4 ≤ k)
    (hv : un v ≼⟦g⟧ 1) (ht : t ≺⟦g⟧ 1) :
    un (f (x + t • v) - (f x + t • ud f x v + (t ^ 2 / 2) • ud2 f x v v +
          (t ^ 3 / 6) • ud3 f x v v v))
      ≼⟦g⟧ w * t ^ 4 := by
  rw [← utaylor_three (h.ucont.of_le ((show 3 ≤ (4 : ℕ∞) by decide).trans hk))]
  exact (h.taylor 3 hk ((step hv t).trans_lt ht)).trans
    ((Gauge.LE.refl ..).mul (step_pow hv _))

theorem Good.taylor_line (h : Good g k f x w) (hk : 2 ≤ k)
    (hv : un v ≼⟦g⟧ 1) (ht : t ≺⟦g⟧ 1) :
    un (f (x + t • v) - (f x + t • ud f x v)) ≼⟦g⟧ w * t ^ 2 := by
  rw [← ud_smul_input]
  exact (h.taylor_one hk ((step hv t).trans_lt ht)).trans
    ((Gauge.LE.refl ..).mul (step_pow hv _))

/-! ### Sparse cubic expansion -/

omit [NormedSpace ℝ F] in
private theorem cusp_add {p q : Ul F} {b : Ul ℝ} (hp : un p ≼⟦g⟧ b)
    (hq : un q ≼⟦g⟧ b) : un (p + q) ≼⟦g⟧ b :=
  (g.of_le (un_nonneg _) (un_add_le ..)).trans (hp.add hq)

private theorem cusp_cross {a b : Ul ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≼⟦g⟧ b ^ 2 + a ^ 2 := by
  refine g.of_le (mul_nonneg ha hb) ?_
  rcases le_total a b with h | h
  · rw [pow_two]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h hb) (sq_nonneg _)
  · rw [pow_two a]
    exact le_add_of_nonneg_of_le (sq_nonneg _) (mul_le_mul_of_nonneg_left h ha)

omit [NormedSpace ℝ F] in
private theorem cusp_combine {p q p' q' z : Ul F} {a : Ul ℝ} (ha : 0 ≤ a)
    (hz : un (z - (p + q)) ≼⟦g⟧ w * a ^ 2)
    (hp : un (p - p') ≼⟦g⟧ w * t ^ 4)
    (hq : un (q - q') ≼⟦g⟧ w * a * t ^ 2) :
    un (z - (p' + q')) ≼⟦g⟧ w * (t ^ 4 + a ^ 2) := by
  rw [show t ^ 4 = _ from pow_mul t 2 2] at hp ⊢
  rw [← sub_add_sub_cancel z (p + q), add_sub_add_comm]
  rw [mul_assoc] at hq
  have ha2 := sq_nonneg a
  have ht2 := sq_nonneg (t ^ 2)
  have hw := Gauge.LE.refl g w
  exact cusp_add
    (hz.trans (hw.mul (g.of_le ha2 (le_add_of_nonneg_left ht2))))
    (cusp_add
      (hp.trans (hw.mul (g.of_le ht2 (le_add_of_nonneg_right ha2))))
      (hq.trans (hw.mul (cusp_cross ha (sq_nonneg t)))))

/-- A sparse Taylor expansion, keeping terms below weight four when
one direction has weight one and all others weight two. -/
theorem Good.taylor_cusp (h : Good g k f x w) (hk : 4 ≤ k)
    (hv : un v ≼⟦g⟧ 1) (ht : t ≺⟦g⟧ 1) {a : Ul E} (ha : un a ≺⟦g⟧ 1) :
    un (f (x + t • v + a) -
      (f x + t • ud f x v +
        (t ^ 2 / 2) • ud2 f x v v +
        (t ^ 3 / 6) • ud3 f x v v v +
        (ud f x a + t • ud2 f x v a))) ≼⟦g⟧ w * (t ^ 4 + un a ^ 2) := by
  have h2 : 2 ≤ k := (show 2 ≤ (4 : ℕ∞) by decide).trans hk
  have hy : un (x + t • v - x) ≺⟦g⟧ 1 := by
    rw [add_sub_cancel_left]
    exact (step hv t).trans_lt ht
  have hd := h.ud (m := 2) ((show 3 ≤ (4 : ℕ∞) by decide).trans hk) a
  rw [ud2_symm (h.ucont.of_le h2) v a]
  exact cusp_combine (un_nonneg _) ((h.shift hy).taylor_one h2 ha)
    (h.taylor_three hk hv ht) (hd.taylor_line le_rfl hv ht)

end OAI.MathematicalPhysics.NewtonianGravity
