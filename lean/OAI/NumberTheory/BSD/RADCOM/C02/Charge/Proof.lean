module
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Theory

import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Compose
import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Slope

/-! # Certifying the charge by ledger comparisons -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Charge
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.RankCircuits Bose Aero
open Real Matrix

open Filter
open scoped Topology

namespace Card

variable {K S α : Type} [Field K] {C : Card K} {t : ℕ+} {b e s : ℝ}

def dust (C : Card K) (t : ℕ+) (e : ℝ) : ℝ :=
  e / t + 2 * (log (Fintype.card (C.col t)) / t)
    + log (Fintype.card (C.row t)) / t + log (Fintype.card C.X) / t

lemma dust_lim (c : C.Cert) {f : ℕ+ → ℝ} (hf : Tendsto (fun t => f t / t) atTop (𝓝 0)) :
    Tendsto (fun t => dust C t (f t)) atTop (𝓝 0) := by
  have hx : Tendsto (fun t : ℕ+ => log (Fintype.card C.X) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop pnat_top
  simpa only [dust, mul_zero, add_zero] using
    ((hf.add (c.col_lim.const_mul 2)).add c.row_lim).add hx

lemma cost (u : Arch S t) {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ ≤ exp e) :
    (plain u).k * log ((plain u).v z) ≤ e / t := by
  change (1 / (t : ℝ)) * log ‖z‖ ≤ _
  rw [one_div, ← div_eq_inv_mul]
  gcongr
  exact (log_le_iff_le_exp (by positivity)).mpr h

variable (x : α → C.X) (u : Arch S t) (p q : S)
local notation "W" => window u (by positivity)
local notation "D" => dust C t e

omit [Field K] in
lemma losses (he : 0 ≤ e) :
    0 ≤ D ∧ (1 / (t : ℝ)) * log (Fintype.card (C.col t)) ≤ D ∧
    e / t + (W).fee (C.col t) (C.row t) ≤ D ∧
    e / t + (W).fee (C.col t) (C.col t × C.X) ≤ D := by
  have nn (I : Type) [Fintype I] [Nonempty I] :
      0 ≤ log (Fintype.card I) / (t : ℝ) :=
    div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) (by positivity)
  simp (disch := positivity) only [dust, Counter.fee, Fintype.card_prod, Nat.cast_mul,
    log_mul, one_div, ← div_eq_inv_mul, add_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    linarith [nn (C.col t), nn (C.row t), nn C.X, show 0 ≤ e / t by positivity]

section

variable {σ : K →+* ℂ} [DecidableEq C.X] [DecidableEq (C.col t)]
variable (N : C.Normal σ t b e)

abbrev slip (s : ℝ) (Z : C.Mat ℂ t) (a : C.col t → ℝ) : Ledger (plain u) α :=
  (W).slip p q (fun k => slab Z (x k)) a (fun j => s * C.m t j)

local notation "emit" => slip x u p q
local notation "base" => (fun i => s * C.a t i)
local notation "hot" => (fun i => s * C.a t i + N.w i)
local notation "real" => emit s (Matrix.map (C.Y t) σ) base
local notation "ctrl" => stamp (plain u) q x

lemma transfer (he : 0 ≤ e) (hs : 0 ≤ s) :
    Inc real (emit s N.Z hot) D ∧ Inc (emit s N.Z hot) real D := by
  let M := diagonal (fun i => glow t (N.w i))
  let row := fun j => s * C.m t j
  have shift : emit s N.Z hot =
      (W).slip p q (fun k => slab N.Z (x k) * M) base row := by
    unfold slip Counter.slip
    change warm _ _ _ = warm _ _ _
    rw [post_glow, post_glow]
    congr 1
    ext ⟨i,j⟩ k
    simp only [M, mul_diagonal, glow_add, row]
    ring
  rw [shift]
  have bd := (losses (C := C) u he).2.2.1
  constructor
  · refine Inc.mono ((W).col p q row N.T ?_ ?_) bd
    · intro k
      rw [N.eqn, Matrix.mul_assoc _ N.R, N.rt, Matrix.mul_one]; rfl
    · exact fun i j h => add_le_add (mul_le_mul_of_nonneg_left (N.triT _ _ h) hs)
        (cost u h (N.normT ..))
  · exact Inc.mono ((W).col p q row N.R (fun _ => (N.eqn _).symm)
      (fun i j h => add_le_add (mul_le_mul_of_nonneg_left (N.triR _ _ h) hs)
        (cost u h (N.normR ..)))) bd

variable (c : C.Cert) (he : 0 ≤ e)

include c he in
lemma bracket (hs : 0 ≤ s) (hd : u.dist p q = s * C.H + 1/t)
    (a : C.col t → ℝ) :
    Inc (emit s N.Z a) ctrl (D - lick (u.dist p q) a) ∧
    Inc ctrl (emit s N.Z a) (s * C.Δ + lick (s*C.H) a + 2 * D) := by
  let row := fun j => s * C.m t j
  have cap j : row j ∈ Set.Icc 0 (s * C.Δ) :=
    ⟨mul_nonneg hs (c.range t j).1, mul_le_mul_of_nonneg_left (c.range t j).2 hs⟩
  obtain ⟨l, h⟩ := (W).corridor p q x a cap N.vz
    (fun _ _ hz => cost u hz (N.normZ ..)) (fun _ _ hv => cost u hv (N.normV ..))
  obtain ⟨_, drift, f1, f2⟩ := losses (C := C) u he
  refine ⟨(l.mono f2).of_right, h.of_left.mono ?_⟩
  rw [show (plain u).q.dist = u.dist from rfl, hd, add_assoc (s * C.Δ) (e / t)]
  have := (lick_secant (mul_nonneg hs c.pos.le)
    (show s * C.H ≤ s * C.H + 1/t by simp) a).2
  rw [add_sub_cancel_left] at this
  linarith

include c he

lemma charge_one (hd : u.dist p q = 1 * C.H + 1/t) :
    Inc (emit 1 N.Z (C.a t)) (emit 1 N.Z (fun i => C.a t i + N.w i))
      (C.budget + 3 * D) := by
  have nn := (losses (C := C) u he).1
  rcases N.upper with zero|⟨r, hr, budget⟩
  · simp_rw [zero, add_zero]
    refine Inc.mono (a := 0) (by simp [Inc]) ?_
    linarith [c.nonneg]
  apply slip_slope u (by positivity) _ _ _ _ _ _ hr
  have B := bracket x u p q N c he zero_le_one hd
  refine ((B (C.a t)).1.trans (B (fun i => C.a t i + r * N.w i)).2).mono ?_
  have lo := (lick_secant c.pos.le (show C.H ≤ u.dist p q by rw [hd, one_mul]; simp)
    (C.a t)).1
  rw [lick_pos c.pos] at lo
  rw [one_mul, one_mul, lick_pos c.pos]
  linarith only [lo, budget, mul_le_mul_of_nonneg_right hr nn]

lemma snapshot {A : ℝ} (ha : D ≤ A) (hs : 0 ≤ s) (hd : u.dist p q = s * C.H + 1/t) :
    let ideal := emit s N.Z base + coin (-(s * lse C.H (C.a t)))
    let hit := real + coin (-(s * lse C.H (C.a t)))
    Inc hit ctrl (4 * D) ∧
    Inc ctrl ideal (s * C.Δ + 4 * D) ∧
    Inc hit ideal (b + 2*A) ∧ Inc ideal hit (b + 2*A) ∧
    (s = 1 → Inc ideal hit (C.budget + 4 * D)) := by
  obtain ⟨nn, _, fee, _⟩ := losses (C := C) u he
  have en : 0 ≤ e / t := by positivity
  obtain ⟨toHot, ofHot⟩ := transfer x u p q N he hs
  have B := bracket x u p q N c he hs hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ((toHot.trans (B hot).1).add_left _).mono ?_
    have h := mul_nonneg hs c.pos.le
    have lt : s * C.H < u.dist p q := by rw [hd]; simp
    have lower : s * lse C.H (C.a t) ≤ lick (u.dist p q) hot := by
      rw [← lick_scale hs c.pos]
      refine ((lick_secant h lt.le base).1).trans ?_
      have hp := h.trans_lt lt
      rw [lick_pos hp, lick_pos hp]
      exact N.lower hs hp
    linarith
  · refine ((B base).2.add_right _).mono ?_
    rw [lick_scale hs c.pos]
    linarith
  · refine ((toHot.trans ((W).cols p q _ _ (c := b) ?_)).shift _).mono ?_
    · intro i; linarith [(abs_le.mp (N.bound i)).1]
    · linarith
  · refine ((((W).cols p q _ _ (c := b) ?_).trans ofHot).shift _).mono ?_
    · intro i; linarith [(abs_le.mp (N.bound i)).2]
    · linarith
  · rintro rfl
    have bridge : Inc (emit 1 N.Z (fun i => 1 * C.a t i))
        (emit 1 N.Z (fun i => 1 * C.a t i + N.w i)) (C.budget + 3 * D) := by
      simpa using charge_one x u p q N c he hd
    exact ((bridge.trans ofHot).shift _).mono (by linarith)

end

lemma Cert.good [NumberField K] (c : C.Cert) : C.Good where
  pos := c.pos
  nonneg := c.nonneg
  col_poly := c.col_poly
  row_poly := c.row_poly
  bounded := c.bounded
  range := c.range
  integral := c.integral
  growth := c.growth
  inner := c.inner
  ideal σ := by
    classical
    obtain ⟨b, e, he, small, N⟩ := c.norm σ
    have lim := dust_lim c small
    obtain ⟨A, ha⟩ := pnat_upper lim
    exact ⟨{
      Z t := (N t).some.Z
      cap := b + 2*A
      ε t := 4 * dust C t (e t)
      tends := by simpa only [mul_zero] using lim.const_mul 4
      compare t x u p q _ hs hd := snapshot x u p q (N t).some c (he t) (ha t) hs hd
    }⟩

end Card

public theorem charge : Theory :=
  theory_of_cert Card.Cert.good

end OAI.NumberTheory.BSD.RADCOM.Charge
