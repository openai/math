module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Chamber.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourcePrice
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Chamber.Travel
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Chamber.Uniform
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Discrete transmission estimate

Along a successful signal finishing in the angular target, work backward.
Far enough down the lattice, yet not too close in time to the signal's
beginning, we have small scale by `BriefPast`. We can then propagate

1. angular confinement (about the chosen generator) to within order scale;
2. a sharp log-price test with **bounded total loss**.

Key closure: the scale growth outpaces angular error amplification. Conversely
we construct signals when the log-price is affordable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section

section
namespace Law.Chamber
open SmoothBranching
open scoped SmoothBranching.RealArith

open Filter Set SmoothBranching.World SmoothBranching.Graph
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open SmoothBranching.ADS.Star (Core)

open Real (exp log)

section Setup

variable {ρ : ℝ} {c : Core} (m : Market ρ c)
variable {p q : V 4} {z : V 3} {n k : ℕ} {A : Set (V 4)}

def scale (c : Core) (p : V 4) := √(depth c p)

def aim (c : Core) (z : V 3) (n : ℕ) := c.h.flow (seam c n, z)

/-- Seam-to-seam cost. -/
def cost (c : Core) (z : V 3) (n : ℕ) := bill c z (n+1) - bill c z n

/-- Expected log surplus for a transmission from this point. -/
def margin (c : Core) (z : V 3) (d : ℝ) (n : ℕ) (p : V 4) :=
  log (depth c p) - bill c z n + d

def pass (c : Core) (A : Set (V 4)) (p : V 4) : Prop :=
  ∃ q, sends c p q ∧ q 0 = 0 ∧ q ∈ A

lemma pass.of_sends (h : pass c A q) (sig : sends c p q) : pass c A p := by
  obtain ⟨_, sig', h⟩ := h
  exact ⟨_, sig.trans sig', h⟩

lemma scale_nonneg (c : Core) (p : V 4) : 0 ≤ scale c p := Real.sqrt_nonneg _

lemma scale_log (hp : p ∈ pre c) : scale c p = exp (log (depth c p) / 2) := by
  rw [scale, Real.exp_half, Real.exp_log (depth_pos hp)]

include m in
lemma scale_le_one (hp : p ∈ pre c) : scale c p ≤ 1 :=
  Real.sqrt_le_one.mpr (depth_le_one m hp)

include m in
lemma aim_zero (hz : rad z = 1) : aim c z 0 = z := by
  rw [aim, seam_zero, m.horizon.zero hz]

include m in
lemma exists_aim (hp : p ∈ pre c) (ht : p 0 = seam c n) :
    ∃ x, rad x = 1 ∧ dirAt p = aim c x n := by
  refine ⟨_, m.horizon.rad_label hp.1.1 (rad_dirAt p), ?_⟩
  rw [aim, ← ht]
  exact (m.horizon.flow_label hp.1.1 (rad_dirAt p)).symm

/-! ## Lattice -/

structure Grid (c : Core) (z : V 3) where
  hz : rad z = 1
  N : ℕ
  one : 1 ≤ N
  μ : ℝ
  L : ℝ
  ε : ℝ
  hμ : 0 < μ
  hL : 0 < L
  hε : 0 < ε
  cost_range {n : ℕ} (hn : N ≤ n) : cost c z n ∈ Icc (3*μ) L
  expand {n : ℕ} (hn : N ≤ n) {x : V 3} (hx : rad x = 1)
      (near : dist (aim c x n) (aim c z n) < ε) :
    dist (aim c x (n+1)) (aim c z (n+1)) ≤ exp (cost c z n / 3) * dist (aim c x n) (aim c z n) ∧
    |cost c x n - cost c z n| ≤ L * dist (aim c x n) (aim c z n)
  C : ℝ
  δ : ℝ
  hC : 0 < C
  hδ : 0 < δ
  step : Steps c (-seam c N) C δ

include m in
lemma seam_neg {N : ℕ} (h : 1 ≤ N) : seam c N < 0 :=
  neg_neg_of_pos (mul_pos (Nat.cast_pos.mpr h) m.pos)

include m in
lemma grid [SpeedAPI] [Lor.PathTheory] {K : ℝ} (b : (actual c).Control eCoords K)
    (prem : Premium c z) : Nonempty (Grid c z) := by
  obtain ⟨μ, hμ, L, hL, ε, hε, h⟩ := prem.step
  obtain ⟨N, h⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  have one := (h N le_rfl).2
  obtain ⟨C, hC, δ, hδ, st⟩ := steps m b (neg_pos.mpr (seam_neg m one))
  have ae {x : V 3} (hx : rad x = 1) (n : ℕ) : aim c x n = traceAngle c 0 (seam c n) x :=
    (m.trace_zero _ hx).symm
  refine ⟨⟨prem.rad, N, one, μ, L, ε, hμ, hL, hε, ?_, ?_, C, δ, hC, hδ, st⟩⟩
  · intro n hn
    rw [cost, m.bill_succ prem.rad]
    exact (h n hn).1.1
  intro n hn x hx near
  simp only [ae hx, ae prem.rad, cost, m.bill_succ hx, m.bill_succ prem.rad] at near ⊢
  have ht := m.seam_nonpos n
  have h' := (h n hn).1.2 _ (m.rad_trace le_rfl ht hx) near
  rw [m.trace_comp le_rfl ht _ hx, m.trace_comp le_rfl ht _ prem.rad] at h'
  exact h'

namespace Grid

variable (g : Grid c z)

def Hop (g : Grid c z) (n k : ℕ) : Prop :=
  seam c n < seam c k ∧ seam c k - seam c n ≤ -seam c g.N

include m in
lemma first : g.Hop g.N 0 := by
  rw [Hop, seam_zero, zero_sub]
  exact ⟨seam_neg m g.one, le_rfl⟩

include m in
lemma next (n : ℕ) : g.Hop (n+1) n := by
  refine ⟨m.seam_lt _, ?_⟩
  have h : (1 : ℝ) ≤ g.N := Nat.one_le_cast.mpr g.one
  rw [seam_succ, seam, seam]
  rarith [h * m.pos]

lemma need (sig : sends c p q) (tp : p 0 = seam c n) (tq : q 0 = seam c k)
    (hop : g.Hop n k) {x : V 3} (hx : rad x = 1) (hp : dirAt p = aim c x n) :
    dist (dirAt q) (aim c x k) ≤ g.C * scale c p ∧
    log (depth c q) - bill c x k ≤
      log (depth c p) - bill c x n + g.C * scale c p := by
  have h := g.step.need sig (by rw [tp, tq]; exact hop.2) hx (by rw [tp]; exact hp)
  rw [tp, tq] at h
  exact h

include m in
lemma launch (d : ℝ) (hop : g.Hop n k) (hp : p ∈ pre c) (tp : p 0 = seam c n)
    (small : scale c p ≤ √g.δ) (ang : dirAt p = aim c z n) :
    ∃ q, sends c p q ∧ q 0 = seam c k ∧ dirAt q = aim c z k ∧
      margin c z d n p ≤ margin c z d k q + g.C * scale c p := by
  obtain ⟨q, sig, tq, aq, gain⟩ := g.step.launch hp ((Real.sqrt_le_sqrt_iff g.hδ.le).mp small)
    g.hz (by rw [tp]; exact ang) (tp.trans_lt hop.1) (m.seam_nonpos _)
    (by rw [tp]; exact hop.2)
  rw [tp] at gain
  refine ⟨q, sig, tq, aq, ?_⟩
  rw [margin, margin, add_right_comm _ d (_ * _)]
  exact add_le_add gain le_rfl

/-! ## Threshold at the first seam -/

structure Head (g : Grid c z) (δ M : ℝ) where
  radius : ℝ
  width : ℝ
  offset : ℝ
  hr : 0 < radius
  room : radius ≤ √g.δ
  hw : 0 ≤ width
  need {d : ℝ} {A : Set (V 4)} (h : Upper c z δ M d A) {p : V 4} (success : pass c A p)
      (tp : p 0 = seam c g.N) (small : scale c p ≤ radius) :
    dist (dirAt p) (aim c z g.N) ≤ width * scale c p ∧ -offset ≤ margin c z d g.N p
  supply {d : ℝ} {A : Set (V 4)} (h : Lower c z δ M d A) {p : V 4} (hp : p ∈ pre c)
      (tp : p 0 = seam c g.N) (small : scale c p ≤ radius) (ang : dirAt p = aim c z g.N)
      (gain : offset < margin c z d g.N p) : pass c A p

include m

lemma aim_lip :
    ∃ K, 0 ≤ K ∧ ∀ x, rad x = 1 →
      dist (aim c x g.N) (aim c z g.N) ≤ K * dist x z := by
  have hf : LocallyLipschitzOn {x | rad x = 1} (fun x => aim c x g.N) := by
    intro x hx
    have ha : ContDiffAt ℝ 1 (fun x => aim c x g.N) x :=
      ((m.horizon.cd_flow (m.seam_nonpos g.N) hx).of_le (by decide)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    obtain ⟨K, t, ht, hl⟩ := ha.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hl⟩
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith_of_compact (isCompact_rad_eq 1)
  exact ⟨K, K.prop, fun x hx => hK.dist_le_mul x hx z g.hz⟩

lemma swing {x : V 3} (hx : rad x = 1) : |bill c x g.N| ≤ g.C := by
  have sw : |bill c x 0 - bill c x g.N| ≤ g.C :=
    g.step.swing hx (g.first m).1.le (m.seam_nonpos _) (g.first m).2
  rwa [bill_zero, zero_sub, abs_neg] at sw

lemma head_bounds (sig : sends c p q) (tp : p 0 = seam c g.N)
    (tq : q 0 = seam c 0) :
    log (depth c q) ≤ log (depth c p) + 2*g.C ∧ scale c q ≤ exp g.C * scale c p := by
  suffices h : log (depth c q) ≤ log (depth c p) + 2*g.C by
    refine ⟨h, ?_⟩
    rw [scale_log sig.left_mem, scale_log sig.right_mem, ← Real.exp_add, Real.exp_le_exp]
    rarith [h]
  obtain ⟨x, hx, hx'⟩ := exists_aim m sig.left_mem tp
  have h := (g.need sig tp tq (g.first m) hx hx').2
  rw [bill_zero] at h
  rarith [h, g.hC * scale_le_one m sig.left_mem, (abs_le.mp (g.swing m hx)).1]

lemma head {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) : Nonempty (g.Head δ M) := by
  obtain ⟨K, hK, lip⟩ := g.aim_lip m
  let r := min (√δ / exp g.C) (√g.δ)
  have hr : 0 < r := lt_min (div_pos (Real.sqrt_pos.mpr hδ) (Real.exp_pos _))
    (Real.sqrt_pos.mpr g.hδ)
  have room : r ≤ √g.δ := min_le_right ..
  have fit {p q : V 4} (sm : scale c p ≤ r) (b : scale c q ≤ exp g.C * scale c p) :
      depth c q ≤ δ :=
    (Real.sqrt_le_sqrt_iff hδ.le).mp (b.trans
      ((le_div_iff₀' (Real.exp_pos _)).mp (sm.trans (min_le_left ..))))
  let a := g.C + √M * exp g.C
  have ha : 0 ≤ a := add_nonneg g.hC.le
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  refine ⟨⟨r, K*a, log M + 3*g.C, hr, room, mul_nonneg hK ha, ?_, ?_⟩⟩
  · intro d A test p success tp sm
    obtain ⟨q, sig, tq', hq⟩ := success
    have tq := tq'.trans (seam_zero c).symm
    obtain ⟨hb, hs⟩ := g.head_bounds m sig tp tq
    have h : exp (-d) + dist (dirAt q) z ^ 2 ≤ M * depth c q :=
      test q sig.right_mem tq' (fit sm hs) hq
    constructor
    · have close : dist (dirAt q) z ≤ √M * scale c q := by
        rw [scale, ← Real.sqrt_mul hM.le]
        exact Real.le_sqrt_of_sq_le (by rarith [h, Real.exp_pos (-d)])
      obtain ⟨x, hx, hx'⟩ := exists_aim m sig.left_mem tp
      rw [hx', mul_assoc]
      refine (lip x hx).trans (mul_le_mul_of_nonneg_left ?_ hK)
      refine (dist_triangle x (dirAt q) z).trans ?_
      have drag := (g.need sig tp tq (g.first m) hx hx').1
      rw [aim_zero m hx, dist_comm] at drag
      unfold a
      rarith [drag, close, Real.sqrt_nonneg M * hs]
    · have req : exp (-d) ≤ M * depth c q :=
        (le_add_of_nonneg_right (sq_nonneg _)).trans h
      have hl := Real.log_le_log (Real.exp_pos _) req
      rw [Real.log_exp, Real.log_mul hM.ne' (depth_pos sig.right_mem).ne'] at hl
      rw [margin]
      rarith [hb, hl, le_of_abs_le (g.swing m g.hz)]
  · intro d A test p hp tp sm ang gain
    obtain ⟨q, sig, tq, aq, mv⟩ := g.launch m d (g.first m) hp tp (sm.trans room) ang
    have hs := (g.head_bounds m sig tp tq).2
    rw [seam_zero] at tq
    rw [aim_zero m g.hz] at aq
    refine ⟨q, sig, tq, test q sig.right_mem tq (fit sm hs) aq ?_⟩
    refine (Real.log_lt_log_iff (mul_pos hM (Real.exp_pos _))
      (depth_pos sig.right_mem)).mp ?_
    rw [Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp]
    simp only [margin, bill_zero] at mv gain
    rarith [gain, mv, g.hC * scale_le_one m hp, g.hC]

end Grid

end Setup

/-! ## Invariance parameters -/

namespace Grid

variable {ρ : ℝ} {c : Core} (m : Market ρ c) {z : V 3}
variable {g : Grid c z} {δ M : ℝ} {a : g.Head δ M}

def factor (g : Grid c z) := exp (-g.μ / 4)

/-- Parameters for the invariant tube: width coefficient `W`, log-loss
coefficient `H`, upper scale `η`. -/
structure Tube (a : g.Head δ M) where
  W : ℝ
  R : ℝ
  H : ℝ
  η : ℝ
  wide : a.width ≤ W
  error : g.C + g.L * (g.C + W) ≤ R
  hH : 0 ≤ H
  hη : 0 < η
  fit : η ≤ a.radius
  angle : exp (g.L / 3) * g.C + g.factor * W ≤ W
  slack : R + g.factor * H ≤ H
  close : (g.C + W) * η < g.ε
  small : R * η ≤ g.μ / 2

lemma factor_lt (g : Grid c z) : g.factor < 1 :=
  Real.exp_lt_one_iff.mpr (by rarith [g.hμ])

lemma buffer (g : Grid c z) (x y : ℝ) : ∃ r, x ≤ r ∧ y + g.factor * r ≤ r := by
  let r := max x (y / (1-g.factor))
  have h : y ≤ r * (1-g.factor) :=
    (div_le_iff₀ (sub_pos.mpr g.factor_lt)).mp (le_max_right ..)
  exact ⟨r, le_max_left .., by rarith [h]⟩

lemma tube (a : g.Head δ M) : Nonempty (Tube a) := by
  obtain ⟨W, wide, angle⟩ := g.buffer a.width (exp (g.L / 3) * g.C)
  have hw := add_pos_of_pos_of_nonneg g.hC (a.hw.trans wide)
  let R := g.C + g.L * (g.C + W)
  have hr : 0 < R := add_pos g.hC (mul_pos g.hL hw)
  obtain ⟨H, hH, slack⟩ := g.buffer 0 R
  obtain ⟨η, hη, h⟩ := exists_between <| lt_min a.hr <| lt_min
    (div_pos g.hε hw) (div_pos (half_pos g.hμ) hr)
  obtain ⟨fit, h⟩ := lt_min_iff.mp h
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
  exact ⟨⟨W, R, H, η, wide, le_rfl, hH, hη, fit.le, angle, slack,
    (lt_div_iff₀' hw).mp h₁, ((lt_div_iff₀' hr).mp h₂).le⟩⟩

variable {n : ℕ} {p q : V 4} {d : ℝ} {A : Set (V 4)}

lemma shrink (hn : g.N ≤ n) (hp : p ∈ pre c) (hq : q ∈ pre c)
    (h : log (depth c q) - log (depth c p) ≤ -cost c z n + g.μ / 2) :
    exp (cost c z n / 3) * scale c q ≤ g.factor * scale c p ∧
    scale c q ≤ g.factor * scale c p ∧ scale c q ≤ scale c p := by
  have hb := (g.cost_range hn).1
  have drag : exp (cost c z n / 3) * scale c q ≤ g.factor * scale c p := by
    rw [scale_log hq, scale_log hp, factor, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    rarith [h, hb]
  have one : 1 ≤ exp (cost c z n / 3) :=
    Real.one_le_exp_iff.mpr (by rarith [hb, g.hμ])
  have frac : scale c q ≤ g.factor * scale c p := by
    rarith [drag, one * scale_nonneg c q]
  exact ⟨drag, frac, by rarith [frac, g.factor_lt * scale_nonneg c p]⟩

namespace Tube

variable (t : Tube a)

lemma hW : 0 ≤ t.W := a.hw.trans t.wide

lemma pay (frac : scale c q ≤ g.factor * scale c p) :
    t.R * scale c p + t.H * scale c q ≤ t.H * scale c p := by
  rarith [frac * t.hH, t.slack * scale_nonneg c p]

include m

/-! ## Sufficient test -/

lemma supply (test : Lower c z δ M d A) (hn : g.N ≤ n)
    (hp : p ∈ pre c) (tp : p 0 = seam c n) (sm : scale c p ≤ t.η)
    (ang : dirAt p = aim c z n)
    (gain : a.offset + t.H * scale c p < margin c z d n p) : pass c A p := by
  induction n, hn using Nat.le_induction generalizing p with
  | base =>
    exact a.supply test hp tp (sm.trans t.fit) ang
      (by rarith [gain, t.hH * scale_nonneg c p])
  | succ n hn ih =>
    have hop := g.next m n
    obtain ⟨q, sig, tq, aq, mv⟩ :=
      g.launch m d hop hp tp ((sm.trans t.fit).trans a.room) ang
    have hq := sig.right_mem
    have cr : g.C ≤ t.R := (le_add_of_nonneg_right <|
      mul_nonneg g.hL.le (add_nonneg g.hC.le t.hW)).trans t.error
    have rough : log (depth c q) - log (depth c p) ≤ -cost c z n + g.μ / 2 := by
      have err := (mul_le_mul cr sm (scale_nonneg c p) (g.hC.le.trans cr)).trans t.small
      unfold cost
      rarith [(g.need sig tp tq hop g.hz ang).2, err]
    obtain ⟨_, frac, less⟩ := shrink hn hp hq rough
    refine (ih hq tq (less.trans sm) aq ?_).of_sends sig
    rarith [gain, mv, t.pay frac, cr * scale_nonneg c p]

/-! ## Necessary test -/

omit m in
def Inside (t : Tube a) (d : ℝ) (n : ℕ) (p : V 4) : Prop :=
  dist (dirAt p) (aim c z n) ≤ t.W * scale c p ∧
    -a.offset - t.H * scale c p ≤ margin c z d n p

lemma pull (hn : g.N ≤ n) (sig : sends c p q)
    (tp : p 0 = seam c (n+1)) (tq : q 0 = seam c n)
    (sm : scale c p ≤ t.η) (sm' : scale c q ≤ t.η)
    (inside : t.Inside d n q) : t.Inside d (n+1) p := by
  have hp := sig.left_mem
  have hq := sig.right_mem
  obtain ⟨x, hx, ang⟩ := exists_aim m hp tp
  obtain ⟨drift, price⟩ := g.need sig tp tq (g.next m n) hx ang
  rw [dist_comm] at drift
  let sep := dist (aim c x n) (aim c z n)
  have near : sep ≤ g.C * scale c p + t.W * scale c q :=
    (dist_triangle ..).trans (add_le_add drift inside.1)
  have maxSep (r : ℝ) (h : scale c p ≤ r) (h' : scale c q ≤ r) :
      sep ≤ (g.C + t.W) * r := by
    rarith [near, g.hC * h, t.hW * h']
  obtain ⟨expand, abs⟩ := g.expand hn hx ((maxSep _ sm sm').trans_lt t.close)

  -- Lose order max of the two scales.
  have dif : cost c z n - cost c x n ≤ g.L * sep := by
    rw [abs_sub_comm] at abs
    exact le_of_abs_le abs
  have paid (r : ℝ) (h : scale c p ≤ r) (h' : scale c q ≤ r) :
      log (depth c q) - log (depth c p) ≤ -cost c z n + t.R * r := by
    have rn := (scale_nonneg c p).trans h
    unfold cost at dif ⊢
    rarith [dif, price, g.hL * maxSep r h h', g.hC * h, t.error * rn]

  -- But now the scales are separated, beating angular expansion.
  have rough := (paid _ sm sm').trans (add_le_add le_rfl t.small)
  obtain ⟨drag, frac, less⟩ := shrink hn hp hq rough
  constructor
  · rw [ang]
    refine (expand.trans (mul_le_mul_of_nonneg_left near (Real.exp_pos _).le)).trans ?_
    have ub : exp (cost c z n / 3) ≤ exp (g.L / 3) :=
      Real.exp_le_exp.mpr (by rarith [(g.cost_range hn).2])
    have driftCost := mul_le_mul_of_nonneg_right ub (mul_nonneg g.hC.le (scale_nonneg c p))
    rarith [driftCost, t.hW * drag, t.angle * scale_nonneg c p]
  · have gain := inside.2
    have sharp := paid _ le_rfl less
    unfold margin at gain ⊢
    unfold cost at sharp
    rarith [sharp, gain, t.pay frac]

omit m in
def Lag (t : Tube a) (D : ℝ) : Prop :=
  ∀ f p, sends c f p → D < p 0 - f 0 → scale c p ≤ t.η

lemma lag : ∃ D, t.Lag D := by
  obtain ⟨D, hD⟩ := m.brief 0 (mem_Iic.mpr le_rfl) _ (pow_pos t.hη 2)
  refine ⟨D, fun f p hist long => Real.sqrt_le_iff.mpr ⟨t.hη.le, ?_⟩⟩
  by_contra! h
  unfold depth at h
  exact long.not_ge (hD p f (hist.mono (fun _ hx => hx.1)) hist.right_mem.1.1 (by rarith [h]))

lemma need {D : ℝ} (lag : t.Lag D) (test : Upper c z δ M d A) (hn : g.N ≤ n)
    (success : pass c A p) (tp : p 0 = seam c n)
    {f : V 4} (hist : sends c f p) (long : D < p 0 - f 0) : t.Inside d n p := by
  induction n, hn using Nat.le_induction generalizing p with
  | base =>
    obtain ⟨hang, gain⟩ := a.need test success tp ((lag f p hist long).trans t.fit)
    exact ⟨hang.trans (mul_le_mul_of_nonneg_right t.wide (scale_nonneg c p)),
      (sub_le_self _ (mul_nonneg t.hH (scale_nonneg c p))).trans gain⟩
  | succ n hn ih =>
    obtain ⟨r, through, tr, hr⟩ := success
    have h := tp.trans_lt (m.seam_lt n)
    obtain ⟨q, sig, tq, onward⟩ := cross_time through h.le ((m.seam_nonpos n).trans_eq tr.symm)
    have hist' := hist.trans sig
    have long' : D < q 0 - f 0 := by
      rw [tq]
      rarith [long, h]
    exact t.pull m hn sig tp tq (lag _ _ hist long) (lag _ _ hist' long')
      (ih ⟨r, onward, tr, hr⟩ tq hist' long')

/-! ## Threshold -/

lemma enough (test : Lower c z δ M d A) (hn : g.N ≤ n)
    (budget : bill c z n + (a.offset + t.H - log (t.η ^ 2)) < d) :
    reach c A n := by
  have room : t.η ^ 2 ≤ g.δ :=
    (pow_le_pow_left₀ t.hη.le (t.fit.trans a.room) 2).trans_eq (Real.sq_sqrt g.hδ.le)
  obtain ⟨p, hp, tp, ang, dep⟩ :=
    g.step.room g.hz (m.seam_nonpos n) ⟨pow_pos t.hη 2, room⟩
  have gain : a.offset + t.H * scale c p < margin c z d n p := by
    rw [margin, dep]
    rarith [budget, t.hH * scale_le_one m hp]
  obtain ⟨q, sig, hq⟩ := t.supply m test hn hp tp
    (Real.sqrt_le_iff.mpr ⟨t.hη.le, dep.le⟩) ang gain
  exact ⟨p, q, tp.le, sig, hq⟩

omit m in
lemma advance (hn : g.N ≤ n) (j : ℕ) : bill c z (n+j) ≤ bill c z n + j * g.L := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := (g.cost_range (hn.trans (Nat.le_add_right n j))).2
    unfold cost at h
    rw [← Nat.add_assoc, Nat.cast_succ]
    rarith [h, ih]

lemma necessary {D : ℝ} (lag : t.Lag D) (test : Upper c z δ M d A)
    (hn : g.N ≤ n) {j : ℕ} (hj : D < j * c.T) (success : reach c A (n+j)) :
    bill c z (n+j) ≤ d + (a.offset + t.H + j * g.L) := by
  obtain ⟨f, q, tf, sig, tq, hq⟩ := success
  have seam_eq : seam c (n+j) = seam c n - j * c.T := by
    rw [seam, seam, Nat.cast_add]
    rarith
  rw [seam_eq] at tf
  have early := tf.trans (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) m.pos.le))
  obtain ⟨p, hist, tp, onward⟩ := cross_time sig early ((m.seam_nonpos n).trans_eq tq.symm)
  have long : D < p 0 - f 0 := by rarith [tp, tf, hj]
  have gain := (t.need m lag test hn ⟨q, onward, tq, hq⟩ tp hist long).2
  have hp := hist.right_mem
  have ceiling := Real.log_nonpos (depth_pos hp).le (depth_le_one m hp)
  unfold margin at gain
  rarith [gain, ceiling, t.hH * scale_le_one m hp, advance hn j]

include t in
theorem threshold :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ d A,
      (Upper c z δ M d A → reach c A n → bill c z n ≤ d + C) ∧
      (Lower c z δ M d A → bill c z n + C ≤ d → reach c A n) := by
  obtain ⟨D, hD⟩ := t.lag m
  obtain ⟨j, hj⟩ := exists_nat_gt (D / c.T)
  obtain ⟨C, h⟩ := exists_gt (max 0 <|
    max (a.offset + t.H + j * g.L) (a.offset + t.H - log (t.η ^ 2)))
  obtain ⟨hC, h⟩ := max_lt_iff.mp h
  obtain ⟨hnec, hsuf⟩ := max_lt_iff.mp h
  refine ⟨C, hC, eventually_atTop.mpr ⟨g.N+j, ?_⟩⟩
  intro n hn d A
  constructor
  · rw [← Nat.sub_add_cancel ((Nat.le_add_left j g.N).trans hn)]
    intro test success
    exact (t.necessary m hD test (Nat.le_sub_of_add_le hn)
      ((div_lt_iff₀ m.pos).mp hj) success).trans (add_le_add le_rfl hnec.le)
  intro test budget
  exact t.enough m test ((Nat.le_add_right _ _).trans hn) (by rarith [budget, hsuf])

end Tube
end Grid

public theorem provider [SpeedAPI] [Lor.PathTheory] : API := by
  constructor
  intro _ _ _ m prem _ _ hδ hM
  obtain ⟨_, b⟩ := uniform m
  obtain ⟨g⟩ := grid m b prem
  obtain ⟨a⟩ := g.head m hδ hM
  obtain ⟨t⟩ := Grid.tube a
  exact t.threshold m

end Law.Chamber
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Law.Chamber.provider
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
