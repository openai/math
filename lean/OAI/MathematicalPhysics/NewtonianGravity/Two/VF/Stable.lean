module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Scattering
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Spec

import OAI.MathematicalPhysics.NewtonianGravity.Two.J.LingerBuild
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Step
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Planar
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Ratio
import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.Corner.DwellTheorem
import OAI.MathematicalPhysics.NewtonianGravity.Directional

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF
open Euler Scattering Filter Real
open scoped Topology ContDiff FastNormed FastBox

namespace Stable
open J

set_option maxSynthPendingDepth 3

/-- Seed format `((J, decaying modes), H, growing mode)`:
scaled angular momentum and energy J = j/r and H = h r². -/
abbrev Z := Seed ES ℝ
abbrev X := ℝ × ES
abbrev Chart := W ≃L[ℝ] ES × ℝ

def start (c : Chart) (J : ℝ) (x : W) : Z := seed c 0 J x

variable (o : PFrame) (s : Side) (c : Chart)

/-- Interpolate by a fraction of a log-step. -/
def walk (t : ℝ) (z : Z) : W :=
  o.step s t z.2.1 z.1.1 (shape c z)

def fee (t : ℝ) (z : Z) : Pair :=
  o.fee s t z.2.1 z.1.1 (shape c z)

/-- Clock increment, scaled: outward elapsed physical time divided by r³. -/
def clock (t : ℝ) (z : Z) : ℝ :=
  s.time (fee o s c t z).1

def yaw (t : ℝ) (z : Z) : ℝ :=
  (fee o s c t z).2

abbrev I := Set.Icc (0 : ℝ) 1

/-- Stepping is regular on a full interval. -/
def Ready (z : Z) : Prop :=
  ∀ t ∈ I, o.StepAt s t z.2.1 z.1.1 (shape c z)

/-- Interpolation stays in a δ-patch. -/
def Near (δ : ℝ) (z : Z) : Prop :=
  ∀ t ∈ I, ‖walk o s c t z‖ < δ

def run (z : Z) (n : ℕ) : Z :=
  (advance o s 1 c)^[n] z

lemma run_succ (z : Z) (n : ℕ) :
    run o s c z (n + 1) = advance o s 1 c (run o s c z n) :=
  Function.iterate_succ_apply' ..

/-! ### Passage-keeping -/

/-- From initial cut data (ρ, j, x), we reached radius r, seed z
after outward elapsed physical time e and with yaw b. -/
structure Arrived (ρ j : ℝ) (x : W) (r : ℝ) (z : Z) (e b : ℝ) : Prop where
  spin : z.1.1 = j / r
  energy : z.2.1 = 0
  on : o.On r 0 j (shape c z)
  hop : Hop o.m 0 (o.slice s ρ 0 (j, x)) (o.slice s r 0 (j, shape c z)) (s.time e, b)

variable {o s c} {ρ j : ℝ} {x : W} {r : ℝ} {z : Z} {e b δ : ℝ}

lemma walk_shape (t) :
    shape c (advance o s t c z) = walk o s c t z :=
  shape_seed ..

lemma last : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

lemma Ready.clock_pos (h : Ready o s c z) : 0 < clock o s c 1 z :=
  (h _ last).elapsed_pos zero_lt_one

lemma Ready.source (h : Ready o s c (start c (j / ρ) x)) (hr : 0 < ρ) :
    o.On ρ 0 j x := by
  have hs := (h _ last).source hr (h := 0) (j := j) (zero_mul _).symm rfl
  rwa [start, shape_seed] at hs

lemma arrived_start (ho : o.Good) (hx : o.On ρ 0 j x) :
    Arrived o s c ρ j x ρ (start c (j / ρ) x) 0 0 := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> rw [start, shape_seed]
  · exact hx
  · rw [show s.time 0 = 0 by cases s <;> simp]
    exact Hop.refl (ho.sliceAt s hx).good ho.central.pos

lemma Arrived.more (a : Arrived o s c ρ j x r z e b) (ho : o.Good)
    (hz : Ready o s c z) (t) (ht : t ∈ I) :
    Arrived o s c ρ j x (r * exp t) (advance o s t c z)
      (e + r ^ 3 * clock o s c t z) (b + yaw o s c t z) := by
  have h := hz t ht
  have he : z.2.1 = 0 * r ^ 2 := by rw [zero_mul, a.energy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change down t * z.1.1 = _
    rw [down, a.spin, div_mul_eq_div_div, mul_comm]
    exact (div_eq_mul_inv ..).symm
  · change _ * z.2.1 = 0
    rw [a.energy, mul_zero]
  · rw [walk_shape]
    exact h.target a.on.pos he a.spin
  · have e' : s.time (e + r ^ 3 * clock o s c t z) = s.time e + r ^ 3 * (fee o s c t z).1 := by
      cases s
      · rfl
      · rw [clock, Side.time_past, Side.time_past, Side.time_past, mul_neg, neg_add, neg_neg]
    rw [walk_shape, e']
    exact a.hop.trans (h.hop a.on.pos he a.spin) ho.central.pos (.inl rfl)

lemma Arrived.small (a : Arrived o s c ρ j x r z e b)
    (ho : o.Good) (hs : Stays o s δ ρ j x) (he : 0 ≤ e) :
    ‖shape c z‖ < δ := by
  obtain ⟨_, _, _, h, hon, hh⟩ := hs e he
  exact (ho.eq_of_hop hon a.on hh a.hop rfl).2 ▸ h

/-- Small cut states at small scaled spin fit in the seed ball. -/
def Fits (c : Chart) (δ R : ℝ) : Prop :=
  ∀ ⦃J x⦄, ‖J‖ < δ → ‖x‖ < δ → ‖start c J x‖ < R

variable {R : ℝ}

/-- Necessity: staying near in physical time keeps all discrete steps small. -/
lemma captured (ho : o.Good) (h : ∀ ⦃z⦄, ‖z‖ < R → Ready o s c z)
    (hf : Fits c δ R) (hx : o.On ρ 0 j x) (hj : ‖j / ρ‖ < δ)
    (hs : Stays o s δ ρ j x) (n : ℕ) :
    ‖run o s c (start c (j / ρ) x) n‖ < R := by
  let P (z : Z) := ‖z.1.1‖ < δ ∧ ∃ r e b, 0 ≤ e ∧ Arrived o s c ρ j x r z e b
  have small {z} (hz : P z) : ‖z‖ < R := by
    obtain ⟨hj', _, _, _, he, a⟩ := hz
    rw [← seed_shape c z, a.energy]
    exact hf hj' (a.small ho hs he)
  apply small
  induction n with
  | zero => exact ⟨hj, _, _, _, le_rfl, arrived_start ho hx⟩
  | succ n ih =>
    have hk := h (small ih)
    obtain ⟨hj', r, e, b, he, a⟩ := ih
    rw [run_succ]
    refine ⟨?_, _, _, _, add_nonneg he
      (mul_nonneg (pow_pos a.on.pos _).le hk.clock_pos.le), a.more ho hk 1 last⟩
    change ‖down 1 * _‖ < _
    rw [norm_mul, Real.norm_of_nonneg (down_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (down_lt zero_lt_one).le).trans_lt hj'

/-! ### Interpolation -/

def cumul (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, f i

lemma cumul_zero (f) : cumul f 0 = 0 := Finset.sum_range_zero f
lemma cumul_succ (f n) : cumul f (n + 1) = cumul f n + f n := Finset.sum_range_succ f n

/-- Fill all physical times by interpolation within a step. The step number
necessarily goes to infinity with time. -/
lemma fill {f : ℕ → ℝ → ℝ} (h : ∀ n, ContinuousOn (f n) I)
    (h0 : ∀ n, f n 0 = 0) (hp : ∀ n, 0 < f n 1)
    (ht : Tendsto (fun n => f n 1) atTop atTop) :
    ∃ (N : ℝ → ℕ) (τ : ℝ → ℝ), Tendsto N atTop atTop ∧ (∀ t, τ t ∈ I) ∧
      ∀ t ≥ 0, cumul (fun n => f n 1) (N t) + f (N t) (τ t) = t := by
  let E := cumul (fun n => f n 1)
  have e (n) : E (n + 1) = E n + f n 1 := cumul_succ ..
  have hm : StrictMono E := strictMono_nat_of_lt_succ (fun n => by
    rw [e]
    exact lt_add_of_pos_right _ (hp n))
  have hE : E 0 = 0 := cumul_zero ..
  have hb (t) : ∃ n, E n ≤ max 0 t ∧ max 0 t < E (n + 1) := by
    have hex : ∃ n, max 0 t < E (n + 1) := by
      obtain ⟨n, hn⟩ := (ht.eventually (eventually_gt_atTop (max 0 t))).exists
      exact ⟨n, by rw [e]; exact lt_add_of_nonneg_of_lt (hE ▸ hm.monotone n.zero_le) hn⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases hN : Nat.find hex with
    | zero => rw [hE]; exact le_max_left ..
    | succ n =>
      exact le_of_not_gt (Nat.find_min hex (show n < _ by rw [hN]; exact n.lt_succ_self))
  choose N hlo hhi using hb
  have hx (t) : ∃ u ∈ I, E (N t) + f (N t) u = max 0 t := by
    apply intermediate_value_Icc zero_le_one (continuousOn_const.add (h (N t)))
    change max 0 t ∈ Set.Icc (_ + _) (_ + _)
    rw [h0, add_zero, ← e]
    exact ⟨hlo t, (hhi t).le⟩
  choose τ hτ eq using hx
  refine ⟨N, τ, tendsto_atTop.mpr (fun n => ?_), hτ, fun t ht => (eq t).trans (max_eq_right ht)⟩
  filter_upwards [eventually_ge_atTop (E n)] with t ht
  exact Nat.le_of_lt_succ (hm.lt_iff_lt.mp ((ht.trans (le_max_right ..)).trans_lt (hhi t)))

def arg (c : Chart) (p : Z × ℝ) :=
  (p.2, p.1.2.1, p.1.1.1, shape c p.1)

lemma analytic_arg (c : Chart) (p) : AnalyticAt ℝ (arg c) p :=
  analyticAt_snd.prod <|
    (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).prod <|
      (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).prod <|
        ((shape c).analyticAt _).comp analyticAt_fst

namespace Ready

variable {t : ℝ}

lemma fee_analytic (h : Ready o s c z) (ht : t ∈ I) :
    AnalyticAt ℝ (fun p => fee o s c p.2 p.1) (z, t) :=
  (h t ht).fee_analytic.comp_of_eq (analytic_arg c _) rfl

lemma clock_cont (h : Ready o s c z) (ht : t ∈ I) :
    ContinuousAt (fun p => clock o s c p.2 p.1) (z, t) := by
  cases s
  · exact (h.fee_analytic ht).continuousAt.fst
  · exact (h.fee_analytic ht).continuousAt.fst.neg

lemma clock_zero (h : Ready o s c z) : clock o s c 0 z = 0 := by
  rw [clock, fee, (h 0 ⟨le_rfl, zero_le_one⟩).zero_fee rfl]
  cases s
  · rfl
  · exact neg_zero

lemma walk_cont (h : Ready o s c z) (ht : t ∈ I) :
    ContinuousAt (fun p => walk o s c p.2 p.1) (z, t) :=
  ((h t ht).analytic.comp_of_eq (analytic_arg c _) rfl).continuousAt

lemma yaw_analytic (h : Ready o s c z) (ht : t ∈ I) :
    AnalyticAt ℝ (fun p => yaw o s c p.2 p.1) (z, t) :=
  analyticAt_snd.comp (h.fee_analytic ht)

lemma walk_zero (h : Ready o s c 0) (ht : t ∈ I) : walk o s c t 0 = 0 := by
  rw [walk, map_zero]
  exact (h _ ht).step_zero

lemma yaw_zero (h : Ready o s c 0) (ho : o.Good) (ht : t ∈ I) : yaw o s c t 0 = 0 := by
  rw [yaw, fee, map_zero, (h _ ht).fee_zero]
  exact Hom.radialFee_yaw _ (.zero ho.b_pos zero_lt_one) (.zero ho.b_pos (exp_pos _))

end Ready

lemma yaw_sum (ho : o.Good) (h0 : Ready o s c 0)
    {u : ℕ → Z} (hs : Summable (fun n => ‖u n‖)) :
    Summable (fun n => yaw o s c 1 (u n)) := by
  have hu := tendsto_zero_iff_norm_tendsto_zero.mpr hs.tendsto_atTop_zero
  have h : AnalyticAt ℝ (yaw o s c 1) 0 :=
    (h0.yaw_analytic last).comp (f := fun z => (z, 1)) (analyticAt_id.prod analyticAt_const)
  have hb := h.differentiableAt.isBigO_sub
  simp only [h0.yaw_zero ho last, sub_zero] at hb
  obtain ⟨C, hC⟩ := (hb.comp_tendsto hu).isBigOWith
  exact (hs.mul_left C).of_norm_bounded_eventually_nat hC.bound

lemma interpolate_limit {T : Type} [TopologicalSpace T] {f : ℝ → Z → T} {v : T}
    (hf : ∀ t ∈ I, ContinuousAt (fun p => f p.2 p.1) (0, t))
    (h0 : ∀ t ∈ I, f t 0 = v) {u : ℝ → Z} (hu : Tendsto u atTop (𝓝 0))
    {τ : ℝ → ℝ} (hτ : ∀ t, τ t ∈ I) :
    Tendsto (fun t => f (τ t) (u t)) atTop (𝓝 v) := by
  intro S hS
  have h : ∀ᶠ z in 𝓝 0, ∀ t ∈ I, f t z ∈ S :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht =>
      (hf t ht).eventually (by dsimp only; rw [h0 t ht]; exact hS))
  exact (hu.eventually h).mono fun t ht => ht _ (hτ t)

/-- Sufficiency: if iterates stay small and decay, interpolate
to obtain an actual end. Clock increments go to infinity since
elapsed time scales as radius-parameter cubed. -/
lemma end_of_run (ho : o.Good) (h0 : Ready o s c 0) (hx : o.On ρ 0 j x)
    (h : ∀ n, Ready o s c (run o s c (start c (j / ρ) x) n))
    (hn : ∀ n, Near o s c δ (run o s c (start c (j / ρ) x) n))
    (hs : Summable (fun n => ‖run o s c (start c (j / ρ) x) n‖)) :
    HasEnd o s δ ρ j x := by
  let u := run o s c (start c (j / ρ) x)
  let r (n : ℕ) := ρ * exp 1 ^ n
  have hu : Tendsto u atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hs.tendsto_atTop_zero
  have hr (n) : 0 < r n := mul_pos hx.pos (pow_pos (exp_pos _) _)
  have htop : Tendsto r atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_exp_iff.mpr zero_lt_one)).const_mul_atTop hx.pos
  let f n t := r n ^ 3 * clock o s c t (u n)
  let g n t := yaw o s c t (u n)
  have hclk := (h0.clock_cont last).tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)
  have hf : Tendsto (fun n => f n 1) atTop atTop :=
    ((tendsto_pow_atTop (show (3 : ℕ) ≠ 0 by decide)).comp htop).atTop_mul_pos h0.clock_pos hclk
  have hc (n) : ContinuousOn (f n) I := fun _ ht =>
    (continuousAt_const.mul (((h n).clock_cont ht).comp
      (f := fun t => (u n, t)) (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
  obtain ⟨N, τ, hN, hτ, eq⟩ := fill hc
    (fun n => by dsimp only [f, u]; rw [(h n).clock_zero, mul_zero])
    (fun n => mul_pos (pow_pos (hr n) _) (h n).clock_pos) hf
  let E := cumul (fun n => f n 1)
  let B := cumul (fun n => g n 1)
  have ha (n) : Arrived o s c ρ j x (r n) (u n) (E n) (B n) := by
    induction n with
    | zero =>
      unfold E B r
      rw [cumul_zero, cumul_zero, pow_zero, mul_one]
      exact arrived_start ho hx
    | succ n ih =>
      unfold E B r u
      rw [cumul_succ, cumul_succ, pow_succ, ← mul_assoc, run_succ]
      exact ih.more ho (h n) _ last
  obtain ⟨b, hb⟩ := yaw_sum ho h0 hs
  have hZ := hu.comp hN
  have grows (t) : r (N t) ≤ r (N t) * exp (τ t) :=
    le_mul_of_one_le_right (hr _).le (one_le_exp_iff.mpr (hτ t).1)
  refine ⟨fun t => r (N t) * exp (τ t), fun t => walk o s c (τ t) (u (N t)),
    fun t => B (N t) + g (N t) (τ t), b + 0, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have lo : ρ ≤ r (N t) :=
      le_mul_of_one_le_right hx.pos.le (one_le_pow₀ (one_le_exp_iff.mpr zero_le_one))
    have k := (ha (N t)).more ho (h _) _ (hτ t)
    have e : E (N t) + r (N t) ^ 3 * clock o s c (τ t) (u (N t)) = t := eq t ht
    rw [e] at k
    refine ⟨lo.trans (grows t), hn _ _ (hτ t), ?_⟩
    dsimp only
    rw [← walk_shape]
    exact ⟨k.on, k.hop⟩
  · exact tendsto_atTop_mono grows (htop.comp hN)
  · exact interpolate_limit (f := walk o s c) (fun _ => h0.walk_cont)
      (fun _ => h0.walk_zero) hZ hτ
  · exact (hb.tendsto_sum_nat.comp hN).add (interpolate_limit (f := yaw o s c)
      (fun _ ht => (h0.yaw_analytic ht).continuousAt) (fun _ => h0.yaw_zero ho) hZ hτ)

/-! ### Stable graphs -/

open Corner

/-- Decay on the infinite stable orbit, by comparison with the zero orbit. -/
lemma fades {P S U : Type} [FastBox P] [FastBox S] [FastBox U]
    {F : P → S × U → S × U} {A : S →L[ℝ] S} {B : U ≃L[ℝ] U}
    {Ω : Set P} {p : P} {q : ℝ}
    (d : NearLinear ω F A B Ω R q 1) (hp : p ∈ Ω) (h0 : F p 0 = 0)
    {u : ℕ → S × U} (h : ∀ n, F p (u n) = u (n + 1)) (hb : ∀ n, ‖u n‖ < R) :
    Summable (fun n => ‖u n‖) ∧ ∀ n, ‖u n‖ ≤ ‖u 0‖ := by
  have k (n) : ‖u n‖ ≤ q ^ n * ‖u 0‖ := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one d.q_pos.le d.hq
    have ht := (tendsto_const_nhds (x := q ^ n * ‖u 0‖)).max (ht.mul_const R)
    have hn := pow_nonneg d.q_pos.le n
    rw [zero_mul, max_eq_left (mul_nonneg hn (norm_nonneg _))] at ht
    refine ge_of_tendsto' ht (fun j => ?_)
    have hs : Segment (F p) R (n + j) u := ⟨fun i _ => hb i, fun i _ => h i⟩
    have h' := d.compare hp (y := fun _ => 0) hs
      ⟨fun _ _ => norm_zero.trans_lt d.r_pos, fun _ _ => h0⟩ (Nat.le_add_right n j)
    simp only [Nat.add_sub_cancel_left, Prod.fst_zero, Prod.snd_zero, sub_zero] at h'
    exact h'.trans (max_le_max
      (mul_le_mul_of_nonneg_left (le_max_left ..) hn)
      (mul_le_mul_of_nonneg_left (right_lt (hb _)).le (pow_nonneg d.q_pos.le _)))
  exact ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) k
    ((summable_geometric_of_lt_one d.q_pos.le d.hq).mul_right _),
    fun n => (k n).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ d.q_pos.le d.hq.le))⟩

lemma energy_zero (h : Summable (fun n => ‖run o s c z n‖)) : z.2.1 = 0 := by
  rw [← norm_le_zero_iff]
  refine ge_of_tendsto' h.tendsto_atTop_zero (fun n => ?_)
  refine le_trans (b := ‖(run o s c z n).2.1‖) ?_
    ((le_max_left ..).trans (le_max_right ..))
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    refine ih.trans ?_
    rw [run_succ]
    change _ ≤ ‖exp 1 ^ 2 * (run o s c z n).2.1‖
    rw [norm_mul, norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (one_le_exp_iff.mpr zero_le_one))

/-- The stable graph, on a ball suitable for taking steps.
The unstable energy coordinate vanishes identically on this graph,
so we give it on the zero-energy shell, as a function to ℝ. -/
structure Graph (s : Side) (c : Chart) (R : ℝ) (g : Wedge × X → ℝ) (m : Wedge) : Prop where
  pos : 0 < R
  good : m.frame.Good
  ready : ∀ ⦃z⦄, ‖z‖ < R → Ready m.frame s c z
  analytic : ∀ ⦃v⦄, ‖v‖ < R → AnalyticAt ℝ g (m, v)
  graph : ∀ ⦃z : Z⦄, ‖z‖ < R → z.2.1 = 0 →
    (z.2.2 = g (m, z.1) ↔ ∀ n, ‖run m.frame s c z n‖ < R)
  decay : ∀ ⦃z⦄, (∀ n, ‖run m.frame s c z n‖ < R) →
    Summable (fun n => ‖run m.frame s c z n‖) ∧ ∀ n, ‖run m.frame s c z n‖ ≤ ‖z‖

def F (s : Side) (c : Chart) (m : Wedge) : Z → Z := advance m.frame s 1 c

variable {m : Wedge}

lemma F_zero (h : Ready m.frame s c 0) : F s c m 0 = 0 := by
  change seed c (_ * 0) (_ * 0) (walk m.frame s c 1 0) = _
  rw [h.walk_zero last, mul_zero, mul_zero, seed_zero]

lemma graph_of_dwell {A : X →L[ℝ] X} {B : Pair ≃L[ℝ] Pair} {Ω q}
    (d : Dwell ω (F s c) A B Ω R q 1)
    (hm : m ∈ Ω) (ho : m.frame.Good)
    (h : ∀ ⦃z⦄, ‖z‖ < R → Ready m.frame s c z) :
    Graph s c R (fun a => (d.stable a.1 a.2).2) m := by
  have h0 := F_zero (h (norm_zero.trans_lt d.r_pos))
  have hd (z : Z) := fades d.toNearLinear hm h0 (u := run m.frame s c z)
    (fun _ => (run_succ ..).symm)
  refine ⟨d.r_pos, ho, h, fun _ hv => analyticAt_snd.comp (d.cd_stable hm hv).analyticAt,
    ?_, fun z => hd z⟩
  intro z hz he
  rw [show run m.frame s c z = fun n => (F s c m)^[n] z from rfl]
  rw [← d.stable_iff hm (left_lt hz)]
  let w : Z := (z.1, d.stable m z.1)
  have hw := hd w ((d.stable_iff hm (z := w) (left_lt (z := z) hz)).mp rfl)
  exact ⟨Prod.ext (he.trans (energy_zero hw.1).symm), congrArg _⟩

/-! ### Uniformity and analytic mass parameters -/

variable (s c)

lemma regular (hm : m.Pos) (t : ℝ) :
    AnalyticAt ℝ (fun p : (Wedge × Z) × ℝ => walk p.1.1.frame s c p.2 p.1.2) ((m, 0), t) ∧
    ∀ᶠ p in 𝓝 ((m, 0), t), p.1.1.frame.StepAt s p.2 p.1.2.2.1 p.1.2.1.1 (shape c p.1.2) := by
  let g (p : (Wedge × Z) × ℝ) := (p.1.1, arg c (p.1.2, p.2))
  have hg : AnalyticAt ℝ g ((m, 0), t) :=
    (analyticAt_fst.comp analyticAt_fst).prod ((analytic_arg c _).comp
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
  have hg0 : g ((m, 0), t) = (m, t, 0, 0, 0) := by
    dsimp only [g, arg]
    rw [map_zero]
    rfl
  have h := Wedge.step_regular hm s t
  rw [← hg0] at h
  exact ⟨h.self_of_nhds.2.comp hg, (hg.continuousAt.eventually h).mono (fun _ h => h.1)⟩

lemma analytic_F (hm : m.Pos) :
    AnalyticAt ℝ (Function.uncurry (F s c)) (m, 0) := by
  have h := (c.toContinuousLinearMap.analyticAt _).comp
    ((regular s c hm 1).1.comp (f := fun a => (a, 1)) (analyticAt_id.prod analyticAt_const))
  exact ((analyticAt_const.mul (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd))).prod
    (analyticAt_fst.comp h)).prod
    ((analyticAt_const.mul (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))).prod
      (analyticAt_snd.comp h))

lemma ready (hm : m.Pos) : ∀ᶠ p : Wedge × Z in 𝓝 (m, 0), Ready p.1.frame s c p.2 := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  exact fun t _ => (regular s c hm t).2

lemma near (hm : m.Pos) (hδ : 0 < δ) :
    ∀ᶠ p : Wedge × Z in 𝓝 (m, 0), Near p.1.frame s c δ p.2 := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have he := (ready s c hm).self_of_nhds.walk_zero ht
  exact (regular s c hm t).1.continuousAt.eventually
    (near_lt (show ‖walk m.frame s c t 0‖ < δ by rwa [he, norm_zero]))

lemma uniform {P : Wedge × Z → Prop} (h : ∀ᶠ p in 𝓝 (m, 0), P p) :
    ∃ R > 0, ∀ᶠ m' in 𝓝 m, ∀ ⦃z⦄, ‖z‖ < R → P (m', z) := by
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨R, hR, ?_⟩
  filter_upwards [Metric.ball_mem_nhds m hR] with m' hm' z hz
  exact h (max_lt hm' ((dist_zero_right z).trans_lt hz))

/-- At the base mass, the chart and hyperbolic linearization are those in
`J.LingerBuild`. Apply the same corner theorem as there, now including the mass
parameters (keeping the chart fixed); also take the patch small enough, uniformly,
for within-step interpolation. -/
lemma graphs (e : Euler.Spec) (hm : m.Ordered) :
    ∃ c R g, ∀ᶠ m' in 𝓝 m, Graph s c R g m' := by
  have hν := Wedge.Pos.nu_lb hm.pos .B hm.bc (hm.ab.trans hm.bc)
  have he : Spiral m.frame :=
    ⟨e.frame.frame hm.pos, m.frame_real, by rw [Wedge.frame_k₁]; linear_combination 2 * hν,
      by rw [Wedge.frame_k₂]; linear_combination hν⟩
  let c := echart m.frame s
  obtain ⟨_, _, A, B, hA, hB, hT⟩ := e_hyper e.radial he zero_lt_one s
  obtain ⟨q, hq, hq'⟩ := exists_between (max_lt hA hB)
  obtain ⟨a, b⟩ := max_lt_iff.mp hq
  have hr := ready s c hm.pos
  obtain ⟨R, hR, h⟩ := uniform hr
  obtain ⟨r, _, hr', Ω, hΩ, ⟨d⟩⟩ := dwell_local (k := ω) (F := F s c) le_top a b hq'
    ((analytic_F s c hm.pos).eventually_analyticAt.mono (fun _ h => h.contDiffAt))
    (F_zero hr.self_of_nhds) hT.fderiv hR zero_lt_one
  refine ⟨c, r, fun p => (d.stable p.1 p.2).2, ?_⟩
  filter_upwards [h, d.isOpen.mem_nhds hΩ, hm.pos.eventually] with m' h hΩ hm'
  exact graph_of_dwell d hΩ (e.frame.frame hm') (fun _ hz => h (hz.trans hr'))

/-! ### The defining function -/

def D (g : Wedge × X → ℝ) (ρ : ℝ) (a : Param × W) :=
  (c a.2).2 - g (a.1.1, a.1.2 / ρ, (c a.2).1)

variable {s c} {g : Wedge × X → ℝ}

lemma Graph.regular (h : Graph s c R g m) (hr : 0 < ρ)
    (hz : ‖start c (j / ρ) x‖ < R) :
    AnalyticAt ℝ (D c g ρ) ((m, j), x) ∧
    fderiv ℝ (fun y => D c g ρ ((m, j), y)) x ≠ 0 := by
  have hg : AnalyticAt ℝ g (m, j / ρ, (c x).1) := h.analytic (left_lt hz)
  constructor
  · have ha := (c.toContinuousLinearMap.analyticAt _).comp
      (analyticAt_snd (p := ((m, j), x)))
    exact (analyticAt_snd.comp ha).sub (hg.comp_of_eq
      ((analyticAt_fst.comp analyticAt_fst).prod
        (((analyticAt_snd.comp analyticAt_fst).div analyticAt_const hr.ne').prod
          (analyticAt_fst.comp ha))) rfl)
  · obtain ⟨v, hv⟩ := c.surjective (0, 1)
    have f : Dx x v c (0, 1) := (Dx.clm x v c.toContinuousLinearMap).congr hv
    have k : Dx x v (fun y => g (m, j / ρ, (c y).1)) 0 :=
      Dx.comp ((Dx.fderiv hg.differentiableAt 0).congr (map_zero _))
        ((Dx.const ..).prodMk ((Dx.const ..).prodMk f.fst))
    have a : Dx x v (fun y => D c g ρ ((m, j), y)) 1 := (f.snd.sub k).congr (sub_zero _)
    intro e
    have b := a.eq
    rw [e] at b
    exact zero_ne_one b

lemma Graph.branch (h : Graph s c R g m) (hf : Fits c δ R)
    (hr : 0 < ρ) (hj : ‖j / ρ‖ < δ) (hx : ‖x‖ < δ)
    (hn : ∀ ⦃z⦄, ‖z‖ ≤ ‖start c (j / ρ) x‖ → Near m.frame s c δ z) :
    BranchAt (D c g ρ) s δ ρ ((m, j), x) := by
  have hz := hf hj hx
  have hi := (h.ready hz).source hr
  have he : D c g ρ ((m, j), x) = 0 ↔ ∀ n, ‖run m.frame s c (start c (j / ρ) x) n‖ < R :=
    sub_eq_zero.trans (h.graph hz rfl)
  have has (hd : D c g ρ ((m, j), x) = 0) : HasEnd m.frame s δ ρ j x := by
    have k := he.mp hd
    obtain ⟨hs, hb⟩ := h.decay k
    exact end_of_run h.good (h.ready (norm_zero.trans_lt h.pos)) hi
      (fun n => h.ready (k n)) (fun n => hn (hb n)) hs
  obtain ⟨ha, hb⟩ := h.regular hr hz
  refine ⟨ha, hb, hi, hx, ⟨?_, fun hs => he.mpr (captured h.good h.ready hf hi hj hs)⟩, has⟩
  intro hd t ht
  obtain ⟨_, _, _, _, hw, -⟩ := has hd
  exact ⟨_, _, _, (hw t ht).2⟩

lemma start_tendsto (c : Chart) :
    Tendsto (fun p : ℝ × W => start c p.1 p.2) (𝓝 0) (𝓝 0) := by
  have h := (c.continuous.comp continuous_snd).tendsto (0 : ℝ × W)
  rw [Function.comp_apply, Prod.snd_zero, c.map_zero] at h
  exact ((continuous_fst.tendsto _).prodMk_nhds h.fst_nhds).prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds h.snd_nhds)

lemma fits_small (c : Chart) (hR : 0 < R) : ∀ᶠ δ in 𝓝 0, Fits c δ R := by
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.mp <|
    (start_tendsto c).eventually (near_lt (norm_zero.trans_lt hR))
  filter_upwards [gt_mem_nhds hη] with δ hδ J x hJ hx
  exact h ((dist_zero_right _).trans_lt ((pair_lt hJ hx).trans hδ))

/-- Work in the normalized units; radius and spin enter only through j/ρ.
First R, the seed-ball radius for discrete characterization. Then δ small enough
for capture. Finally take sufficiently small data so interpolation of the discrete
stable orbit stays in the δ patch. -/
lemma normalized (e : Euler.Spec) (hm : m.Ordered) (s : Side) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ d : ℝ → Param × W → ℝ, ∀ᶠ p : Wedge × ℝ × W in 𝓝 (m, 0),
      ∀ ρ > 0, ∀ j, p.2.1 = j / ρ → BranchAt (d ρ) s δ ρ ((p.1, j), p.2.2) := by
  obtain ⟨c, R, g, hg⟩ := graphs s e hm
  filter_upwards [mem_nhdsWithin_of_mem_nhds (fits_small c hg.self_of_nhds.pos),
    self_mem_nhdsWithin] with δ hf hδ
  obtain ⟨η, hη, h⟩ := uniform (near s c hm.pos hδ)
  refine ⟨D c g, ?_⟩
  have hs : ∀ᶠ p : ℝ × W in 𝓝 0, ‖p‖ < δ ∧ ‖start c p.1 p.2‖ < η :=
    (near_lt (norm_zero.trans_lt hδ)).and <|
      (start_tendsto c).eventually (near_lt (norm_zero.trans_lt hη))
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually hg, tendsto_fst.eventually h,
    tendsto_snd.eventually hs] with ⟨a, u, x⟩ ha hn hs ρ hr j hj
  change u = _ at hj
  subst u
  exact ha.branch hf hr (left_lt hs.1) (right_lt hs.1)
    (fun _ hz => hn (hz.trans_lt hs.2))

end Stable

/-- Local analytic branch characterization at sufficiently late Euler cuts. -/
public theorem stableSpec (e : Euler.Spec) : StableSpec := by
  intro m j hm _
  filter_upwards [eventually_all.mpr (Stable.normalized e hm)] with δ h
  choose d hd using h
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr hd)
  refine ⟨ε, hε, ?_⟩
  have hu : Tendsto (fun ρ : ℝ => j / ρ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ), hu.eventually (Metric.ball_mem_nhds _ hε)]
    with ρ hr hj s x hx
  let f (p : Param × W) := (p.1.1, p.1.2 / ρ, p.2)
  have hf : Continuous f :=
    continuous_fst.fst.prodMk ((continuous_fst.snd.div_const _).prodMk continuous_snd)
  have hb : f ((m, j), x) ∈ Metric.ball (m, 0) ε :=
    max_lt ((dist_self _).trans_lt hε) (max_lt hj ((dist_zero_right _).trans_lt hx))
  refine ⟨d s ρ, ?_⟩
  filter_upwards [(hf.tendsto _).eventually (Metric.isOpen_ball.mem_nhds hb)] with p hp
  exact h hp s ρ hr p.1.2 rfl

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
