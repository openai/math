module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.StressApproximation
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Flow
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Phase.Carrier
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Estimate
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Dependence

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.SequenceSpaces OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates


/-!
# Assembly of velocity increments (Paper V §§3,4,17)

* `Pulse.decaying_wave` (Lemma 3.1)
* `Pulse.separated` (Corollary 3.2)
* `Assembly`: small cost, doubling (Lemma 4.3), preparation about
  any background in diffusion time.
-/

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ViscosityControl
open Filter Set
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob

/-!
## Velocity increment from one wave (V Lemma 3.1)

Combine the phase-dependent energy estimate with the modulation calculations.
`decaying_wave` states the result of the lemma.
-/

namespace Pulse

open scoped Real RealInnerProductSpace
open _root_.MeasureTheory

open Analysis.Fourier.WeightedSobolev.HartleySpace SobolevSolution

variable {k : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- V Lemma 3.1 (velocity left by one wave). Evolution in order `k+2`;
thus the joint continuity here also gives continuity as paths in that order.
The estimate is in order `k`. For the curl formula see `wave_apply`.
No solenoidal hypothesis on the background or sign assumption on `c` is
needed for this estimate in the projected equation. -/
theorem decaying_wave (hk : 1 ≤ k) (f : Frame)
    (c : C(X, ℝ)) (v : C(X, Vel (k + 2))) (d : C(X, Amp (k + 2))) :
    ∃ K : ℝ, ∀ᶠ N in atTop,
    let a := fun x => v x + wave f N (d x)
    let t := time (k + 2) N
    let E := fun x => solution 1 (c x) (a x) t - (v x + response f.e (c x) (d x))
    (∀ x, (t : EReal) < lifespan 1 (c x) (a x) ∧ ‖E x‖ ≤ K ∧
      ‖toWeight (.polynomial k) (E x)‖ ≤ K * N⁻¹) ∧
    Continuous (fun p : X × Icc 0 t => solution 1 (c p.1) (a p.1) p.2) := by
  have hp := Phase.packets (by omega) f c d
  have hg := Phase.algebra (m := k + 2) (by omega) ‖c‖
  obtain ⟨B, hb, hv, hp, hg⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop ‖v‖).and (hp.and hg))).exists
  obtain ⟨K, h⟩ := packet_end (k := k) hb
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h] with N hN h a t E
  let phase : Phase := ⟨f, N, hN⟩
  have h x := h phase rfl (hg phase (c.norm_coe_le_norm x)) ((v.norm_coe_le_norm x).trans hv)
    (hp phase rfl x).some
  constructor
  · exact h
  · have ha : Continuous a := by unfold a; fun_prop
    exact continuous_iff_continuousAt.mpr fun p =>
      (LWP.jointly continuousAt_const
        (c.continuous.comp continuous_fst).continuousAt (ha.comp continuous_fst).continuousAt
        (continuous_subtype_val.comp continuous_snd).continuousAt
        (lwp ℝ (w := .polynomial (k + 2)) (by simp) one_pos _)
        (fun q => q.2.property.1)
        ((EReal.coe_le_coe p.2.property.2).trans_lt (h p.1).1)).2

end Pulse

/-!
## Wave kicks and separated frequencies (V Corollary 3.2)

Turn the one-wave calculation into a kick, and then add the kicks. For use
in preparation it is convenient to work over rough backgrounds; the
rough-background version of the one-wave estimate, followed by arbitrarily
short smoothing, produces the kicks required.
-/

namespace Pulse

open SobolevSolution Analysis.Fourier.WeightedSobolev.HartleySpace Evolution
open scoped Topology

variable {k : ℕ} {X : Type*} [TopologicalSpace X]

/-- The wave seed family (angular frequency `2 ^ n`). -/
def seeds (f : Frame) (d : C(X, Amp k)) (n : ℕ) : C(X, Vel k) :=
  ⟨fun x => wave f (2 ^ n) (d x), by fun_prop⟩

/-- The family of responses. -/
def responses (f : Frame) (c : C(X, ℝ)) (d : C(X, Amp k)) : C(X, Vel k) :=
  ⟨fun x => response f.e (c x) (d x), by unfold response deposit; fun_prop⟩

theorem ord3 (hk : 3 ≤ k) : 2 ≤ (Weight.polynomial k).order := Nat.le_trans (by decide) hk

variable [CompactSpace X] (hk : 3 ≤ k) (c : C(X, ℝ))

/-- A wave produces a kick, even over rough backgrounds. -/
theorem seed_kick (f : Frame) (d : C(X, Amp k))
    (S : Set C(X, Vel k)) (hS : ∀ᶠ n in atTop, seeds f d n ∈ S) :
    (flow (ord3 hk) c).Kick S (responses f c d) := by
  obtain _ | _ | m := k
  · omega
  · omega
  have hm : 1 ≤ m := by omega
  intro v T hT U hU hv
  obtain ⟨K, h⟩ := decaying_wave hm f c v d
  have hl : Weight.polynomial m ≤ Weight.polynomial (m + 2) := Weight.le_up _ _
  obtain ⟨δ, hδ, s, hs, hw⟩ := wait _ (ord3 hk) c K hl (half_pos hT) hU hv
  have small : ∀ᶠ N : ℝ in atTop, K * N⁻¹ ≤ δ :=
    (tendsto_inv_atTop_zero.const_mul K).eventually (ge_mem_nhds (by simpa using hδ))
  have ht := (time_small (m + 2)).eventually (gt_mem_nhds (half_pos hT))
  have high := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n, hn, hN, ht, hδ', he, -⟩ :=
    (hS.and (high.eventually ((eventually_gt_atTop 1).and (ht.and (small.and h))))).exists
  let e := flow (ord3 hk) c
  obtain ⟨y, hy⟩ := step_of_life (ord3 hk) c (v + seeds f d n)
    (time_pos (m := m + 2) (by omega) hN) fun x => (he x).1
  obtain ⟨z, hz, hyz⟩ := hw y fun x => by
    rw [← (hy.2 x).2]
    exact ⟨(he x).2.1, (he x).2.2.trans hδ'⟩
  exact ⟨_, hn, _, (add_lt_add ht hs).trans_eq (add_halves _), z, hz, e.trans hy hyz⟩

variable {m : ℕ}

/-- Several waves with high frequencies selected in order. -/
theorem seeds_kick (f : Fin m → Frame) (d : Fin m → C(X, Amp k))
    (S : Set C(X, Vel k))
    (hS : ∀ᶠ n in high m, ∑ i, seeds (f i) (d i) (n i) ∈ S) :
    (flow (ord3 hk) c).Kick S (∑ i, responses (f i) c (d i)) :=
  kick_sum _ _ (fun i => seed_kick hk c (f i) (d i)) hS

private theorem often {E I : Type*} [AddCommGroup E] [TopologicalSpace E]
    {e : Evolution E} {g : E} {p : I → E} {l : Filter I}
    (h : ∀ S, (∀ᶠ n in l, p n ∈ S) → e.Kick S g)
    (x : E) {T : ℝ} (hT : 0 < T) {U} (hU : IsOpen U) (hm : x + g ∈ U) :
    ∃ᶠ n in l, ∃ t < T, ∃ y ∈ U, e.step t (x + p n) y := by
  let S := {a | ¬∃ t < T, ∃ y ∈ U, e.step t (x + a) y}
  intro hn
  obtain ⟨a, ha, h'⟩ := h S hn x hT hU hm
  exact ha h'

include hk in
/-- V Corollary 3.2, even for rough backgrounds. One may choose a tuple of
strictly increasing indices, choosing each arbitrarily high after the earlier
ones: see `high`, `frequently_high` (at zero length `high` is pure). -/
theorem separated (v : C(X, Vel k)) (f : Fin m → Frame) (d : Fin m → C(X, Amp k))
    {T η : ℝ} (hT : 0 < T) (hη : 0 < η) :
    ∃ᶠ n in high m, StrictMono n ∧
    ∃ t ∈ Ioo 0 T, ∀ x,
      let a := v x + ∑ i, wave (f i) (2 ^ n i) (d i x)
      (t : EReal) < lifespan 1 (c x) a ∧
      dist (solution 1 (c x) a t)
        (v x + ∑ i, response (f i).e (c x) (d i x)) < η := by
  have h := often (p := fun n : Fin m → ℕ => ∑ i, seeds (f i) (d i) (n i))
    (seeds_kick hk c f d) v hT Metric.isOpen_ball (Metric.mem_ball_self hη)
  refine (h.and_eventually (high_strict m 0)).mono ?_
  rintro n ⟨⟨t, ht, y, hy, hs⟩, hn, -⟩
  refine ⟨hn, t, ⟨hs.1, ht⟩, fun x => ?_⟩
  have hg := hs.2 x
  rw [ContinuousMap.add_apply, ContinuousMap.sum_apply] at hg
  simp only [seeds, ContinuousMap.coe_mk] at hg
  refine ⟨hg.1, ?_⟩
  have hu := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) (Metric.mem_ball.mp hy)
  rw [ContinuousMap.add_apply, ContinuousMap.sum_apply, ← hg.2] at hu
  exact hu

end Pulse

/-!
## Attainable increments (Paper V §§4,17)

A single doubling induction handles both the original preparation
theorem and relative preparation. We prove them in an incremental
form over arbitrary backgrounds, allowing simple addition and
composition (`Evolution.Kick`).
-/

open Pulse
open scoped ENNReal

/-- Fixed parameters for preparation. X indexes inverse viscosity,
Q the spectator parameters. -/
structure Assembly (k : ℕ) (X Q : Type) [TopologicalSpace X] where
  hk : 3 ≤ k
  c : C(X, ℝ)
  boundary : Set Q
  χ : Dyadic
  h : ℝ≥0∞
  hh : 2 < h

namespace Assembly

variable {k : ℕ} {X Q : Type} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace Q] [CompactSpace Q] (p : Assembly k X Q)

def coef : C(X × Q, ℝ) := ⟨_, p.c.continuous.comp continuous_fst⟩

/-- The allowable perturbations: independent of viscosity, solenoidal,
vanish on the boundary, and small cost. -/
def budget : Evolution.Budget C(X × Q, Vel k) where
  allowed δ := {v | ∃ a : C(Q, Vel k),
    a.comp ContinuousMap.snd = v ∧
    (∀ q, HartleySpace.leray (a q) = a q) ∧ (∀ q ∈ p.boundary, a q = 0) ∧
    ∀ q, p.χ.cost p.h (a q) < δ}
  zero_mem δ hδ := by
    refine ⟨0, rfl, by simp, by simp, fun q => ?_⟩
    rw [ContinuousMap.zero_apply, p.χ.cost_zero (ord3 p.hk) p.hh.le]
    exact hδ
  add_mem δ hδ := by
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    rintro _ ⟨a, rfl, ha, ha₀, ha'⟩ _ ⟨b, rfl, hb, hb₀, hb'⟩
    refine ⟨a + b, rfl, by simp [ha, hb],
      fun q hq => by simp [ha₀ q hq, hb₀ q hq], fun q => ?_⟩
    exact (p.χ.cost_subadd (ord3 p.hk) p.hh.le (a q) (b q)).trans_lt
      ((add_lt_add (ha' q) (hb' q)).trans_eq (add_halves _))

abbrev e := flow (ord3 p.hk) p.coef

/-- Closed additive monoid of cheaply producible increments. -/
abbrev cheap := p.e.cheap p.budget

/-! ## Distributing stress -/

omit [CompactSpace X] [CompactSpace Q] in
private theorem responses_smul (f : Frame) (d : C(X × Q, Amp k)) (a : ℝ) :
    responses f p.coef (a • d) = (a ^ 2) • responses f p.coef d := by
  apply ContinuousMap.ext; intro x
  change response _ _ (a • d x) = (a ^ 2) • response _ _ (d x)
  unfold response deposit
  rw [map_smul (times _), map_smul times, smul_apply, smul_smul a, ← sq,
    smul_comm _ (a ^ 2), map_smul _ (a ^ 2)]

/-- The cost of a single wave localizes with geometric decay away
from the carrier scale. -/
theorem wave_band (hk : 3 ≤ k) (χ : Dyadic) :
    ∃ B > 0, ∀ (f : Frame) (n : ℕ) (d : Amp k) (j : ℤ),
      χ.band (wave f (2 ^ n) d) j ≤ B * decay (j - n) * ‖d‖ := by
  obtain ⟨K, hK, C, hc, h⟩ := χ.envelope
  obtain ⟨L, hl, hw⟩ := Phase.wave_envelope hk
  refine ⟨C * K ^ 2 * L, by positivity, fun f n d j => ?_⟩
  rw [show (2 : ℝ) ^ n = dyadicScale n by simp [dyadicScale]]
  have hn : 1 ≤ dyadicScale n := one_le_zpow₀ (by norm_num) (by positivity)
  obtain ⟨M, hm, hi, hL, he⟩ := hw ⟨f, dyadicScale n, hn⟩ d
  have hd : 0 ≤ K ^ 2 * decay (j - n) := mul_nonneg (sq_nonneg _) (decay_pos _).le
  rw [← Finset.sum_singleton (f := χ.band _) j]
  refine (h (ord3 hk) _ _ M hm hi hd ?_).trans ?_
  · filter_upwards [he] with ξ he j' hj hr
    obtain rfl := Finset.mem_singleton.mp hj
    rw [← mul_assoc]
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (hm ξ))
    change min (dyadicScale n) _ ≤ _
    rcases le_total j' n with hj | hj
    · rw [decay_sub hj]
      refine (min_le_right ..).trans ?_
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (HartleySpace.angularFrequency_nn _) hr _) (dyadicScale_pos _).le).trans_eq
        (by ring)
    · rw [decay_sub_comm, decay_sub hj, mul_left_comm, mul_div_cancel₀ _ (dyadicScale_pos j').ne']
      exact (min_le_left ..).trans (le_mul_of_one_le_left (dyadicScale_pos _).le (one_le_pow₀ hK))
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hd) hc.le).trans_eq (by ring)

/-- A single stress from external waves. The amplitude must be
independent of viscosity. Distribute among high frequencies to
keep cost small. -/
theorem external_wave (f : Frame) (d : C(Q, Amp k)) (hd : ∀ q ∈ p.boundary, d q = 0) :
    responses f p.coef (d.comp ContinuousMap.snd) ∈ p.cheap := by
  intro δ hδ
  obtain ⟨K, hK, h⟩ := wave_band p.hk p.χ
  have hB : 0 < K * (‖d‖ + 1) := by positivity
  obtain ⟨m, w, hw, hs, cost⟩ := Lorentz.exists_weights p.hh (div_pos hδ (mul_pos hB mass_pos))
  rw [lt_div_iff₀' (mul_pos hB mass_pos)] at cost
  let D := d.comp (ContinuousMap.snd (α := X))
  have e : ∑ i, responses f p.coef (w i • D) = responses f p.coef D := by
    simp_rw [p.responses_smul, ← Finset.sum_smul, hs, one_smul]
  rw [← e]
  apply seeds_kick p.hk p.coef (fun _ => f) _
  filter_upwards [Evolution.high_strict m 0] with n hn
  refine ⟨∑ i, seeds f (w i • d) (n i), ?_, ?_, ?_, fun q => ?_⟩
  · exact ContinuousMap.ext fun x => by
      rw [ContinuousMap.comp_apply, ContinuousMap.sum_apply, ContinuousMap.sum_apply]; rfl
  · intro q
    rw [ContinuousMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => leray_wave f _ _
  · intro q hq
    simp [ContinuousMap.sum_apply, seeds, hd q hq]
  · rw [ContinuousMap.sum_apply]
    have hinj : Function.Injective (fun i => (n i : ℤ)) := fun _ _ e =>
      hn.1.injective (Int.ofNat_inj.mp e)
    refine (cost_decay hinj p.hh.le hB.le (p.χ.strong (ord3 p.hk) _) hw (fun j => ?_)).trans_lt cost
    refine (p.χ.band_sum (ord3 p.hk) ..).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (h f (n i) (w i • d q) j).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (hw.nonneg i), mul_comm (w i), ← mul_assoc, mul_right_comm K]
    have := hw.nonneg i; have := decay_pos (j - n i)
    gcongr
    exact (d.norm_coe_le_norm q).trans (lt_add_one _).le

/-! ## Generating powers -/

open ContinuousMap

/-- Ability to produce an increment with coefficient `a`, for arbitrary
solenoidal family `u` vanishing on the boundary. -/
def Generates (a : C(X × Q, ℝ)) : Prop :=
  ∀ u : C(Q, Vel k), (∀ q, Solenoidal (u q)) → (∀ q ∈ p.boundary, u q = 0) →
    a • u.comp snd ∈ p.cheap

private def frame (i : Fin 3) : Frame where
  n := unitVec (i + 1)
  e := unitVec i
  norm_n := norm_unitVec _
  norm_e := norm_unitVec _
  perp := by rw [← dot_eq_inner, dot_unitVec_left, unitVec_apply]; simp

/-- Signed products. To generate coefficient `c * a * b`, it suffices
to cheaply produce the response to any amplitude of the form
`a * f + b * g`. We can even require that both factors vanish on
the boundary. -/
theorem product (a b : C(X × Q, ℝ))
    (h : ∀ e, ∀ f g : C(Q, Amp k),
      (∀ q ∈ p.boundary, f q = 0) → (∀ q ∈ p.boundary, g q = 0) →
      responses e p.coef (a • f.comp snd + b • g.comp snd) ∈ p.cheap) :
    p.Generates (p.coef * (a * b)) := by
  intro u hu hz
  -- By closure, we only need to replace u by an approximation.
  let T : C(Q, Vel k) →+ C(X × Q, Vel k) :=
    AddMonoidHom.mk' (fun v => (p.coef * (a * b)) • v.comp snd)
      (fun v w => smul_add _ (v.comp snd) (w.comp snd))
  have hT : Continuous T :=
    continuous_of_continuous_uncurry _ (((p.coef * (a * b)).continuous.comp continuous_snd).smul
      (continuous_fst.eval (continuous_snd.comp continuous_snd)))
  have hc := (p.e.closed_cheap p.budget).preimage hT
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨L, hL, he⟩ := stress_approx (isCompact_range u.continuous)
    (forall_mem_range.mpr hu) hε
  let v i : C(Q, Vel k) := ⟨fun q => stress (unitVec i) (L i (u q)), by fun_prop⟩
  refine ⟨∑ i, v i, ?_, (dist_lt_iff hε).mpr fun q => by
    rw [ContinuousMap.sum_apply]
    exact he _ (mem_range_self q)⟩
  change T _ ∈ p.cheap
  rw [map_sum]
  refine p.cheap.sum_mem fun i _ => ?_
  -- Each stress factors and thus is a sum of three responses.
  obtain ⟨r, s, hr, hs, he⟩ := (hL i).factor
  let f := r.comp u
  let g := s.comp u
  have hf q (hq : q ∈ p.boundary) : f q = 0 := by simp [f, hz q hq, hr]
  have hg q (hq : q ∈ p.boundary) : g q = 0 := by simp [g, hz q hq, hs]
  have eq : T (v i) =
      responses (frame i) p.coef (a • f.comp snd + b • g.comp snd) +
      ∑ j ∈ Finset.univ.erase i, responses (frame j) p.coef (a • f.comp snd + b • (-g).comp snd) := by
    apply ContinuousMap.ext; intro x
    rw [ContinuousMap.add_apply, ContinuousMap.sum_apply]
    change (p.coef x * (a x * b x)) • stress _ (L i (u x.2)) = _
    rw [← he]
    exact (three_wave i _ _ _ _ _).symm
  rw [eq]
  exact p.cheap.add_mem (h _ f g hf hg)
    (p.cheap.sum_mem fun j _ => h _ f (-g) hf (fun q hq => by simp [hg q hq]))

/-- First power: external waves. -/
theorem base : p.Generates p.coef := by
  rw [show p.coef = p.coef * (1 * 1) by simp]
  refine p.product _ _ (fun e f g hf hg => ?_)
  rw [one_smul, one_smul]
  exact p.external_wave e (f + g) (fun q hq => by simp [hf q hq, hg q hq])

/-- Recursive step: generate the wave seeds themselves. -/
theorem step {a b} (ha : p.Generates a) (hb : p.Generates b) :
    p.Generates (p.coef * (a * b)) := by
  refine p.product _ _ (fun e f g hf hg => ?_)
  apply Evolution.cheap_of_kick
  apply seed_kick p.hk _ e _
  refine .of_forall fun n => ?_
  -- Split the wave linearly.
  let w (d : C(Q, Amp k)) := seeds e d n
  have hw (d) q : Solenoidal (w d q) := (HartleySpace.solenoidal_iff _).mpr (leray_wave ..)
  have zero (d : C(Q, Amp k)) (hd : ∀ q ∈ p.boundary, d q = 0) q (hq : q ∈ p.boundary) :
      w d q = 0 := by simp [w, seeds, hd q hq]
  have split : seeds (X := X × Q) e (a • f.comp snd + b • g.comp snd) n =
      a • (w f).comp snd + b • (w g).comp snd := by
    apply ContinuousMap.ext; intro x
    simp only [w, seeds, coe_mk, ContinuousMap.add_apply, smul_apply', comp_apply,
      map_add, map_smul]
  rw [split]
  exact p.cheap.add_mem (ha _ (hw f) (zero f hf)) (hb _ (hw g) (zero g hg))

/-- Through exponent 2d+1; of course then any odd polynomial of
this degree, by additivity. -/
def Through (d : ℕ) : Prop := ∀ n ≤ d, p.Generates (p.coef ^ (2 * n + 1))

/-- Doubling step (V Lemma 4.3 in incremental form). -/
theorem double {d : ℕ} (h : p.Through d) : p.Through (2 * d + 1) := by
  intro n hn
  rcases le_or_gt n d with le | gt
  · exact h _ le
  · let j := n - d - 1
    rw [show 2 * n + 1 = ((2 * d + 1) + (2 * j + 1)) + 1 by unfold j; omega, pow_succ', pow_add]
    exact p.step (h _ le_rfl) (h _ (by unfold j; omega))

theorem all_odd (d : ℕ) : p.Through d := by
  induction d with
  | zero =>
    intro n hn
    simpa [Nat.eq_zero_of_le_zero hn] using p.base
  | succ d ih =>
    exact fun n hn => p.double ih n (by omega)

/-- Thus by odd polynomial approximation, arbitrary targets are cheap. -/
theorem target (hc : ∀ x, 0 ≤ p.c x) (hi : Function.Injective p.c)
    (w : C(X × Q, Vel k)) (hw : ∀ x, Solenoidal (w x))
    (hz : ∀ x : X × Q, p.c x.1 = 0 ∨ x.2 ∈ p.boundary → w x = 0) :
    w ∈ p.cheap := by
  have : T2Space X := (p.c.continuous.isClosedEmbedding hi).isEmbedding.t2Space
  let T : C(X, C(Q, Vel k)) →+ C(X × Q, Vel k) := AddMonoidHom.mk' uncurry (fun _ _ => rfl)
  have h : IsClosed (p.cheap.comap T : Set C(X, C(Q, Vel k))) :=
    (p.e.closed_cheap p.budget).preimage continuous_uncurry
  change w.curry ∈ p.cheap.comap T
  refine closure_minimal ?_ h (odd_approximation (le_trans (by decide) p.hk) p.c hc hi
    p.boundary w.curry (fun _ _ => hw _) (fun x q => hz (x, q)) 0)
  apply AddSubmonoid.closure_le.mpr
  rintro _ ⟨n, v, hv, h₀, rfl⟩
  exact p.all_odd n n le_rfl v hv.solenoidal h₀

/-- From the monoid to actual attainment, imposing also compact support
and moments at the very end. -/
theorem realize (f w : C(X × Q, Vel k)) (hw : w ∈ p.cheap)
    (N : ℕ) {β T : ℝ} (hβ : 0 < β) (hT : 0 < T)
    {U : Set C(X × Q, Vel k)} (hU : IsOpen U) (hm : f + w ∈ U) :
    ∃ t < T, ∃ a : C(Q, Vel k), SmoothFamily a ∧ (∀ q ∈ p.boundary, a q = 0) ∧
      (∀ q, Launch N p.χ p.h β (a q)) ∧
      ∃ y ∈ U, p.e.step t (f + a.comp snd) y := by
  obtain ⟨_, ⟨a, rfl, ha, hz, ha'⟩, t, ht, y, hy, he⟩ :=
    hw _ (half_pos hβ) f hT hU hm
  have approx := mem_closure_goodFamily (ord3 p.hk) N a
    (fun q => (HartleySpace.solenoidal_iff _).mpr (ha q))
  have hc : IsOpen {a : C(Q, Vel k) | ∀ q, p.χ.cost p.h (a q) < β / 2} := by
    have : IsOpen {f : Vel k | p.χ.cost p.h f < β / 2} :=
      isOpen_lt (p.χ.continuous_cost (ord3 p.hk) p.hh.le) continuous_const
    simpa [range_subset_iff] using isOpen_setOfPred_range_subset (X := Q) this
  have cont : Continuous (fun b : C(Q, Vel k) => f + b.comp snd) :=
    continuous_const.add (continuous_precomp snd)
  have ho := hc.inter ((p.e.open_start t hU).preimage cont)
  obtain ⟨b, ⟨hb, hr⟩, hg, hzero⟩ := mem_closure_iff.mp approx _ ho ⟨ha', y, hy, he⟩
  change GoodFamily N b at hg
  exact ⟨t, ht, b, hg.toSmoothFamily, fun q hq => hzero q (hz q hq), fun q =>
    ⟨hg.solenoidal q, hg.moments q, hb q,
      (p.χ.besovLorentzQuasinorm_le_cost (ord3 p.hk) p.hh.le _).trans_lt (hb q)⟩, hr⟩

end Assembly

end OAI.MathematicalPhysics.NavierStokes.ViscosityControl
