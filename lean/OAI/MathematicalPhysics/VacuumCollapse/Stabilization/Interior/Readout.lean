module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.IVDetuneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.GraphRealize
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior.Tidal

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Interior readout

We read the final disk of interior stations, converting the uniform
power estimate and alignment to the statements of Decay, and including
the light ray graph.

Contents:

* Seam bound from a stabilized station
* Bounds on interior states
* Transfer to comoving states
* Readout (ReadAPI instance)
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped SmoothBranching.Ultra.UPar

section
open Stabilization.Branching

open Stabilization.Branching.Cal SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Ultra Filter
open scoped Topology

public class ReadAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] : Prop where
  disk {G : Network} {e : Env} (hc : e.circuit = G.circuit)
      {X : Type} [Zero X] [PseudoMetricSpace X]
      {s : Show e.θ} {t : X → Show e.θ} (h0 : t 0 = s)
      (sync : ∀ᶠ x in 𝓝 0, Headliner.Sync e s (t x))
      (lim : ∀ x : Hy X, Near (𝓝 0) x →
        s.Limit (t x).toTake ∧ s.Near (t x).toTake) :
    ∃ C, ∀ᶠ x in 𝓝 0,
      Decays e.θ s.rates (t x).P s.γ C (t x).setup (t x).u (t x).site.shell.sheet.radGraph ∧
      G.Realized (t x).P (Ha.met (t x).u) {z | rad (sp z) < 0.130}

end

/-! ## Seam bound -/

/-!
### Propagating decay to lower orders

Given

* high-order splitting with trivial past space
* a model part with the desired low-order decay
* smoothing difference,

obtain decay at low orders with the same loss as on the model. This is
used in the interior stabilization proof to pass from the high reference
band in the spectral bookkeeping to the exact orders around `s+2`.
-/

section
open Stabilization.Branching

open SmoothBranching.Green

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {p q : Gauge E} {A : Module.End ℝ E} {r K : ℝ}

theorem future_estimate
    (hp : p.Valid)
    (hs : Split p q A r K)
    (h : Past p A r = ⊥)
    {y : ℤ → E} {b : ℝ}
    (hy : ∀ n ≤ 0, y n = 0)
    (hd : full q r (defect A y) b)
    (n : ℕ) :
    p (y n) (K * b * weight r n) := by
  let x := green p A r (defect A y)
  have bx : full p r x (K * b) := hs.green_bound.2 hd
  have hom : defect A (x - y) = 0 :=
    (map_sub ..).trans (sub_eq_zero.mpr (hs.green_solves ⟨b, hd⟩))
  have e : (x - y) 0 ∈ Past p A r := by
    refine (mem_past hp).mpr ⟨_, ⟨K * b, bx.1, fun m hm => ?_⟩, hom, rfl⟩
    rw [Pi.sub_apply, hy m hm, sub_zero]
    exact full_at bx m
  rw [h, Submodule.mem_bot] at e
  have f := forward hom 0 n
  rw [e, map_zero, zero_add, Pi.sub_apply, sub_eq_zero] at f
  exact f ▸ full_at bx n

/-- Decay transfer. Here q,p are upper input/output gauges, a,b lower
input/output. -/
theorem lower_decay
    {H : Module.End ℝ E} {a b : Gauge E} {M D : ℝ}
    (ha : a.Valid) (hb : b.Valid) (hq : q.Valid) (hp : p.Valid)
    (hs : Split p q A r K)
    (h : Past p A r = ⊥)
    (model : Decay a b H r M)
    (diff : (b.op q) (A - H : Module.End ℝ E) D)
    (lo : ∀ x c, p x c → b x c) :
    Decay a b A r (K * (D * M * weight r (-1)) + M) := by
  have hK := hs.green_bound.1
  have hD := diff.1
  have hM := model.nonneg
  intro n
  constructor
  · exact mul_nonneg (add_nonneg (mul_nonneg hK
      (mul_nonneg (mul_nonneg hD hM) (w_nn ..))) hM) (w_nn ..)
  intro v c hv
  let y (i : ℤ) := (A ^ i.toNat) v - (H ^ i.toNat) v
  have hy (i) (hi : i ≤ 0) : y i = 0 := by
    simp [y, Int.toNat_of_nonpos hi]
  -- Defect is just difference operator applied to the model orbit.
  have hd : full q r (defect A y) (D * M * c * weight r (-1)) := by
    have nn := mul_nonneg (mul_nonneg (mul_nonneg hD hM) (ha.nonneg hv)) (w_nn r (-1))
    refine ⟨nn, fun i _ => ?_⟩
    rw [defect_apply]
    by_cases hi : i ≤ 0
    · rw [hy i hi, hy _ (by omega), map_zero, sub_zero]
      exact hq.mono hq.zero (mul_nonneg nn (w_nn ..))
    dsimp only [y]
    rw [show i.toNat = (i - 1).toNat + 1 by omega, pow_succ', pow_succ',
      Module.End.mul_apply, Module.End.mul_apply, map_sub, sub_sub_sub_cancel_left]
    refine hq.mono (diff.2 ((model (i - 1).toNat).2 hv)) ?_
    apply ge_of_eq
    rw [mul_assoc _ (weight r (-1)), ← w_add,
      show -1 + i = ((i - 1).toNat : ℤ) by omega]
    ring
  have e := hb.add (lo _ _ (future_estimate hp hs h hy hd n)) ((model n).2 hv)
  dsimp only [y] at e
  rw [Int.toNat_natCast, sub_add_cancel] at e
  convert e using 1
  ring

end

/-! ### Application to the seam problem -/

section
open Stabilization.Branching

open SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Ultra SmoothBranching.Green

/-- Working input/output levels in the decay estimate. -/
@[upar_def] def high (θ : Turf) : ℝ := θ.S + 2
@[upar_def] def low (θ : Turf) : ℝ := high θ - 0.01

/-- The estimate on Eulerian remainder states. -/
def SeamDecay [Tracks] {θ : Turf} (τ : Take θ) (N : ℝ) : Prop :=
  Decay (stGauge θ (high θ)) (stGauge θ (low θ)) τ.A (-τ.γ * τ.P) N

variable [Tracks] {θ : Turf} {τ : Take θ}

variable [StateAPI]

theorem of_split (v : τ.Ready) (hs : τ.Stable)
    {M R K : ℝ} {H : Module.End ℝ (State θ)}
    (hsplit : Split (stGauge θ θ.floor) (stGauge θ θ.readLevel) τ.A (-τ.γ * τ.P) K)
    (hi : τ.Ice θ.roof H M) (hR : M ≤ R) :
    SeamDecay τ (K * (R * R * weight (-τ.γ * τ.P) (-1)) + R) := by
  have d : Decay (stGauge θ (high θ)) (stGauge θ (low θ)) H (θ.frost * τ.P) M :=
    hi.decay_relax (θ.S + 2) (by upar at v.valid.tower)
  have fr := mul_le_mul_of_nonneg_right v.frost_gamma.le v.pos.le
  have d' : Decay (stGauge θ (high θ)) (stGauge θ (low θ)) H (-τ.γ * τ.P) M :=
    fun n => (st_valid.op st_valid).mono (d n)
      (mul_le_mul_of_nonneg_left (w_future fr (by omega)) d.nonneg)
  have diff : (stGauge θ (low θ)).op (stGauge θ θ.readLevel)
      (τ.A - H : Module.End ℝ (State θ)) M :=
    ⟨d.nonneg, fun _ _ hx => st_down
      (hi.smooth.2 (st_down hx (by upar at v.valid.tower))) v.readLevel.2⟩
  have out := lower_decay st_valid st_valid st_valid st_valid hsplit hs d' diff
    (fun _ _ hx => st_down hx (by unfold Turf.floor; upar at v.valid.tower))
  intro n
  refine (st_valid.op st_valid).mono (out n) (mul_le_mul_of_nonneg_right ?_ (w_nn ..))
  apply add_le_add _ hR
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_self_le_mul_self d.nonneg hR) (w_nn ..))
    hsplit.green_bound.1

theorem seam_decay [Cold] [Dichotomy] {σ : Hy (Take θ)}
    (hs : τ.Stable) (l : τ.Limit σ) (hγ : Ev (σ.γ = τ.γ)) :
    ∃ N, Ev (SeamDecay σ N) := by
  have hr : -σ.γ - -τ.γ ≺₀ 1 := by simpa [sub_eq_add_neg, add_comm] using Little.zero.sub l.gamma
  obtain ⟨K, hK⟩ := (l.split l.ready.frost_gamma (gap_of_zero hs) hr).bound
  obtain ⟨H, M, hM, hi⟩ := l.priced.ice
  obtain ⟨R, hR⟩ := bound_one_iff.mp (Budget.bound_base.mp hM)
  refine ⟨K * (R * R * weight (-τ.γ * τ.P) (-1)) + R, ?_⟩
  filter_upwards [l.priced.period, l.priced.venue, l.stable hs, hK, hi, hR, hγ]
    with i ep v z s a b eg
  rw [← ep, ← eg]
  exact of_split v z s a ((le_abs_self _).trans b)

end

/-!
## Bounds on interior states

Arithmetic, comparison with canonical representatives.
-/

section
open Stabilization.Branching

open SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Cusp Stabilization.Branching.Cusp SmoothBranching.EAlg Stabilization.Branching.EAlg
open Set
open scoped SmoothBranching.FastInstances Stabilization.Branching.Cusp.Fast

variable {θ : Turf} {x y z : State θ} {j k A B : ℝ}

namespace Bound

theorem of_same (hx : Bound j x A) (h : Same y x) : Bound j y A :=
  let ⟨z, g, b⟩ := hx
  ⟨z, h.trans g, b⟩

theorem nonneg (hx : Bound j x A) : 0 ≤ A :=
  let ⟨_, _, _, h⟩ := hx
  (norm_nonneg _).trans h

theorem mono (hx : Bound j x A) (h : A ≤ B) : Bound j x B :=
  let ⟨y, g, b, c⟩ := hx
  ⟨y, g, Phase.gauge_valid.mono b h, c.trans h⟩

theorem down (hx : Bound j x A) (h : k ≤ j) : Bound k x A :=
  let ⟨y, g, b, c⟩ := hx
  ⟨y, g, Phase.gauge_of_le b h, c⟩

theorem add (hx : Bound j x A) (hy : Bound j y B) : Bound j (x + y) (A + B) :=
  let ⟨u, g, b, c⟩ := hx
  let ⟨v, g', b', c'⟩ := hy
  ⟨u + v, g.add g', Phase.gauge_valid.add b b',
    (norm_add_le _ _).trans (add_le_add c c')⟩

theorem neg (hx : Bound j x A) : Bound j (-x) A :=
  let ⟨y, g, b, c⟩ := hx
  ⟨-y, g.neg, Phase.gauge_valid.neg b, (norm_neg y.slots).trans_le c⟩

theorem sub (hx : Bound j x A) (hy : Bound j y B) : Bound j (x - y) (A + B) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem of_st [Engine] [Tracks] [LawAPI] (h : stGauge θ j x A) :
    Bound j x A :=
  let ⟨h₁, h₂⟩ := LawAPI.st_iff.mp h
  ⟨x, Same.refl x, h₁.2, h₂⟩

end Bound

/-- Cost for changing from arbitrary to canonical extension. -/
def Extension (θ : Turf) [Tracks] (j K : ℝ) : Prop :=
  ∀ ⦃x : State θ⦄ ⦃M : ℝ⦄, Bound j x M →
    ∃ y, Same y x ∧ stGauge θ j y (K * M)

theorem extend [Engine] [Tracks] [LawAPI] [Ha.PanelAPI] [Ha.StateAPI]
    (θ : Turf) (hj : 20 ≤ j) : ∃ K, Extension θ j K := by
  obtain ⟨C, -, g⟩ := Ha.StateAPI.cut_bound (Fin 10) Ha.shopI.st j
  refine ⟨max C 1, ?_⟩
  rintro x M ⟨y, hy, p, s⟩
  have hM := (norm_nonneg _).trans s
  have b₁ := (Phase.gauge_of_le p (le_trans (by norm_num : (5 : ℝ) ≤ 20) hj)).1
  have b₂ := (Phase.gauge_of_le p (le_trans (by norm_num : (6 : ℝ) ≤ 20) hj)).2
  norm_num at b₂
  refine ⟨State.mk (Ha.shopI.cutPair y.pair) y.slots, Same.trans ?_ hy.symm, ?_⟩
  · exact ⟨(Ha.PanelAPI.projectsI.agree ⟨M, b₁⟩).mono chamber_sub,
      (Ha.PanelAPI.projectsI.agree ⟨M, b₂⟩).mono chamber_sub, rfl⟩
  have h := g Ha.PanelAPI.goodI rfl ⟨_, Phase.gauge_of_le p hj⟩ p
  exact LawAPI.st_iff.mpr
    ⟨⟨⟨⟨Ha.PanelAPI.projectsI.idem ⟨M, b₁⟩, fun _ a => a.elim⟩,
         ⟨Ha.PanelAPI.projectsI.idem ⟨M, b₂⟩, fun _ a => a.elim⟩⟩,
       Phase.gauge_valid.mono h (mul_le_mul_of_nonneg_right (le_max_left ..) hM)⟩,
     s.trans (le_mul_of_one_le_left hM (le_max_right ..))⟩

theorem atZero (τ : Take θ) : τ.Start true 0 := fun _ => ⟨0, by simp⟩

theorem stage (τ : Take θ) (T : ℝ) : τ.StageOn true (Icc 0 T) :=
  fun _ => .inr ⟨0, T, rfl, atZero _⟩

end

/-!
## Transferring the seam estimate to comoving states

Main result: `uniform_decay`, a uniform power estimate in the comoving
variables along limits in the sense of the seam theory. This file takes
the finite-slab dictionary of `Bridge` as input. That dictionary is
proved separately.
-/

section
open Stabilization.Branching

open Set Filter SmoothBranching.Cusp Stabilization.Branching.Cusp SmoothBranching.Stab Stabilization.Branching.Stab SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances Stabilization.Branching.Cusp.Fast

variable {θ : Turf} {τ : Take θ} {T t U : ℝ} {s : Song θ}

/-! ### Finite-slab estimates -/

/-- Orders within our transfer band. -/
structure Band (θ : Turf) (j : ℝ) : Prop where
  level : θ.Level θ.roof j
  top : j ≤ θ.S + (5 : ℝ)
  bot : 20 ≤ j

section Slab

variable [Engine] [Tracks]

/-- Costs for transfer on a slab: correction, desk, extension. -/
structure Costs (τ : Take θ) (j T c d k : ℝ) : Prop where
  band : Band θ j
  active : Active τ
  ready : τ.Ready
  pos : 0 < T
  correction : Corrects τ c
  desk : τ.Desk true 0 T j 1 d
  extension : Extension θ j k

def outCost (c d : ℝ) := (1 + c) * d
def inCost (c d k : ℝ) := k * (1 + c * d * k * (1 + c * d * k))

variable {j c d k M : ℝ} {x : State θ}

namespace Costs

variable (p : Costs τ j T c d k)
include p

theorem start : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr p.pos.le

theorem start_ivp (h : T ≤ U) (hx : Bound j x M) :
    ∃ s, Free τ U s ∧ Same (τ.slice 0 s) x ∧ stGauge θ j (τ.slice 0 s) (k * M) := by
  obtain ⟨y, hy, b⟩ := p.extension hx
  obtain ⟨s, f, g, e⟩ := p.ready.ivp (p.pos.trans_le h) (atZero _) p.band.level zero_lt_one
    ⟨_, Take.vol_valid.zero⟩ ⟨_, b⟩
  exact ⟨s, ⟨f, g⟩, e ▸ hy, e ▸ b⟩

variable [LawAPI]

theorem estimates (hs : Free τ T s)
    (hi : stGauge θ j (τ.slice 0 s) M) :
    Body.volume θ (Icc 0 T) s.body (d * M) ∧
    ∀ t ∈ Icc 0 T, stGauge θ j (τ.slice t s) (d * M) :=
  p.desk.bound hs.flow (by
    rw [hs.drive]
    exact Take.vol_valid.mono Take.vol_valid.zero (Bound.of_st hi).nonneg) hi

theorem adjustment (hs : Free τ T s)
    (hi : stGauge θ j (τ.slice 0 s) M) (ht : t ∈ Icc 0 T) :
    Bound j (adjust τ t s) (c * (d * M)) :=
  (p.correction p.pos hs (p.estimates hs hi).1 ht).down p.band.top

theorem end_bound (hs : Free τ T s)
    (hi : stGauge θ j (τ.slice 0 s) M) (ht : t ∈ Icc 0 T) :
    Bound j (moving τ t s) (outCost c d * M) := by
  rw [outCost, mul_assoc, add_mul, one_mul]
  exact (Bound.of_st ((p.estimates hs hi).2 _ ht)).add (p.adjustment hs hi ht)

variable [BridgeAPI]

/-- Invert the change of state at the start by three applications of the
finite-slab Eulerian IVP, getting slots right first, then displacement,
then the whole state. The last solve can go longer than T: we
only use T to price the input state. -/
theorem solve (h : T ≤ U) (hx : Bound j x M) :
    ∃ s, Free τ U s ∧ Same (moving τ 0 s) x ∧ stGauge θ j (τ.slice 0 s) (inCost c d k * M) := by
  obtain ⟨s, hs, es, bs⟩ := p.start_ivp le_rfl hx
  obtain ⟨r, hr, er, br⟩ := p.start_ivp le_rfl (hx.sub (p.adjustment hs bs p.start))
  obtain ⟨q, hq, eq, bq⟩ := p.start_ivp h (hx.sub (p.adjustment hr br p.start))
  refine ⟨q, hq, ?_, ?_⟩
  · have s0 := es.slots
    have r0 := er.slots
    have q0 := eq.slots
    rw [LawAPI.slice_slots] at s0
    rw [LawAPI.slice_slots, map_sub, no_slots, sub_zero] at r0 q0
    have e : adjust τ 0 q = adjust τ 0 r := by
      have short : Free τ T q := ⟨p.ready.restrict hq.flow
        (Icc_subset_Icc_right h) (stage _ _) (stage _ _), hq.drive⟩
      apply BridgeAPI.triangular p.active p.pos short hr p.start (q0.trans r0.symm)
      refine eq.displacement.trans (EqOn.trans ?_ er.displacement.symm)
      rw [map_sub, map_sub, Prod.fst_sub, Prod.fst_sub, displacement τ (s0.trans r0.symm)]
      exact fun {_} _ => rfl
    rw [moving, e]
    exact sub_add_cancel x _ ▸ eq.add (Same.refl _)
  · convert bq using 1
    unfold inCost
    ring

theorem ivp (hx : Bound j x M) :
    ∃ v, (program τ).Linearized v (Icc 0 T) ∧ Same ((program τ).dstate v 0) x := by
  obtain ⟨s, hs, es, _⟩ := p.solve le_rfl hx
  obtain ⟨hv, g⟩ := BridgeAPI.decode p.active p.pos hs
  exact ⟨_, hv, (g _ p.start).trans es⟩

theorem lift (h : T ≤ U) {v : Body θ} (hv : (program τ).Linearized v (Icc 0 U))
    (hi : Bound j ((program τ).dstate v 0) M) (ht : t ∈ Icc 0 U) :
    ∃ s, Free τ U s ∧ stGauge θ j (τ.slice 0 s) (inCost c d k * M) ∧
      Same ((program τ).dstate v t) (moving τ t s) := by
  obtain ⟨s, hs, es, bs⟩ := p.solve h hi
  have hU := p.pos.trans_le h
  obtain ⟨g, e⟩ := BridgeAPI.decode p.active hU hs
  have base := (e _ (left_mem_Icc.mpr hU.le)).trans es
  exact ⟨s, hs, bs, (BridgeAPI.unique p.active hU hv g base.symm ht).1.trans (e _ ht)⟩

theorem finite
    {v : Body θ} (hv : (program τ).Linearized v (Icc 0 T))
    (hi : Bound j ((program τ).dstate v 0) M) (ht : t ∈ Icc 0 T) :
    Bound j ((program τ).dstate v t) (outCost c d * inCost c d k * M) := by
  obtain ⟨s, hs, b, g⟩ := p.lift le_rfl hv hi ht
  rw [mul_assoc]
  exact (p.end_bound hs b ht).of_same g

end Costs

end Slab

/-! ### Bands and costs -/

section

theorem high_band (h : θ.Valid) : Band θ (high θ) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> upar at h.tower

theorem low_band (h : θ.Valid) : Band θ (low θ) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> upar at h.tower

variable [Engine]

theorem levels (h : Active τ) :
    high θ ≤ τ.rates.s + 3 ∧ τ.rates.s + 2 ≤ low θ := by
  have e : |τ.rates.s - θ.Splan| < 0.01 := h.play.reg.bright.near
  rw [abs_lt, Turf.Splan] at e
  unfold low high
  constructor <;> linarith only [e.1, e.2]

theorem data_band (h : Active τ) {j} (hj : j ∈ Icc (τ.rates.s + 3) (τ.rates.s + 4)) :
    Band θ j := by
  obtain ⟨lo, hi⟩ := levels h
  have down := lo.trans hj.1
  have x := high_band h.play.valid
  have top : j ≤ θ.S + (5 : ℝ) := by unfold low high at hi; linarith only [hj.2, hi]
  exact ⟨⟨x.level.1.trans down, top.trans (by upar at h.play.valid.tower)⟩, top, x.bot.trans down⟩

variable [Tracks] {j c : ℝ}

omit [Engine] in
theorem desk_mono [StateAPI] {d d' : ℝ} (u : τ.Desk true 0 T j 1 d) (h : d ≤ d') :
    τ.Desk true 0 T j 1 d' :=
  ⟨u.nonneg.trans h, fun hs hd hx =>
    let ⟨b, g⟩ := u.bound hs hd hx
    let h' := mul_le_mul_of_nonneg_right h (st_valid.nonneg hx)
    ⟨Body.volume_valid.mono b h', fun _ ht => st_valid.mono (g _ ht) h'⟩⟩

section Prices
variable [LawAPI] [Ha.PanelAPI] [Ha.StateAPI]

theorem data_costs (ha : Active τ) (v : τ.Ready) (h : Corrects τ c) (hT : 0 < T)
    (hj : j ∈ Icc (τ.rates.s + 3) (τ.rates.s + 4)) :
    ∃ d k, Costs τ j T c d k := by
  have b := data_band ha hj
  obtain ⟨d, g⟩ := v.desk hT (atZero _) b.level zero_lt_one
  obtain ⟨k, e⟩ := extend θ b.bot
  exact ⟨_, _, b, ha, v, hT, h, g, e⟩

theorem uniform_costs [StateAPI] {σ : Hy (Take θ)}
    (l : τ.Limit σ) (ha : Ev (Active σ)) (h : Ev (Corrects σ c)) (b : Band θ j) :
    ∃ d k : ℝ, Ev (Costs σ j σ.P c d k) := by
  have z : Ev (σ.Start true 0) := Eventually.of_forall fun _ => atZero _
  obtain ⟨D, hD, g⟩ := l.priced.desk l.ready.pos z b.level zero_lt_one
  obtain ⟨d, hd⟩ := bound_one_iff.mp (Budget.bound_base.mp hD)
  obtain ⟨k, e⟩ := extend θ b.bot
  refine ⟨d, k, ?_⟩
  filter_upwards [ha, h, l.priced.period, l.priced.venue, g, hd] with i a r hp v g' h'
  rw [hp]
  exact ⟨b, a, v, l.ready.pos, r, desk_mono g' ((le_abs_self _).trans h'), e⟩

end Prices

end

/-! ### Estimates for arbitrarily many periods -/

def price (P γ outC inC N : ℝ) :=
  max 1 (outC * (N * inC) * Real.exp (γ * P))

theorem price_pos {P γ outC inC N C : ℝ}
    (hc : price P γ outC inC N ≤ C) : 0 < C :=
  zero_lt_one.trans_le ((le_max_left ..).trans hc)

theorem price_step {P γ outC inC N C M : ℝ}
    (hc : price P γ outC inC N ≤ C) (hM : 0 ≤ M) (n : ℕ) :
    outC * (N * Green.weight (-γ * P) n * (inC * M)) ≤
      C * Real.exp (-γ * ((n + 1 : ℝ) * P)) * M := by
  have e : Green.weight (-γ * P) n =
      Real.exp (γ * P) * Real.exp (-γ * ((n + 1 : ℝ) * P)) := by
    rw [Green.weight, ← Real.exp_add, Int.cast_natCast]; congr 1; ring
  have h := (le_max_right ..).trans hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le) hM)
  rw [e]
  exact ge_of_eq (by ring)

variable [Engine] [Tracks] {c : ℝ}
variable [BridgeAPI]

theorem last (ha : Active τ) (hs : Free τ T s)
    {n : ℕ} (hn : (n + 1 : ℝ) * τ.P ≤ T) :
    ∃ r, Free τ τ.P r ∧ τ.slice 0 r = τ.slice (n * τ.P) s ∧
      τ.slice τ.P r = τ.slice ((n + 1 : ℝ) * τ.P) s ∧
      moving τ τ.P r = moving τ ((n + 1 : ℝ) * τ.P) s := by
  rw [add_mul, one_mul] at hn ⊢
  obtain ⟨r, hr, g⟩ := BridgeAPI.restart ha hs n hn
  have z := g _ (left_mem_Icc.mpr ha.play.pos.le)
  rw [zero_add] at z
  rw [add_comm _ τ.P]
  exact ⟨r, hr, z.1, g _ (right_mem_Icc.mpr ha.play.pos.le)⟩

variable [StateAPI]

theorem iterate (ha : Active τ) (v : τ.Ready) (hs : Free τ T s)
    {n : ℕ} (hn : n * τ.P ≤ T) :
    τ.slice (n * τ.P) s = (τ.A ^ n) (τ.slice 0 s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hn ⊢
    obtain ⟨r, hr, e, z, _⟩ := last ha hs hn
    rw [← z, v.step hr.flow, e, hr.drive, map_zero, add_zero,
        ih (by linarith only [hn, v.pos]), pow_succ', Module.End.mul_apply]

variable [LawAPI] {dh dl kh kl N C : ℝ}

/-- Use the seam power estimate between the beginning of the first
and beginning of the last period. -/
theorem moving_decay (ph : Costs τ (high θ) τ.P c dh kh) (pl : Costs τ (low θ) τ.P c dl kl)
    (d : SeamDecay τ N) (hc : price τ.P τ.γ (outCost c dl) (inCost c dh kh) N ≤ C)
    {v : Body θ} (hv : (program τ).Linearized v (Icc 0 T))
    {M : ℝ} (hi : Bound (high θ) ((program τ).dstate v 0) M)
    (n : ℕ) (hn : n * τ.P ≤ T) :
    Bound (low θ) ((program τ).dstate v (n * τ.P)) (C * Real.exp (-τ.γ * (n * τ.P)) * M) := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one]
    exact (hi.down (sub_le_self _ (by norm_num))).mono
      (le_mul_of_one_le_left hi.nonneg ((le_max_left ..).trans hc))
  | succ n =>
    rw [Nat.cast_succ] at hn ⊢
    have hP := (le_mul_of_one_le_left ph.pos.le
      (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans hn
    obtain ⟨s, hs, b, g⟩ := ph.lift hP hv hi
      ⟨mul_nonneg (by positivity) ph.pos.le, hn⟩
    obtain ⟨r, hr, e, _, z⟩ := last ph.active hs hn
    rw [iterate ph.active ph.ready hs (by linarith only [hn, ph.pos])] at e
    have endcost := (d n).2 b
    rw [← e] at endcost
    rw [← z] at g
    exact ((pl.end_bound hr endcost (right_mem_Icc.mpr ph.pos.le)).mono
      (price_step hc hi.nonneg n)).of_same g

variable [Ha.PanelAPI] [Ha.StateAPI]

theorem evolution (ph : Costs τ (high θ) τ.P c dh kh) (pl : Costs τ (low θ) τ.P c dl kl)
    (d : SeamDecay τ N) (hc : price τ.P τ.γ (outCost c dl) (inCost c dh kh) N ≤ C) :
    (program τ).Evolution τ.γ C where
  ivp h _ _ hx := by
    obtain ⟨_, _, p⟩ := data_costs ph.active ph.ready ph.correction h
      (left_mem_Icc.mpr (by linarith))
    exact p.ivp hx
  unique h _ _ hv hw hi _ ht := BridgeAPI.unique ph.active h hv hw hi ht
  bounded h _ hj := by
    obtain ⟨_, _, p⟩ := data_costs ph.active ph.ready ph.correction h hj
    exact ⟨_, fun _ hv _ hi _ ht => p.finite hv hi ht⟩
  decay _ _ hv _ hi n hn := by
    obtain ⟨lo, hi'⟩ := levels ph.active
    exact (moving_decay ph pl d hc hv (hi.down lo) n hn).down hi'

open SmoothBranching.Green

/-- Uniform transfer of interior stabilization along limits. -/
theorem uniform_decay [Cold] [Dichotomy] {σ : Hy (Take θ)}
    (ha : Active τ) (hs : τ.Stable) (l : τ.Limit σ) (hn : τ.Near σ)
    (hact : Ev (Active σ)) (hγ : Ev (σ.γ = τ.γ)) :
    ∃ C₀ : ℝ, Ev (∀ C ≥ C₀, 0 < σ.γ ∧ 0 < C ∧
      (program σ).Frames C ∧ (program σ).Evolution σ.γ C) := by
  obtain ⟨c, B, h⟩ := BridgeAPI.uniform ha hn hact
  obtain ⟨dh, kh, ph⟩ := uniform_costs l hact (h.mono fun h => h.1) (high_band ha.play.valid)
  obtain ⟨dl, kl, pl⟩ := uniform_costs l hact (h.mono fun h => h.1) (low_band ha.play.valid)
  obtain ⟨N, d⟩ := seam_decay hs l hγ
  refine ⟨max B (price τ.P τ.γ (outCost c dl) (inCost c dh kh) N), ?_⟩
  filter_upwards [ph, pl, d, l.priced.period, hγ, h] with i v w g e a f
  rw [← e, ← a]
  intro C hc
  obtain ⟨hb, hc⟩ := max_le_iff.mp hc
  exact ⟨v.ready.gamma, price_pos hc, f.2 _ hb, evolution v w g hc⟩

end

/-! ## Readout -/

open Stabilization.Branching

open Filter SmoothBranching.Ultra SmoothBranching.Stab Stabilization.Branching.Stab Stabilization.Branching.Cal
open scoped Topology SmoothBranching.FastInstances

/-! ### Marked rays and the network -/

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] {e : Env}
  {s : Show e.θ}

theorem active (h : Headliner e s) : Active s.toTake :=
  ⟨h.golden.on, h.deck.cues.k⟩

theorem realized [HeaderFace] [Hb.EndAPI] [Hb.DAGAPI]
    (h : Headliner e s) {G : Network} (hc : e.circuit = G.circuit) :
    G.Realized s.P (Ha.met s.u) {z | rad (sp z) < 0.130} := by
  have geo := h.marks.geo
  rw [hc] at geo
  rw [h.period]
  refine G.realized_of_marked geo
    (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const) ?_ ?_
  · intro z hz
    change rad (sp z) < 0.130 at hz
    refine ⟨1, zero_lt_one, ?_⟩
    rw [one_smul]
    exact (h.mantle.i z (hz.le.trans (by norm_num))).symm
  · intro z hz
    have band := (HeaderFace.front h.header).band (RadGraph.base z).1 (RadGraph.base z).2
    exact (sub_neg.mp hz).trans (band.2.trans (by norm_num))

variable [HeaderFace]

theorem source (h : Headliner e s) :
    (program s.toTake).Source s.site.shell.sheet.radGraph := by
  have b := h.header
  have a := h.deck.duet.story
  refine ⟨s.site.i, fun z hz => h.mantle.i z (chamber_sub hz), s.site.shell.sheet, s.site.shell.src,
    s.site.shell.sink, s.site.shell.k, rfl, ?_, ?_, ?_, a.seam⟩
  · change Geometry.Sheet.Pole _ _ s.P _ _ _ s.rates.κ s.rates.b _
    rw [a.period, a.rates, HeaderFace.rates_κ b]
    exact HeaderFace.pole b
  · change Function.Periodic _ s.P
    rw [a.period]
    exact HeaderFace.periodic_src b
  · change Function.Periodic _ s.P
    rw [a.period]
    exact HeaderFace.periodic_sink b

variable [CurvatureAPI] [Frame.ReadingAPI] [SecondAPI]

/-! ### Passage to a disk -/

variable [BridgeAPI] [StateAPI] [LawAPI] [Ha.PanelAPI] [Ha.StateAPI]
  [Green.Cold] [Green.Dichotomy]

public theorem readAPI [Hb.EndAPI] [Hb.DAGAPI] : ReadAPI where
  disk {G} {e} hc {X} _ _ {s} {t} h0 sync lim := by
    have hs := sync.self_of_nhds.headliner
    rw [h0] at hs
    -- Uniform decay cost along any approach to disk center.
    suffices ∀ᶠ z : ℝ × X in atTop ×ˢ 𝓝 0,
        Decays e.θ s.rates (t z.2).P s.γ z.1 (t z.2).setup (t z.2).u
          (t z.2).site.shell.sheet.radGraph ∧
        G.Realized (t z.2).P (Ha.met (t z.2).u) {z | rad (sp z) < 0.130}
      from this.curry.exists
    apply eventually_iff_near.mpr
    intro z hz
    have hx := hz.map tendsto_snd
    have ht := hx.ev sync
    obtain ⟨l, n⟩ := lim _ hx
    obtain ⟨C, hC⟩ := uniform_decay (active hs) hs.stable l n
      (ht.mono fun hi => active hi.headliner)
      (ht.mono fun hi => by unfold Take.γ; rw [hi.rates])
    filter_upwards [ht, hC, (hz.map tendsto_fst).ev (eventually_ge_atTop C)] with i hi h hle
    have a := hi.headliner
    refine ⟨?_, realized a hc⟩
    unfold Take.γ
    rw [← hi.rates]
    obtain ⟨pos, pos', evo⟩ := h _ hle
    have data := BridgeAPI.data (active a) a.built
    exact ⟨pos, pos', _, rfl, rfl, rfl, rfl, source a, data, data.marked, evo⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Interior.readAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior
