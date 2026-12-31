module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TubeLemmas
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Dependence
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Local

/-!
# Preparing families by arbitrarily short evolutions

* `Evolution.Kick`: abstract attainability.
* `flow`: diffusion-time evolution on families.
* `wait`: a short additional wait allows the use of a weaker norm.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace ViscosityControl

open Set Filter
open scoped FastNormed FastVector FastLp FastSob Topology

/-!
## Attainability

An abstract version of the induction with separated frequencies from Paper V,
§§3–4. Later a state is a continuous family of velocities, parametrized by inverse
viscosity and auxiliary parameters. An admissible motion runs *every* member of
the family for the same positive diffusion time.

The main predicate is a little stronger than attainability of a target. We ask to
produce an **increment**: starting from any background state plus a perturbation
in a specified class, we can reach arbitrarily close to the background plus the
desired increment. This stronger notion has a simple composition law. It neatly
isolates the order of choices and will ensure there really is only one initial
velocity (independent of viscosity) in the final assertion.
-/

/-- Just the properties of regular evolution that we need in the induction. -/
structure Evolution (E : Type*) [TopologicalSpace E] where
  /-- State `y` can be reached from `x` in positive time `t`. -/
  step : ℝ → E → E → Prop
  trans : ∀ {t s x y z}, step t x y → step s y z → step (t + s) x z
  open_start : ∀ t {U}, IsOpen U → IsOpen {x | ∃ y ∈ U, step t x y}
  start : ∀ x {T : ℝ}, 0 < T → ∀ {U}, IsOpen U → x ∈ U → ∃ t < T, ∃ y ∈ U, step t x y

namespace Evolution

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] (e : Evolution E)

/-- Produce increment `g` using perturbations in `P`, arbitrarily fast. -/
def Kick (P : Set E) (g : E) : Prop :=
  ∀ x {T : ℝ}, 0 < T → ∀ {U}, IsOpen U → x + g ∈ U →
  ∃ p ∈ P, ∃ t < T, ∃ y ∈ U, e.step t (x + p) y

variable {e} {P Q R : Set E} {g h : E}

theorem kick_of_mem (hg : g ∈ P) : e.Kick P g :=
  fun x _ hT _ hU hm => ⟨g, hg, e.start (x + g) hT hU hm⟩

theorem closed_kick [ContinuousAdd E] : IsClosed {g | e.Kick P g} := by
  rw [← closure_subset_iff_isClosed]
  intro g hg x T hT U hU hm
  have ho : IsOpen ((x + ·) ⁻¹' U) := hU.preimage (by fun_prop)
  obtain ⟨g', hm', hg'⟩ := mem_closure_iff.mp hg _ ho hm
  exact hg' x hT hU hm'

/-- The basic gluing step. Choose the last motion (for `g`) first, with
background `x + h`. Then it suffices to reach close enough to its initial
state via another motion. Both motions follow the very same dynamics;
continuity at one fixed positive time is all that is needed. -/
theorem Kick.extend (hg : e.Kick P g) (hn : ∀ p ∈ P, e.Kick R (p + h)) : e.Kick R (g + h) := by
  intro x T hT U hU hm
  rw [add_comm g h, ← add_assoc] at hm
  obtain ⟨p, hp, t, ht, y, hy, hs⟩ := hg (x + h) (half_pos hT) hU hm
  rw [add_assoc, add_comm h p] at hs
  obtain ⟨r, hr, s, hs, z, ⟨w, hw, he⟩, he'⟩ :=
    hn p hp x (half_pos hT) (e.open_start t hU) ⟨y, hy, hs⟩
  exact ⟨r, hr, s + t, (add_lt_add hs ht).trans_eq (add_halves _), w, hw, e.trans he' he⟩

theorem Kick.bind (hg : e.Kick P g) (hn : ∀ p ∈ P, e.Kick R p) : e.Kick R g := by
  rw [← add_zero g]
  exact hg.extend (by simpa)

theorem Kick.shift (hh : e.Kick Q h) (p : E) (inc : ∀ q ∈ Q, p + q ∈ R) :
    e.Kick R (p + h) := by
  intro x T hT U hU hm
  rw [← add_assoc] at hm
  obtain ⟨q, hq, h⟩ := hh _ hT hU hm
  exact ⟨_, inc q hq, by rw [← add_assoc]; exact h⟩

theorem Kick.add (hg : e.Kick P g) (hh : e.Kick Q h)
    (inc : ∀ p ∈ P, ∀ q ∈ Q, p + q ∈ R) : e.Kick R (g + h) :=
  hg.extend fun p hp => hh.shift p (inc p hp)

/-- Choose one high frequency index after another. An eventual property
here means it holds for all sufficiently high first indices, then all
sufficiently high second indices, etc. -/
def high : (m : ℕ) → Filter (Fin m → ℕ)
  | 0 => pure Fin.elim0
  | m + 1 => atTop.bind (fun n => (high m).map (Fin.cons n))

theorem high_succ {m} {q : (Fin (m + 1) → ℕ) → Prop} :
    (∀ᶠ n in high (m + 1), q n) ↔ ∀ᶠ k in atTop, ∀ᶠ n in high m, q (Fin.cons k n) := Iff.rfl

/-- Thus "frequently" means arbitrarily high first indices then arbitrarily
high second indices, etc. -/
theorem frequently_high {m} {q : (Fin (m + 1) → ℕ) → Prop} :
    (∃ᶠ n in high (m + 1), q n) ↔ ∃ᶠ k in atTop, ∃ᶠ n in high m, q (Fin.cons k n) := by
  simp only [Filter.Frequently, high_succ, not_not]

theorem high_strict (m M : ℕ) :
    ∀ᶠ n in high m, StrictMono n ∧ ∀ i, M < n i := by
  induction m generalizing M with
  | zero => exact ⟨fun {i} => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    rw [high_succ]
    filter_upwards [eventually_gt_atTop M] with k hk
    filter_upwards [ih k] with n hn
    refine ⟨?_, Fin.cases hk (fun i => hk.trans (hn.2 i))⟩
    intro i j
    cases j using Fin.cases
    · exact fun h => (h.not_ge (Fin.zero_le _)).elim
    cases i using Fin.cases
    · exact fun _ => hn.2 _
    exact fun h => hn.1 (Fin.succ_lt_succ_iff.mp h)

/-- Add a finite list of increments under any eventual constraint on
the combined perturbation. -/
theorem kick_sum {m : ℕ} (g : Fin m → E) (p : Fin m → ℕ → E)
    (hk : ∀ i (S : Set E), (∀ᶠ n in atTop, p i n ∈ S) → e.Kick S (g i))
    (hp : ∀ᶠ n in high m, ∑ i, p i (n i) ∈ P) :
    e.Kick P (∑ i, g i) := by
  induction m generalizing P with
  | zero => exact kick_of_mem (by simpa [high] using hp)
  | succ m ih =>
    simp_rw [high_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hp
    rw [Fin.sum_univ_succ]
    let S := {v | ∀ᶠ n in high m, v + ∑ i, p i.succ (n i) ∈ P}
    apply (hk 0 S hp).extend
    exact fun v hv => (ih (P := {x | v + x ∈ P}) _ _ (fun i => hk i.succ) hv).shift v (fun _ h => h)

/-- A family of allowable perturbation sets; for any required economy
we can afford the sum of two more economical perturbations. -/
structure Budget (E : Type*) [AddCommGroup E] where
  allowed : ℝ → Set E
  zero_mem : ∀ δ > 0, 0 ∈ allowed δ
  add_mem : ∀ δ > 0, ∃ η > 0, ∀ p ∈ allowed η, ∀ q ∈ allowed η, p + q ∈ allowed δ

/-- Increments attainable with arbitrarily small cost. -/
def cheap (e : Evolution E) (b : Budget E) : AddSubmonoid E where
  carrier := {g | ∀ δ > 0, e.Kick (b.allowed δ) g}
  zero_mem' := fun δ hδ => kick_of_mem (b.zero_mem δ hδ)
  add_mem' := by
    intro g h hg hh δ hδ
    obtain ⟨η, hη, hadd⟩ := b.add_mem δ hδ
    exact (hg η hη).add (hh η hη) hadd

theorem closed_cheap [ContinuousAdd E] (e : Evolution E) (b : Budget E) :
    IsClosed (e.cheap b : Set E) := by
  change IsClosed {g | ∀ δ > 0, _}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => closed_kick

/-- Closure property: if `g` can be produced using initial perturbations
which are themselves cheaply producible, then so is `g`. -/
theorem cheap_of_kick {b : Budget E} (h : e.Kick (e.cheap b) g) : g ∈ e.cheap b :=
  fun δ hδ => h.bind fun _ hp => hp δ hδ

end Evolution

open SobolevSolution

variable {k : ℕ}

/-! ## Diffusion-time evolution -/

/-- The evolution goes through time t, with outcome g. -/
def Goes (c t : ℝ) (f g : Sobolev k R3) : Prop :=
  (t : EReal) < lifespan 1 c f ∧ solution 1 c f t = g

section

variable (hk : 2 ≤ (Weight.polynomial k).order) {X : Type*} [TopologicalSpace X]
include hk

theorem Goes.trans {c s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f g h : Sobolev k R3}
    (h₁ : Goes c s f g) (h₂ : Goes c t g h) : Goes c (s + t) f h := by
  obtain ⟨hl, rfl⟩ := h₁
  have hl' := (restart_lifespan hk zero_lt_one hs hl ht).mpr h₂.1
  exact ⟨hl', (restart hk zero_lt_one hs ht hl').trans h₂.2⟩

private theorem goes_zero (c : ℝ) (f : Sobolev k R3) : Goes c 0 f f :=
  let H := lwp ℝ hk zero_lt_one c
  ⟨H.lifespan_pos f, H.solution_zero f⟩

variable [CompactSpace X] (c : C(X, ℝ))

omit [CompactSpace X] in
private theorem goes_of_life (f : C(X, Sobolev k R3)) {t : ℝ} (ht : 0 ≤ t)
    (hl : ∀ x, (t : EReal) < lifespan 1 (c x) (f x)) :
    ∃ g : C(X, Sobolev k R3), ∀ x, Goes (c x) t (f x) (g x) := by
  refine ⟨⟨fun x => solution 1 (c x) (f x) t, continuous_iff_continuousAt.mpr fun x => ?_⟩,
    fun x => ⟨hl x, rfl⟩⟩
  exact ((lwp ℝ hk zero_lt_one _).jointly continuousAt_const c.continuous.continuousAt
    f.continuous.continuousAt continuousAt_const (fun _ => ht) (hl x)).2

private theorem open_reach {t : ℝ} (ht : 0 ≤ t) {f g : C(X, Sobolev k R3)}
    (go : ∀ x, Goes (c x) t (f x) (g x)) {U} (hU : IsOpen U) (hg : g ∈ U) :
    ∃ r > 0, ∀ {s}, 0 ≤ s → dist s t < r → ∀ {v}, dist v f < r →
      ∃ y ∈ U, ∀ x, Goes (c x) s (v x) (y x) := by
  obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hg)
  obtain ⟨r, hr, _, h⟩ := Pulse.uniform_compact (m := k) hk
    continuous_const c.continuous f.continuous (fun _ => zero_lt_one) (fun x => (go x).1) he
  refine ⟨r, hr, fun {s} hs ds {v} dv => ?_⟩
  have H x := h x t ⟨ht, le_rfl⟩ hs (v := 1) (d := c x) (g := v x) (by
    simp only [Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hr, hr, (ContinuousMap.dist_apply_le_dist x).trans_lt dv, ds⟩)
  obtain ⟨y, hy⟩ := goes_of_life hk c v hs (fun x => (H x).1)
  exact ⟨y, sub ((ContinuousMap.dist_lt_iff he).mpr (fun x => by
    rw [← (hy x).2, ← (go x).2]; exact (H x).2.2)), hy⟩

/-- Each step runs the entire family for a common positive diffusion time.
No solenoidal restriction is needed on background families. -/
def flow : Evolution C(X, Sobolev k R3) where
  step t f g := 0 < t ∧ ∀ x, Goes (c x) t (f x) (g x)
  trans := by
    rintro _ _ _ _ _ ⟨hs, h⟩ ⟨ht, h'⟩
    exact ⟨add_pos hs ht, fun x => Goes.trans hk hs.le ht.le (h x) (h' x)⟩
  open_start t U hU := by
    rw [Metric.isOpen_iff]
    rintro f ⟨g, hg, ht, go⟩
    obtain ⟨r, hr, h⟩ := open_reach hk c ht.le go hU hg
    refine ⟨r, hr, fun v hv => ?_⟩
    obtain ⟨y, hy, go⟩ := h ht.le (by simpa) hv
    exact ⟨y, hy, ht, go⟩
  start f T hT U hU hf := by
    obtain ⟨r, hr, h⟩ := open_reach hk c (t := 0) le_rfl
      (fun x => goes_zero hk _ (f x)) hU hf
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hT hr)
    obtain ⟨hT, hr'⟩ := lt_min_iff.mp ht'
    obtain ⟨y, hy, go⟩ := h ht.le (by simpa [abs_of_pos ht]) (v := f) (by simpa)
    exact ⟨t, hT, y, hy, ht, go⟩

theorem step_of_life (f : C(X, Sobolev k R3)) {t : ℝ} (ht : 0 < t)
    (hl : ∀ x, (t : EReal) < lifespan 1 (c x) (f x)) :
    ∃ g, (flow hk c).step t f g := by
  obtain ⟨g, go⟩ := goes_of_life hk c f ht.le hl
  exact ⟨g, ht, go⟩

end

/-! ## Heat estimates -/

section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (w : C(X, Sobolev k R3)) {ε : ℝ}

variable {I : Type*} {l : Filter I} {t : I → ℝ} {f : I → Sobolev k R3}
    {u v : Sobolev k R3}

private theorem heat_limit (ht : ∀ᶠ i in l, 0 ≤ t i)
    (hf : Tendsto f l (𝓝 u)) (h : Tendsto (fun i => HartleySpace.heat (t i) u) l (𝓝 v)) :
    Tendsto (fun i => HartleySpace.heat (t i) (f i)) l (𝓝 v) := by
  refine h.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_iff_dist_tendsto_zero.mp hf))
  filter_upwards [ht] with i hi
  rw [dist_comm, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact HartleySpace.norm_heat_le hi _

private theorem heat_limit_short (ht : Tendsto t l (𝓝[≥] 0))
    (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun i => HartleySpace.heat (t i) (f i)) l (𝓝 u) :=
  heat_limit (ht.eventually self_mem_nhdsWithin) hf (by
    simpa only [HartleySpace.heat_zero, Function.comp_def] using
      (HartleySpace.continuousOn_heat_const u 0 self_mem_Ici).tendsto.comp ht)

/-- For the heat equation, any limit at one viscosity forces the same limit
at all higher viscosities when the observation time tends to zero (V intro). -/
theorem heat_obstruction (ht : Tendsto t l (𝓝[≥] 0)) {ν μ : ℝ}
    (hν : 0 ≤ ν) (hle : ν ≤ μ) (h : Tendsto (fun i => HartleySpace.heat (ν * t i) (f i)) l (𝓝 u)) :
    Tendsto (fun i => HartleySpace.heat (μ * t i) (f i)) l (𝓝 u) := by
  have hn : ∀ᶠ i in l, 0 ≤ t i := ht.eventually self_mem_nhdsWithin
  have hn' := sub_nonneg.mpr hle
  have ht' : Tendsto (fun i => (μ - ν) * t i) l (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
        (ht.mono_right nhdsWithin_le_nhds).const_mul (μ - ν),
      hn.mono fun _ hi => mul_nonneg hn' hi⟩
  apply (heat_limit_short ht' h).congr'
  filter_upwards [hn] with i hi
  rw [← HartleySpace.heat_add (mul_nonneg hn' hi) (mul_nonneg hν hi), sub_mul, sub_add_cancel]

theorem eventually_heat_short (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ x, dist (HartleySpace.heat t (w x)) (w x) < ε := by
  apply ReturningProfiles.tube_filter
  intro x
  have hw := (w.continuous.tendsto x).comp (tendsto_snd (f := 𝓝[≥] (0 : ℝ)))
  exact ((heat_limit_short tendsto_fst hw).dist hw).eventually (gt_mem_nhds (by simpa))

theorem heat_short (hε : 0 < ε) :
    ∃ T > 0, ∀ t ∈ Icc 0 T, ∀ x, ‖HartleySpace.heat t (w x) - w x‖ ≤ ε := by
  obtain ⟨T, hT, h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (eventually_heat_short w hε)
  refine ⟨T, hT, fun t ht x => ?_⟩
  simpa only [dist_eq_norm] using (h ht x).le

/-- A short additional wait. To reach a neighborhood of the target,
we can start with bounded error sufficiently small in lower order. -/
theorem wait (hk : 2 ≤ (Weight.polynomial k).order) (c : C(X, ℝ))
    (K : ℝ) {m : ℕ} (hm : Weight.polynomial m ≤ Weight.polynomial k) {T : ℝ} (hT : 0 < T)
    {U} (hU : IsOpen U) (hw : w ∈ U) :
    ∃ δ > 0, ∃ t < T, ∀ v : C(X, Sobolev k R3),
      (∀ x, ‖v x - w x‖ ≤ K ∧ ‖HartleySpace.toWeight (.polynomial m) (v x - w x)‖ ≤ δ) →
      ∃ y ∈ U, (flow hk c).step t v y := by
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hw)
  have hb : 0 < ε / 3 := by positivity
  obtain ⟨t, ⟨ht, ht'⟩, hw, hc⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hT)).and
    (((eventually_heat_short w hb).and (Pulse.near_heat_short hk (K + ‖w‖) ‖c‖ hb)).filter_mono
      (nhdsWithin_mono _ Ioi_subset_Ici_self))).exists

  let H : Sobolev m R3 →L[ℝ] Sobolev k R3 := HartleySpace.heatTo (.polynomial k) t
  have h : ∀ᶠ z in 𝓝 0, ‖H z‖ < ε / 3 :=
    (H.continuous.norm.tendsto _).eventually (gt_mem_nhds (by simpa using hb))
  obtain ⟨δ, hδ, hd⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  refine ⟨δ, hδ, t, ht', fun v hv => ?_⟩
  have hg x := hc ((norm_le_norm_sub_add ..).trans
    (add_le_add (hv x).1 (w.norm_coe_le_norm x))) (c.norm_coe_le_norm x)
  obtain ⟨y, hy⟩ := step_of_life hk c v ht fun x => (hg x).1
  refine ⟨y, he <| (ContinuousMap.dist_lt_iff hε).mpr fun x => ?_, hy⟩
  have hd' : dist (HartleySpace.heat t (v x)) (HartleySpace.heat t (w x)) < ε / 3 := by
    have h := (v x - w x).hasHart
    rw [dist_eq_norm, ← map_sub,
      (h.heat ht.le).eq ((h.toWeight hm).heatTo ht.le (fun e => (ht.ne' e).elim)) (fun _ => rfl)]
    exact hd (mem_closedBall_zero_iff.mpr (hv x).2)
  rw [← (hy.2 x).2]
  exact (dist_triangle4 ..).trans_lt ((add_lt_add (add_lt_add (hg x).2 hd') (hw x)).trans_eq
    (add_thirds ε))

theorem heat_decay (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x, ‖HartleySpace.heat t (w x)‖ < ε := by
  apply ReturningProfiles.tube_filter
  intro x
  have hw := (w.continuous.tendsto x).comp (tendsto_snd (f := (atTop : Filter ℝ)))
  exact (heat_limit (tendsto_fst.eventually (eventually_ge_atTop 0)) hw
    ((HartleySpace.tendsto_heat_zero (w x)).comp tendsto_fst)).norm.eventually
      (gt_mem_nhds (by simpa))

end

end ViscosityControl

end

end OAI.MathematicalPhysics.NavierStokes
