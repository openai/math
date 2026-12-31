module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The flag estimate for transport (V E1), and splitting (V G2)

Evolution in a fixed finite-dimensional space, along one ray at a
time. An invariant three-piece flag has fast, slow, fast transport
on its successive quotients. We deduce uniform forward bounds. In
the bi-infinite case there is also a unique bounded-slow / fast-decaying
splitting. Everything quantitative uniformly along arbitrarily long segments.
The space E is abstract; we don't even assume a Euclidean norm.

Strategy (in `Good`):

* `bound`: bootstrap the forward bound up the flag, using
  induction on the duration. To bound transport on B, cut off the
  *final* fixed duration and use contraction on A there. To bound it
  on all of E, cut off the *initial* fixed duration and use
  contraction modulo B there.
* On a bi-infinite orbit, split any input into a bounded orbit and
  a forward-decaying one, with explicit costs (`whole`). By compactness
  it's enough to do this on arbitrarily long finite segments. See `finite`
  on how to play the two ends against each other.
* Read off uniqueness and the relation of the splitting to the flag by
  running far forward and far back. Projection onto bounded orbits,
  `proj`, can be defined intrinsically (even without a flag).
* For continuity use uniqueness plus the uniform bounds.

In the application: A = gauge, B = Lorenz, B/A carries gravitational
polarization.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FlagBound

set_option autoImplicit false

open Set Filter Real
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- U evolves, preserving A ⊆ B. H controls the associated graded
transport; K controls the full transport over a suitable duration
(chosen based on H). -/
structure Good (I : Set ℝ) (U : ℝ → ℝ → E →ₗ[ℝ] E)
    (A B : ℝ → Submodule ℝ E) (H K : ℝ) : Prop where
  ord : I.OrdConnected
  id : ∀ a ∈ I, ∀ x, U a a x = x
  trans : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ∀ x, U b c (U a b x) = U a c x
  incl : ∀ a ∈ I, A a ≤ B a
  map_A : ∀ a ∈ I, ∀ b ∈ I, ∀ x ∈ A a, U a b x ∈ A b
  map_B : ∀ a ∈ I, ∀ b ∈ I, ∀ x ∈ B a, U a b x ∈ B b
  H_nn : 0 ≤ H
  K_nn : 0 ≤ K
  fast_A : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∀ x ∈ A a,
    ‖U a b x‖ ≤ H * exp (-60 * (b-a)) * ‖x‖
  near_A : ∀ a ∈ I, ∀ b ∈ I, ∀ x ∈ B a,
    ∃ y ∈ A b, ‖U a b x - y‖ ≤ H * ‖x‖
  near_B : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∀ x,
    ∃ y ∈ B b, ‖U a b x - y‖ ≤ H * exp (-60 * (b-a)) * ‖x‖
  short : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → b-a ≤ H+1 →
    ∀ x, ‖U a b x‖ ≤ K * ‖x‖

variable {U : ℝ → ℝ → E →ₗ[ℝ] E} {A B : ℝ → Submodule ℝ E} {H K : ℝ}
variable {a b c : ℝ} {x : E}

-- Cost bookkeeping at one induction step. E.g. dB solves
-- D ≥ K, D ≥ (1/2)(D+H) + K H.

def dB (H K : ℝ) := K + 2 * ((K + 1/2) * H)

def cost (H K : ℝ) := K + 2 * (dB H K * (K + 1/2))

theorem cost_nonneg (hH : 0 ≤ H) (hK : 0 ≤ K) : 0 ≤ cost H K := by
  unfold cost dB
  positivity

private theorem half (hH : 0 ≤ H) : H * exp (-60 * (H+1)) ≤ 1/2 := by
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith only [add_one_le_exp (60 * (H+1)), hH]

/-- Strong induction on duration (calls shorten it by at least one). -/
private theorem duration {I : Set ℝ} {P : ℝ → ℝ → Prop}
    (step : ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
      (∀ c ∈ I, ∀ d ∈ I, c ≤ d → d-c ≤ b-a-1 → P c d) → P a b) :
    ∀ a ∈ I, ∀ b ∈ I, a ≤ b → P a b := by
  intro a ha b hb hab
  obtain ⟨n, hn⟩ := exists_nat_gt (b-a)
  induction n generalizing a b with
  | zero => simp only [Nat.cast_zero, sub_neg] at hn; exact False.elim (hab.not_gt hn)
  | succ n ih =>
    exact step _ ha _ hb hab fun _ hc _ hd hcd hlen =>
      ih _ hc _ hd hcd (hlen.trans_lt (sub_lt_iff_lt_add.mpr (by simpa using hn)))

/-- One step: split off a piece y, charging according to bounds
on the whole input and the remainder. -/
private theorem split {T : E →ₗ[ℝ] E} {x y : E} {p q F G : ℝ}
    (h₁ : ‖T y‖ ≤ F * ‖y‖)
    (h₂ : ‖T (x-y)‖ ≤ G * ‖x-y‖)
    (hx : ‖x‖ ≤ p) (hd : ‖x-y‖ ≤ q)
    (hf : 0 ≤ F) (hg : 0 ≤ G) :
    ‖T x‖ ≤ F * (p+q) + G * q := by
  have hy := (norm_le_insert _ _).trans (add_le_add hx hd)
  rw [map_sub] at h₂
  rw [norm_sub_rev (T x)] at h₂
  exact (norm_le_insert _ _).trans (add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left hy hf))
    (h₂.trans (mul_le_mul_of_nonneg_left hd hg)))

namespace Good
section

variable {I : Set ℝ} (h : Good I U A B H K)
include h

/-- Bound on B: cut off a final piece of the segment. -/
private theorem bound_B : ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
    ∀ x ∈ B a, ‖U a b x‖ ≤ dB H K * ‖x‖ := by
  have hH := h.H_nn
  have hK := h.K_nn
  apply duration
  intro a ha b hb hab ih x hx
  by_cases ht : b-a ≤ H+1
  · exact (h.short _ ha _ hb hab ht x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
  let c := b - (H+1)
  have hac : a ≤ c := by dsimp [c]; linarith only [ht]
  have hcb : c ≤ b := sub_le_self _ (by positivity)
  have he : b-c = H+1 := sub_sub_cancel ..
  have hc := h.ord.out ha hb ⟨hac, hcb⟩
  obtain ⟨y, hy, hd⟩ := h.near_A _ ha _ hc x hx
  have h₁ := h.fast_A _ hc _ hb hcb y hy
  rw [he] at h₁
  have h₂ := h.short _ hc _ hb hcb he.le
  have hx' := ih _ ha _ hc hac (by linarith only [he, hH]) x hx

  rw [← h.trans _ ha _ hc _ hb]
  refine (split (h₁.trans (mul_le_mul_of_nonneg_right (half hH) (norm_nonneg _)))
    (h₂ _) hx' hd (by norm_num) hK).trans ?_
  unfold dB
  linear_combination K / 2 * (norm_nonneg x)

/-- Uniform forward bound: cut off an initial piece. -/
theorem bound : ∀ a ∈ I, ∀ b ∈ I, a ≤ b →
    ∀ x, ‖U a b x‖ ≤ cost H K * ‖x‖ := by
  have hH := h.H_nn
  have hK := h.K_nn
  have hB : 0 ≤ dB H K := by unfold dB; positivity
  apply duration
  intro a ha b hb hab ih x
  by_cases ht : b-a ≤ H+1
  · exact (h.short _ ha _ hb hab ht x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
  let c := (H+1) + a
  have hac : a ≤ c := le_add_of_nonneg_left (by positivity)
  have hcb : c ≤ b := by dsimp [c]; linarith only [ht]
  have he : c-a = H+1 := add_sub_cancel_right ..
  have hc := h.ord.out ha hb ⟨hac, hcb⟩
  obtain ⟨y, hy, hd⟩ := h.near_B _ ha _ hc hac x
  rw [he] at hd
  have hd' := hd.trans (mul_le_mul_of_nonneg_right (half hH) (norm_nonneg _))
  have h₁ := h.bound_B _ hc _ hb hcb y hy
  have h₂ := ih _ hc _ hb hcb (by linarith only [he, hH])

  rw [← h.trans _ ha _ hc _ hb]
  refine (split h₁ (h₂ _) (h.short _ ha _ hc hac he.le x) hd' hB (cost_nonneg hH hK)).trans ?_
  unfold cost
  linear_combination K / 2 * (norm_nonneg x)

end

section
variable (h : Good univ U A B H K)
include h

local notation "D" => (cost H K)

theorem same (a : ℝ) (x : E) : U a a x = x := h.id a trivial x

theorem comp (a b c : ℝ) (x : E) : U b c (U a b x) = U a c x :=
  h.trans _ trivial _ trivial _ trivial _

theorem forward (hab : a ≤ b) (x : E) : ‖U a b x‖ ≤ D * ‖x‖ :=
  h.bound _ trivial _ trivial hab _

def dA (H K : ℝ) := H + H * (H + cost H K * H)

private theorem dA_nn : 0 ≤ dA H K := by
  have := h.H_nn
  have := cost_nonneg h.H_nn h.K_nn
  unfold dA
  positivity

/-- If the endpoint is known to be close to A, so are all intermediate
points, by the neutral estimate in reverse. -/
private theorem interior {z : E} {r : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hx : ‖x‖ ≤ r)
    (hz : z ∈ A b) (he : ‖U a b x - z‖ ≤ H * exp (-60 * (b-a)) * r) :
    ∃ y ∈ A c, ‖U a c x - y‖ ≤ dA H K * exp (-60 * (c-a)) * r := by
  have hH := h.H_nn
  have hD := cost_nonneg hH h.K_nn
  have hr := (norm_nonneg _).trans hx
  let e := exp (-60 * (c-a))
  have he' : ‖U a b x - z‖ ≤ H * e * r := he.trans (by
    dsimp [e]; gcongr 3; linarith only [hcb])
  -- Approximate at c by a B orbit. It then hits close to A at b.
  obtain ⟨v, hv, hd⟩ := h.near_B _ trivial _ trivial hac x
  have hd' : ‖U a c x - v‖ ≤ H * e * r :=
    hd.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  have herr : ‖U c b v - z‖ ≤ H * e * r + D * (H * e * r) := by
    rw [show U c b v - z = U a b x - z - U c b (U a c x - v) by
      rw [map_sub, h.comp]; abel]
    exact (norm_sub_le _ _).trans (add_le_add he'
      ((h.forward hcb _).trans (mul_le_mul_of_nonneg_left hd' hD)))
  -- Neutral transport back, modulo A. Hence the approximation is
  -- itself close to A at c.
  obtain ⟨y, hy, hf⟩ := h.near_A b trivial c trivial _ ((B b).sub_mem
    (h.map_B _ trivial _ trivial _ hv) (h.incl _ trivial hz))
  have hf' := hf.trans (mul_le_mul_of_nonneg_left herr hH)
  rw [map_sub, h.comp, h.same] at hf'
  refine ⟨_, (A c).add_mem (h.map_A _ trivial _ trivial _ hz) hy, ?_⟩
  rw [← sub_sub]
  rw [show U a c x - U b c z - y = U a c x - v + (v - U b c z - y) by abel]
  exact (norm_add_le _ _).trans ((add_le_add hd' hf').trans (by
    unfold dA e
    exact le_of_eq (by ring)))

def dF (H K : ℝ) := H * (cost H K + dA H K) + cost H K * dA H K

/-- Under this endpoint hypothesis, we actually get decay.
Look halfway: we're already close to A; now propagate forwards. -/
private theorem decay {z : E} {r : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hx : ‖x‖ ≤ r)
    (hz : z ∈ A b) (he : ‖U a b x - z‖ ≤ H * exp (-60 * (b-a)) * r) :
    ‖U a c x‖ ≤ dF H K * exp (-30 * (c-a)) * r := by
  have hH := h.H_nn
  have hD := cost_nonneg hH h.K_nn
  let p := (a+c)/2
  have hap : a ≤ p := by dsimp [p]; linarith only [hac]
  have hpc : p ≤ c := by dsimp [p]; linarith only [hac]
  obtain ⟨y, hy, hd⟩ := h.interior hap (hpc.trans hcb) hx hz he
  rw [show -60 * (p-a) = -30 * (c-a) by dsimp [p]; ring] at hd
  have hf := h.fast_A _ trivial _ trivial hpc _ hy
  rw [show -60 * (c-p) = -30 * (c-a) by dsimp [p]; ring] at hf
  rw [← h.comp a p]
  refine (split hf (h.forward hpc _)
    ((h.forward hap x).trans (mul_le_mul_of_nonneg_left hx hD)) hd
    (by positivity) hD).trans ?_
  have he : exp (-30 * (c-a)) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hac])
  have hr := (norm_nonneg _).trans hx
  have hA := h.dA_nn
  unfold dF
  linear_combination H * exp (-30 * (c-a)) * dA H K * r * he

def slowCost (H K : ℝ) := cost H K * (H * (cost H K + H))
def fastCost (H K : ℝ) := dF H K * (1 + slowCost H K)

/-- Finite splitting around input time a.

* Far endpoint b: approximately in B.
* Follow this B orbit far back and adjust it by an A orbit to be
  bounded at p. From p onward it stays bounded.
* Remainder therefore hits very close to A at b. Thus it decays,
  up to b. -/
private theorem finite {p : ℝ} (hpa : p ≤ a) (hab : a ≤ b) (x : E) :
    ∃ y : E,
      (∀ c, p ≤ c → ‖U a c y‖ ≤ slowCost H K * ‖x‖) ∧
      (∀ c, a ≤ c → c ≤ b →
        ‖U a c (x - y)‖ ≤ fastCost H K * exp (-30 * (c-a)) * ‖x‖) := by
  obtain ⟨v, hv, hv'⟩ := h.near_B _ trivial _ trivial hab x
  obtain ⟨w, hw, hw'⟩ := h.near_A _ trivial p trivial v hv
  let y := U p a (U b p v - w)
  have hH := h.H_nn
  have hD := cost_nonneg hH h.K_nn
  have hvb : ‖v‖ ≤ (D + H) * ‖x‖ := by
    rw [add_mul]
    apply (norm_le_insert _ _).trans (add_le_add (h.forward hab x) (hv'.trans _))
    gcongr
    exact mul_le_of_le_one_right hH (exp_le_one_iff.mpr (by linarith only [hab]))
  have hs (c) (hc : p ≤ c) : ‖U a c y‖ ≤ slowCost H K * ‖x‖ := by
    unfold y slowCost
    rw [h.comp, mul_assoc, mul_assoc H]
    exact (h.forward hc _).trans (mul_le_mul_of_nonneg_left
      (hw'.trans (mul_le_mul_of_nonneg_left hvb hH)) hD)
  refine ⟨y, hs, ?_⟩
  intro c hac hcb
  have hy := hs _ hpa
  rw [h.same] at hy
  let r := ‖x‖ + slowCost H K * ‖x‖
  have hr : ‖x-y‖ ≤ r := (norm_sub_le _ _).trans (add_le_add le_rfl hy)
  have he : ‖U a b (x - y) - U p b w‖ ≤ H * exp (-60 * (b-a)) * r := by
    unfold y
    rw [map_sub, h.comp, map_sub, h.comp, h.same, sub_sub, sub_add_cancel]
    exact hv'.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right ((norm_nonneg _).trans hy)) (by positivity))
  refine (h.decay hac hcb hr (h.map_A _ trivial _ trivial _ hw) he).trans ?_
  unfold r fastCost
  exact le_of_eq (by ring)

private theorem whole [FiniteDimensional ℝ E] (a : ℝ) (x : E) :
    ∃ y : E,
      (∀ c, ‖U a c y‖ ≤ slowCost H K * ‖x‖) ∧
      (∀ c, a ≤ c → ‖U a c (x - y)‖ ≤ fastCost H K * exp (-30 * (c-a)) * ‖x‖) := by
  have hp (n : ℕ) : a - n ≤ a := sub_le_self _ (by positivity)
  choose z hs hf using fun n =>
    h.finite (hp n) (show a ≤ a + n from le_add_of_nonneg_right (by positivity)) x
  have hz (n) : z n ∈ Metric.closedBall 0 (slowCost H K * ‖x‖) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, h.same] using hs n a (hp n)
  obtain ⟨y, _, φ, hm, hy⟩ := (isCompact_closedBall _ _).tendsto_subseq hz
  have hφ : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop
  have hc (c) := (U a c).continuous_of_finiteDimensional
  refine ⟨y, fun c => ?_, fun c hac => ?_⟩
  · apply le_of_tendsto (((hc c).tendsto _).comp hy).norm
    filter_upwards [hφ.eventually (eventually_ge_atTop (a - c))] with n hn
    exact hs _ c (sub_le_comm.mp hn)
  · apply le_of_tendsto (((hc c).tendsto _).comp (tendsto_const_nhds.sub hy)).norm
    filter_upwards [hφ.eventually (eventually_ge_atTop (c - a))] with n hn
    exact hf _ c hac (sub_le_iff_le_add'.mp hn)

end
end Good

/-! For a fixed starting time a, read the splitting from transport as
a function of elapsed time. -/

section
variable (W : ℝ → E →ₗ[ℝ] E)

def slow : Submodule ℝ E where
  carrier := {x | ∃ C : ℝ, ∀ t, ‖W t x‖ ≤ C}
  zero_mem' := ⟨0, fun t => by rw [map_zero, norm_zero]⟩
  add_mem' := by
    rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c+d, fun t => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hc t) (hd t))
  smul_mem' := by
    rintro c x ⟨d, hd⟩
    refine ⟨‖c‖*d, fun t => ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hd t) (norm_nonneg _)

def fast : Submodule ℝ E where
  carrier := {x | Tendsto (fun t => W t x) atTop (𝓝 0)}
  zero_mem' := by simpa only [mem_ofPred, map_zero] using (tendsto_const_nhds (x := (0 : E)))
  add_mem' := by
    simp only [mem_ofPred, map_add]
    intro x y hx hy
    simpa only [add_zero] using hx.add hy
  smul_mem' := by
    simp only [mem_ofPred, map_smul]
    intro c x hx
    simpa only [smul_zero] using hx.const_smul c

open Classical in
def proj : E →ₗ[ℝ] E :=
  if h : IsCompl (slow W) (fast W) then (slow W).projection _ h else 0

structure Dichotomy (C F : ℝ) : Prop where
  zero (x : E) : W 0 x = x
  compl : IsCompl (slow W) (fast W)
  bound (x : E) (t : ℝ) : ‖W t (proj W x)‖ ≤ C * ‖x‖
  decay (x : E) (t : ℝ) (ht : 0 ≤ t) :
    ‖W t (x - proj W x)‖ ≤ F * exp (-30 * t) * ‖x‖

private theorem proj_unique (h : IsCompl (slow W) (fast W)) {y : E}
    (hs : y ∈ slow W) (hf : x - y ∈ fast W) : proj W x = y := by
  unfold proj
  rw [dite_eq_left h]
  have h' := Submodule.projection_apply_of_mem_right h hf
  rwa [map_sub, Submodule.projection_apply_of_mem_left h hs, sub_eq_zero] at h'

private theorem falls {k : ℝ} (hk : k < 0) (C r : ℝ) :
    Tendsto (fun t => C * exp (k * t) * r) atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hk)
  simpa only [mul_zero, zero_mul, Function.comp_apply, id_eq] using (h.const_mul C).mul_const r

private theorem fast_of_bound {F k r : ℝ} (hk : k < 0)
    (hf : ∀ t, 0 ≤ t → ‖W t x‖ ≤ F * exp (k * t) * r) :
    x ∈ fast W :=
  squeeze_zero_norm' ((eventually_ge_atTop 0).mono hf) (falls hk F r)

end

def run (U : ℝ → ℝ → E →ₗ[ℝ] E) (a t : ℝ) := U a (t + a)

namespace Good
variable (h : Good univ U A B H K)
include h

/-- A slow vector can be presented as transport for a very long
time of bounded data (fee term as small as desired). -/
private theorem past (hs : x ∈ slow (run U a)) {ε : ℝ} (he : 0 < ε) :
    ∃ b ≤ a, H * exp (-60 * (a-b)) * ‖U a b x‖ < ε := by
  obtain ⟨C, hc⟩ := hs
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop 0).and
    ((falls (by norm_num : (-60 : ℝ) < 0) H C).eventually (gt_mem_nhds he))).exists
  have := h.H_nn
  refine ⟨-t+a, add_le_of_nonpos_left (neg_nonpos.mpr ht), ?_⟩
  rw [show a - (-t+a) = t by ring]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hc (-t)) (by positivity)) ht'

theorem fast_of_A (hx : x ∈ A a) : x ∈ fast (run U a) := by
  have hf (t) (ht : 0 ≤ t) := h.fast_A a trivial (t+a) trivial
    (le_add_of_nonneg_left ht) x hx
  simp only [add_sub_cancel_right] at hf
  exact fast_of_bound _ (by norm_num) hf

variable [FiniteDimensional ℝ E]

theorem B_of_slow (hs : x ∈ slow (run U a)) : x ∈ B a := by
  apply (B a).closed_of_finiteDimensional.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨b, hb, he'⟩ := h.past hs he
  obtain ⟨v, hv, hd⟩ := h.near_B _ trivial _ trivial hb (U a b x)
  rw [h.comp, h.same, ← dist_eq_norm] at hd
  exact ⟨v, hv, hd.trans_lt he'⟩

theorem A_of_fast (hb : x ∈ B a) (hf : x ∈ fast (run U a)) : x ∈ A a := by
  apply (A a).closed_of_finiteDimensional.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε he
  change Tendsto _ _ _ at hf
  have ht := hf.norm.const_mul H
  rw [norm_zero, mul_zero] at ht
  obtain ⟨t, ht⟩ := (ht.eventually (gt_mem_nhds he)).exists
  obtain ⟨v, hv, hd⟩ := h.near_A _ trivial a trivial _
    (h.map_B a trivial (t+a) trivial x hb)
  rw [h.comp, h.same, ← dist_eq_norm] at hd
  exact ⟨v, hv, hd.trans_lt ht⟩

private theorem disjoint (a : ℝ) : Disjoint (slow (run U a)) (fast (run U a)) := by
  apply Submodule.disjoint_def.mpr
  intro x hs hf
  have hx := h.A_of_fast (h.B_of_slow hs) hf
  by_contra hn
  obtain ⟨b, hb, he⟩ := h.past hs (norm_pos_iff.mpr hn)
  have hf' := h.fast_A _ trivial _ trivial hb _ (h.map_A _ trivial _ trivial _ hx)
  rw [h.comp, h.same] at hf'
  exact he.not_ge hf'

theorem dichotomy (a : ℝ) :
    Dichotomy (run U a) (slowCost H K) (fastCost H K) := by
  choose y hs hf using h.whole a
  have hf' (x : E) (t : ℝ) (ht : 0 ≤ t) :
      ‖run U a t (x - y x)‖ ≤ fastCost H K * exp (-30 * t) * ‖x‖ := by
    simpa only [run, add_sub_cancel_right] using hf x (t+a) (le_add_of_nonneg_left ht)
  have hslow (x) : y x ∈ slow (run U a) := ⟨_, fun t => hs x _⟩
  have hfast (x) : x - y x ∈ fast (run U a) := fast_of_bound _ (by norm_num) (hf' x)
  have hc : IsCompl (slow (run U a)) (fast (run U a)) := ⟨h.disjoint _,
    Submodule.codisjoint_iff_exists_add_eq.mpr fun z =>
      ⟨_, _, hslow z, hfast z, add_sub_cancel _ _⟩⟩
  have hy (x) := proj_unique _ hc (hslow x) (hfast x)
  exact ⟨fun z => by rw [run, zero_add, h.same], hc,
    fun x _ => by rw [hy]; exact hs x _,
    fun x t ht => by rw [hy]; exact hf' x t ht⟩

theorem proj_B (a : ℝ) (x : E) : proj (run U a) x ∈ B a := by
  apply h.B_of_slow
  rw [proj, dite_eq_left (h.dichotomy a).compl]
  exact Submodule.projection_apply_mem ..

theorem proj_kill (hx : x ∈ A a) : proj (run U a) x = 0 := by
  rw [proj, dite_eq_left (h.dichotomy a).compl]
  exact Submodule.projection_apply_of_mem_right _ (h.fast_of_A hx)

theorem proj_lift (hx : x ∈ B a) : x - proj (run U a) x ∈ A a := by
  refine h.A_of_fast ((B a).sub_mem hx (h.proj_B _ _)) ?_
  rw [proj, dite_eq_left (h.dichotomy a).compl]
  exact Submodule.sub_projection_mem ..

theorem commute (a b : ℝ) (x : E) :
    proj (run U b) (U a b x) = U a b (proj (run U a) x) := by
  have eq (t) (v : E) : run U b t (U a b v) = run U a (t+(b-a)) v := by
    unfold run
    rw [h.comp]; congr 2; abel
  conv_rhs => rw [proj, dite_eq_left (h.dichotomy a).compl]
  apply proj_unique _ (h.dichotomy b).compl
  · obtain ⟨C, hC⟩ := Submodule.projection_apply_mem (h.dichotomy a).compl x
    refine ⟨C, fun t => ?_⟩
    rw [eq]
    exact hC _
  · have hf := Submodule.sub_projection_mem (h.dichotomy a).compl x
    rw [← map_sub]
    change Tendsto _ _ _ at hf ⊢
    simp_rw [eq]
    exact hf.comp (tendsto_atTop_add_const_right _ _ tendsto_id)

end Good

theorem Dichotomy.idem {W : ℝ → E →ₗ[ℝ] E} (h : Dichotomy W H K) (x : E) :
    proj W (proj W x) = proj W x := by
  rw [proj, dite_eq_left h.compl]
  exact Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _)

/-- Continuity via compactness-uniqueness. -/
theorem continuousOn_proj [FiniteDimensional ℝ E]
    {P : Type} [TopologicalSpace P] {S : Set P} {w : P → ℝ → E →ₗ[ℝ] E}
    (h : ∀ p ∈ S, Dichotomy (w p) H K)
    (hc : ∀ t, ContinuousOn (fun p : P × E => w p.1 t p.2) (S ×ˢ univ)) (x : E) :
    ContinuousOn (fun p => proj (w p) x) S := by
  intro p hp
  apply (isCompact_closedBall (0 : E) (H * ‖x‖)).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [self_mem_nhdsWithin] with q hq
    rw [Metric.mem_closedBall, dist_zero_right, ← (h q hq).zero (proj _ _)]
    exact (h q hq).bound _ _
  intro y _ hcl
  let f q := proj (w q) x
  let l := 𝓝[S] p ⊓ comap f (𝓝 y)
  have : l.NeBot := by
    apply (map_neBot_iff f).mp
    rw [Filter.push_pull, inf_comm]
    exact hcl
  have hl : Tendsto id l (𝓝[S] p) := tendsto_id'.mpr inf_le_left
  have hy : Tendsto f l (𝓝 y) := tendsto_iff_comap.mpr inf_le_right
  have ev := (tendsto_nhdsWithin_iff.mp hl).2
  have pass (t) {g : P → E} {z : E} (hg : Tendsto g l (𝓝 z)) :
      Tendsto (fun q => w q t (g q)) l (𝓝 (w p t z)) := by
    have hpair : Tendsto (fun q => (q, g q)) l (𝓝[S ×ˢ univ] (p, z)) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact hl.prodMk hg
    exact (hc t (p, z) ⟨hp, trivial⟩).tendsto.comp hpair
  refine (proj_unique _ (h p hp).compl ?_ ?_).symm
  · exact ⟨_, fun t => le_of_tendsto (pass t hy).norm
      (ev.mono fun q hq => (h q hq).bound x t)⟩
  · exact fast_of_bound _ (by norm_num) fun t ht =>
      le_of_tendsto (pass t (tendsto_const_nhds.sub hy)).norm
        (ev.mono fun q hq => (h q hq).decay x t ht)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FlagBound
