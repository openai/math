module

public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Tools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Compact Sweep: extension operators

We need to do through-wall extensions on a drum. For this we put
a Seeley operator in a collar.

* `ExtCollar s` describes a normalized depth and a way to step to
  different depths.
  `c.touch x`: sampling set. Finite, upper semi-continuous; for
  `x ∈ s` it's just `{x}`.
* `c.extend f`: extension depending only on the restriction of
  `f` to `s`. For `s` the tube or base of a drum `d`, use
  `d.collar`, `d.baseCollar`. Also denoted
  `d.extend f`, `d.extendBase f` respectively.
* Keeps all orders of regularity; satisfies `Clean`. Includes jet
  estimates and continuity results also in nonstandard form
  (`c.jetAt_extend`, `c.little_extend`, `c.nearJet_extend`).
  These only require information at the samples, or, for results at
  points near x, at points near the samples and in s. A typical use
  is extending an NSA bound on the relative halo to the full halo,
  with no loss.
* Linear. For convergence proofs, one may use not just `c.extend f`
  but `f₀ + c.extend (f - f₀)` where `f₀` is an intended limit.

Analytic results assume `[Seeley.Theory]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open CEFE _root_.Set _root_.Filter Ultra
open scoped _root_.ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Data for through-boundary extension. `step (x, t)` steps to normalized
depth `t`, for x in a collar given by normalized depth `dep x < 1`. -/
structure ExtCollar (s : Set E) where
  dep : E → ℝ
  step : E × ℝ → E
  uniq : UniqueDiffOn ℝ s
  mem {x} : x ∈ s ↔ 0 ≤ dep x
  cont : Continuous dep
  cd_dep {x} : dep x < 1 → ContDiffAt ℝ ∞ dep x
  cd_step {x} : dep x < 1 → ∀ t, ContDiffAt ℝ ∞ step (x, t)
  step_id {x} : dep x < 1 → step (x, dep x) = x
  dep_step {x} {t} : dep x < 1 → t < 1 → dep (step (x, t)) = t

namespace ExtCollar

variable {s : Set E} (c : ExtCollar s)
variable {x : E} {f g : E → F}

def touch (x : E) : Set E :=
  if 0 ≤ c.dep x then {x}
  else (fun t => c.step (x, t)) '' Seeley.touch (c.dep x)

def extend (f : E → F) (x : E) : F :=
  if 0 ≤ c.dep x then f x
  else Seeley.extend (f ∘ c.step) (x, c.dep x)

include c in
lemma isClosed : IsClosed s := by
  have h : s = {x | 0 ≤ c.dep x} := Set.ext fun _ => c.mem
  rw [h]
  exact isClosed_le continuous_const c.cont

lemma touch_finite (x : E) : (c.touch x).Finite := by
  unfold touch
  split
  · exact finite_singleton _
  · exact (Seeley.touch_finite _).image _

lemma touch_eq (hx : x ∈ s) : c.touch x = {x} := ite_eq_left (c.mem.mp hx)

lemma extend_eq (hx : x ∈ s) : c.extend f x = f x := ite_eq_left (c.mem.mp hx)

lemma eqOn_extend (f : E → F) : EqOn (c.extend f) f s :=
  fun _ => c.extend_eq

lemma touch_collar (hx : c.dep x < 1) :
    c.touch x = (fun t => c.step (x, t)) '' Seeley.touch (c.dep x) := by
  unfold touch
  split
  next h => rw [Seeley.touch_nonneg h, image_singleton, c.step_id hx]
  next => rfl

lemma extend_collar (hx : c.dep x < 1) :
    c.extend f x = Seeley.extend (f ∘ c.step) (x, c.dep x) := by
  unfold extend
  split
  next h => rw [Seeley.extend_nonneg h, Function.comp_apply, c.step_id hx]
  next => rfl

lemma extend_congr (h : EqOn f g (c.touch x)) :
    c.extend f x = c.extend g x := by
  unfold extend
  split
  next hx =>
    rw [c.touch_eq (c.mem.mpr hx)] at h
    exact h rfl
  next hx =>
    rw [touch, ite_eq_right hx] at h
    exact Seeley.extend_congr fun t ht => h ⟨t, ht, rfl⟩

lemma step_touch (hx : c.dep x < 1) {t : ℝ} (ht : t ∈ Seeley.touch (c.dep x)) :
    c.step (x, t) ∈ c.touch x := by
  rw [c.touch_collar hx]
  exact ⟨t, ht, rfl⟩

lemma touch_lt (hx : c.dep x < 1) {t : ℝ} (ht : t ∈ Seeley.touch (c.dep x)) : t < 1 := by
  rcases le_or_gt 0 (c.dep x) with h|h
  · rw [Seeley.touch_nonneg h, mem_singleton_iff] at ht; exact ht ▸ hx
  · exact (Seeley.touch_bounds h ht).2.1.trans_lt (by norm_num)

lemma step_mem (hx : c.dep x < 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : c.step (x, t) ∈ s :=
  c.mem.mpr ((c.dep_step hx ht').symm ▸ ht)

lemma touch_subset (x : E) : c.touch x ⊆ s := by
  unfold touch
  split
  next hx => exact singleton_subset_iff.mpr (c.mem.mpr hx)
  next hx =>
    have hx' := (lt_of_not_ge hx).trans zero_lt_one
    rintro y ⟨t, ht, rfl⟩
    exact c.step_mem hx' (Seeley.nonneg_of_mem ht) (c.touch_lt hx' ht)

lemma extend_of_eqOn (h : EqOn f g s) : c.extend f = c.extend g :=
  funext fun x => c.extend_congr (h.mono (c.touch_subset x))

lemma extend_add (f g : E → F) :
    c.extend (f + g) = c.extend f + c.extend g := by
  funext x
  rw [Pi.add_apply]
  unfold extend
  split
  · rfl
  · exact Seeley.extend_add _ _ _

lemma extend_sub (f g : E → F) :
    c.extend (f - g) = c.extend f - c.extend g := by
  funext x
  rw [Pi.sub_apply]
  unfold extend
  split
  · rfl
  · exact Seeley.extend_sub _ _ _

lemma extend_map (T : F →ₗ[ℝ] G) (f : E → F) :
    c.extend (T ∘ f) = T ∘ c.extend f := by
  funext x
  rw [Function.comp_apply]
  unfold extend
  split
  · rfl
  · exact Seeley.extend_map _ _ _

lemma extend_zero : c.extend (0 : E → F) = 0 := by
  funext x
  unfold extend
  split
  · rfl
  · exact Seeley.extend_zero _

section upper

private abbrev half : Set (E × ℝ) := univ ×ˢ Ici 0

private def tip (x : E) : E × ℝ := (x, c.dep x)

private lemma cd_tip (hx : c.dep x < 1) : ContDiffAt ℝ ∞ c.tip x :=
  contDiffAt_id.prodMk (c.cd_dep hx)

private lemma ev_dep (hx : c.dep x < 1) : ∀ᶠ y in 𝓝 x, c.dep y < 1 :=
  c.cont.continuousAt.eventually (gt_mem_nhds hx)

private lemma hood (hx : 0 < c.dep x) : s ∈ 𝓝 x :=
  (c.cont.continuousAt.eventually (le_mem_nhds hx)).mono fun _ => c.mem.mpr

private lemma tendsto_step (hx : c.dep x < 1)
    {t : ℝ} (ht : t ∈ Seeley.touch (c.dep x)) :
    Tendsto c.step (𝓝[half] (x, t)) (𝓝[s] (c.step (x, t))) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(c.cd_step hx t).continuousAt.continuousWithinAt, ?_⟩
  have h : ∀ᶠ q in 𝓝 (x, t), c.dep q.1 < 1 ∧ q.2 < 1 :=
    (continuous_fst.continuousAt.eventually (c.ev_dep hx)).and
      (continuous_snd.continuousAt.eventually (gt_mem_nhds (c.touch_lt hx ht)))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q h hq
  exact c.step_mem h.1 hq.2 h.2

private lemma ev_tip (hx : c.dep x < 1) {P : E × ℝ → Prop}
    (h : ∀ t ∈ Seeley.touch (c.dep x), ∀ᶠ q in 𝓝[half] (x, t), P q) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Seeley.touch (c.dep y), P (y, t) := by
  have h' := Seeley.eventually_touch h
  rw [univ_prod_univ, nhdsWithin_univ] at h'
  exact (c.cd_tip hx).continuousAt.eventually h'

lemma touch_upper {P : E → Prop} (h : ∀ y ∈ c.touch x, ∀ᶠ z in 𝓝[s] y, P z) :
    ∀ᶠ x' in 𝓝 x, ∀ y ∈ c.touch x', P y := by
  rcases lt_or_ge 0 (c.dep x) with hx|hx
  · rw [c.touch_eq (c.mem.mpr hx.le)] at h
    have hx' := h x rfl
    rw [nhdsWithin_eq_nhds.mpr (c.hood hx)] at hx'
    filter_upwards [hx', c.hood hx] with y hy hmem
    rw [c.touch_eq hmem]
    rintro z rfl; exact hy
  · have hx' := hx.trans_lt zero_lt_one
    have g := c.ev_tip (P := P ∘ c.step) hx' fun t ht =>
      (c.tendsto_step hx' ht).eventually (h _ (c.step_touch hx' ht))
    filter_upwards [g, c.ev_dep hx'] with y hy hmem
    rw [c.touch_collar hmem]
    rintro _ ⟨t, ht, rfl⟩
    exact hy t ht

lemma extend_eventuallyEq (h : ∀ y ∈ c.touch x, f =ᶠ[𝓝[s] y] g) :
    c.extend f =ᶠ[𝓝 x] c.extend g :=
  (c.touch_upper h).mono fun _ h => c.extend_congr fun _ => h _

end upper

private lemma cd_pull {k : ℕ∞ω} (hk : k ≤ ∞)
    (hx : c.dep x < 1)
    (h : ∀ y ∈ c.touch x, ContDiffWithinAt ℝ k f s y) :
    ∀ t ∈ Seeley.touch (c.dep x), ContDiffWithinAt ℝ k (f ∘ c.step) half (x, t) :=
  fun t ht => (h _ (c.step_touch hx ht)).comp_of_preimage_mem_nhdsWithin _
    (((c.cd_step hx t).of_le hk).contDiffWithinAt)
    (c.tendsto_step hx ht self_mem_nhdsWithin)

private lemma collar_eq (hx : c.dep x < 1) :
    c.extend f =ᶠ[𝓝 x] (Seeley.extend (f ∘ c.step)) ∘ c.tip :=
  (c.ev_dep hx).mono fun _ => c.extend_collar

private lemma interior_eq (hx : 0 < c.dep x) :
    c.extend f =ᶠ[𝓝 x] f :=
  (show ∀ᶠ y in 𝓝 x, y ∈ s from c.hood hx).mono fun _ => c.extend_eq

private lemma self_touch (hx : 0 < c.dep x) : x ∈ c.touch x := by
  rw [c.touch_eq (c.mem.mpr hx.le)]
  exact rfl

section regularity
variable [Seeley.Theory]

lemma cd_extend {k : ℕ∞ω} (hk : k ≤ ∞)
    (h : ∀ y ∈ c.touch x, ContDiffWithinAt ℝ k f s y) :
    ContDiffAt ℝ k (c.extend f) x := by
  rcases lt_or_ge 0 (c.dep x) with hx|hx
  · exact ((h _ (c.self_touch hx)).contDiffAt (c.hood hx)).congr_of_eventuallyEq
      (c.interior_eq hx)
  · have hx' := hx.trans_lt zero_lt_one
    have hp := Seeley.contDiffAt_extend hk (c.cd_pull hk hx' h)
    exact (hp.comp (f := c.tip) x ((c.cd_tip hx').of_le hk)).congr_of_eventuallyEq
      (c.collar_eq hx')

lemma cd_extend_here {k : ℕ∞ω} (hk : k ≤ ∞)
    (hx : x ∈ s) (h : ContDiffWithinAt ℝ k f s x) :
    ContDiffAt ℝ k (c.extend f) x :=
  c.cd_extend hk (by simpa only [c.touch_eq hx, forall_eq, mem_singleton_iff])

lemma ev_cd_extend {k : ℕ∞ω} (hk : k ≤ ∞)
    (h : ∀ y ∈ c.touch x, ∀ᶠ z in 𝓝[s] y, ContDiffWithinAt ℝ k f s z) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k (c.extend f) y :=
  (c.touch_upper h).mono fun _ => c.cd_extend hk

lemma smooth_extend (h : ∀ y ∈ c.touch x, SmoothNear f y) :
    SmoothNear (c.extend f) x :=
  c.ev_cd_extend le_rfl fun y hy =>
    ((h y hy).eventually.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.cd.contDiffWithinAt

lemma smooth_extend_here (hx : x ∈ s) (h : SmoothNear f x) :
    SmoothNear (c.extend f) x :=
  c.smooth_extend (by simpa only [c.touch_eq hx, forall_eq, mem_singleton_iff])

lemma clean_extend (f : E → F) : Clean s (c.extend f) := by
  intro x hx k hk h
  rw [← c.extend_of_eqOn (c.eqOn_extend f)]
  refine c.ev_cd_extend hk ?_
  simpa only [c.touch_eq hx, forall_eq, mem_singleton_iff]

end regularity

section estimate

private lemma geom_bound (k : ℕ) (hx : c.dep x < 1) :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
      ∀ᶠ y in 𝓝 x,
        jnorm k c.tip y ≤ A ∧ ∀ t ∈ Seeley.touch (c.dep y), jnorm k c.step (y, t) ≤ B := by
  have hk := cast_le_infty k
  obtain ⟨B, hB⟩ := ((Seeley.touch_finite (c.dep x)).image (fun t =>
    jnorm k c.step (x, t))).bddAbove
  let a := 1 + jnorm k c.tip x
  refine ⟨max 1 a, max 1 (B+1), le_max_left .., le_max_left .., Eventually.and ?_ ?_⟩
  · have ha : jnorm k c.tip x < a := lt_add_of_pos_left _ one_pos
    exact ((c.cd_tip hx).of_le hk).continuousAt_jnorm.eventually
      (ge_mem_nhds (ha.trans_le (le_max_right ..)))
  · refine c.ev_tip (P := fun p => jnorm k c.step p ≤ _) hx fun t ht => ?_
    have hb : jnorm k c.step (x, t) ≤ B := hB ⟨t, ht, rfl⟩
    refine mem_nhdsWithin_of_mem_nhds ?_
    exact ((c.cd_step hx t).of_le hk).continuousAt_jnorm.eventually
      (ge_mem_nhds ((hb.trans_lt (lt_add_one _)).trans_le (le_max_right ..)))

private lemma estimate_pull {k : ℕ} (hx : c.dep x < 1) {B : ℝ} (hb : 1 ≤ B)
    (hstep : ∀ t ∈ Seeley.touch (c.dep x), jnorm k c.step (x, t) ≤ B)
    (h : ∀ y ∈ c.touch x, ContDiffWithinAt ℝ k f s y)
    {M : ℝ} (hm : 0 ≤ M) (hM : ∀ y ∈ c.touch x, jnormWithin k f s y ≤ M) :
    ∀ t ∈ Seeley.touch (c.dep x),
      jnormWithin k (f ∘ c.step) half (x, t) ≤ k.factorial * M * B^k := by
  intro t ht
  have hd := (c.cd_step hx t).of_le (cast_le_infty k)
  have hq : (x, t) ∈ half := ⟨mem_univ _, Seeley.nonneg_of_mem ht⟩
  have hu : UniqueDiffOn ℝ (half (E := E)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)
  have hy := c.step_touch hx ht
  refine (jnormWithin_comp hu c.uniq hq (h _ hy) hd.contDiffWithinAt
    (c.tendsto_step hx ht self_mem_nhdsWithin)).trans ?_
  rw [jnormWithin_eq_jnorm hu hq hd]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hM _ hy) (by positivity))
    (pow_le_pow_left₀ (by positivity) (max_le hb (hstep t ht)) _)
    (by positivity) (by positivity)

variable [Seeley.Theory]

/-- Locally uniform estimate by the largest jet at any sample. -/
lemma local_estimate (k : ℕ) (x : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ∀ f : E → F,
        (∀ z ∈ c.touch y, ContDiffWithinAt ℝ k f s z) →
        ∀ M : ℝ, 0 ≤ M → (∀ z ∈ c.touch y, jnormWithin k f s z ≤ M) →
        jnorm k (c.extend f) y ≤ C * M := by
  rcases lt_or_ge 0 (c.dep x) with hx|hx
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [c.cont.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    intro f h M hm hM
    have ht := c.self_touch hy
    have hf := (h _ ht).contDiffAt (c.hood hy)
    rw [one_mul, jnorm_congr (c.interior_eq hy),
      ← jnormWithin_eq_jnorm c.uniq (c.touch_subset y ht) hf]
    exact hM _ ht
  · have hx' := hx.trans_lt zero_lt_one
    obtain ⟨A, B, hA, hB, g⟩ := c.geom_bound k hx'
    have ha := zero_lt_one.trans_le hA
    have hb := zero_lt_one.trans_le hB
    have hc := zero_lt_one.trans_le (Seeley.cost_one_le k)
    have hkf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
    refine ⟨k.factorial * (Seeley.cost k * (k.factorial * B^k)) * A^k, by positivity, ?_⟩
    filter_upwards [g, c.ev_dep hx'] with y gy hy
    intro f h M hm hM
    have hk := cast_le_infty k
    have hp := c.cd_pull hk hy h
    have he := Seeley.jnorm_extend_le hp (B := k.factorial * M * B^k) (by positivity)
      (c.estimate_pull hy hB gy.2 h hm hM)
    rw [jnorm_congr (c.collar_eq hy)]
    refine (jnorm_comp (f := c.tip) (Seeley.contDiffAt_extend hk hp)
      ((c.cd_tip hy).of_le hk)).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left he hkf.le)
      (pow_le_pow_left₀ (by positivity) (max_le hA gy.1) _)
      (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)

end estimate

section ultra
open Ultra.NearJet.Extensions
variable {p : Hy E} {u : Hy (E → F)}

lemma near_touch (hp : Near (𝓝 x) p)
    {y : Hy E} (hy : Ev (y ∈ c.touch p)) :
    ∃ a ∈ c.touch x, Near (𝓝[s] a) y := by
  have h : Near (𝓝ˢ (c.touch x)) y := by
    intro U hU
    have he := hp.ev (c.touch_upper (P := fun z => z ∈ U) fun a ha =>
      mem_nhdsWithin_of_mem_nhds (mem_nhdsSet_iff_forall.mp hU a ha))
    exact (he.and hy).mono fun h => h.1 _ h.2
  obtain ⟨a, ha, hn⟩ := (near_set_iff (c.touch_finite x).isCompact y).mp h
  exact ⟨a, ha, tendsto_nhdsWithin_iff.mpr ⟨hn, hy.mono fun h => c.touch_subset _ h⟩⟩

lemma near_touch_here (hx : x ∈ s) (hp : Near (𝓝 x) p)
    {y : Hy E} (hy : Ev (y ∈ c.touch p)) :
    Near (𝓝[s] x) y := by
  simpa only [c.touch_eq hx, mem_singleton_iff, exists_eq_left] using c.near_touch hp hy

variable [Seeley.Theory] {k : ℕ} {σ : Hy ℝ}

lemma smooth_hy_extend
    (h : ∀ y : Hy E, Ev (y ∈ c.touch p) → Ev (SmoothNear u y)) :
    Ev (SmoothNear (c.extend u) p) := by
  have h' : Ev (∀ y ∈ c.touch p, SmoothNear u y) :=
    ev_forall.mpr fun y => ev_imp.mpr (h y)
  exact h'.mono fun g => c.smooth_extend g

lemma smooth_hy_extend_here (hx : x ∈ s) (hp : Near (𝓝 x) p)
    (h : ∀ y : Hy E, Near (𝓝[s] x) y → Ev (SmoothNear u y)) :
    Ev (SmoothNear (c.extend u) p) :=
  c.smooth_hy_extend fun y hy => h y (c.near_touch_here hx hp hy)

/-- Any scale predicate stable under ≲ propagates from sample points. -/
lemma estimate_hy_within (hp : Near (𝓝 x) p)
    (P : Hy ℝ → Prop) (h0 : P 0)
    (hP : ∀ a b : Hy ℝ, a ≲ b → P b → P a)
    (h : ∀ y : Hy E, Ev (y ∈ c.touch p) →
      Ev (ContDiffWithinAt ℝ k u s y) ∧ P (jnormWithin k u s y)) :
    Ev (ContDiffAt ℝ k (c.extend u) p) ∧ P (jnorm k (c.extend u) p) := by
  have hd : Ev (∀ y ∈ c.touch p, ContDiffWithinAt ℝ k u s y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => (h y hy).1
  refine ⟨hd.mono fun g => c.cd_extend (cast_le_infty k) g, ?_⟩
  obtain ⟨C, _, he⟩ := c.local_estimate (F := F) k x
  suffices ∃ M : Hy ℝ, P M ∧
      Ev (0 ≤ M ∧ ∀ y ∈ c.touch p, jnormWithin k u s y ≤ M) by
    obtain ⟨M, hm, hM⟩ := this
    refine hP _ M (.of_at C ?_) hm
    filter_upwards [hp.ev he, hd, hM] with i he hd hm
    rw [abs_of_nonneg (jnorm_nonneg ..), abs_of_nonneg hm.1]
    exact he _ hd _ hm.1 hm.2
  by_cases hn : Ev ((c.touch p).Nonempty)
  · have hmax : Ev (∃ y ∈ c.touch p, ∀ z ∈ c.touch p,
        jnormWithin k u s z ≤ jnormWithin k u s y) :=
      hn.mono fun h => exists_max_image _ _ (c.touch_finite _) h
    obtain ⟨y, hy⟩ := ev_exists.mp hmax
    exact ⟨_, (h y hy.left).2, hy.mono fun h => ⟨jnormWithin_nonneg .., h.2⟩⟩
  · exact ⟨0, h0, (ev_not.mpr hn).mono fun h => ⟨le_rfl, fun y hy => (h ⟨y, hy⟩).elim⟩⟩

lemma estimate_hy (hp : Near (𝓝 x) p)
    (P : Hy ℝ → Prop) (h0 : P 0)
    (hP : ∀ a b : Hy ℝ, a ≲ b → P b → P a)
    (h : ∀ y : Hy E, Ev (y ∈ c.touch p) →
      Ev (ContDiffAt ℝ k u y) ∧ P (jnorm k u y)) :
    Ev (ContDiffAt ℝ k (c.extend u) p) ∧ P (jnorm k (c.extend u) p) := by
  apply c.estimate_hy_within hp P h0 hP
  intro y hy
  obtain ⟨hd, hb⟩ := h y hy
  refine ⟨hd.mono fun h => h.contDiffWithinAt, hP _ _ (.of_ev_eq ?_) hb⟩
  exact (hd.and hy).mono fun h => jnormWithin_eq_jnorm c.uniq (c.touch_subset _ h.2) h.1

lemma jetAt_extend {b : Budget} (hp : Near (𝓝 x) p)
    (h : ∀ y : Hy E, Ev (y ∈ c.touch p) → JetAt b k σ u y) :
    JetAt b k σ (c.extend u) p := by
  obtain ⟨hd, hb⟩ := c.estimate_hy (u := u) (k := k) hp (fun a => a ≲[b] σ)
    (b.of_bound .zero) (fun _ _ he => (b.of_bound he).trans)
    fun y hy => ⟨(h y hy).cd, (h y hy).bound⟩
  exact ⟨hd, hb⟩

lemma jetAt_extend_here {b : Budget} (hx : x ∈ s) (hp : Near (𝓝 x) p)
    (h : ∀ y : Hy E, Near (𝓝[s] x) y → JetAt b k σ u y) :
    JetAt b k σ (c.extend u) p :=
  c.jetAt_extend hp fun y hy => h y (c.near_touch_here hx hp hy)

lemma little_extend (hp : Near (𝓝 x) p)
    (h : ∀ y : Hy E, Ev (y ∈ c.touch p) →
      Ev (ContDiffAt ℝ k u y) ∧ jnorm k u y ≺₀ σ) :
    Ev (ContDiffAt ℝ k (c.extend u) p) ∧ jnorm k (c.extend u) p ≺₀ σ :=
  c.estimate_hy hp (fun a => a ≺₀ σ) Little.zero (fun _ _ => Bound.trans_little) h

lemma little_extend_here (hx : x ∈ s) (hp : Near (𝓝 x) p)
    (h : ∀ y : Hy E, Near (𝓝[s] x) y →
      Ev (ContDiffAt ℝ k u y) ∧ jnorm k u y ≺₀ σ) :
    Ev (ContDiffAt ℝ k (c.extend u) p) ∧ jnorm k (c.extend u) p ≺₀ σ :=
  c.little_extend hp fun y hy => h y (c.near_touch_here hx hp hy)

lemma nearJet_extend (hp : Near (𝓝 x) p)
    (h : ∀ a ∈ c.touch x, ∀ y : Hy E,
      Near (𝓝[s] a) y → NearJet k u f y a) :
    NearJet k (c.extend u) (c.extend f) p x := by
  have h0 : ContDiffAt ℝ k (c.extend f) x :=
    c.cd_extend (cast_le_infty k) fun a ha =>
      (h a ha a (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds, Eventually.of_forall fun _ => c.touch_subset x ha⟩)).cd₀.contDiffWithinAt
  have hsub : NearJet k (c.extend (u - f)) (fun _ => 0) p x := by
    suffices Ev (ContDiffAt ℝ k (c.extend (u - f)) p) ∧
        jnorm k (c.extend (u - f)) p ≺₀ 1 by
      exact .of_jnorm hp this.1 (near_zero_iff.mpr (little_one_iff.mp this.2))
    apply c.little_extend hp
    intro y hy
    obtain ⟨a, ha, hn⟩ := c.near_touch hp hy
    have hj := h a ha y hn
    exact ⟨(hj.sub (hj.cd₀.nearJet hj.point)).cd,
      little_one_iff.mpr (near_zero_iff.mp hj.jnorm_sub)⟩
  simpa only [extend_sub, Pi.sub_apply, sub_add_cancel, zero_add] using hsub.add (h0.nearJet hp)

lemma nearJet_extend_here (hx : x ∈ s) (hp : Near (𝓝 x) p)
    (h : ∀ y : Hy E, Near (𝓝[s] x) y → NearJet k u f y x) :
    NearJet k (c.extend u) (c.extend f) p x :=
  c.nearJet_extend hp (by simpa only [c.touch_eq hx, mem_singleton_iff, forall_eq])

end ultra

section param

/-- Additional parameters. -/
def prod : ExtCollar (s ×ˢ (univ : Set G)) where
  dep p := c.dep p.1
  step q := (c.step (q.1.1, q.2), q.1.2)
  uniq := c.uniq.prod uniqueDiffOn_univ
  mem := by intro x; simp only [mem_prod, mem_univ, and_true, c.mem]
  cont := c.cont.comp continuous_fst
  cd_dep := by intro p hp; exact (c.cd_dep hp).comp _ contDiffAt_fst
  cd_step := by
    intro p hp t
    exact ((c.cd_step hp t).comp (p, t) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).prodMk
      contDiffAt_fst.snd
  step_id := by intro p hp; rw [c.step_id hp]
  dep_step := by intro _ _ hp ht; exact c.dep_step hp ht

lemma extend_prod (f : E × G → F) (p : E × G) :
    c.prod.extend f p = c.extend (fun x => f (x, p.2)) p.1 := by
  unfold extend
  rw [show c.prod.dep p = c.dep p.1 from rfl]
  split <;> rfl

lemma touch_prod (p : E × G) :
    c.prod.touch p = (fun x => (x, p.2)) '' c.touch p.1 := by
  unfold touch
  rw [show c.prod.dep p = c.dep p.1 from rfl]
  split
  · rw [image_singleton]
  · rw [image_image]; rfl

end param

end ExtCollar

/-! ## Drum collars -/

namespace Drum

variable (d : Drum)

/-- Normal step (at normalized depth) on the base. -/
def shift (q : V 3 × ℝ) : V 3 :=
  d.project q.1 + (q.2 * d.width) • d.normal (d.project q.1)

def baseCollar : ExtCollar d.base where
  dep x := d.depth x / d.width
  step := d.shift
  uniq := d.uniqueDiffOn_base
  mem := by intro x; rw [mem_base, le_div_iff₀ d.width_pos, zero_mul]
  cont := d.continuous_depth.div_const _
  cd_dep := by
    intro x hx; rw [div_lt_one d.width_pos] at hx
    exact (contDiffAt_depth' hx).div_const _
  cd_step := by
    intro x hx t; rw [div_lt_one d.width_pos] at hx
    have hp : ContDiffAt ℝ ∞ (d.project ∘ Prod.fst) (x, t) :=
      (contDiffAt_project' hx).comp _ contDiffAt_fst
    exact hp.add ((contDiffAt_snd.mul contDiffAt_const).smul
      (d.contDiff_normal.contDiffAt.comp _ hp))
  step_id := by
    intro x hx; rw [div_lt_one d.width_pos] at hx
    rw [shift, div_mul_cancel₀ _ d.width_pos.ne', step_project hx]
  dep_step := by
    intro x t hx ht; rw [div_lt_one d.width_pos] at hx
    have h := mul_lt_of_lt_one_left d.width_pos ht
    rw [shift, depth_step (project_mem hx) h, mul_div_cancel_right₀ _ d.width_pos.ne']

def collar : ExtCollar d.tube where
  dep p := d.baseCollar.dep (sp p)
  step q := tx (q.1 0) (d.baseCollar.step (sp q.1, q.2))
  uniq := d.uniqueDiffOn_tube
  mem := d.baseCollar.mem
  cont := d.baseCollar.cont.comp continuous_sp
  cd_dep := fun hx => (d.baseCollar.cd_dep hx).comp _ contDiff_sp.contDiffAt
  cd_step := by
    intro p hp t
    exact ((contDiff_apply ℝ ℝ 0).contDiffAt.comp _ contDiffAt_fst).tx
      ((d.baseCollar.cd_step hp t).comp (p, t)
        ((contDiff_sp.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
  step_id := by intro p hp; rw [d.baseCollar.step_id hp, tx_sp]
  dep_step := by intro p t hp ht; rw [sp_tx, d.baseCollar.dep_step hp ht]

/-- Extend from base. See the generic `ExtCollar` lemmas: e.g.
`d.baseCollar.extend_eq` on base. -/
abbrev extendBase (f : V 3 → F) := d.baseCollar.extend f

/-- Extend from tube. See the generic `ExtCollar` lemmas: e.g.
`d.collar.extend_eq` on the tube. -/
abbrev extend (f : V 4 → F) := d.collar.extend f

lemma extend_sp (f : V 4 → F) (p : V 4) :
    d.extend f p = d.extendBase (f ∘ tx (p 0)) (sp p) := by
  unfold extend extendBase ExtCollar.extend
  rw [show d.collar.dep p = d.baseCollar.dep (sp p) from rfl]
  split
  · rw [Function.comp_apply, tx_sp]
  · rfl

lemma touch_sp (p : V 4) :
    d.collar.touch p = tx (p 0) '' d.baseCollar.touch (sp p) := by
  unfold ExtCollar.touch
  rw [show d.collar.dep p = d.baseCollar.dep (sp p) from rfl]
  split
  · rw [image_singleton, tx_sp]
  · rw [image_image]; rfl

lemma extend_tx (f : V 4 → F) (t : ℝ) (x : V 3) :
    d.extend f (tx t x) = d.extendBase (f ∘ tx t) x := by
  rw [extend_sp, sp_tx, tx_zero]

lemma touch_tx (t : ℝ) (x : V 3) :
    d.collar.touch (tx t x) = tx t '' d.baseCollar.touch x := by
  rw [touch_sp, sp_tx, tx_zero]

end Drum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
