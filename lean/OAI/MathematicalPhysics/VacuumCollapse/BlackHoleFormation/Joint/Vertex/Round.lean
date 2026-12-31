module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Frame
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Boost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Roundness across scales

Cf. manuscript subsection “Comparing frames and separating points”.
Abstract version isolating the dyadic step: round models at every
concentric scale are stable under pointwise limits of uniformly bounded
families (`compact`). They imply continuity at center with a common modulus,
by iterating an upper estimate (`Regular.tends`). They also give a lower
estimate in the following qualitative sense: if the image spans at some
scale then it spans at every smaller scale and no point other than the
center maps to zero (`Regular.separates`). This suffices thanks to stability.

Apply to coordinates in frames on a fixed ball. They have such models
since changing frame there is linear. At a nearby center, *the log of the
map* has round models and serves as a proxy (`Link`). This gives continuous
convergence. Apply the lower estimate at center to get openness, then
nearby too to get injectivity (see `root`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Round

set_option autoImplicit false

noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-! ## Comparing one scale -/

abbrev Op := X →L[ℝ] X

/-- Round at one scale (in some linear coordinates on target). -/
def Scale (x : X) (r : ℝ) (f : X → X) (A : Op) :=
  ∀ w : X, ‖w‖ ≤ 1 → ∃ v, ‖v - w‖ ≤ 1/16 ∧ f (x + r • w) = A v

def Bounded (x : X) (r : ℝ) (f : X → X) (b : ℝ) :=
  ∀ y, dist y x ≤ r → ‖f y‖ ≤ b

/-- Image spans. -/
def Full (x : X) (r : ℝ) (f : X → X) :=
  ∀ L : X →L[ℝ] ℝ, (∀ y, dist y x ≤ r → L (f y) = 0) → L = 0

variable {x y : X} {r : ℝ}

lemma inBall (x : X) (hr : 0 < r) {w : X} (h : ‖w‖ ≤ 1) :
    dist (x + r • w) x ≤ r := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le h

lemma coords (hr : 0 < r) (hy : dist y x ≤ r) :
    ∃ w : X, ‖w‖ ≤ 1 ∧ dist y x = r * ‖w‖ ∧ y = x + r • w := by
  refine ⟨r⁻¹ • (y - x), ?_⟩
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← dist_eq_norm, inv_mul_le_iff₀ hr,
    mul_one, mul_inv_cancel_left₀ hr.ne', smul_inv_smul₀ hr.ne']
  simp [hy]

lemma net {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : X →L[ℝ] F}
    {d e b : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hb : 0 ≤ b)
    (h : ∀ w : X, ‖w‖ = 1 → ∃ v, ‖v - d • w‖ ≤ e ∧ ‖A v‖ ≤ b) :
    (d - e) * ‖A‖ ≤ b := by
  have : ‖d • A‖ ≤ b + e * ‖A‖ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w hw => ?_
    obtain ⟨v, hv, h⟩ := h w hw
    change ‖d • A w‖ ≤ _
    rw [← map_smul, mul_comm e]
    refine (norm_le_insert' _ (A v)).trans (add_le_add h ?_)
    rw [norm_sub_rev, ← map_sub]
    exact A.le_of_opNorm_le_of_le le_rfl hv
  rw [norm_smul, Real.norm_of_nonneg hd] at this
  rwa [sub_mul, sub_le_iff_le_add]

lemma net_zero {L : X →L[ℝ] ℝ} {d e : ℝ} (he : 0 ≤ e) (hd : e < d)
    (h : ∀ w : X, ‖w‖ = 1 → ∃ v, ‖v - d • w‖ ≤ e ∧ L v = 0) :
    L = 0 := by
  by_contra ne
  refine (mul_pos (sub_pos.mpr hd) (norm_pos_iff.mpr ne)).not_ge
    (net (he.trans hd.le) he le_rfl ?_)
  simpa using h

namespace Scale

variable {f : X → X} {A : Op} (hr : 0 < r) (h : Scale x r f A) {b : ℝ}
include hr h

lemma norm_le (hb : Bounded x r f b) : ‖A‖ ≤ (16/15) * b := by
  have b0 : 0 ≤ b := (norm_nonneg _).trans (hb x (by simpa using hr.le))
  suffices (1 - 1/16) * ‖A‖ ≤ b by linarith
  refine net zero_le_one (by norm_num) b0 fun w hw => ?_
  obtain ⟨v, hv, e⟩ := h w hw.le
  refine ⟨v, ?_, ?_⟩
  · simpa using hv
  · rw [← e]
    exact hb _ (inBall _ hr hw.le)

lemma half (hb : Bounded x r f b) : Bounded x (r/2) f ((3/5) * b) := by
  intro y hy
  obtain ⟨w, hw, hd, rfl⟩ := coords hr (hy.trans (half_le_self hr.le))
  obtain ⟨v, hv, e⟩ := h w hw
  have : ‖w‖ ≤ 1 / 2 := (mul_le_mul_iff_right₀ hr).mp (by linarith)
  have hv' : ‖v‖ ≤ 9 / 16 := by linarith [norm_le_insert' v w]
  rw [e]
  exact (A.le_of_opNorm_le_of_le (h.norm_le hr hb) hv').trans (by linarith)

lemma lower (hf : Full x r f) : Full x (r/2) f := by
  intro L hl
  have z : L.comp A = 0 := by
    refine net_zero (d := 1/2) (e := 1/16) (by norm_num) (by norm_num) fun w hw => ?_
    have u : ‖(1/2 : ℝ) • w‖ = 1/2 := by rw [norm_smul, hw]; norm_num
    obtain ⟨v, hv, e⟩ := h _ (u.trans_le (by norm_num))
    refine ⟨v, hv, ?_⟩
    change L (A v) = 0
    rw [← e]
    apply hl
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, u, Real.norm_of_nonneg hr.le]
    linarith
  apply hf
  intro y hy
  obtain ⟨w, hw, -, rfl⟩ := coords hr hy
  obtain ⟨v, -, e⟩ := h w hw
  rw [e]
  exact congrArg (· v) z

lemma injective (hf : Full x r f) : Function.Injective A := by
  change Function.Injective A.toLinearMap
  rw [LinearMap.injective_iff_surjective, ← LinearMap.dualMap_injective_iff,
    ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro L hl
  suffices LinearMap.toContinuousLinearMap L = 0 from congrArg (·.toLinearMap) this
  apply hf
  intro y hy
  obtain ⟨w, hw, -, rfl⟩ := coords hr hy
  obtain ⟨v, -, e⟩ := h w hw
  rw [e]
  exact congrArg (· v) hl

end Scale

/-- All scales up to r are round. -/
def Regular (x : X) (r : ℝ) (f : X → X) :=
  ∀ t ∈ Ioc 0 r, ∃ A, Scale x t f A

private def rad (r : ℝ) (n : ℕ) := r * (1/2)^n

private lemma stage (hr : 0 < r) (n : ℕ) : rad r n ∈ Ioc 0 r :=
  ⟨by unfold rad; positivity, mul_le_of_le_one_right hr.le (pow_le_one₀
    (by norm_num) (by norm_num))⟩

private lemma step (n : ℕ) : rad r (n+1) = rad r n / 2 := by
  unfold rad
  rw [pow_succ, ← mul_assoc, mul_one_div]

namespace Regular

variable {f : X → X}

lemma separates (hr : 0 < r) (h : Regular x r f) (hf : Full x r f)
    (hy : dist y x ≤ r) (eq : f y = 0) : y = x := by
  by_contra ne
  have lower (n : ℕ) : Full x (rad r n) f := by
    induction n with
    | zero => simpa [rad] using hf
    | succ n ih =>
      rw [step]
      exact (h _ (stage hr n)).elim fun _ s => s.lower (stage hr n).1 ih
  have t : Tendsto (rad r) atTop (𝓝 0) := by
    unfold rad
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
      (by norm_num) (by norm_num)).const_mul r
  have d := dist_pos.mpr ne
  obtain ⟨n, hn⟩ := (t.eventually (ge_mem_nhds d)).exists
  obtain ⟨A, s⟩ := h _ ⟨d, hy⟩
  have inj := s.injective d (fun _ hz => lower n _ fun _ hb => hz _ (hb.trans hn))
  obtain ⟨w, hw, hd, e⟩ := coords (y := y) d le_rfl
  obtain ⟨v, hv, p⟩ := s w hw
  have one : ‖w‖ = 1 := mul_left_cancel₀ d.ne' (hd.symm.trans (mul_one _).symm)
  have zero : v = 0 := inj (by rw [← p, ← e, eq, map_zero])
  rw [zero, zero_sub, norm_neg, one] at hv
  norm_num at hv

lemma tends {f : ℕ → X → X} {u : Ultrafilter ℕ} {b : ℝ}
    (hr : 0 < r) (h : ∀ᶠ i in u, Regular x r (f i) ∧ Bounded x r (f i) b) :
    Tendsto (fun p => f p.1 p.2) (u ×ˢ 𝓝 x) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3/5 : ℝ))
    (by norm_num) (by norm_num)).mul_const b
  rw [zero_mul] at t
  obtain ⟨n, hn⟩ := (t.eventually (gt_mem_nhds hε)).exists
  filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually
    (Metric.closedBall_mem_nhds x (stage hr n).1)] with p hp dp
  have hi k : Bounded x (rad r k) (f p.1) ((3/5)^k * b) := by
    induction k with
    | zero => simpa [rad] using hp.2
    | succ k ih =>
      rw [step, pow_succ', mul_assoc]
      exact (hp.1 _ (stage hr k)).elim fun _ s => s.half (stage hr k).1 ih
  simpa using (hi n p.2 dp).trans_lt hn

end Regular

/-! ## Limits under the roundness hypothesis -/

lemma pick {Y : Type} {u : Ultrafilter ℕ} {p : ℕ → Y → Prop}
    (h : ∀ᶠ i in u, ∃ y, p i y) : ∃ f : ℕ → Y, ∀ᶠ i in u, p i (f i) :=
  letI : Nonempty Y := h.exists.elim fun _ hi => hi.elim fun y _ => ⟨y⟩
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ => Classical.epsilon_spec⟩

variable {f : ℕ → X → X} {u : Ultrafilter ℕ} {b : ℝ}

lemma compact
    (h : ∀ᶠ i in u, Regular x r (f i) ∧ Bounded x r (f i) b) :
    ∃ g : X → X, Regular x r g ∧ ∀ y, dist y x ≤ r → Tendsto (fun i => f i y) u (𝓝 (g y)) := by
  let g y := limUnder u fun i => f i y
  have tg y (hy : dist y x ≤ r) : Tendsto (fun i => f i y) u (𝓝 (g y)) := by
    obtain ⟨_, t⟩ := Boost.limit (h.mono fun _ hi => hi.2 y hy)
    unfold g
    rwa [t.limUnder_eq]
  refine ⟨g, fun s hs => ?_, tg⟩
  obtain ⟨A, hA⟩ := pick (h.mono fun i hi => hi.1 s hs)
  obtain ⟨B, tB⟩ := Boost.limit ((hA.and h).mono fun _ hi =>
    hi.1.norm_le hs.1 (b := b) fun y hy => hi.2.2 y (hy.trans hs.2))
  refine ⟨B, fun w hw => ?_⟩
  obtain ⟨v, hv⟩ := pick (hA.mono fun _ hi => hi w hw)
  obtain ⟨v', tv⟩ := Boost.limit (hv.mono fun i hi =>
    (norm_le_insert' (v i) w).trans (add_le_add hw hi.1))
  exact ⟨v', le_of_tendsto (tv.sub tendsto_const_nhds).norm (hv.mono fun _ hi => hi.1),
    tendsto_nhds_unique_of_eventuallyEq (tg _ ((inBall _ hs.1 hw).trans hs.2))
      (((continuousAt_fst.clm_apply continuousAt_snd).tendsto).comp (tB.prodMk_nhds tv))
      (hv.mono fun _ hi => hi.2)⟩

/-- A proxy for the displacement at x (in application: a logarithm). -/
def Link (x : X) (r : ℝ) (f k : X → X) :=
  ∀ y, dist y x ≤ r → ‖k y - (f y - f x)‖ ≤ dist (f y) (f x) / 2

lemma Link.isolated {f k : X → X} (hk : Link x r f k) (reg : Regular x r k)
    (hr : 0 < r) (hit : f '' Metric.closedBall x r ∈ 𝓝 (f x)) (hy : dist y x ≤ r)
    (eq : f y = f x) : y = x := by
  have z : k y = 0 := by simpa [eq] using hk y hy
  refine reg.separates hr ?_ hy z
  intro L hL
  obtain ⟨d, hd, s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hit
  refine net_zero (half_pos hd).le (half_lt_self hd) fun w hw => ?_
  have e := inBall (f x) hd hw.le
  obtain ⟨v, hv, ev⟩ := s (Metric.mem_closedBall.mpr e)
  have hk := hk v (Metric.mem_closedBall.mp hv)
  rw [ev, add_sub_cancel_left] at hk
  exact ⟨_, hk.trans (by gcongr), hL v (Metric.mem_closedBall.mp hv)⟩

lemma via_link {k : ℕ → X → X} {g : X → X} (hr : 0 < r)
    (tg : ∀ y, dist y x ≤ r → Tendsto (fun i => f i y) u (𝓝 (g y)))
    (h : ∀ᶠ i in u, Bounded x r (f i) b ∧ Link x r (f i) (k i) ∧ Regular x r (k i)) :
    Tendsto (fun p => f p.1 p.2) (u ×ˢ 𝓝 x) (𝓝 (g x)) ∧
    (g '' Metric.closedBall x r ∈ 𝓝 (g x) →
      ∀ y, dist y x ≤ r → g y = g x → y = x) := by
  have dx : dist x x ≤ r := by simpa using hr.le
  have hk : ∀ᶠ i in u, Regular x r (k i) ∧ Bounded x r (k i) (3 * b) := by
    filter_upwards [h] with i hi
    refine ⟨hi.2.2, fun y hy => ?_⟩
    have l := hi.2.1 y hy
    rw [dist_eq_norm] at l
    have e := (norm_sub_le _ _).trans (add_le_add (hi.1 y hy) (hi.1 x dx))
    exact (norm_le_insert' _ _).trans ((add_le_add e l).trans (by linarith))
  constructor
  · have t := (Regular.tends hr hk).norm.const_mul 2
    rw [norm_zero, mul_zero] at t
    refine (tendsto_iff_of_dist ?_).mpr ((tg x dx).comp tendsto_fst)
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ t
    filter_upwards [tendsto_fst.eventually h, tendsto_snd.eventually
      (Metric.closedBall_mem_nhds x hr)] with ⟨i, y⟩ hi hy
    change dist (f i y) (f i x) ≤ _
    have l := hi.2.1 y (Metric.mem_closedBall.mp hy)
    rw [norm_sub_rev, dist_eq_norm] at l
    rw [dist_eq_norm]
    linarith [norm_le_insert' (f i y - f i x) (k i y)]
  · obtain ⟨K, hK, tK⟩ := compact hk
    have link : Link x r g K := fun y hy =>
      le_of_tendsto_of_tendsto ((tK y hy).sub ((tg y hy).sub (tg x dx))).norm
        (((tg y hy).dist (tg x dx)).div_const _) (h.mono fun _ hi => hi.2.1 y hy)
    exact fun hit _ => link.isolated hK hr hit

/-- Normalize one of the scales. -/
def Unit (x : X) (r : ℝ) (f : X → X) :=
  ∀ w : X, ‖w‖ ≤ 1 → ‖f (x + r • w) - w‖ ≤ 1/16

lemma Unit.bounded {f : X → X} (hr : 0 < r) (h : Unit x r f) : Bounded x r f 2 := by
  intro y hy
  obtain ⟨w, hw, -, rfl⟩ := coords hr hy
  exact (norm_le_insert' _ w).trans ((add_le_add hw (h w hw)).trans (by norm_num))

public lemma converge {Y Z ι : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [RegularSpace Z] {x : Y} {l : Filter ι} [l.NeBot] {f : ι → Y → Z} {g : Y → Z}
    (h : ∀ᶠ y in 𝓝 x, Tendsto (fun p => f p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (g y))) :
    ContinuousAt g x := by
  intro V hv
  obtain ⟨U, hu, c, sub⟩ := exists_mem_nhds_isClosed_subset hv
  exact (h.and (spread (h.self_of_nhds.eventually (eventually_mem_set.mpr hu)))).mono
    fun _ ⟨t, e⟩ => sub (c.mem_of_tendsto t e)

lemma root (hr : 0 < r)
    (h : ∀ᶠ i in u, Regular x r (f i) ∧ Unit x r (f i))
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ r / 2)
    {k : X → ℕ → X → X}
    (link : ∀ᶠ y in 𝓝 x, ∀ᶠ i in u, Link y s (f i) (k y i) ∧ Regular y s (k y i))
    (m : ∀ᶠ p in u ×ˢ 𝓝 x, map (f p.1) (𝓝 p.2) = 𝓝 (f p.1 p.2)) :
    ∃ g : X → X, g x = 0 ∧
      (∀ᶠ y in 𝓝 x, Tendsto (fun p => f p.1 p.2) (u ×ˢ 𝓝 y) (𝓝 (g y))) ∧
      ∃ V ∈ 𝓝 x, InjOn g V := by
  have h' := h.mono fun _ hi => And.intro hi.1 (hi.2.bounded hr)
  obtain ⟨g, reg, tg⟩ := compact h'
  have full : Full x r g := by
    intro L hl
    refine net_zero (d := 1) (e := 1/16) (by norm_num) (by norm_num) fun w hw => ?_
    have e := inBall x hr hw.le
    refine ⟨_, ?_, hl _ e⟩
    rw [one_smul]
    exact le_of_tendsto ((tg _ e).sub tendsto_const_nhds).norm
      (h.mono fun _ hi => hi.2 w hw.le)
  have chase : ∀ᶠ y in 𝓝 x, Tendsto (fun p => f p.1 p.2) (u ×ˢ 𝓝 y) (𝓝 (g y)) ∧
      (g '' Metric.closedBall y s ∈ 𝓝 (g y) →
        ∀ z, dist z y ≤ s → g z = g y → z = y) := by
    filter_upwards [link, Metric.closedBall_mem_nhds x hs] with y link hy
    have sub z (hz : dist z y ≤ s) : dist z x ≤ r :=
      (dist_triangle _ y _).trans
        ((add_le_add (hz.trans hs') ((Metric.mem_closedBall.mp hy).trans hs')).trans
          (add_halves r).le)
    refine via_link (k := k y) (b := 2) hs (fun z hz => tg z (sub z hz)) ?_
    exact (h'.and link).mono fun _ hi => ⟨fun z hz => hi.1.2 z (sub z hz), hi.2⟩
  have t := chase.mono fun _ => And.left
  have z : g x = 0 := tendsto_nhds_unique t.self_of_nhds (Regular.tends hr h')
  have iso : ∀ᶠ y in 𝓝 x, g y = g x → y = x :=
    (eventually_mem_set.mpr (Metric.closedBall_mem_nhds x hr)).mono fun _ hy e =>
      reg.separates hr full (Metric.mem_closedBall.mp hy) (e.trans z)
  have bd := Metric.closedBall_mem_nhds x (half_pos hs)
  have hit := (image_near_limit t m iso bd).2
  have near := (converge t).tendsto.eventually (eventually_eventually_nhds.mpr hit)
  refine ⟨g, z, t, _, inter_mem bd (chase.and near), ?_⟩
  intro y hy w hw e
  have sub : Metric.closedBall x (s/2) ⊆ Metric.closedBall w s :=
    Metric.closedBall_subset_closedBall' (by
      rw [dist_comm]
      exact (add_le_add_right (Metric.mem_closedBall.mp hw.1) _).trans (add_halves _).le)
  exact hw.2.1.2 (mem_of_superset hw.2.2 (image_mono sub)) y
    (Metric.mem_closedBall.mp (sub hy.1)) e

/-! ## Selecting a round frame sequence -/

variable {c : Cell} {d : Device}

public lemma cancel {p : Frame} (det : p.A.det ≠ 0) (x : X) :
    p.A *ᵥ p.read d x = d.log p.p x := by
  rw [Frame.read, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det), one_mulVec]

lemma scale (δ : d.δ ≤ 1/16) {f : X → X} (g : Good c d f x r) (D : Matrix4) :
    ∃ A, Scale x r (fun y => D *ᵥ d.log (f x) (f y)) A := by
  obtain ⟨p, px, hp, h⟩ := g
  refine ⟨LinearMap.toContinuousLinearMap (mulVecLin (D * p.A)), fun w hw =>
    ⟨_, (h w hw).2.trans δ, ?_⟩⟩
  change _ = (D * p.A) *ᵥ _
  rw [← mulVec_mulVec, cancel hp.det, px]

/-- Select the patch frames. As soon as we can read them on local
neighborhoods and link short displacements by normal logarithms, we also
get a locally injective limit. -/
public theorem select {z : ℕ → Zoom}
    (δ : d.δ ≤ 1/16) (goods : GoodNear c d u z x) :
    ∃ b : ℕ → Frame, let h i := (b i).read d ∘ (z i).f
      (∀ᶠ i in u, (b i).p = (z i).f x ∧ (b i).Valid c) ∧
      Tendsto (fun p => h p.1 p.2) (u ×ˢ 𝓝 x) (𝓝 0) ∧
      (∀ᶠ p in u ×ˢ 𝓝 x, (b p.1).emit d (h p.1 p.2) = (z p.1).f p.2) ∧
      ∀ D : ℕ → X → Matrix4,
        (∀ᶠ p in u ×ˢ 𝓝 x, map (h p.1) (𝓝 p.2) = 𝓝 (h p.1 p.2)) →
        (∀ᶠ p in u ×ˢ 𝓝 (x,x), let i := p.1; let y := p.2.1; let v := p.2.2;
          ‖D i y *ᵥ d.log ((z i).f y) ((z i).f v) - (h i v - h i y)‖ ≤
            dist (h i v) (h i y) / 2) →
        ∃ H : X → X, H x = 0 ∧
          (∀ᶠ y in 𝓝 x, Tendsto (fun p => h p.1 p.2) (u ×ˢ 𝓝 y) (𝓝 (H y))) ∧
          ∃ V ∈ 𝓝 x, InjOn H V := by
  obtain ⟨r, hr, g⟩ := goods
  have gx := (tendsto_id.prodMk tendsto_const_nhds).eventually g
  obtain ⟨p, hp⟩ := pick (gx.mono fun i hi => hi r ⟨hr, le_rfl⟩)
  refine ⟨p, ?_⟩
  intro h
  have ok : ∀ᶠ i in u, Regular x r (h i) ∧ Unit x r (h i) := by
    filter_upwards [gx, hp] with i gi hi
    refine ⟨fun s hs => ?_, fun w hw => (hi.2.2 w hw).2.trans δ⟩
    simp only [h, Function.comp_def, Frame.read, hi.1]
    exact scale δ (gi s hs) _
  refine ⟨hp.mono fun _ hi => ⟨hi.1, hi.2.1⟩,
    Regular.tends hr (ok.mono fun _ hi => ⟨hi.1, hi.2.bounded hr⟩), ?_, ?_⟩
  · filter_upwards [tendsto_fst.eventually hp, tendsto_snd.eventually
      (Metric.closedBall_mem_nhds x hr)] with ⟨i, y⟩ hi hy
    obtain ⟨w, hw, -, rfl⟩ := coords hr (Metric.mem_closedBall.mp hy)
    change d.exp _ ((p i).A *ᵥ (p i).read d _) = _
    rw [cancel hi.2.1.det]
    exact (hi.2.2 w hw).1
  intro D m near
  obtain ⟨B, hB, V, hV, q⟩ := eventually_prod_iff.mp near
  obtain ⟨R, hR, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  let s := min (r/2) (R/2)
  have sr : s ≤ r := (min_le_left ..).trans (half_le_self hr.le)
  refine root hr ok (s := s) (lt_min (half_pos hr) (half_pos hR)) (min_le_left ..)
    (k := fun y i v => D i y *ᵥ d.log ((z i).f y) ((z i).f v)) ?_ m
  filter_upwards [Metric.closedBall_mem_nhds x (half_pos hR), spread g] with y hy gy
  filter_upwards [hB, (tendsto_id.prodMk tendsto_const_nhds).eventually gy] with i hi gi
  refine ⟨fun v hv => @q i hi (y, v) (sub ?_),
    fun t ht => scale δ (gi t ⟨ht.1, ht.2.trans sr⟩) (D i y)⟩
  rw [Metric.mem_closedBall, Prod.dist_eq]
  rw [Metric.mem_closedBall] at hy
  exact max_le (hy.trans (half_le_self hR.le))
    ((dist_triangle _ y _).trans
      ((add_le_add (hv.trans (min_le_right ..)) hy).trans (add_halves _).le))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Round
