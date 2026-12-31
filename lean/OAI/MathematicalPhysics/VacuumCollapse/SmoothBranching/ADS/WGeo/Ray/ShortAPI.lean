module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Short-leg estimates

Estimates for bounded length chords of the global ray flow of a compact
metric very close to empty. See e.g. ADS yearly (jets, incidence).
We state:

* `[ShortTheory]`: uniform C¹ estimates (joint in both times and the
  starting phase point), including at glancing. Higher orders in the
  globally smooth case. Linear error estimates.
* `[CrossTheory]`: smooth transverse crossing estimates for legs ending
  away from the wall. The **start** may be on the wall, so more precisely
  the smooth estimates are piecewise at the start. We also give C²
  regularity through that interface.

We formulate asymptotic assertions using `Close`. The quantitative
short-leg error estimate itself is ordinary real.

There are also consequences under `[FlowTheory] [ShortTheory]`,
including occupancy estimates for short rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open Set Filter Matrix
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Ultra

/-- Size of a metric perturbation, used together with regularity
through order `k`. -/
def Small (g : Metric) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ x : ℝ × V 4, 1/2 ≤ rad x.2 → rad x.2 ≤ 2 →
    jnorm k (lift g - lift empty) x ≤ ε

/-- Pair of annulus conditions in phase space. -/
structure band (r R : ℝ) (x : Space) : Prop where
  q : rad x.1 ∈ Icc r R
  p : rad x.2 ∈ Icc r R

lemma band.valid {r R : ℝ} {x : Space} (h : band r R x) (hr : 0 < r) : x ∈ valid :=
  ⟨rad_pos_iff.mp (hr.trans_le h.q.1), rad_pos_iff.mp (hr.trans_le h.p.1)⟩

/-- Region of short legs, with no restriction on center time. -/
def legs (T r R : ℝ) : Set Args :=
  {x | |x.2.1 - x.1| ≤ T ∧ band r R x.2.2}

structure Bounds (f : Args → Space) (k : ℕ) (T r R C : ℝ) : Prop where
  cd {x} : x ∈ legs T r R → ContDiffAt ℝ k f x
  jet {x} : x ∈ legs T r R → jnorm k f x ≤ C
  lip {x y} : x ∈ legs T r R → y ∈ legs T r R → ‖f x - f y‖ ≤ C * ‖x - y‖

/-- Phase space velocity at the end of the leg. -/
def speed (g : Metric) (s : Sense) (x : Args) : Space :=
  field g s x.2.1 (joint g s x)

/-- Regularity and error bounds relative to empty.
`C` for the perturbed quantities themselves; `δ` for the errors. -/
structure Estimates (g : Metric) (k : ℕ) (T r R C δ : ℝ) : Prop where
  flow (s) : Bounds (joint g s) k T r R C
  speed (s) : Bounds (speed g s) k T r R C
  flow_err (s) : Bounds (joint g s - joint empty s) k T r R δ
  speed_err (s) : Bounds (Ray.speed g s - Ray.speed empty s) k T r R δ

class ShortTheory : Prop where
  quantitative (k : ℕ) (hk : 1 ≤ k) (T r R : ℝ) (hr : 0 < r) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (g : Metric), Good g → g.Regular ((k:ℕ∞ω) + 1) →
      ∀ ε : ℝ, 0 < ε → ε < δ → Small g (k+1) ε → Estimates g k T r R C (C*ε)
  small {g : Hy Metric} (h : Close g) (ε : ℝ) (hε : 0 < ε) : Ev (Small g 2 ε)

namespace Close
export ShortTheory (small)
end Close

/-- Wall coordinate on legs: last component of initial position. -/
def wall (x : Args) : ℝ := reQ x.2.2.1

/-- Regularity germ and jet estimates through `k` on either side,
including extension to the boundary. -/
structure Cross (f : Args → Space) (x : Args) (k : ℕ) (C : ℝ) : Prop where
  cd : ContDiffAt ℝ 2 f x
  off : wall x ≠ 0 → ContDiffAt ℝ ∞ f x ∧ jnorm k f x ≤ C
  side (s : Sense) : ∃ F : Args → Space,
    ContDiffAt ℝ ∞ F x ∧ jnorm k F x ≤ C ∧
    ∀ᶠ y in 𝓝 x, 0 ≤ s.val * wall y → f y = F y ∧ jnorm 2 (f - F) y = 0

class CrossTheory : Prop where
  crossing {g : Hy Metric} (h : Close g)
    (k : ℕ) (T r R : ℝ) (hr : 0 < r) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ (s : Sense) (x : Args), x ∈ legs T r R →
      δ ≤ |reQ (joint g s x).1| → Cross (joint g s) x k C)

namespace Close
export CrossTheory (crossing)
end Close

/-! ## Consequences -/

section

variable {k : ℕ} {T r R C : ℝ} {f : Args → Space}

lemma Bounds.mono (h : Bounds f k T r R C) {C' : ℝ} (hle : C ≤ C') :
    Bounds f k T r R C' where
  cd := h.cd
  jet hx := (h.jet hx).trans hle
  lip hx hy := (h.lip hx hy).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

lemma Bounds.norm (h : Bounds f k T r R C) {x : Args} (hx : x ∈ legs T r R) :
    ‖f x‖ ≤ C := (norm_le_jnorm ..).trans (h.jet hx)

lemma Bounds.dnorm (h : Bounds f k T r R C) (hk : 1 ≤ k) {x : Args}
    (hx : x ∈ legs T r R) : ‖fderiv ℝ f x‖ ≤ C :=
  (fderiv_le_jnorm hk).trans (h.jet hx)

lemma Estimates.mono_err {g : Metric} {δ ε : ℝ} (h : Estimates g k T r R C δ)
    (hle : δ ≤ ε) : Estimates g k T r R C ε :=
  ⟨h.flow, h.speed, fun s => (h.flow_err s).mono hle, fun s => (h.speed_err s).mono hle⟩

end

lemma Close.short [ShortTheory] {g : Hy Metric} (h : Close g) (T r R : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → Ev (Estimates g 1 T r R C ε) := by
  obtain ⟨C, δ, hc, hd, he⟩ := ShortTheory.quantitative 1 le_rfl T r R hr
  refine ⟨C, hc, fun ε hε => ?_⟩
  obtain ⟨η, hη, hη'⟩ := exists_between (lt_min hd (div_pos hε hc))
  have le : C * η ≤ ε := by
    rw [mul_comm, ← le_div_iff₀ hc]
    exact hη'.le.trans (min_le_right ..)
  filter_upwards [h.good, h.small η hη] with i hg hs
  exact (he g hg hg.regular η hη (lt_of_lt_of_le hη' (min_le_left ..)) hs).mono_err le

lemma norm_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b C : ℝ} {f : ℝ → E} (f' : ℝ → E)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ uIcc a b, ‖f' t‖ ≤ C) (ha : f a = 0) :
    ‖f b‖ ≤ C * |b-a| := by
  have h := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  rwa [ha, sub_zero, Real.norm_eq_abs] at h

lemma Bounds.leg_lip {f : Args → Space} {k : ℕ} {T r R C : ℝ}
    (h : Bounds f k T r R C) {a b : ℝ} (ht : |b-a| ≤ T)
    {x y : Space} (hx : band r R x) (hy : band r R y) :
    ‖f (a,b,x) - f (a,b,y)‖ ≤ C * ‖x - y‖ := by
  refine (h.lip ⟨ht,hx⟩ ⟨ht,hy⟩).trans ?_
  have he : ‖((a,b,x) : Args) - (a,b,y)‖ = ‖x - y‖ := by
    rw [Prod.norm_def]
    change max ‖a-a‖ ‖(b,x)-(b,y)‖ = _
    rw [sub_self, norm_zero, max_eq_right (norm_nonneg _), Prod.norm_def]
    change max ‖b-b‖ ‖x-y‖ = _
    rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)]
  rw [he]

namespace Estimates

variable [FlowTheory] {k : ℕ} {g : Metric} {T r R C ε : ℝ}
  (h : Estimates g k T r R C ε) (hg : Good g)
  (hr : 0 < r) (s : Sense) {a b : ℝ} (ht : |b-a| ≤ T)
  {x y : Space}
include h hg hr ht

lemma chord (hx : band r R x) :
    ‖liftFlow g s a b x - liftFlow empty s a b x‖ ≤ ε * |b-a| := by
  have hn := (hx.valid hr).2
  refine norm_of_deriv (f := fun t => liftFlow g s a t x - liftFlow empty s a t x)
    (fun t => Ray.speed g s (a,t,x) - Ray.speed empty s (a,t,x))
    (fun t _ => (hg.liftFlow_deriv s a t hn).sub (empty_good.liftFlow_deriv s a t hn))
    ?_ ?_
  · intro t hta
    exact (h.speed_err s).norm ⟨(abs_sub_left_of_mem_uIcc hta).trans ht,hx⟩
  · rw [hg.liftFlow_self s a hn, empty_good.liftFlow_self s a hn, sub_self]

lemma chord_lip (hx : band r R x) (hy : band r R y) :
    ‖(liftFlow g s a b x - liftFlow empty s a b x) -
      (liftFlow g s a b y - liftFlow empty s a b y)‖ ≤ ε * ‖x-y‖ * |b-a| := by
  let f (z : Space) (t : ℝ) := liftFlow g s a t z - liftFlow empty s a t z
  let v := Ray.speed g s - Ray.speed empty s
  have d (z) (hz : band r R z) (t) : HasDerivAt (f z) (v (a,t,z)) t :=
    (hg.liftFlow_deriv s a t (hz.valid hr).2).sub
      (empty_good.liftFlow_deriv s a t (hz.valid hr).2)
  have h0 (z) (hz : band r R z) : f z a = 0 := by
    have hn := (hz.valid hr).2
    unfold f
    rw [hg.liftFlow_self s a hn, empty_good.liftFlow_self s a hn, sub_self]
  exact norm_of_deriv (f := fun t => f x t - f y t)
    (fun t => v (a,t,x) - v (a,t,y))
    (fun t _ => (d x hx t).sub (d y hy t))
    (fun _ hta => (h.speed_err s).leg_lip ((abs_sub_left_of_mem_uIcc hta).trans ht) hx hy)
    (by rw [h0 x hx, h0 y hy, sub_self])

end Estimates

/-! ## Occupancy -/

/-- Endpoint estimates for legs of length up to two with both initial
momenta of Euclidean norm one. In particular the initial direction can be
estimated from both endpoint positions. -/
structure Occupancy (p p' q q' : Point) (Δ : ℝ) : Prop where
  upper : dist q.1 q'.1 ≤ 10 * (dist p.1 p'.1 + |Δ| * dist p.2 p'.2)
  lower : |Δ| * dist p.2 p'.2 ≤ 10 * (dist p.1 p'.1 + dist q.1 q'.1)
  momentum : dist q.2 q'.2 ≤ 10 * (dist p.1 p'.1 + dist p.2 p'.2)

private lemma rad_dist {n : ℕ} (hn : n ≤ 4) (x y : V n) :
    rad (x - y) ≤ 2 * dist x y := by
  rw [dist_eq_norm]
  refine (rad_le _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  exact (Real.sqrt_le_sqrt h).trans (by rw [Real.sqrt_le_iff]; norm_num)

private lemma chord_tri {n : ℕ} (x y z : V n) :
    rad (x-z) ≤ rad (x-y) + rad (z-y) := by
  have e : x-z = (x-y) - (z-y) := by abel
  rw [e]
  exact rad_sub_le ..

lemma rad_frame (q : S3) (v : V 3) : rad (frame q.1 v) = rad v := by
  rw [rad, frame, dot_mulQ, q.2, dot_packQ, zero_mul, add_zero, mul_one, rad]

lemma rad_mulQ_sub (q : S3) (x y : V 4) :
    rad (mulQ q.1 x - mulQ q.1 y) = rad (x-y) := by
  rw [show mulQ q.1 x - mulQ q.1 y = mulQ q.1 (x-y) from (map_sub (leftQ q.1) x y).symm]
  rw [rad, dot_mulQ, q.2, one_mul, rad]

private lemma sin_lower {t : ℝ} (ht : |t| ≤ 2) : |t| ≤ 3 * |Real.sin t| := by
  have he : |Real.sin (|t|)| = |Real.sin t| := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, Real.sin_neg, abs_neg]
  rw [← he]
  have ht0 := abs_nonneg t
  rarith [le_abs_self (Real.sin |t|), Real.sin_ge_sub_cube ht0,
    pow_le_pow_left₀ ht0 ht 2 * ht0]

section

variable [FlowTheory] (s : Sense) (a b : ℝ)

lemma empty_dir_dist (q : S3) {ξ ξ' : V 3} (hu : rad ξ = 1) (hu' : rad ξ' = 1) :
    rad ((flow empty s a b (q,ξ)).1.1 - (flow empty s a b (q,ξ')).1.1) =
      |Real.sin (b-a)| * rad (ξ-ξ') := by
  have term (v : V 3) (hv : rad v = 1) :
      (flow empty s a b (q,v)).1.1 =
      Real.cos (b-a) • q.1 + Real.sin (b-a) • frame q.1 (s.val • v) := by
    have hn : v ≠ 0 := rad_pos_iff.mp (by rw [hv]; exact zero_lt_one)
    rw [flow_empty s a b hn]
    dsimp only
    rw [val_exp_mul q _ (rad_s_dir s hn), dir_eq hv]
  have fe (u v : V 3) : frame q.1 u - frame q.1 v = frame q.1 (u-v) := by
    rw [sub_eq_iff_eq_add, ← frame_add, sub_add_cancel]
  rw [term ξ hu, term ξ' hu', add_sub_add_left_eq_sub, ← smul_sub, fe, ← smul_sub, rad_smul,
    rad_frame, rad_smul, Sense.abs_val, one_mul]

lemma empty_pos_dist (q q' : S3) {ξ : V 3} (hx : ξ ≠ 0) :
    rad ((flow empty s a b (q,ξ)).1.1 - (flow empty s a b (q',ξ)).1.1) =
      rad (q.1-q'.1) := by
  rw [flow_empty s a b hx, flow_empty s a b hx]
  exact rad_mulQ_sub _ _ _

variable {p p' : Point} (hu : rad p.2 = 1) (hu' : rad p'.2 = 1)
include hu hu'

private lemma empty_upper :
    dist (flow empty s a b p).1 (flow empty s a b p').1 ≤
      2 * (dist p.1 p'.1 + |b-a| * dist p.2 p'.2) := by
  obtain ⟨q,ξ⟩ := p
  obtain ⟨q',ξ'⟩ := p'
  have hx : ξ' ≠ 0 := rad_pos_iff.mp (by rw [hu']; exact zero_lt_one)
  simp only [Subtype.dist_eq, dist_eq_norm]
  refine (norm_le_rad _).trans ((chord_tri _ (flow empty s a b (q,ξ')).1.1 _).trans ?_)
  rw [empty_dir_dist s a b q hu hu', empty_pos_dist s a b q' q hx]
  have h := mul_le_mul Real.abs_sin_le_abs (rad_dist (by decide) ξ ξ')
    (rad_nonneg _) (abs_nonneg (b-a))
  have h' := rad_dist (by decide) q'.1 q.1
  rw [dist_comm, dist_eq_norm] at h'
  rw [dist_eq_norm] at h
  rarith [h, h']

private lemma empty_lower (ht : |b-a| ≤ 2) :
    |b-a| * dist p.2 p'.2 ≤
      6 * (dist p.1 p'.1 + dist (flow empty s a b p).1 (flow empty s a b p').1) := by
  obtain ⟨q,ξ⟩ := p
  obtain ⟨q',ξ'⟩ := p'
  have hx : ξ' ≠ 0 := rad_pos_iff.mp (by rw [hu']; exact zero_lt_one)
  have h := chord_tri (flow empty s a b (q,ξ)).1.1 (flow empty s a b (q',ξ')).1.1
      (flow empty s a b (q,ξ')).1.1
  rw [empty_dir_dist s a b q hu hu', empty_pos_dist s a b q q' hx] at h
  have h' := h.trans (add_le_add (rad_dist (by decide) _ _) (rad_dist (by decide) _ _))
  simp only [Subtype.dist_eq]
  have hd : dist ξ ξ' ≤ rad (ξ-ξ') := norm_le_rad _
  rarith [h', mul_le_mul (sin_lower ht) hd dist_nonneg
    (mul_nonneg (by norm_num) (abs_nonneg _))]

end

lemma pack_dist (p p' : Point) :
    ‖pack p - pack p'‖ = max (dist p.1 p'.1) (dist p.2 p'.2) := by rw [Prod.norm_def]; rfl

private lemma cmp_dist (p p' q q' : Point) {ε : ℝ}
    (h : ‖(pack p - pack q) - (pack p' - pack q')‖ ≤ ε) :
    |dist p.1 p'.1 - dist q.1 q'.1| ≤ ε ∧ |dist p.2 p'.2 - dist q.2 q'.2| ≤ ε := by
  rw [sub_sub_sub_comm] at h
  have hf := (norm_fst_le _).trans h
  have hs := (norm_snd_le _).trans h
  simp only [Subtype.dist_eq, dist_eq_norm]
  exact ⟨(abs_norm_sub_norm_le ..).trans hf, (abs_norm_sub_norm_le ..).trans hs⟩

lemma band_pack {p : Point} (hp : rad p.2 = 1) : band 1 1 (pack p) :=
  let he := rad_eq_one.mpr p.1.2
  ⟨⟨he.ge,he.le⟩, hp.ge,hp.le⟩

lemma Estimates.occupancy [FlowTheory] {k : ℕ} {g : Metric} {C : ℝ}
    (h : Estimates g k 2 1 1 C (1/100)) (hg : Good g) (s : Sense)
    {a b : ℝ} (ht : |b-a| ≤ 2)
    {p p' : Point} (hu : rad p.2 = 1) (hu' : rad p'.2 = 1) :
    Occupancy p p' (Ray.flow g s a b p) (Ray.flow g s a b p') (b-a) := by
  have e := h.chord_lip hg zero_lt_one s ht (band_pack hu) (band_pack hu')
  rw [liftFlow_pack, liftFlow_pack, liftFlow_pack, liftFlow_pack] at e
  obtain ⟨dx,dp⟩ := cmp_dist _ _ _ _ e
  have hx0 : 0 ≤ dist p.1 p'.1 := dist_nonneg
  have hp0 : 0 ≤ dist p.2 p'.2 := dist_nonneg
  have ht0 := abs_nonneg (b-a)
  have he : ‖pack p - pack p'‖ ≤ dist p.1 p'.1 + dist p.2 p'.2 := by
    rw [pack_dist]
    exact max_le (le_add_of_nonneg_right hp0) (le_add_of_nonneg_left hx0)
  refine ⟨?_, ?_, ?_⟩
  · rarith [(abs_le.mp dx).2, empty_upper s a b hu hu', he * ht0, ht * hx0, hx0, ht0 * hp0]
  · have hy0 : 0 ≤ dist (Ray.flow g s a b p).1 (Ray.flow g s a b p').1 := dist_nonneg
    rarith [(abs_le.mp dx).1, empty_lower s a b hu hu' ht, he * ht0, ht * hx0, hx0, hy0]
  · have mom {x : Point} (hx : rad x.2 = 1) : (Ray.flow empty s a b x).2 = x.2 := by
      rw [flow_empty s a b (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))]
    rw [mom hu, mom hu'] at dp
    rarith [(abs_le.mp dp).2, he * ht0, ht * hx0, ht * hp0, hx0, hp0]

lemma Close.occupancy [FlowTheory] [ShortTheory] {g : Hy Metric} (h : Close g) :
    Ev (∀ (s : Sense) (a b : ℝ), |b-a| ≤ 2 →
      ∀ p p' : Point, rad p.2 = 1 → rad p'.2 = 1 →
        Occupancy p p' (flow g s a b p) (flow g s a b p') (b-a)) := by
  obtain ⟨_, _, he⟩ := h.short 2 1 1 zero_lt_one
  filter_upwards [h.good, he (1/100) (by norm_num)] with i hg hb
  exact fun s _ _ ht _ _ => hb.occupancy hg s ht

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray
