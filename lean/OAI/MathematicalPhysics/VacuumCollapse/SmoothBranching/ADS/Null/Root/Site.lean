module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastFrontEpochConfined
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIGear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsCuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Session
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIEdgeExterior
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDistance

/-!
# Shape and weight estimates at an event

Consequences of the shell partition.
We also estimate the necessary smoothing of the wall sign in a
weight; per shell, one may use the dimensionless frequency kR in
bounding the cost because the sign is constant in small shells.
See ADS source patches and wall smoothing discussion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root

set_option autoImplicit false

noncomputable section
open scoped Ultra.Auction

section
open scoped FilterAll

open Ultra RM Years Action
open scoped ContDiff

/-! ## The smoothed sign -/

private def σ (x : ℝ) : ℝ :=
  Real.smoothTransition (2*x - 1) - Real.smoothTransition (-2*x - 1)

private lemma smooth_σ : ContDiff ℝ ∞ σ :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma neg_σ (x) : σ (-x) = -σ x := by
  simp [σ]

private lemma pos_σ {x} (hx : 1 ≤ x) : σ x = 1 := by
  rw [σ, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private lemma deriv_σ {x} (h : 1 < |x|) : deriv σ x = 0 := by
  rcases lt_abs.mp h with h|h
  · exact (Filter.EventuallyEq.deriv_eq (f₁ := σ) (f := fun _ => 1)
      ((le_mem_nhds h).mono fun _ => pos_σ)).trans (deriv_const ..)
  · refine (Filter.EventuallyEq.deriv_eq (f₁ := σ) (f := fun _ => -1) ?_).trans (deriv_const ..)
    filter_upwards [continuous_neg.continuousAt.eventually (le_mem_nhds h)] with y hy
    exact neg_eq_iff_eq_neg.mp ((neg_σ y).symm.trans (pos_σ hy))

private lemma coeff : ∃ C, 1 ≤ C ∧ ∀ x, |deriv σ x| ≤ C := by
  obtain ⟨C,h⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((smooth_σ.continuous_deriv (by simp)).continuousOn)
  refine ⟨max 1 C, le_max_left .., fun x => ?_⟩
  rcases le_or_gt |x| 1 with hx|hx
  · exact (h x (abs_le.mp hx)).trans (le_max_right ..)
  · rw [deriv_σ hx, abs_zero]
    exact zero_le_one.trans (le_max_left ..)

section
variable [Request] [Design] [Moment]

private lemma signs {C : ℝ} (hc : ∀ x, |deriv σ x| ≤ C) {k : ℝ}
    (hp : 0 < hWall k) (hl : hWall k ≤ 0.01) : SignRules C k := by
  have hd := smooth_σ.differentiable (by simp)
  have eq : smoothSign k = fun x => σ (ESU.z x / hWall k) := by
    funext x
    rw [smoothSign, sideSign, σ, mul_div_assoc]
    split_ifs with h
    · have hz := div_nonneg h hp.le
      rw [abs_of_nonneg h, one_mul, Real.smoothTransition.zero_of_nonpos
        (show -2 * (ESU.z x / hWall k) - 1 ≤ 0 by linarith only [hz]), sub_zero]
    · have hz := div_nonpos_of_nonpos_of_nonneg (not_le.mp h).le hp.le
      rw [abs_of_neg (not_le.mp h), neg_div, mul_neg, neg_mul, Real.smoothTransition.zero_of_nonpos
        (show 2 * (ESU.z x / hWall k) - 1 ≤ 0 by linarith only [hz])]
      ring_nf

  constructor
  · exact ⟨hp,hl⟩
  · rw [eq]; exact ESU.cm_z.postcomp (smooth_σ.comp (contDiff_id.div_const _))
  · intro x
    have : |sideSign x| = 1 := by unfold sideSign; split <;> simp
    rw [smoothSign, abs_mul, this, one_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · intro x y
    rw [eq]
    simpa only [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hp, div_mul_eq_mul_div,
      ← mul_div_assoc] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hd z) (fun z _ => hc z) (Set.mem_univ (ESU.z y / hWall k))
      (Set.mem_univ (ESU.z x / hWall k))
  · intro x hx
    rw [smoothSign, Real.smoothTransition.one_of_one_le, mul_one]
    rw [le_sub_iff_add_le, le_div_iff₀ hp]; linarith only [hx]
  · intro x hx
    rw [smoothSign, Real.smoothTransition.zero_of_nonpos, mul_zero]
    rw [sub_nonpos, div_le_iff₀ hp]; linarith only [hx]
  · intro x
    simp only [eq, ESU.z_mirror, neg_div, neg_σ]
  · rw [eq]
    intro p; rfl
  · intro q t h
    have g := (hd _).hasDerivAt.comp t (h.hasDerivAt.div_const (hWall k))
    rw [eq]
    refine ⟨g.differentiableAt, ?_⟩
    change HasDerivAt ((fun x => σ (ESU.z x / hWall k)) ∘ q) _ _ at g
    rw [g.deriv]
    constructor
    · rw [abs_mul, abs_div, abs_of_pos hp, div_mul_eq_mul_div, mul_div_assoc]
      gcongr
      apply hc
    · intro hx
      rw [deriv_σ, zero_mul]
      rwa [abs_div, abs_of_pos hp, one_lt_div hp]

end

/-! ## Turning about the wall -/

lemma mirror_le (p q : S3) : dist (S3.mirror p) (S3.mirror q) ≤ dist p q := by
  rw [Subtype.dist_eq, dist_eq_norm, pi_norm_le_iff_of_nonneg dist_nonneg,
    Subtype.dist_eq, dist_eq_norm]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change ‖S3.z (S3.mirror p) - S3.z (S3.mirror q)‖ ≤ _
    rw [S3.z_mirror, S3.z_mirror, neg_sub_neg, norm_sub_rev]
    exact norm_le_pi_norm (p.1 - q.1) 3
  · change ‖S3.xyz (S3.mirror p) j - S3.xyz (S3.mirror q) j‖ ≤ _
    rw [S3.xyz_mirror, S3.xyz_mirror]
    exact norm_le_pi_norm (p.1 - q.1) j.castSucc

public lemma z_diff [Period] (x y) : |ESU.z x - ESU.z y| ≤ cdist x y := by
  refine le_trans ?_ (le_max_right ..)
  rw [Subtype.dist_eq, dist_eq_norm]
  exact norm_le_pi_norm (x.2.1 - y.2.1) 3

public lemma turn_dist [Period] (e : Event) (x y) :
    cdist (e.turn x) (e.turn y) = cdist x y := by
  unfold Event.turn
  split
  · unfold cdist
    congr 1
    exact (mirror_le ..).antisymm (by
      simpa only [S3.mirror_mirror] using mirror_le (S3.mirror x.2) (S3.mirror y.2))
  · rfl

public lemma turn_turn (e : Event) (x) : e.turn (e.turn x) = x := by
  unfold Event.turn
  split
  · exact ESU.mirror_mirror _
  · rfl

public lemma turn_width (e : Event) (x) : Leak.width (e.turn x) = Leak.width x := by
  unfold Event.turn Leak.width
  split
  · change _ + ‖S3.xyz (S3.mirror x.2)‖ = _
    rw [S3.xyz_mirror]
    rfl
  · rfl

variable [Request] [Design]

/-! ## Weight estimates

Build all site estimates with a constant chosen before the event.
-/

section
variable [Moment]

lemma fee {e : Event} (hk : 0 < e.k) (hr : 0.01 ≤ e.tile.R) :
    (hWall e.k)⁻¹ ≤ 100 ^ Dwall * e.fuse := by
  have hr0 : 0 < e.tile.R := lt_of_lt_of_le (by norm_num) hr
  rw [Event.fuse, hWall, mul_inv, neg_mul, Real.rpow_neg N_pos.le, Real.rpow_neg hk.le,
    inv_inv, inv_inv, Real.mul_rpow hk.le hr0.le]
  apply le_trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (Real.rpow_nonneg hk.le Dwall)
      (Real.one_le_rpow (show 1 ≤ 100 * e.tile.R by linarith only [hr]) Dwall_pos.le))
    (Real.rpow_nonneg N_pos.le _))
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 100) hr0.le]
  exact le_of_eq (by ring)

lemma signed_bound [Horizon] (e : Event) {B C : ℝ}
    (hk : 0 < e.k) (hr : 0 < e.tile.R) (hr1 : e.tile.R ≤ 1) (hf : 1 ≤ e.fuse)
    (hs : SignRules C e.k)
    (hb : 0 ≤ B) (hc : 0 ≤ C)
    (range : ∀ x, 0 ≤ e.weight x ∧ e.weight x ≤ 1)
    (lip : ∀ x y, |e.weight x - e.weight y| ≤ B / e.tile.R * cdist x y)
    (small : ∀ x, e.weight x ≠ 0 → e.tile.R ≤ 0.01 → smoothSign e.k (e.turn x) = 1)
    (x y) :
    |e.weight x * smoothSign e.k x - e.weight y * smoothSign e.k y| ≤
      (B + C * 100 ^ Dwall) * e.fuse / e.tile.R * cdist x y := by
  have hxy : 0 ≤ cdist x y := (abs_nonneg _).trans (z_diff x y)
  have hf' := zero_le_one.trans hf
  have h1 : |e.weight x - e.weight y| ≤ B * e.fuse / e.tile.R * cdist x y := by
    apply (lip x y).trans
    gcongr
    exact le_mul_of_one_le_right hb hf
  rw [add_mul, add_div, add_mul]
  rcases le_total e.tile.R 0.01 with h|h
  · have eq (x) : e.weight x * smoothSign e.k x =
        if e.flip then -e.weight x else e.weight x := by
      by_cases hx : e.weight x = 0
      · simp [hx]
      have ht := small x hx h
      unfold Event.turn at ht
      split at ht <;> rename_i r
      · rw [hs.mirror] at ht
        rw [ite_eq_left r, neg_eq_iff_eq_neg.mp ht, mul_neg_one]
      · rw [ite_eq_right r, ht, mul_one]

    rw [eq, eq]
    apply le_add_of_le_of_nonneg _ (by positivity)
    split
    · rwa [neg_sub_neg, abs_sub_comm]
    · exact h1
  · rw [show e.weight x * smoothSign e.k x - e.weight y * smoothSign e.k y =
      (e.weight x - e.weight y) * smoothSign e.k x + e.weight y *
        (smoothSign e.k x - smoothSign e.k y) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (range y).1]
    refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hs.le _)).trans h1)
      ((mul_le_of_le_one_left (abs_nonneg _) (range y).2).trans ?_)
    apply (hs.lip x y).trans
    gcongr 1
    · refine le_trans ?_ (le_div_self (by positivity) hr hr1)
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (fee hk h) hc
    · exact z_diff ..

lemma make (e : Event) {B C : ℝ} (hb : 1 ≤ B) (hc : 1 ≤ C)
    (hk : 1 ≤ e.k) (hm : 1 ≤ m ^ (-gam / 2)) (hn : 1 ≤ N)
    (sh : e.tile.Shape e.k) (sm : Cm ESU ∞ e.tile.bump)
    (lip : ∀ x y, |e.tile.bump x - e.tile.bump y| ≤ B / e.tile.R * cdist x y)
    (s₀ : SignRules C e.k) (s₁ : SignRules (B + C * 100 ^ Dwall) e.k) :
    Site (B + C * 100 ^ Dwall) e := by
  have g := hm.trans sh.G_lo
  have kp := zero_lt_one.trans_le hk
  have rp := sh.pos
  obtain ⟨short,freq⟩ := max_le_iff.mp sh.lo
  have kr : 1 ≤ e.k * e.tile.R := by
    rcases min_le_iff.mp freq with h|h
    · exact one_le_mul_of_one_le_of_one_le hk h
    · exact (Real.one_le_rpow hn thicken_pos.le).trans ((div_le_iff₀' kp).mp h)
  have f : 1 ≤ e.fuse :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hn (mul_pos Dwall_pos thicken_pos).le)
      (Real.one_le_rpow kr Dwall_pos.le)
  have tc (x) : cdist x e.center = cdist (e.turn x) e.tile.center := by
    rw [← turn_dist e x e.center, Event.center, turn_turn]

  have small (x) (h : e.tile.R ≤ 0.01) (hd : cdist x e.center ≤ 0.001) :
      0.4 ≤ ESU.z (e.turn x) ∧ smoothSign e.k (e.turn x) = 1 := by
    rw [tc] at hd
    have hz : 0.4 ≤ ESU.z (e.turn x) := by
      have hp : 1/2 ≤ ESU.z e.tile.center := sh.pole h
      linarith only [hp,(abs_le.mp ((z_diff ..).trans hd)).1]
    refine ⟨hz, ?_⟩
    rw [s₀.outer, sideSign, ite_eq_left ((by norm_num : (0:ℝ) ≤ 0.4).trans hz)]
    exact s₀.wall.2.trans ((by norm_num : (0.01:ℝ) ≤ 0.4).trans (hz.trans (le_abs_self _)))
  have bigger (x y) :
      B / e.tile.R * cdist x y ≤ (B + C * 100 ^ Dwall) / e.tile.R * cdist x y := by
    have hxy := (abs_nonneg _).trans (z_diff x y)
    have hc' := zero_le_one.trans hc
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have wlip [Horizon] (x y) :
      |e.weight x - e.weight y| ≤ B / e.tile.R * cdist x y := by
    simp only [Event.weight, Tile.weight, ← mul_sub, abs_mul,
      abs_of_nonneg (sh.factor_bounds _).1]
    apply (mul_le_of_le_one_left (abs_nonneg _) (sh.factor_bounds _).2).trans
    simpa only [turn_dist] using lip (e.turn x) (e.turn y)
  have supp [Horizon] {x} (h : e.weight x ≠ 0) :
      cdist x e.center ≤ 0.000001 * e.tile.R := by
    rw [tc]
    exact sh.supp _ (right_ne_zero_of_mul h)

  have range [Horizon] (x) : 0 ≤ e.weight x ∧ e.weight x ≤ 1 :=
    let h := sh.factor_bounds tT; let k := sh.bump_bounds (e.turn x)
    ⟨mul_nonneg h.1 k.1, (mul_le_of_le_one_left k.1 h.2).trans k.2⟩
  refine ⟨sh,hk,g,(div_le_iff₀' (zero_lt_one.trans_le g)).mp short,kr,sm,
    fun x y => (lip x y).trans (bigger x y),?_,turn_dist e,?_,range,?_,supp,
    fun x y => (wlip x y).trans (bigger x y),s₁,f,small _,?_⟩
  · rw [Event.center, turn_width]
    exact sh.width
  · intro _ x
    have he : e.turn (ESU.shift Period.len x) = ESU.shift Period.len (e.turn x) := by
      unfold Event.turn; split <;> rfl
    simp only [Event.weight, Tile.weight, he, sh.bump_per _]
  · intro _
    apply cm_const.mul
    unfold Event.turn
    by_cases he : e.flip
    · simp only [ite_eq_left he]
      exact sm.comp ESU.cd_mirror
    · simpa only [ite_eq_right he] using sm
  · intro _
    exact signed_bound _ kp rp sh.hi f s₀ (zero_le_one.trans hb) (zero_le_one.trans hc)
      range wlip fun x hx h => (small x h ((supp hx).trans (by linarith only [h]))).2

end

/-! ## Uniform estimates -/

omit [Request] [Design] in
lemma bump_lip [Period] {f : ESU → ℝ} (sm : Cm ESU ∞ f) (per : Per f)
    {A : ℝ} (h : ∀ i x, |Ederiv i f x| ≤ A) (x y) :
    |f x - f y| ≤ 9 * A * cdist x y := by
  have mvt : ∀ p q, dist (f p) (f q) ≤ 9 * A * dist p q := by
    exact ESU.dist_le_of_Ederiv (sm.of_le (by simp)) h
  let z : ESU := (y.1 + fold (x.1 - y.1), x.2)
  have d : dist z y = cdist x y := by
    rw [Prod.dist_eq, Real.dist_eq]
    simp only [z, add_sub_cancel_left]
    rfl
  have e : Function.Periodic (fun s => f (y.1 + s, x.2)) Period.len :=
    fun s => by dsimp only; rw [← add_assoc]; exact per (_,_)
  have he : f z = f x := by
    simpa only [z, add_sub_cancel] using periodic_fold e (x.1 - y.1)
  rw [← he, ← Real.dist_eq, ← d]
  exact mvt ..

variable [Scene] [Pace] [Mosaic]

lemma bump [MosaicOK] : ∃ B : ℝ, 1 ≤ B ∧
    Ev (∀ k : ℝ, 1 ≤ k → ∀ e ∈ tiles k, ∀ x y,
      |e.bump x - e.bump y| ≤ B / e.R * cdist x y) := by
  obtain ⟨A,_,h⟩ := uniformizeBound
    (α := ℝ × Tile × Fin 4 × ESU)
    (fun a => 1 ≤ a.1 ∧ a.2.1 ∈ tiles a.1)
    (fun a => a.2.1.R * Ederiv a.2.2.1 a.2.1.bump a.2.2.2)
    (fun _ => 1) (by
      intro a h
      obtain ⟨i,hi⟩ : ∃ i : Fin 4, Ev (a.2.2.1 = i) := by
        by_contra! hc
        have hh : Ev (∀ i, a.2.2.1 ≠ i) :=
          Filter.eventually_all.mpr fun i => ev_not.mpr (hc i)
        obtain ⟨_,h⟩ := hh.exists_point
        exact h _ rfl
      refine .trans (.of_ev_eq ?_) (MosaicOK.bump h.left h.right [i] a.2.2.2)
      filter_upwards [hi] with _ e
      rw [e, List.length_singleton, pow_one]
      rfl)
  refine ⟨max 1 (9*A), le_max_left .., ?_⟩
  filter_upwards [MosaicOK.shape,h] with _ hs h
  intro k hk e he x y
  obtain ⟨s,sm⟩ := hs k hk e he
  have hh (i z) : |Ederiv i e.bump z| ≤ A / e.R := by
    rw [le_div_iff₀' s.pos]
    simpa only [abs_mul,abs_of_pos s.pos, abs_one, mul_one] using h (k,e,i,z) ⟨hk,he⟩
  refine (bump_lip sm s.bump_per hh x y).trans ?_
  rw [← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right ..) s.pos.le)
    ((abs_nonneg _).trans (z_diff x y))

open scoped Years.TimePrice

attribute [local price_def] Dwall thicken

variable [MosaicOK] [CutAPI]

lemma all_sites : ∃ C : ℝ, 1 ≤ C ∧
    Ev ((∀ k : ℝ, 1 ≤ k → SignRules C k) ∧
      (∀ e : Event, 1 ≤ e.k → e.tile ∈ tiles e.k → Site C e) ∧
      (∀ e ∈ events, 1 ≤ e.k)) := by
  obtain ⟨C,hc,h⟩ := coeff
  obtain ⟨B,hb,hb'⟩ := bump
  have hb0 := zero_le_one.trans hb
  have hc0 := zero_le_one.trans hc
  have grow : C ≤ B + C * 100 ^ Dwall := le_add_of_nonneg_of_le hb0
    (le_mul_of_one_le_right hc0 (Real.one_le_rpow (by norm_num) Dwall_pos.le))
  refine ⟨_, hc.trans grow, ?_⟩
  have hz : Ev (∀ k : ℝ, 1 ≤ k → 0 < hWall k ∧ hWall k ≤ 0.01) := by
    refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ?_
    unfold hWall
    exact Ev.and (by price [hk]) (by price [hk])
  have hw : Ev (1 ≤ m ^ (-gam / 2) ∧ 1 ≤ N) :=
    Ev.and (by price []) (by price [])
  filter_upwards [MosaicOK.shape,hb',hz,hw] with _ shape lip w s
  have big (k : ℝ) (hk : 1 ≤ k) :=
    signs (fun x => (h x).trans grow) (w k hk).1 (w k hk).2
  exact ⟨big, fun e hk he => make e hb hc hk s.1 s.2
    (shape _ hk _ he).1 (shape _ hk _ he).2 (lip _ hk _ he)

    (signs h (w _ hk).1 (w _ hk).2) (big _ hk),
    fun e he => (dyads_size ((mem_events _).mp he).1).1⟩

lemma site [Span] {i : HPane} {e : Hy Event} (h : Playing i e) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (Site C e) :=
  let ⟨C,hc,h'⟩ := all_sites
  ⟨C,hc,filter_all _ => (¡h').2.1 _ (allBands_size ¡h.band).1 ¡h.tile⟩

lemma card [Sparse] [DyadAPI] : ↑events.card ≲[faint] 1 := by
  have h : Ev (↑events.card ≤ ↑dyads.card * (Yperiod * d⁻¹ * 2)) := by
    filter_upwards [MosaicOK.count] with _ h
    classical
    unfold events
    refine (Nat.cast_le (α := ℝ) |>.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk => ?_
    refine (Nat.cast_le (α := ℝ) |>.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    gcongr
    exact h k (dyads_size hk).1
  price [h, dyads_card, Yperiod_bounds, Front.Epoch.M_faint]

variable [StrongGear] [Timing]

section
variable [Span] [GoodSpan] {i : HPane} {e : Hy Event}

omit [MosaicOK] in
lemma gear (h : Playing i e) :
    Ev (P (mark i) / 16 ≤ e.tile.G ∧ e.tile.G ≤ 16 * P (mark i)) := by
  have hf : Ev (arc (mark i) e.tile.center.1 ≤ d ^ (-4 : ℝ)) := by
    have he : Ev (e.center.1 = e.tile.center.1) := .of_forall (by
      intro; unfold Event.center Event.turn; split <;> rfl)
    suffices Ev (arc (mark i) e.center.1 ≤ d ^ (-4 : ℝ)) from
      filter_all _ => (¡he) ▸ ¡this
    price [h.halo]
  have hf' : Ev (arc e.tile.center.1 (mark i) ≤ d ^ (-4 : ℝ)) :=
    filter_all _ => (arc_comm _ _).trans_le ¡hf

  filter_upwards [StrongGear.bounds,h.band,h.tile,h.factor,
    (Timing.drift (mark i) e.tile.center.1 hf).left,
    (Timing.drift e.tile.center.1 (mark i) hf').left] with _ g b t f d1 d2
  have h := g _ (allBands_size b).1 _ t f
  constructor <;> linarith only [d1,d2,h.1,h.2]

lemma visit (h : Playing i e) : Visit i ⟨e.center, e.tile.R⟩ := by
  obtain ⟨C,_,hs⟩ := site h
  have hp : Ev (0 < e.tile.R) := filter_all _ => (¡hs).pos
  have hn : Ev (N ≤ e.tile.G * e.tile.R) := filter_all _ => (¡hs).short
  refine ⟨hp.and (filter_all _ => (¡hs).hi), h.halo, ?_, ?_⟩
  · dsimp only
    price [hp,hn,gear h]
  · filter_upwards [hs] with _ s
    exact s.place.trans (mul_le_mul_of_nonneg_right (by norm_num) s.pos.le)

end

public theorem siteAPI [Sparse] [DyadAPI] : SiteAPI where
  sites := all_sites
  card := card
  gear := gear
  site := site
  visit := visit

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Root.siteAPI

/-! ## Geometry of neighboring tiles

At a vertex we need to simultaneously use estimates on different
tiles, in a common cell near a pole when using the core estimates.
The radius for a cell based at `y` will be

`max (64 * N / P) (11 * Leak.width y)`.

Events with exchange frequency high on this scale near `y` then
automatically have comparable radius and are at home in that cell.
-/

@[expose] public section

open Ultra RM Years Action Core

/-! ### Arithmetic -/

attribute [scoped price_def] Dwall Cedge Bcore thicken dFlat cross₁ cross₂ nullGain
  gam zed alpha iota chi eps kap eta b N L

lemma width_sub [Request] [Design] [Moment] (x y : ESU) : Leak.width x - Leak.width y ≤ 2 * cdist x y := by
  rw [Leak.width, Leak.width, add_sub_add_comm, two_mul]
  apply add_le_add
  · have h : Function.Periodic Real.sin Period.len := by
      rw [len_eq, Yperiod, Yradius, mul_comm, ← nsmul_eq_mul]
      exact Real.sin_periodic.nsmul _
    have h' : Function.Periodic (fun s => Real.sin (y.1 + s)) Period.len :=
      fun s => by dsimp only; rw [← add_assoc, h]
    have mvt := Real.abs_sin_sub_sin_le (y.1 + fold (x.1 - y.1)) y.1
    have e := periodic_fold h' (x.1 - y.1)
    dsimp only at e
    rw [e, add_sub_cancel, add_sub_cancel_left] at mvt
    exact (norm_sub_norm_le (Real.sin _) (Real.sin _)).trans (mvt.trans (le_max_left ..))
  · refine (norm_sub_norm_le ..).trans (le_trans ?_ (le_max_right ..))
    rw [pi_norm_le_iff_of_nonneg dist_nonneg, Subtype.dist_eq, dist_eq_norm]
    intro i
    exact norm_le_pi_norm (x.2.1 - y.2.1) i.castSucc

variable [Request] [Design]

@[scoped price_rule faint 0]
lemma faint_price [Scene] [Sparse] :
    1 ≺[faint] m⁻¹ ∧ 1 ≲[faint] M :=
  ⟨Front.Epoch.Rates.faint_gap, Front.Epoch.M_faint⟩

@[scoped price_rule coarse 0]
lemma coarse_price [Scene] :
    m⁻¹ ≐[coarse] 1 ∧ faint ≤ coarse :=
  ⟨Front.Epoch.Rates.coarse_gap, Budget.subpow_le_poly ..⟩

open scoped Years.TimePrice

scoped notation "ρ(" e ")" => Tile.R (Event.tile e)

scoped notation "ceiling(" i ")" => P (mark i)

/-! ### Shell radii -/

section
variable [Moment] [Tempo] [Horizon]

def den (i : Pane) (e : Event) : ℝ :=
  max (64 * N / ceiling(i)) (11 * Leak.width e.center)

def house (i : Pane) (e : Event) : Cell :=
  ⟨e.center, e.tile.chart, den i e, ceiling(i)⟩

end

variable [Scene] [Pace] [Span] [Mosaic] {i : HPane} {e f : Hy Event}

/-- Geometrically near (not the same as the halo or radius tests). -/
def Together (e f : Hy Event) : Prop :=
  Ev (cdist e.center f.center ≤ 0.00001 * max ρ(e) ρ(f))

/-- Base-exchange regime: the shell did not enlarge. -/
structure Base (i : HPane) (e : Hy Event) : Prop extends Playing i e where
  bound : Ev (ρ(e) ≤ den i e)

/-- Base event is near a marked pole. -/
structure Central (i : HPane) (e : Hy Event) : Prop extends Base i e where
  central : ρ(e) * ceiling(i) ≲[faint] N ^ (Bcore + 1)

/-- Base event is safely exterior. -/
structure Outer (i : HPane) (e : Hy Event) : Prop extends Base i e where
  outer : N ^ (Bcore + 0.5) ≲[faint] ρ(e) * ceiling(i)

-- Use a common context of geometric and rate assumptions.

set_option linter.unusedSectionVars false

variable [GoodSpan] [Timing]

lemma ceiling_price (i : HPane) :
    Ev (m ^ (-gam) ≤ ceiling(i) ∧ ceiling(i) ≤ 2 * N ^ b / m) :=
  (Timing.P_lower _).and (Timing.P_upper _)

variable [SiteAPI] [MosaicOK] [LocalGeoAPI] [Sparse]

-- Useful hint groups for the valuation arithmetic.

lemma dims (h : Playing i e) :
    Ev (0 < ρ(e) ∧ ρ(e) ≤ 1 ∧ N ≤ e.tile.G * ρ(e) ∧ 1 ≤ e.k ∧ 1 ≤ e.k * ρ(e)) :=
  let ⟨_,_,hs⟩ := h.site
  hs.mono fun s => ⟨s.pos,s.hi,s.short,s.one,s.freq⟩

lemma place (h : Playing i e) :
    Ev (Leak.width e.center ≤ 4 * ρ(e)) :=
  let ⟨_,_,hs⟩ := h.site
  hs.mono fun s => s.place

lemma den_bounds (h : Playing i e) :
    Ev (0 < den i e ∧ den i e ≤ 2000 * ρ(e)) := by
  unfold den
  price [h.gear,dims h,place h]

lemma annulus (h : Playing i e) :
    Ev (ρ(e) ≤ den i e ∨ ρ(e) * e.k ≤ 4 * N ^ thicken) := by
  obtain ⟨_,_,hs⟩ := h.site
  filter_upwards [hs,h.gear] with _ s g
  rcases s.annulus with hf | hw
  · unfold floorRadius at hf
    rw [mul_max_of_nonneg _ _ (by norm_num)] at hf
    rcases le_max_iff.mp hf with hm | hm
    · left; refine hm.trans (le_trans ?_ (le_max_left ..))
      rw [← mul_div_assoc, div_le_div_iff₀ (zero_lt_one.trans_le s.gear) (P_pos _)]
      linarith only [mul_le_mul_of_nonneg_left g.1 N_pos.le]
    · right; rw [← le_div_iff₀ (zero_lt_one.trans_le s.one), mul_div_assoc]
      exact hm.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))
  · left; refine le_trans ?_ (le_max_right ..)
    rw [Event.center,turn_width]
    linarith only [hw,s.pos]

lemma based (h : Playing i e) (hk : N ^ thicken ≺[faint] e.k * ρ(e)) :
    Base i e :=
  ⟨h, by price [annulus h,hk,dims h]⟩

lemma Together.symm (h : Together e f) : Together f e := by
  unfold Together
  exact h.mono fun g => by rw [cdist_comm,max_comm]; exact g

lemma Together.self {e : Hy Event} (h : Playing i e) : Together e e := by
  unfold Together
  simp only [cdist_self, max_self]
  price [dims h]

lemma Together.shift (h : Together e f) (i : HPane) :
    Ev (den i f ≤ den i e + 0.001 * max ρ(e) ρ(f)) := by
  filter_upwards [h.symm] with _ near
  rw [max_comm] at near
  have hn := cdist_nonneg f.center e.center
  unfold den
  exact max_le (le_add_of_le_of_nonneg (le_max_left ..) (by linarith only [near,hn]))
    ((show 11 * Leak.width f.center ≤ 11 * Leak.width e.center + 0.001 * max ρ(e) ρ(f) by
      linarith only [near, hn, width_sub f.center e.center]).trans
      (add_le_add (le_max_right ..) le_rfl))

lemma Base.align (he : Base i e) (hf : Playing i f) (h : Together e f)
    (hk : N ^ thicken ≺[faint] f.k * ρ(e)) :
    Ev (ρ(f) ≤ 2 * den i e ∧ den i e ≤ 3000 * ρ(f)) := by
  have h0 := h.shift i
  have h1 := h.symm.shift i
  price [h0,h1,hk,he.bound,den_bounds hf,dims hf,dims he.toPlaying,annulus hf]

lemma Outer.cost (he : Outer i e) (hf : Playing i f) (h : Together e f)
    (ha : Ev (f.tile.Active f.k)) :
    f.k * ρ(e) ≲[faint] N ^ Cedge := by
  by_cases hk : N ^ thicken ≺[faint] f.k * ρ(e)
  · unfold Tile.Active at ha
    price [he.align hf h hk,he.outer,he.bound,hf.gear,dims hf,dims he.toPlaying,ha]
  · price [hk]

lemma Central.small (he : Central i e) :
    Ev (ρ(e) ≤ 0.001 ∧ den i e ≤ 0.0001) := by
  price [den_bounds he.toPlaying,dims he.toPlaying,he.central,ceiling_price i]

lemma center (n : Ev (e.flip = false)) : Ev (e.center = e.tile.center) := by
  filter_upwards [n] with _ hn
  simp [Event.center,Event.turn,hn]

lemma Central.valid (he : Central i e) (n : Ev (e.flip = false)) :
    Valid i (house i e) := by
  obtain ⟨_,_,hs⟩ := he.site
  have cv : Ev (e.tile.chart.valid e.center ∧ ‖e.tile.chart.focus e.center‖ ≤ 0.11) := by
    filter_upwards [hs,center n] with _ s g
    rw [g]
    have v := s.chart e.tile.center (by rw [cdist_self]; norm_num)
    exact ⟨v.1,v.2.trans (by norm_num)⟩
  have pole : Ev (0.4 ≤ S3.z e.center.2) := by
    filter_upwards [hs,center n,he.small] with _ s g r
    rw [g]
    exact le_trans (by norm_num) (s.pole (r.1.trans (by norm_num)))
  have v := he.visit
  have q := den_bounds he.toPlaying
  have up := he.bound
  refine ⟨⟨?_,v.halo,?_,?_⟩,?_,.of_forall (P_pos _),⟨.rfl,.rfl⟩,?_, cv,pole⟩
    <;> dsimp only [house,Cell.scale]
  · aprice [q,he.small]
  · have hl : N ≲[faint] ρ(e) * ceiling(i) := v.low
    aprice [hl,up,q,dims he.toPlaying]
  · aprice [place he.toPlaying,up,q]
  · unfold den at *
    aprice [q]
  · price [he.central,q]

lemma Central.home_of_align (he : Central i e) (n : Ev (e.flip = false))
    (hf : Playing i f) (h : Together e f)
    (ha : Ev (ρ(f) ≤ 2 * den i e ∧ den i e ≤ 3000 * ρ(f))) :
    Home (house i e) f := by
  obtain ⟨_,_,hs⟩ := he.site
  obtain ⟨_,_,ht⟩ := hf.site
  have q := den_bounds he.toPlaying
  have mn : Ev (ρ(f) ≤ 0.001 ∧ cdist f.center e.center ≤ 0.00005 * den i e ∧
      cdist f.center e.center ≤ 0.001) := by
    have hh := h.symm
    unfold Together at hh
    aprice [hh,q,he.bound,he.small,ha]
  have nn : Ev (f.flip = false) := by
    filter_upwards [hs,ht,n,he.small,mn] with _ s t hn r b
    have wz := (s.small (r.1.trans (by norm_num)) b.2.2).1
    simp only [Event.turn,hn] at wz
    have p : 1 / 2 ≤ ESU.z f.tile.center := t.pole (b.1.trans (by norm_num))
    by_contra! nf
    simp [Event.center,Event.turn,nf,ESU.z_mirror] at wz
    linarith only [wz,p]
  refine ⟨ht.mono (·.one),nn,hf.tile,?_,?_,ha.left,?_⟩
  · filter_upwards [mn,center nn] with _ b hx
    rw [← hx]; exact b.2.1
  · filter_upwards [MosaicOK.chart,hs,ht,he.tile,hf.tile,center n,center nn,he.small,mn]
      with _ g s t se tf en fn r b
    exact g _ _ t.one s.one _ tf _ se b.1 r.1 (by rw [← en,← fn]; exact b.2.2)

  · dsimp only [house]; aprice [ha,q]

lemma Central.home (he : Central i e) (n : Ev (e.flip = false))
    (hf : Playing i f) (h : Together e f)
    (hk : N ^ thicken ≺[faint] f.k * ρ(e)) :
    Home (house i e) f :=
  he.home_of_align n hf h (he.align hf h hk)

lemma Central.own (he : Central i e) (n : Ev (e.flip = false)) :
    Home (house i e) e :=
  he.home_of_align n he.toPlaying (Together.self he.toPlaying)
    (by aprice [den_bounds he.toPlaying,he.bound])

lemma Central.zone (he : Central i e) : Ev (e.zone ⊆ (house i e).zone) := by
  filter_upwards [he.bound,(den_bounds he.toPlaying).left] with _ q p x hx
  exact le_trans hx (show 0.000002 * ρ(e) ≤ 0.0002 * den i e by linarith only [q,p])

/-! ### Separated tiles

If the scales are very different while the exchanges are comparable,
then both frequencies are high on the larger spatial scale, and the
tiles are spatially well separated on that scale as well. -/

lemma unit_or_enlarged (h : Playing i e) :
    Ev (ρ(e) = 1 ∨ N ^ thicken ≤ e.k * ρ(e)) :=
  let ⟨_,_,hs⟩ := h.site
  hs.mono fun s => (min_le_iff.mp (max_le_iff.mp s.lo).2).imp
    s.hi.antisymm ((div_le_iff₀' (zero_lt_one.trans_le s.one)).mp)

/-- Frequency of the second tile is high on the larger scale,
and tiles are far apart. -/
structure Distant (e f : Hy Event) : Prop where
  far : ¬ Together e f
  high : 1 ≺[faint] f.k * max ρ(e) ρ(f)

lemma distant (he : Playing i e) (hf : Playing i f)
    (h : ¬ Together e f) (hk : 1 ≺[faint] f.k * ρ(e)) :
    Distant e f :=
  ⟨h,by aprice [dims he,dims hf,hk]⟩

lemma distinct_radii (he : Playing i e) (hf : Playing i f)
    (hk : Ev (f.k ≤ 1024 * e.k)) (hr : Ev (10^8 * ρ(f) < ρ(e))) :
    Distant e f ∧ Distant f e := by
  have big := unit_or_enlarged hf
  have far : ¬ Together e f := by
    intro h
    aprice [h.symm.shift i,den_bounds hf,annulus he,dims he,dims hf,big,hk,hr]
  have both : 1 ≺[faint] f.k * max ρ(e) ρ(f) := by
    price [dims he,dims hf,big,hr]

  refine ⟨⟨far,both⟩,⟨fun h => far h.symm,?_⟩⟩
  aprice [dims he,dims hf,hk,both]

lemma Distant.remote (h : Distant e f) (he : Playing i e) (hf : Playing i f)
    {z : Hy ESU} (hz : Ev (z ∈ e.zone)) :
    Ev (0.000002 * ρ(f) ≤ cdist z f.center) ∧
    1 ≺[faint] f.k * cdist z f.center := by
  have d : Ev (0.000004 * max ρ(e) ρ(f) ≤ cdist z f.center) := by
    filter_upwards [ev_not.mpr h.far,hz,(dims he).left] with _ hn hb hp
    have he1 : cdist e.center z ≤ 0.000002 * ρ(e) := (cdist_comm ..).trans_le hb
    linarith only [cdist_triangle e.center z f.center,hn,hp,he1,
      le_max_left ρ(e) ρ(f)]
  aprice [d,h.high,dims he,dims hf]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root
