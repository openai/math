module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Show

/-!
# Following the invariant spindles

* Finite strings of successive bank labels give ray segments, contracting
  transversely toward a center orbit in their designated time direction.
* This yields one-period invariance of the two banks at zero and of the
  center germ; socket rays track this center germ with exponential accuracy.
* We thus realize the labels used in address reading.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Code Bichar Set Filter
open Hb hiding Phase
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
sb_fix_matrix
open Act

namespace Show

def hub (a : Show) (j : Node) (s : End) (i : ℤ) (t : ℝ) : V 2 :=
  ((a.Y j).root s i t).2

/-- Propagation among legs. -/
abbrev Skim (a : Show) (j : Node) (i : ℤ) (q : Ends) (l : ℤ) (r : Ends) : Prop :=
  a.Visit (a.p.stamp (cy j i)) (a.p.start (cy j i) q) (cy j l) r

structure Sends (a : Show) (j : Node) (s : End)
    (i : ℤ) (t : ℝ) (l : ℤ) (u : ℝ) (d : ℝ) (G : V 2 → V 2) : Prop where
  pos : 0 ≤ d
  hub : G (a.hub j s i t) = a.hub j s l u
  maps {x} : ‖x‖ ≤ a.k.R → ‖G x‖ ≤ a.k.R
  diff {x} : ‖x‖ ≤ a.k.R → DifferentiableAt ℝ G x
  rate {x} : ‖x‖ ≤ a.k.R → ‖fderiv ℝ G x‖ ≤ d
  skim {x} : ‖x‖ ≤ a.k.R →
    a.Skim j i ((a.Y j).bank s i (t,x)) l ((a.Y j).bank s l (u,G x))

variable {a : Show} {j : Node} {s : End} {i l m : ℤ} {t u v : ℝ}

namespace Sends
variable {d e : ℝ} {G H : V 2 → V 2}

theorem trans (h : a.Sends j s i t l u d G) (k : a.Sends j s l u m v e H) :
    a.Sends j s i t m v (d * e) (H ∘ G) := by
  refine ⟨mul_nonneg h.pos k.pos, by rw [Function.comp_apply, h.hub, k.hub],
    fun hx => k.maps (h.maps hx), fun hx => (k.diff (h.maps hx)).comp _ (h.diff hx), ?_,
    fun hx => (h.skim hx).trans (k.skim (h.maps hx))⟩
  intro x hx
  rw [fderiv_comp x (k.diff (h.maps hx)) (h.diff hx), mul_comm d e]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul (k.rate (h.maps hx)) (h.rate hx) (norm_nonneg _) k.pos)

theorem dist_hub (h : a.Sends j s i t l u d G)
    (hy : ‖a.hub j s i t‖ ≤ a.k.R) {x : V 2} (hx : ‖x‖ ≤ a.k.R) :
    dist (G x) (a.hub j s l u) ≤ d * (2 * a.k.R) := by
  have hc : Convex ℝ {x : V 2 | ‖x‖ ≤ a.k.R} := by
    simpa [Metric.closedBall] using convex_closedBall (0 : V 2) a.k.R
  rw [dist_eq_norm, ← h.hub]
  refine (hc.norm_image_sub_le_of_norm_fderiv_le (fun _ => h.diff) (fun _ => h.rate) hy hx).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans ?_) h.pos)
  rw [two_mul]
  exact add_le_add hx hy

end Sends

/-- Consecutive transport in both orientations, rate governed by leg count. -/
structure Run (a : Show) (j : Node) (i : ℤ) (t : ℝ) (l : ℤ) (u : ℝ) : Prop where
  stable : ∃ G, a.Sends j .stable i t l u ((1/2:ℝ) ^ (l-i)) G
  unstable : ∃ G, a.Sends j .unstable l u i t ((1/2:ℝ) ^ (l-i)) G

theorem Run.trans (h : a.Run j i t l u) (k : a.Run j l u m v) : a.Run j i t m v := by
  constructor
  · obtain ⟨_, hp⟩ := h.stable
    obtain ⟨_, kp⟩ := k.stable
    rw [show m-i = l-i + (m-l) by omega, zpow_add₀ (by norm_num)]
    exact ⟨_, hp.trans kp⟩
  · obtain ⟨_, hp⟩ := h.unstable
    obtain ⟨_, kp⟩ := k.unstable
    rw [show m-i = m-l + (l-i) by omega, zpow_add₀ (by norm_num)]
    exact ⟨_, kp.trans hp⟩

namespace Ready
variable (h : a.Ready) (hj : j ∈ a.s.c.nodes)
include h hj

theorem root_norm (ht : |t| ≤ a.X.span) (s i) : ‖a.hub j s i t‖ ≤ a.k.R :=
  ((h.spindle hj).root_mem s i ht).2

theorem root_lt (ht : |t| ≤ a.X.span) (s i) : ‖a.hub j s i t‖ < a.k.R :=
  ((h.spindle hj).root_inner s i ht).trans_lt (by linarith only [h.good.R_pos])

theorem root_eq (ht : |t| ≤ a.X.span) (s i) :
    (a.Y j).bank s i (t,a.hub j s i t) = (a.Y j).center i t :=
  (h.spindle hj).root_eq s i ht

theorem center_stock (ht : |t| ≤ a.X.span) (i) :
    a.Stock (cy j i) ((a.Y j).center i t) :=
  h.stock hj (((h.spindle hj).center_fits i ht).1.trans h.K_box.le)

theorem bank_stock {p} (hp : p ∈ a.X.patch) (s i) :
    a.Stock (cy j i) ((a.Y j).bank s i p) :=
  h.stock hj (((h.spindle hj).bounds s i hp).fits.1.trans h.K_box.le)

theorem skim_center (hr : a.Run j i t l u) (ht : |t| ≤ a.X.span) (hu : |u| ≤ a.X.span) :
    a.Skim j i ((a.Y j).center i t) l ((a.Y j).center l u) := by
  obtain ⟨_, hg⟩ := hr.stable
  have k := hg.skim (h.root_norm hj ht .stable i)
  rwa [hg.hub, h.root_eq hj ht, h.root_eq hj hu] at k

theorem pair_skim {p q} (hp : a.X.Fits a.K (cy j i) p)
    (hg : a.X.Pair j i p q) : a.Skim j i p (i+1) q := by
  have hl : a.s.Leg (cy j i) := hj
  have hi : a.s.incoming (cy j (i+1)) = cy j i := hl.incoming
  have kw := hp.mono h.K_box.le
  have g := h.visit_iff (s := a.p.stamp (cy j i)) (e := a.p.start (cy j i) p)
    (show a.s.Corner (cy j (i+1)) from hj) (hi.symm ▸ kw) hg
  rw [hi] at g
  exact g.mp (h.stock hl kw.1).visit

theorem run_refl (ht : |t| ≤ a.X.span) (i : ℤ) : a.Run j i t i t := by
  have he (s : End) : a.Sends j s i t i t 1 id :=
    ⟨zero_le_one, rfl, fun hx => hx, fun _ => differentiableAt_id,
      fun _ => by simp, fun hx => (h.bank_stock hj ⟨ht,hx⟩ s i).visit⟩
  constructor <;> rw [sub_self, zpow_zero] <;> exact ⟨_, he _⟩

private theorem maps {p} (hp : p ∈ a.X.patch) (s i) : ‖(a.Y j).feed s i p‖ ≤ a.k.R :=
  ((h.spindle hj).bounds s i hp).feed.trans (by linarith only [h.good.R_pos])

private theorem sends (ht : |t| ≤ a.X.span)
    (he : hand s ((a.Y j).center i t) = a.hub j s l u)
    (hg : ∀ x : V 2, ‖x‖ ≤ a.k.R →
      a.Skim j i ((a.Y j).bank s i (t,x))
        l ((a.Y j).bank s l (u,(a.Y j).feed s i (t,x)))) :
    a.Sends j s i t l u (1/2) (fun x => (a.Y j).feed s i (t,x)) := by
  have hd {x : V 2} (hx : ‖x‖ ≤ a.k.R) :=
    (((h.spindle hj).bounds s i (p := (t,x)) ⟨ht,hx⟩).cd_feed.differentiableAt
      one_ne_zero).hasFDerivAt.comp x
      ((hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id x))
  refine ⟨by norm_num, ?_, fun hx => h.maps hj ⟨ht,hx⟩ _ _, fun hx => (hd hx).differentiableAt,
    ?_, hg _⟩
  · rw [Spindle.feed, h.root_eq hj ht]; exact he
  intro x hx
  rw [show fderiv ℝ (fun y => (a.Y j).feed s i (t,y)) x = _ from (hd hx).fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v =>
    (((h.spindle hj).bounds s i (p := (t,x)) ⟨ht,hx⟩).contraction v).trans
      (mul_le_mul_of_nonneg_right h.tame (norm_nonneg _))

theorem next (ht : |t| ≤ a.X.span) (hu : |u| ≤ a.X.span)
    (hs : (a.Y j).shift a.s.N i t = u) : a.Run j i t (i+1) u := by
  have hy := h.spindle hj
  have he : hand .stable ((a.Y j).center i t) = a.hub j .stable (i+1) u := by
    have hz := ((a.X.pair_iff ..).mp (hy.center_pair i ht hs hu)).pos
    exact (congrArg Prod.snd hz)
  constructor <;> rw [add_sub_cancel_left, zpow_one]
  · refine ⟨_, h.sends hj ht he (fun x hx =>
      h.pair_skim hj ((hy.bounds _ _ ⟨ht,hx⟩).fits) ?_)⟩
    exact hy.stable i ⟨ht,hx⟩ hs hu
  · refine ⟨_, h.sends hj hu he.symm (fun x hx => ?_)⟩
    have hp : (u,x) ∈ a.X.patch := ⟨hu,hx⟩
    have hp' : (t,(a.Y j).feed .unstable (i+1) (u,x)) ∈ a.X.patch :=
      ⟨ht,h.maps hj hp .unstable (i+1)⟩
    exact (h.pair_skim hj (hy.bounds .unstable i hp').fits
      (hy.unstable i ht hp hs)).symm

omit h hj in
private theorem rollover {n : ℤ} (hn : 0 < n) (l : ℤ) :
    (l+1)/n = if (l+1)%n = 0 then l/n+1 else l/n := by
  have hl : (l+1)/n - 1 ≤ l/n :=
    (Int.le_ediv_iff_mul_le hn).mpr (by
      rw [sub_mul, one_mul]; have := (Int.le_ediv_iff_mul_le hn).mp (le_refl ((l+1)/n)); omega)
  have hu := Int.ediv_le_ediv hn (show l ≤ l+1 by omega)
  have := Int.emod_add_ediv_mul (l+1) n
  have := Int.emod_nonneg (l+1) hn.ne'
  have := Int.ediv_lt_iff_lt_mul (a := l) (b := (l+1)/n) hn
  split <;> omega

theorem run (hil : i ≤ l) (f : ℤ → ℝ)
    (hm : ∀ z ∈ Icc (i/a.s.N) (l/a.s.N), |f z| ≤ a.X.span)
    (hs : ∀ z ∈ Ico (i/a.s.N) (l/a.s.N), (a.Y j).f (f z) = f (z+1)) :
    a.Run j i (f (i/a.s.N)) l (f (l/a.s.N)) := by
  have hn := h.score.N_pos
  induction l, hil using Int.leInduction with
  | base => exact h.run_refl hj (hm _ (left_mem_Icc.mpr le_rfl)) _
  | succ l hil ih =>
    have hi := Int.ediv_le_ediv hn hil
    have hl := Int.ediv_le_ediv hn (show l ≤ l+1 by omega)
    refine (ih (fun z hz => hm z ⟨hz.1, hz.2.trans hl⟩)
      (fun z hz => hs z ⟨hz.1, hz.2.trans_le hl⟩)).trans (h.next hj (hm _ ⟨hi,hl⟩)
        (hm _ (right_mem_Icc.mpr (hi.trans hl))) ?_)
    rw [Spindle.shift, rollover hn]
    split
    next hz =>
      exact hs _ ⟨hi, by rw [rollover hn, ite_eq_left hz]; exact lt_add_one _⟩
    · rfl

theorem period (ht : |t| ≤ a.X.span) (hf : |(a.Y j).f t| ≤ a.X.span) (i) :
    a.Run j i t (i + a.s.N) ((a.Y j).f t) := by
  have he : (i + a.s.N)/a.s.N = i/a.s.N + 1 := by
    rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self h.score.N_pos.ne']
  have hr := h.run hj (le_add_of_nonneg_right h.score.N_pos.le : i ≤ i + a.s.N)
    (fun z => if z ≤ i/a.s.N then t else (a.Y j).f t)
    (by intro z _; split <;> assumption)
  rw [he, ite_eq_left le_rfl, ite_eq_right (not_le.mpr (lt_add_one _))] at hr
  refine hr ?_
  intro z hz
  obtain ⟨hl, hh⟩ := hz
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]

theorem lean (ht : |t| ≤ a.X.span) : (a.Y j).f t ≤ t := by
  obtain ⟨z, hz, he⟩ := h.sag hj ht
  rw [← sub_nonneg, he]
  exact mul_nonneg ((one_div_pos.mpr h.K_pos).le.trans ((h.spindle hj).bulge hz).1)
    (by positivity)

end Ready

def innerLabel (a : Show) (s : End) : Set ℝ := {t | signed s t ∈ Ioo 0 a.X.span}

def orient : End → ℤ → ℤ
  | .stable => id
  | .unstable => Neg.neg

def trail (a : Show) (j : Node) (s : End) (t : ℝ) (z : ℤ) : ℝ :=
  (Lasso.step (a.Y j).f s)^[(orient s z).toNat] t

theorem inner_small (ht : t ∈ a.innerLabel s) : |t| ≤ a.X.span := by
  cases s
  · change t ∈ Ioo _ _ at ht
    exact (abs_of_pos ht.1).trans_le ht.2.le
  · change -t ∈ Ioo _ _ at ht
    rw [← abs_neg, abs_of_pos ht.1]; exact ht.2.le

theorem trail_zero (a : Show) (j : Node) (s : End) (t) : a.trail j s t 0 = t := by
  cases s <;> rfl

namespace Ready
variable (h : a.Ready) (hj : j ∈ a.s.c.nodes)
include h hj

theorem step (s) : MapsTo (Lasso.step (a.Y j).f s) (a.innerLabel s) (a.innerLabel s) := by
  have hy := h.spindle hj
  intro t ht
  have he := h.lean hj (inner_small ht)
  cases s
  · exact ⟨hy.zero ▸ hy.strict ht.1, he.trans_lt ht.2⟩
  · have hf := Function.rightInverse_invFun hy.onto t
    have hl : t ≤ Function.invFun (a.Y j).f t := hy.strict.le_iff_le.mp (by rwa [hf])
    have hu : Function.invFun (a.Y j).f t < 0 :=
      hy.strict.lt_iff_lt.mp (by rw [hf, hy.zero]; exact neg_pos.mp ht.1)
    exact ⟨neg_pos.mpr hu, (neg_le_neg hl).trans_lt ht.2⟩

theorem trail_small (ht : t ∈ a.innerLabel s) (z) : |a.trail j s t z| ≤ a.X.span :=
  inner_small ((h.step hj s).iterate _ ht)

theorem run_future (hi : i/a.s.N = 0) (ht : t ∈ a.innerLabel .stable) (hl : i ≤ l) :
    a.Run j i t l (a.trail j .stable t (l/a.s.N)) := by
  have hr := h.run hj hl (a.trail j .stable t) (fun _ _ => h.trail_small hj ht _)
  rw [hi, trail_zero] at hr
  refine hr (fun z hz => ?_)
  have := hz.1
  simp only [trail, orient, id_eq]
  rw [show (z+1).toNat = z.toNat+1 by omega, Function.iterate_succ_apply']
  rfl

theorem run_past (hi : i/a.s.N = 0) (ht : t ∈ a.innerLabel .unstable) (hl : l ≤ i) :
    a.Run j l (a.trail j .unstable t (l/a.s.N)) i t := by
  have hr := h.run hj hl (a.trail j .unstable t) (fun _ _ => h.trail_small hj ht _)
  rw [hi, trail_zero] at hr
  refine hr (fun z hz => ?_)
  have := hz.2
  simp only [trail, orient]
  rw [show (-z).toNat = (-(z+1)).toNat+1 by omega, Function.iterate_succ_apply']
  exact Function.rightInverse_invFun (h.spindle hj).onto _

theorem sends_later (hi : i/a.s.N = 0) (ht : t ∈ a.innerLabel s)
    (hf : s = .stable → i ≤ l) (hp : s = .unstable → l ≤ i) :
    ∃ G, a.Sends j s i t l (a.trail j s t (l/a.s.N)) ((1/2:ℝ)^|l-i|) G := by
  cases s
  · rw [abs_of_nonneg (sub_nonneg.mpr (hf rfl))]
    exact (h.run_future hj hi ht (hf rfl)).stable
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hp rfl))]
    exact (h.run_past hj hi ht (hp rfl)).unstable

omit hj in
theorem neck_period {x} (hx : x ∈ a.s.c.sockets) : a.s.neckIndex x 0 / a.s.N = 0 :=
  h.score.period_zero.mpr (h.score.neck_here hx)

end Ready

theorem Done.tail [Lasso.API] (h : a.Done) {x} (hx : x ∈ a.s.c.sockets)
    (hf : x.side = .stable → (a.s.fork x 0).i ≤ i)
    (hp : x.side = .unstable → i < (a.s.fork x 0).i) :
    Touch a.p a.g a.s.b⁻¹ (a.time x.cord) (a.cord x.cord) (cy (x.bridge a.s.c) i) := by
  have ht : (a.X.pick x).1 ∈ a.innerLabel x.side := h.label _
  have hj := h.socket_node hx
  have hf' (hs : x.side = .stable) : a.s.neckIndex x 0 ≤ i := by
    rw [Score.neckIndex, hs]; exact hf hs
  have hp' (hs : x.side = .unstable) : i ≤ a.s.neckIndex x 0 := by
    rw [Score.neckIndex, hs]; exact Int.le_sub_one_of_lt (hp hs)
  obtain ⟨_, k⟩ := h.sends_later hj (h.neck_period hx) ht hf' hp'
  have hy := (h.pick_mem x).2
  exact Visit.touch ((h.socket_visit hx).trans (k.skim hy))
    (((h.spindle hj).bounds _ _ ⟨h.trail_small hj ht _, k.maps hy⟩).fits.mono h.K_upper)

/-! ## The center at the seam -/

def axle (a : Show) (j : Node) : ℝ → Phase :=
  normed ∘ a.p.start (cy j 0) ∘ (a.Y j).center 0

namespace Ready
variable (h : a.Ready) (hj : j ∈ a.s.c.nodes)
include h hj

omit hj in
theorem labels : ∀ᶠ t in 𝓝 0, |t| ≤ a.X.span := by
  have ht : |(0:ℝ)| < a.X.span := by rw [abs_zero]; exact h.good.span_pos
  exact (continuous_abs.tendsto 0 |>.eventually (gt_mem_nhds ht)).mono fun _ h => h.le

theorem diff_center (i : ℤ) : DifferentiableAt ℝ ((a.Y j).center i) 0 :=
  ((h.spindle hj).cd_center i h.good.zero_small).differentiableAt (by decide)

theorem tangent (i : ℤ) : ‖fderiv ℝ ((a.Y j).center i) 0 (1:ℝ)‖ ≤ a.K :=
  (h.spindle hj).tangent i h.good.zero_small

theorem longitudinal (i : ℤ) :
    8/10 ≤ (fderiv ℝ ((a.Y j).center i) 0 (1:ℝ)).1.1 := by
  let Y := a.Y j
  let r := Y.root .stable i
  let W := fderiv ℝ (Y.w a.X j .stable i) (r 0)
  have hy := h.spindle hj
  have b := hy.bounds .stable i (hy.root_mem .stable i h.good.zero_small)
  have dc := (h.diff_center hj i).hasFDerivAt
  have he := DFunLike.congr_fun (dc.unique
    (((b.cd.differentiableAt one_ne_zero).hasFDerivAt.comp (f := r) 0
     ((hasFDerivAt_id _).prodMk dc.fst.snd)).congr_of_eventuallyEq
      (h.labels.mono fun t ht => (hy.root_eq .stable i ht).symm))) 1
  let v := (fderiv ℝ (Y.center i) 0 (1:ℝ)).1.2
  have hv : ‖v‖ ≤ a.K :=
    (norm_snd_le _).trans ((norm_fst_le _).trans (h.tangent hj i))
  have hx : (fderiv ℝ (Y.center i) 0 (1:ℝ)).1.1 = W (1,v) := by
    have ew := DFunLike.congr_fun (b.cd.differentiableAt
      one_ne_zero).hasFDerivAt.fst.fst.fderiv (1, v)
    exact (congrArg (fun q : Ends => q.1.1) he).trans ew.symm
  have hs : |W (0,v)| ≤ 1/10 := by
    have hl : a.κ ≤ (1/10)/a.K := (le_div_iff₀ h.K_pos).mpr (mul_comm a.K a.κ ▸ h.K_tilt)
    refine (b.shear _).trans ((mul_le_mul hl hv (norm_nonneg _)
      (div_nonneg (by norm_num) h.K_pos.le)).trans ?_)
    exact (div_mul_cancel₀ _ h.K_pos.ne').le
  have hl : 9/10 ≤ W (1,0) := b.dw.1
  rw [hx, show ((1:ℝ),v) = (1,0) + (0,v) by simp, map_add]
  linarith only [hl, (abs_le.mp hs).1]

theorem flux_center (i : ℤ) :
    0 < flux (a.p.start (cy j i) ∘ (a.Y j).center i) 0 1 := by
  let q := (a.Y j).center i
  let L := a.p.E (cy j i)
  have k := h.center_stock hj h.good.zero_small i
  change 0 < flux ((a.p.cut _ .future).ofChart ∘ (launch L ∘ q)) (0:ℝ) 1
  rw [flux_slip (p := launch L ∘ q) ((h.player.charts k.leg .future).there _)
    (h.diff_center hj i).fst, slip_launch (h.diff_center hj i), pair]
  apply sub_pos.mpr
  have he : ‖(launch L (q 0)).2‖ ≤ a.s.ε := by
    refine (h.quiet' k.leg k.box).launch_small.trans
      (pow_le_of_le_one h.ε_pos.le (h.tiny.trans (by norm_num)) (by decide))
  have hx : a.K * a.s.ε ≤ 1/8 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<8), mul_right_comm]
    apply le_trans _ h.K_gain
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.K_lower h.K_pos.le) h.ε_pos.le
  refine (le_abs_self _).trans_lt ((small_dot ..).trans_lt ?_)
  apply lt_of_lt_of_le _ (h.longitudinal hj i)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
    ((norm_snd_le _).trans ((norm_fst_le _).trans (h.tangent hj i)))
    (norm_nonneg _) (mul_nonneg (by norm_num) h.ε_pos.le)).trans_lt
  linarith only [hx]

theorem axle_cd : ContDiffAt ℝ 1 (a.axle j) 0 :=
  let k := h.center_stock hj h.good.zero_small 0
  (cd_normed k.valid.ne).comp 0 ((k.cd_start.of_le (by decide)).comp 0
    (((h.spindle hj).cd_center 0 h.good.zero_small).of_le (by decide)))

theorem axle_zero : a.axle j 0 = a.bridge j := by
  unfold axle
  rw [Function.comp_apply, Function.comp_apply, (h.spindle hj).chord]
  rfl

theorem axle_pos : 0 < taut (a.axle j 0) (deriv (a.axle j) 0) := by
  let d := a.p.start (cy j 0) ∘ (a.Y j).center 0
  obtain ⟨_, hp, he⟩ := exists_rescale (d 0)
  change 0 < taut _ (fderiv ℝ _ 0 (1:ℝ))
  rw [← flux_eq ((h.axle_cd hj).differentiableAt one_ne_zero),
    flux_scale (f := d) (d := a.axle j) (Eventually.of_forall fun _ => rfl) he]
  exact mul_pos hp (h.flux_center hj 0)

theorem period_labels : ∀ᶠ t in 𝓝 0, |t| ≤ a.X.span ∧ |(a.Y j).f t| ≤ a.X.span := by
  have hd := ((h.spindle hj).cd_f h.good.zero_small).continuousAt.tendsto
  rw [(h.spindle hj).zero] at hd
  exact h.labels.and (hd.eventually h.labels)

theorem center {c : Cell} (hc : c.dir 0 = a.bridge j) :
    Lasso.Center a.s.P a.g c (a.axle j) (a.Y j).f := by
  refine ⟨h.axle_cd hj, (h.axle_zero hj).trans hc.symm, h.axle_pos hj, ?_⟩
  filter_upwards [h.period_labels hj] with t ht
  have r := h.skim_center hj (h.period hj ht.1 ht.2 0) ht.1 ht.2
  have hl : a.s.Leg (cy j 0) := hj
  have hz : a.p.stamp (cy j 0) = 0 := h.player.zero hj
  have he : cy j (0+a.s.N) = a.s.shift 1 (cy j 0) := by
    simpa using seam_shift a j 1
  unfold Skim Visit at r
  rw [he, h.stamp_shift hl.start, h.start_shift hl, hz,
    Int.cast_one, one_mul, zero_add, (h.spindle hj).periodic] at r
  exact ⟨rad_normed (h.center_stock hj ht.1 0).valid.ne, lives_normed.mpr r.lives,
    (pRay_normed ..).trans r.wave⟩

theorem lip (s : End) :
    ∃ M, LipschitzOnWith M (normed ∘ a.p.start (cy j 0) ∘ (a.Y j).bank s 0) a.X.patch := by
  have he : a.X.patch =
      Icc (-a.X.span) a.X.span ×ˢ Metric.closedBall (0 : V 2) a.k.R := by
    ext; simp [Strings.patch, abs_le]
  refine ContDiffOn.exists_lipschitzOnWith ?_ (one_ne_zero : (1:ℕ∞ω) ≠ 0)
    (he.symm ▸ (convex_Icc ..).prod (convex_closedBall ..))
    (he.symm ▸ isCompact_Icc.prod (isCompact_closedBall ..))
  intro p hp
  have k := h.bank_stock hj hp s 0
  exact ((cd_normed k.valid.ne).comp p ((k.cd_start.of_le (by decide)).comp p
    ((h.spindle hj).bounds _ _ hp).cd)).contDiffWithinAt

theorem seam_bank (s : End) (z : ℤ) : (a.Y j).bank s (z * a.s.N) = (a.Y j).bank s 0 := by
  simpa using ((h.spindle hj).periodic_bank s).zsmul z 0

theorem seam_hub (s : End) (z : ℤ) (u) : a.hub j s (z * a.s.N) u = a.hub j s 0 u := by
  have he : (a.Y j).center (z * a.s.N) = (a.Y j).center 0 := by
    simpa using (h.spindle hj).periodic.zsmul z 0
  unfold hub Spindle.root; rw [he]

end Ready

private theorem steps {N i : ℤ} (hi : 0 ≤ i) (hN : i < N)
    (s : End) {n : ℕ} (hn : 1 ≤ n) :
    let l := Lasso.index s n * N
    (s = .stable → i ≤ l) ∧ (s = .unstable → l ≤ i) ∧
      (1/2:ℝ) ^ |l-i| ≤ Real.exp (-Real.log 2 * n) := by
  have hm : (n:ℤ) ≤ n * N - i := by
    have := mul_nonneg (show 0 ≤ (n:ℤ)-1 by omega) (show 0 ≤ N-1 by omega)
    nlinarith
  dsimp
  refine ⟨by rintro rfl; rw [Lasso.index]; omega, by
    rintro rfl; rw [Lasso.index, neg_mul]; omega, ?_⟩
  rw [mul_comm _ (n:ℝ), Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num),
      ← zpow_natCast, ← one_div]
  apply zpow_le_zpow_right_of_le_one₀ (by norm_num) (by norm_num)
  cases s
  · exact hm.trans (le_abs_self _)
  · rw [Lasso.index, neg_mul, abs_sub_comm]
    exact (show (n:ℤ) ≤ _ by omega).trans (le_abs_self _)

namespace Ready
variable (h : a.Ready) (hj : j ∈ a.s.c.nodes)
include h hj

open scoped NNReal

theorem shadow (hi : a.s.Here (cy j i))
    {M : ℝ≥0} (hM : LipschitzOnWith M
      (normed ∘ a.p.start (cy j 0) ∘ (a.Y j).bank s 0) a.X.patch)
    {x : V 2} (ht : t ∈ a.innerLabel s) (hx : ‖x‖ ≤ a.k.R) {τ e}
    (hv : a.Visit τ e (cy j i) ((a.Y j).bank s i (t,x))) {n} (hn : 1 ≤ n) :
    Lives a.g τ e (Lasso.index s n * a.s.P) ∧
    dist (pRay a.g τ e (Lasso.index s n * a.s.P))
        (a.axle j ((Lasso.step (a.Y j).f s)^[n] t)) ≤
      M * (2 * a.k.R) * Real.exp (-Real.log 2 * n) := by
  obtain ⟨hf,hp,hd⟩ := steps (show 0 ≤ i from hi.1) (show i < a.s.N from hi.2) s hn
  obtain ⟨G,k⟩ := h.sends_later hj (show i/a.s.N = 0 from h.score.period_zero.mpr hi)
    ht hf hp
  rw [Int.mul_ediv_cancel _ h.score.N_pos.ne'] at k
  have hv' := hv.trans (k.skim hx)
  rw [h.seam_stamp hj, h.seam_bank hj, seam_shift,
      h.start_shift (show a.s.Leg (cy j 0) from hj)] at hv'
  let u := a.trail j s t (Lasso.index s n)
  have hu : |u| ≤ a.X.span := h.trail_small hj ht _
  refine ⟨hv'.lives, ?_⟩
  have ue : u = (Lasso.step (a.Y j).f s)^[n] t := by
    unfold u; cases s <;> simp [trail, Lasso.index, orient]
  rw [hv'.wave, ← ue, axle, Function.comp_apply, Function.comp_apply, ← h.root_eq hj hu s]
  have hd' := k.dist_hub (h.root_norm hj (inner_small ht) s i) hx
  rw [h.seam_hub hj] at hd'
  refine (hM.dist_le_mul (u,G x) ⟨hu,k.maps hx⟩
      (u,a.hub j s 0 u) ⟨hu,h.root_norm hj hu s 0⟩).trans ?_
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, mul_assoc, mul_comm (2*a.k.R)]
  exact mul_le_mul_of_nonneg_left (hd'.trans (mul_le_mul_of_nonneg_right hd
    (mul_nonneg (by norm_num) h.good.R_pos.le))) M.coe_nonneg

end Ready

theorem Done.tracks [Lasso.API] (h : a.Done) {x} (hx : x ∈ a.s.c.sockets) :
    a.track x (a.axle (x.bridge a.s.c)) := by
  have hj := h.socket_node hx
  obtain ⟨M,hM⟩ := h.lip hj x.side
  have hopen : IsOpen (a.innerLabel x.side) :=
    isOpen_Ioo.preimage (show Continuous (signed x.side) by
      cases x.side
      · exact continuous_id
      · exact continuous_neg)
  have hl : (a.X.pick x).1 ∈ a.innerLabel x.side := h.label _
  refine ⟨M * (2 * a.k.R), Real.log 2, Real.log_pos (by norm_num), ?_⟩
  filter_upwards [tendsto_snd.eventually (h.eventually_escort hx),
    tendsto_snd.eventually (h.good.pick_mem x),
    tendsto_snd.fst_nhds.eventually (hopen.mem_nhds hl),
    tendsto_fst.eventually (eventually_ge_atTop 1)] with y hv hp ht hn
  exact h.shadow hj (h.score.neck_here hx) hM ht hp.2 hv hn

/-- Hinge and bridge verification, with a common alignment tolerance. -/
structure Hinged (a : Show) (Λ η : ℝ) : Prop where
  bridge : ∀ j ∈ a.s.c.nodes, ∃ b, AtBridge a.s.P a.g (a.bridge j) b
  hinge : ∀ j ∈ a.s.c.nodes, ∀ i, a.s.Here (cy j i) → ∀ t, a.p.Mid a.s (cy j i) t →
    ∃ v, Hinge Λ a.s.P a.g (a.bridge j) v ∧ v.x 0 = t ∧
      ‖v.E - (a.p.v (cy j i)).E‖ ≤ η

theorem Done.gold [Lasso.API] [EndAPI] (h : a.Done) {Λ η}
    (hc : a.Clear) (hf : a.Hinged Λ η) :
    a.medal.Gold a.s a.toScorecard Λ η where
  target _ hg := h.solved.place hg
  gate _ hb := h.gate hb
  path _ _ _ hi := (h.visit hi).touch (h.fits' hi)
  tail _ hx _ := h.tail hx
  atBridge := hf.bridge
  through _ hj := (h.loop hj).through
  cycle _ hj i := (h.cy_visit hj i).touch (h.fits' hj)
  speed _ hj := h.speed_pos hj
  reads _ hj := h.reading hc hj (fun _ => h.center hj) (by rintro x hx rfl; exact h.tracks hx)
  trap _ hj := h.trap hj
  hinge := hf.hinge

end Show

theorem Venue.Pass.win [Lasso.API] [EndAPI] {v : Venue} {W}
    (hp : v.Pass W) {Λ η} (hc : ∀ x ∈ W, (v.f x).Clear)
    (hf : ∀ x ∈ W, (v.f x).Hinged Λ η) : v.game.Win v.s Λ η :=
  ⟨W, fun x => (v.f x).medal, hp.reap,
    ⟨fun _ hj _ hx => (hp.tends hx).bridge hj, fun _ hj _ hx => (hp.tends hx).speed hj,
     fun _ hw _ hx => (hp.tends hx).cord (hp.done hx) hw⟩,
    fun x hx => (hp.done hx).gold (hc x hx) (hf x hx)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
