module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Rays on periodic slabs

Completeness through the slab and spatial lattice equivariance.
Only periodicity *on* the slab is needed (even on a closed slab),
since force uses just spatial derivatives.

Also a local propagation tool: backward confinement in robust
domains of dependence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix

public section
noncomputable section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter PDE
open scoped Topology _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed

structure Torus (I : Set ℝ) (g : Met) : Prop where
  interval : I.OrdConnected
  regular {z} : z 0 ∈ I → Regular g z
  per : PerOn I g

namespace Torus

variable {I : Set ℝ} {g : Met} {s t : ℝ} {e : Phase}

variable (h : Torus I g)
include h

lemma mono {J : Set ℝ} (hj : J.OrdConnected) (hs : J ⊆ I) : Torus J g :=
  ⟨hj, fun hz => h.regular (hs hz), h.per.mono hs⟩

lemma reg (hs : s ∈ I) (x : V 3) : Regular g (tx s x) :=
  h.regular (by simpa using hs)

lemma force_add (hs : s ∈ I) (x p : V 3) (k : Freq) :
    force g (tx s (x + latt k)) p = force g (tx s x) p := by
  let H z := ham (g z) p
  have hd (y) : DifferentiableAt ℝ H (tx s y) := by
    by_cases hp : p = 0
    · simp [H, hp, ham_zero]
    exact ((cd_ham (n := 2) (h.reg hs y).sliced hp).comp (tx s y) (f := fun z => (g z, p))
      ((h.reg hs y).cd.prodMk contDiffAt_const)).differentiableAt (by decide)
  have he : (fun y => H (tx s (y + latt k))) = (fun y => H (tx s y)) :=
    funext fun y => congrArg (fun G => ham G p) (h.per s hs y k)
  rw [force, force, neg_inj]
  funext i
  change pd i.succ H _ = pd i.succ H _
  rw [← pd_tx_right (hd _), ← pd_tx_right (hd _)]
  simp only [pd]
  rw [← fderiv_comp_add_right, he]

lemma field_add (hs : s ∈ I) (x p : V 3) (k : Freq) :
    field g (s, x + latt k, p) = field g (s, x, p) :=
  Prod.ext (congrArg (fun G => vel G p) (h.per s hs x k)) (h.force_add hs x p k)

private lemma lives_add (hs : s ∈ I) (ht : t ∈ I) (hl : Lives g s e t) (k : Freq) :
    Lives g s (e.1 + latt k, e.2) t ∧
    ray g s (e.1 + latt k, e.2) t = ((ray g s e t).1 + latt k, (ray g s e t).2) := by
  refine follows (c := fun t => ((ray g s e t).1 + latt k, (ray g s e t).2)) ?_ (by simp)
  intro u hu
  have hlu := hl.sub hu
  have hu' := h.interval.uIcc_subset hs ht hu
  refine ⟨⟨h.reg hu' _, hlu.finish.2⟩, ?_⟩
  rw [h.field_add hu']
  apply HasDerivAt.hasDerivWithinAt
  rw [show (fun t => ((ray g s e t).1 + latt k, (ray g s e t).2)) =
      (fun t => ray g s e t + (latt k, 0)) from funext fun _ => Prod.ext rfl (add_zero _).symm]
  exact hlu.deriv.add_const _

/-- On a spatially periodic slab rays with nonzero momentum are complete
up through all times of the slab. By periodicity and homogeneity,
one has a common local existence interval for all such phases,
which gives the result by connectedness. -/
lemma lives (hs : s ∈ I) (ht : t ∈ I) (he : e.2 ≠ 0) :
    Lives g s e t := by
  refine h.interval.isPreconnected.induction₂' (fun s t => ∀ (e : Phase), e.2 ≠ 0 → Lives g s e t)
    ?_ ?trans hs ht e he
  case trans =>
    intro _ _ _ _ _ _ lives₁ lives₂ e he
    have l := lives₁ e he
    exact l.trans (lives₂ _ l.finish.2)
  intro u hu
  let K : Set Phase := Metric.closedBall 0 (1/2) ×ˢ {p | rad p = 1}
  have ck : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_rad_eq _)
  have suff (a b) (ha : a ∈ I) (hb : b ∈ I) (hl : ∀ e ∈ K, Lives g a e b) (e : Phase)
      (he : e.2 ≠ 0) : Lives g a e b := by
    apply lives_normed.mp
    obtain ⟨k, hk⟩ := exists_reduce e.1
    have hm : (reduce e.1, (normed e).2) ∈ K :=
      ⟨by simpa [Metric.mem_closedBall] using norm_reduce_le e.1, rad_normed he⟩
    have lh := (h.lives_add ha hb (hl _ hm) (-k)).1
    simp only [hk, latt_neg, add_neg_cancel_right] at lh
    exact lh
  have near : ∀ᶠ v in 𝓝 u, ∀ e ∈ K, Lives g u e v ∧ Lives g v e u := by
    refine ck.eventually_forall_of_forall_eventually fun e he => ?_
    have hn : e.2 ≠ 0 := by
      have : rad e.2 = 1 := he.2
      rintro h0
      simp [h0] at this
    have l : Lives g u e u := lives_refl ⟨h.reg hu _, hn⟩
    have c : ContinuousAt (fun q => (u,q.2,q.1)) (u,e) :=
      continuousAt_const.prodMk (continuousAt_snd.prodMk continuousAt_fst)
    have d : ContinuousAt (fun q => (q.1,q.2,u)) (u,e) :=
      continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)
    exact (c.eventually l.eventually).and (d.eventually l.eventually)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hl hv
  exact ⟨suff _ _ hu hv (fun e he => (hl e he).1), suff _ _ hv hu (fun e he => (hl e he).2)⟩

lemma ray_add (hs : s ∈ I) (ht : t ∈ I) (x : V 3) {p : V 3} (hp : p ≠ 0) (k : Freq) :
    ray g s (x + latt k, p) t = ((ray g s (x, p) t).1 + latt k, (ray g s (x, p) t).2) :=
  (h.lives_add hs ht (h.lives (e := (x,p)) hs ht hp) k).2

end Torus

/-! ## Confinement -/

variable {K : Set (V 4)} {g : Met}

/-- Continuous induction along short straight strokes. -/
private lemma stroke (hc : IsClosed K) {z v : V 4} {r : ℝ}
    (hz : z ∈ K) (hr : 0 ≤ r)
    (h : ∀ t ∈ Icc 0 r, z - t • v ∈ K →
      ∀ᶠ a in 𝓝[>] (0:ℝ), z - t • v - a • v ∈ K) :
    z - r • v ∈ K := by
  have cl : IsClosed ({t | z - t • v ∈ K} ∩ Icc 0 r) :=
    (hc.preimage (continuous_const.sub (continuous_id.smul continuous_const))).inter isClosed_Icc
  refine cl.Icc_subset_of_forall_exists_gt (by simpa using hz) ?_ ⟨hr, le_rfl⟩
  intro t ht y hy
  obtain ⟨a,ha,hm⟩ := ((h t ⟨ht.2.1, ht.2.2.le⟩ ht.1).and
    (Ioc_mem_nhdsGT (sub_pos.mpr hy))).exists
  exact ⟨t + a, (by simpa only [mem_ofPred_eq, add_smul, ← sub_sub] using ha),
    by linarith only [hm.1], by linarith only [hm.2]⟩

private lemma enter (hc : IsClosed K) {f : ℝ → V 4} {t : ℝ} {v : V 4}
    (hf : HasDerivAt f v t) (hx : f t ∈ K) (ht : 0 < v 0) {G : Mat 4 4}
    (hv : bil G v v < 0)
    (h : ∀ᶠ z in 𝓝 (f t), z ∈ K → PastStep (fun _ => G) K z) :
    ∀ᶠ y in 𝓝[<] t, f y ∈ K := by
  obtain ⟨r, hr, near⟩ := Metric.mem_nhds_iff.mp h
  have sl := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsLT_le_nhdsNE _)
  have cb : Continuous (fun w => bil G w w) :=
    continuous_const.bil continuous_id continuous_id
  filter_upwards [sl.eventually ((isOpen_lt cb continuous_const).eventually_mem hv),
    sl.eventually ((isOpen_lt continuous_const (continuous_apply _)).eventually_mem ht),
    self_mem_nhdsWithin, (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Metric.ball_mem_nhds _ hr)] with y hy hy' yl hd
  have yl : y < t := yl
  have e : f t - (t-y) • slope f t y = f y := by
    rw [← neg_sub y t, neg_smul, sub_smul_slope, vsub_eq_sub]
    abel
  rw [← e]
  refine stroke hc hx (sub_nonneg.mpr yl.le) fun u hu hm => near ?_ hm _ hy' hy
  change dist (f t - u • slope f t y) (f t) < r
  rw [mem_preimage, ← e] at hd
  simp only [Metric.mem_ball, dist_eq_norm, sub_right_comm (f t), sub_self, zero_sub,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, abs_of_pos (sub_pos.mpr yl)]
    at hd ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)) hd

private lemma widen {H : Mat 4 4} (hs : Sliced H) {v : V 4}
    (hne : v ≠ 0) (hv : bil H v v = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G, Sliced G ∧ dist H G < δ ∧ bil G v v < 0 := by
  have c : Continuous (fun t : ℝ => H - t • (1 : Mat 4 4)) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have l : Tendsto (fun t : ℝ => H - t • (1 : Mat 4 4)) (𝓝[>] 0) (𝓝 H) :=
    by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa using c.tendsto 0
  obtain ⟨t,⟨sw,hd⟩,ht⟩ := ((l.eventually (hs.eventually_symm.and
    (Metric.eventually_nhds_iff.mpr ⟨δ,hδ,fun _ h => h⟩))).and self_mem_nhdsWithin).exists
  refine ⟨_, sw (hs.isSymm.sub (Matrix.isSymm_one.smul _)), (dist_comm ..).trans_lt hd, ?_⟩
  rw [sub_bil, smul_bil, bil_one, hv, sub_neg]
  exact mul_pos ht (lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hne)))

/-- Backward confinement on a robust dependence set.
This uses only the straight-step condition with a uniform margin,
not any specific description of the boundary. -/
lemma through_of_pastStep {s t : ℝ} {e : Phase}
    (hl : Lives g s e t) (ht : t ≤ s)
    (hc : IsClosed K) (hx : tx s e.1 ∈ K) {δ : ℝ} (hδ : 0 < δ)
    (step : ∀ z ∈ K, t < z 0 → ∀ G, Sliced G → dist (g z) G < δ →
      PastStep (fun _ => G) K z) :
    Through g K s e t := by
  let f u := tx u (ray g s e u).1
  have sub {u} (hu : u ∈ Icc t s) := hl.sub (show u ∈ uIcc s t by rwa [uIcc_of_ge ht])
  have c : ContinuousOn f (Icc t s) := fun _ hu =>
    (sub hu).base_deriv.continuousAt.continuousWithinAt
  have cl : IsClosed ((f ⁻¹' K) ∩ Icc t s) :=
    inter_comm .. ▸ c.preimage_isClosed_of_isClosed isClosed_Icc hc
  refine ⟨hl, ?_⟩
  rw [uIcc_of_ge ht]
  change Icc t s ⊆ f ⁻¹' K
  refine cl.Icc_subset_of_forall_exists_lt (by simpa [f] using hx) ?_
  rintro u ⟨hu, htu, hus⟩ y hy
  have lv := sub ⟨htu.le, hus⟩
  let v := tang (g (f u)) (ray g s e u).2
  have hv : 0 < v 0 := by simp [v, tang]
  have hn : v ≠ 0 := fun he => hv.ne (congrFun he.symm _)
  have hr : Regular g (f u) := lv.finish.1
  obtain ⟨G,hg,hd,hneg⟩ := widen hr.sliced hn (tang_null hr.sliced lv.finish.2) hδ
  have near : ∀ᶠ z in 𝓝 (f u), z ∈ K → PastStep (fun _ => G) K z := by
    have fu : t < f u 0 := by simpa [f] using htu
    filter_upwards [((continuous_apply _).tendsto (f u)).eventually (lt_mem_nhds fu),
      (hr.cd.continuousAt.dist continuousAt_const).eventually (gt_mem_nhds hd)] with z hz gd hm
    exact step z hm hz G hg gd
  exact ((enter hc (f := f) lv.base_deriv hu hv hneg near).and (Ico_mem_nhdsLT hy)).exists

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
