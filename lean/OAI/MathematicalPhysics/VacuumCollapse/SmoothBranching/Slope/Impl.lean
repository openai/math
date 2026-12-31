module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.EmitterShootAffAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Tactic.ScopedNS

/-!
# Slope evolution theory

Implementation of the API in `Slope.Defs`. In order:

* Basic properties, including translation and scaling (window change),
  conservation ODE for `b` and smooth dependence.
* Compactness of causal rays in a cylinder.
* Reparameterization between affine geodesics and slope solutions.

See `Emitter.Shoot` for consequences involving affine length
(`Slope.AffAPI`, proved using the basic slope API and in turn used here
for compactness and reparameterization).
For the bridge to `Lor` see `geoOn_iff` in `Emitter.Lift`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
sb_fix_matrix

open Set Filter
open scoped ContDiff Matrix.Norms.Elementwise Topology

open SmoothBranching.Extensions
open Coord

/-! ## Basic properties -/

namespace Basic

section Shift

variable {g g' : V 4 → Mat 4 4} {a s t : ℝ} {z : Z}

structure IsShift (g' g : V 4 → Mat 4 4) (a : ℝ) : Prop where
  metric (t : ℝ) (z : Z) : IsMetricAt 2 g' (pos t z) ↔ IsMetricAt 2 g (pos (a + t) z)
  field (t : ℝ) (z : Z) : rhs g' (t, z) = rhs g (a + t, z)

namespace IsShift

lemma reverse (h : IsShift g' g a) : IsShift g g' (-a) where
  metric _ _ := by rw [h.metric, add_neg_cancel_left]
  field _ _ := by rw [h.field, add_neg_cancel_left]

lemma sol (h : IsShift g' g a) {γ : ℝ → Z}
    (hγ : (evol g).Sol γ (uIcc (a + s) (a + t))) :
    (evol g').Sol (fun u => γ (a + u)) (uIcc s t) := by
  have hm : MapsTo (fun u => a + u) (uIcc s t) (uIcc (a + s) (a + t)) := by
    rw [← image_const_add_uIcc]
    exact mapsTo_image ..
  intro u hu
  obtain ⟨hg, hd⟩ := hγ _ (hm hu)
  refine ⟨(h.metric ..).mpr hg, ?_⟩
  rw [h.field]
  have dt : HasDerivWithinAt (fun v => a + v) 1 (uIcc s t) u :=
    (hasDerivWithinAt_id _ _).const_add a
  exact (hd.scomp _ dt hm).congr_deriv (one_smul ..)

lemma lives (h : IsShift g' g a) : Lives g' s z t ↔ Lives g (a + s) z (a + t) := by
  have fwd {g₁ g₂ : V 4 → Mat 4 4} {b u v : ℝ} (hs : IsShift g₁ g₂ b) :
      Lives g₂ (b + u) z (b + v) → Lives g₁ u z v :=
    fun ⟨_, hγ, he⟩ => ⟨_, hs.sol hγ, he⟩
  refine ⟨fun l => fwd h.reverse ?_, fwd h⟩
  rwa [neg_add_cancel_left, neg_add_cancel_left]

lemma flow_eq (h : IsShift g' g a) (hg : (evol g').Good) :
    flow g' s z t = flow g (a + s) z (a + t) := by
  by_cases hl : Lives g (a + s) z (a + t)
  · obtain ⟨γ, hγ, rfl, he⟩ := Evolution.Lives.exists_sol hl
    exact (hg.eq_of_sol isPreconnected_uIcc (h.sol hγ) left_mem_uIcc right_mem_uIcc).trans he
  · unfold flow Evolution.flow
    rw [dite_eq_right (mt h.lives.mp hl), dite_eq_right hl]

lemma stays (h : IsShift g' g a) (hg : (evol g').Good) {K : Set (V 3)} :
    Stays g' s z t K ↔ Stays g (a + s) z (a + t) K := by
  constructor
  · intro hf
    refine ⟨h.lives.mp hf.lives, ?_⟩
    rw [← image_const_add_uIcc]
    rintro _ ⟨u, hu, rfl⟩
    rw [← h.flow_eq hg]
    exact hf.mem u hu
  · intro hf
    refine ⟨h.lives.mpr hf.lives, fun u hu => ?_⟩
    rw [h.flow_eq hg]
    apply hf.mem
    rw [← image_const_add_uIcc]
    exact mem_image_of_mem _ hu

end IsShift

variable {L : ℝ}

lemma pos_shift (a t : ℝ) (z : Z) :
    tx a 0 + pos t z = pos (a + t) z := by
  rw [pos, ← tx_add, zero_add]
  rfl

lemma b_window :
    b (window g a L) t z = (L ^ 2)⁻¹ * b g (a + t) z := by
  rw [b, b, window, smul_bil, pos_shift, mul_neg]

lemma gamma_window (h : L ≠ 0) :
    gamma (window g a L) t z = gamma g (a + t) z := by
  funext i
  simp only [gamma, christApply, christ_window _ _ h, pos_shift]

lemma q_window (h : L ≠ 0) :
    q (window g a L) t z = q g (a + t) z :=
  congrFun (gamma_window h) 0

lemma shift_window (h : L ≠ 0) : IsShift (window g a L) g a where
  metric _ _ := by rw [isMetricAt_window _ _ h, pos_shift]
  field _ _ := by rw [rhs, rhs, gamma_window h, q_window h]

end Shift

section Regularity

variable {k : ℕ∞ω} {g : V 4 → Mat 4 4} {t : ℝ} {z : Z}
variable {ι : Type} {l : Filter ι} {f : ι → V 4 → Mat 4 4}

lemma contDiff_pos : ContDiff ℝ k (Function.uncurry pos) :=
  contDiff_fst.tx contDiff_snd.fst

lemma contDiff_vec : ContDiff ℝ k vec :=
  contDiff_const.tx contDiff_snd

lemma tends_vec :
    TendsCAt k l (fun _ p => vec p.2) (fun p => vec p.2) (t, z) :=
  tendsCAt_snd.post contDiff_vec.contDiffAt

lemma tends_pos :
    TendsCAt k l (fun _ => Function.uncurry pos) (Function.uncurry pos) (t, z) :=
  contDiff_pos.contDiffAt.tendsCAt

lemma tends_gamma (h : TendsMetricAt (k + 1) l f g (pos t z)) :
    TendsCAt k l (fun i => Function.uncurry (gamma (f i))) (Function.uncurry (gamma g)) (t, z) :=
  (tends_pos.prodMk (tends_vec.prodMk tends_vec)).andThen (h.christApply le_rfl _ _)

lemma tends_q (h : TendsMetricAt (k + 1) l f g (pos t z)) :
    TendsCAt k l (fun i => Function.uncurry (q (f i))) (Function.uncurry (q g)) (t, z) :=
  (tends_gamma h).apply 0

lemma tends_rhs (h : TendsMetricAt (k + 1) l f g (pos t z)) :
    TendsCAt k l (fun i => rhs (f i)) (rhs g) (t, z) :=
  tendsCAt_snd.snd.prodMk (((tends_gamma h).post contDiff_sp.contDiffAt).neg.add
    ((tends_q h).smul tendsCAt_snd.snd))

lemma cd_rhs (h : IsMetricAt (k + 1) g (pos t z)) :
    ContDiffAt ℝ k (rhs g) (t, z) :=
  (tends_rhs (l := pure ()) h.tendsMetricAt).contDiffAt

lemma good (g : V 4 → Mat 4 4) : (evol g).Good := by
  apply ode_good
  · refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    change IsMetricAt 2 g _ at hp
    exact (contDiff_pos (k := 0)).continuous.continuousAt.eventually (hp.eventually (by decide))
  · exact fun p hp => OdeAt.of_contDiffAt (cd_rhs hp)

lemma tends_b (h : TendsMetricAt k l f g (pos t z)) :
    TendsCAt k l (fun i => Function.uncurry (b (f i))) (Function.uncurry (b g)) (t, z) :=
  (((tends_pos.andThen h.tends).prodMk tends_vec).post
    (contDiffAt_fst.bil contDiffAt_snd contDiffAt_snd)).neg

end Regularity

section Derivatives

variable {g : V 4 → Mat 4 4} {z : ℝ → Z} {t : ℝ}
  (hz : HasDerivAt z (rhs g (t, z t)) t)
include hz

lemma deriv_pos :
    HasDerivAt (fun u => pos u (z u)) (vec (z t)) t :=
  (hasDerivAt_id t).tx
    ((ContinuousLinearMap.fst ℝ (V 3) (V 3)).hasFDerivAt.comp_hasDerivAt _ hz)

lemma deriv_vec :
    HasDerivAt (fun u => vec (z u)) (-gamma g t (z t) + q g t (z t) • vec (z t)) t := by
  have h : HasDerivAt (fun u => vec (z u)) (tx 0 (rhs g (t, z t)).2) t :=
    (hasDerivAt_const t (1 : ℝ)).tx
      ((ContinuousLinearMap.snd ℝ (V 3) (V 3)).hasFDerivAt.comp_hasDerivAt _ hz)
  apply h.congr_deriv
  change (tx 0 (rhs g (t, z t)).2 : Fin (3 + 1) → ℝ) = _
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change 0 = -q g t (z t) + q g t (z t) * 1
    rw [mul_one, neg_add_cancel]
  · rw [tx_succ, Pi.add_apply, Pi.smul_apply, vec, tx_succ]
    rfl

lemma deriv_b [CurvatureAPI] (hg : IsMetricAt 1 g (pos t (z t))) :
    HasDerivAt (fun u => b g u (z u)) (2 * q g t (z t) * b g t (z t)) t := by
  have hd := (hg.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    (deriv_pos hz)
  apply (hd.bil (deriv_vec hz) (deriv_vec hz)).neg.congr_deriv
  simp only [hg.bil_fderiv, bil_add_left, bil_add_right, bil_neg_left, bil_neg_right,
    bil_smul_left, bil_smul_right, gamma, b, Function.comp_apply]
  ring

end Derivatives

section Dependence

variable {g : V 4 → Mat 4 4} {s t : ℝ} {z : Z} (h : Lives g s z t)
include h

lemma cd_rhs_lives (u : ℝ) (hu : u ∈ uIcc s t) :
    ContDiffAt ℝ 1 (rhs g) (u, flow g s z u) :=
  cd_rhs ((good g).finish ((good g).uIcc_life h hu))

lemma cd_flow {k : ℕ∞ω}
    (hm : ∀ u ∈ uIcc s t, IsMetricAt (k + 1) g (pos u (flow g s z u)))
    (hk : k ≤ ∞) : ContDiffAt ℝ k (evol g).flowMap (s, z, t) := by
  rcases le_total k 1 with hk'|hk'
  · exact ((good g).contDiffAt_flowMap h le_rfl (by decide) (cd_rhs_lives h)).of_le hk'
  · exact (good g).contDiffAt_flowMap h hk' (hk.trans_lt (by simp)).ne
      (fun u hu => cd_rhs (hm u hu))

lemma stability {ι : Type} {l : Filter ι} {f : ι → V 4 → Mat 4 4}
    (ha : Along 2 l f g s z t) :
    TendsCAt 1 l (fun i => (evol (f i)).flowMap) (evol g).flowMap (s, z, t) ∧
    (∀ᶠ p in l ×ˢ 𝓝 (s, z, t), p.2 ∈ (evol (f p.1)).flowSet) := by
  refine (good g).tendsCAt_flowMap h (.of_forall fun i => good (f i)) le_rfl (by decide)
    (fun u hu => ?_) (fun u hu => tends_rhs (ha u hu))
  have hp := (contDiff_pos (k := 0)).continuous.tendsto (u, flow g s z u)
  exact (tendsto_id.prodMap hp).eventually
    ((ha u hu).eventually_isMetricAt le_rfl (by decide))

end Dependence

end Basic

public theorem makeAPI [CurvatureAPI] : API where
  evol_good := Basic.good
  contDiff_pos := Basic.contDiff_pos
  contDiff_vec := Basic.contDiff_vec
  contDiffAt_b h := (Basic.tends_b (l := pure ()) h.tendsMetricAt).contDiffAt
  contDiffAt_q h := (Basic.tends_q (l := pure ()) h.tendsMetricAt).contDiffAt
  contDiffAt_rhs := Basic.cd_rhs
  tendsCAt_b := Basic.tends_b
  tendsCAt_q := Basic.tends_q
  tendsCAt_rhs := Basic.tends_rhs

  b_window _ _ _ _ _ := Basic.b_window
  q_window := Basic.q_window
  lives_window h := (Basic.shift_window h).lives
  flow_window h := (Basic.shift_window h).flow_eq (Basic.good _)
  stays_window h := (Basic.shift_window h).stays (Basic.good _)

  deriv_pos h := Basic.deriv_pos ((Basic.good _).hasDerivAt h)
  deriv_vec h := Basic.deriv_vec ((Basic.good _).hasDerivAt h)
  deriv_b h := Basic.deriv_b ((Basic.good _).hasDerivAt h)
    (IsMetricAt.of_le ((Basic.good _).finish h) (by decide))
  deriv_Dflow h := (Basic.good _).hasDerivAt_stateDeriv h (Basic.cd_rhs_lives h)
  contDiffAt_of h := Basic.cd_flow h
  tendsCAt h ha := (Basic.stability h ha).1
  eventually_lives h ha := (Basic.stability h ha).2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Slope.makeAPI

/-!
## Compactness of causal rays

Implementation of `Slope.CompactAPI`. On a compact cylinder where metrics
converge in C² and the limiting slices are spacelike, causal vectors
normalized by coordinate time are uniformly bounded. Given a family of
causal rays in the cylinder with convergent initial conditions, pass to
an ultrafilter and take pointwise limits; the uniform bound on the right
hand sides upgrades to joint limits. This allows passage to the limit in
the ODE itself, without needing any convergence hypothesis outside the
cylinder.
-/

namespace Compact

section Limit

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {I : Set ℝ} {f v : ι → ℝ → E} {t : ℝ}

lemma joint (hI : Convex ℝ I) (ht : t ∈ I) (C : ℝ)
    (hd : ∀ᶠ i in l, ∀ s ∈ I, HasDerivWithinAt (f i) (v i s) I s ∧ ‖v i s‖ ≤ C)
    {z : E} (hz : Tendsto (fun i => f i t) l (𝓝 z)) :
    Tendsto (fun p => f p.1 p.2) (l ×ˢ 𝓝[I] t) (𝓝 z) := by
  have h : Tendsto (fun p => f p.1 p.2 - f p.1 t) (l ×ˢ 𝓝[I] t) (𝓝 0) := by
    have hs : Tendsto Prod.snd (l ×ˢ 𝓝[I] t) (𝓝 t) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    have hc : Tendsto (fun p => C * ‖p.2 - t‖) (l ×ˢ 𝓝[I] t) (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using ((hs.sub_const t).norm.const_mul C)
    refine squeeze_zero_norm' ?_ hc
    filter_upwards [tendsto_fst.eventually hd, tendsto_snd.eventually self_mem_nhdsWithin]
      with p h hp
    exact hI.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (h s hs).1) (fun s hs => (h s hs).2) ht hp
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using h.add (hz.comp tendsto_fst)

lemma deriv_limit [l.NeBot] (hI : Convex ℝ I) (ht : t ∈ I)
    (hd : ∀ᶠ i in l, ∀ s ∈ I, HasDerivWithinAt (f i) (v i s) I s)
    {g : ℝ → E} (hg : ∀ s ∈ I, Tendsto (fun i => f i s) l (𝓝 (g s)))
    {w : E} (hw : Tendsto (fun p => v p.1 p.2) (l ×ˢ 𝓝[I] t) (𝓝 w)) :
    HasDerivWithinAt g w I t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨P, hP, Q, hQ, h⟩ := eventually_prod_iff.mp (hw.eventually (Metric.ball_mem_nhds w hε))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hQ
  let J := Metric.ball t r ∩ I
  have hJ : Convex ℝ J := (convex_ball _ _).inter hI
  have ht' : t ∈ J := ⟨Metric.mem_ball_self hr, ht⟩
  have hm : J ∈ 𝓝[I] t := by
    unfold J
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hr)
  filter_upwards [hm] with s hs
  refine le_of_tendsto (((hg s hs.2).sub (hg t ht)).sub_const ((s - t) • w)).norm ?_
  filter_upwards [hd, hP] with i hi hp
  let L := ContinuousLinearMap.toSpanSingletonLIE ℝ E
  refine hJ.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := L w) (f' := fun u => L (v i u))
    (fun u hu => (hi u hu.2).mono inter_subset_right) (fun u hu => ?_) ht' hs
  rw [← dist_eq_norm, L.isometry.dist_eq]
  exact (h hp (hball hu)).le

end Limit

variable {ι : Type} {l : Filter ι} {f : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}
  {s t : ℝ} {K : Set (V 3)}

lemma causal_lim {u : Ultrafilter ι} (hK : IsCompact K)
    (h : ∀ x ∈ K, TendsMetricAt 2 u f g (tx t x))
    (hs : ∀ x ∈ K, SpacelikeTime (g (tx t x)))
    {τ : ι → ℝ} (hτ : Tendsto τ u (𝓝 t)) {z : ι → Z}
    (hz : ∀ᶠ i in u, (z i).1 ∈ K ∧ 0 ≤ b (f i) (τ i) (z i)) :
    ∃ w : Z, w.1 ∈ K ∧ Tendsto z u (𝓝 w) := by
  obtain ⟨x, hx, hzx⟩ := compact_lim hK (x := fun i => (z i).1) (hz.mono fun _ h => h.1)
  have hp : Tendsto (fun i => pos (τ i) (z i)) u (𝓝 (tx t x)) :=
    ((txCLE 3).continuous.tendsto _).comp (hτ.prodMk_nhds hzx)
  have hk : SpacelikeKer (g (tx t x)) (Pi.single 0 1) := by
    intro v hv hne
    rw [single_dotProduct, one_mul] at hv
    exact lt_of_not_ge fun le => hne (hs x hx v le hv)
  obtain ⟨C, -, hC⟩ := hk.eventually_speed
  have hm : ∀ᶠ i in u, (z i).2 ∈ Metric.closedBall 0 C := by
    have ev := (((h x hx).tends.tendsto_apply hp).prodMk_nhds tendsto_const_nhds).eventually hC
    filter_upwards [ev, hz] with i hi hz
    have hb := hi (vec (z i)) (neg_nonneg.mp hz.2)
    rw [single_dotProduct, vec, tx_zero, one_mul, abs_one, mul_one, norm_tx] at hb
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_right _ _).trans hb
  obtain ⟨v, -, hv⟩ := compact_lim (isCompact_closedBall ..) hm
  exact ⟨(x, v), hx, hzx.prodMk_nhds hv⟩

variable [API]

lemma bound (hK : IsCompact K)
    (h : ∀ r ∈ uIcc s t, ∀ x ∈ K, TendsMetricAt 2 l f g (tx r x))
    (hs : ∀ r ∈ uIcc s t, ∀ x ∈ K, SpacelikeTime (g (tx r x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ r ∈ uIcc s t, ∀ z : Z, z.1 ∈ K → 0 ≤ b (f i) r z →
      (‖z‖ ≤ C ∧ b (f i) r z ≤ C ∧ |(f i (pos r z)).det| ≤ C) ∧ ‖rhs (f i) (r, z)‖ ≤ C := by
  refine bd_ultra fun u ht hu => ev_all fun τ => Ultrafilter.eventually_imp.mpr fun hτ =>
    ev_all fun z => Ultrafilter.eventually_imp.mpr fun hz =>
      Ultrafilter.eventually_imp.mpr fun hb => ?_
  obtain ⟨r, hr, hτr⟩ := compact_lim isCompact_uIcc hτ
  let f' (p : ℝ × ι) := f p.2
  have hf (x) (hx : x ∈ K) : TendsMetricAt 2 u f' g (tx r x) :=
    (h r hr x hx).reindex hu
  obtain ⟨w, hw, tw⟩ := causal_lim hK hf (hs r hr) hτr (hz.and hb)
  have ht' : TendsMetricAt 2 u f' g (pos r w) := hf w.1 hw
  have tzw := hτr.prodMk_nhds tw
  have tb := (tendsCAt_b ht').tendsto_apply tzw
  have tv := (tendsCAt_rhs (k := 1) ht').tendsto_apply tzw
  have tp : Tendsto (fun i => pos (τ i) (z i)) u (𝓝 (pos r w)) :=
    ((contDiff_pos (k := 1)).continuous.tendsto _).comp tzw
  have td := (continuous_id.matrix_det.tendsto _).comp (ht'.tends.tendsto_apply tp)
  have ev {a : ℝ × ι → ℝ} {b : ℝ} (h : Tendsto a u (𝓝 b)) :
      ∀ᶠ i in u, a i ≤ i.1 := by
    obtain ⟨c, hc⟩ := exists_gt b
    filter_upwards [h.eventually (gt_mem_nhds hc), ht.eventually (eventually_ge_atTop c)]
      with i hi hi' using (le_of_lt hi).trans hi'
  exact ((ev tw.norm).and ((ev tb).and (ev td.abs))).and (ev tv.norm)

lemma stays [AffAPI] {u : Ultrafilter ι} {zi : ι → Z} {z : Z}
    (hK : IsCompact K)
    (h : ∀ r ∈ uIcc s t, ∀ x ∈ K, TendsMetricAt 2 u f g (tx r x))
    (hs : ∀ r ∈ uIcc s t, ∀ x ∈ K, SpacelikeTime (g (tx r x)))
    (tz : Tendsto zi u (𝓝 z))
    (hzi : ∀ᶠ i in u, Stays (f i) s (zi i) t K ∧ 0 ≤ b (f i) s (zi i)) :
    Stays g s z t K := by
  let I := uIcc s t
  let y i := flow (f i) s (zi i)
  have hI : Convex ℝ I := convex_Icc _ _
  have hy : ∀ᶠ i in u, ∀ r ∈ I, (y i r).1 ∈ K ∧ 0 ≤ b (f i) r (y i r) :=
    hzi.mono fun _ hi r hr => ⟨hi.1.mem r hr, by
      rw [b_flow (hi.1.lives.sub hr)]
      exact mul_nonneg hi.2 (sq_nonneg _)⟩
  obtain ⟨C, -, hC⟩ := bound hK h hs
  let v i r := rhs (f i) (r, y i r)
  have hd : ∀ᶠ i in u, ∀ r ∈ I, HasDerivWithinAt (y i) (v i r) I r ∧ ‖v i r‖ ≤ C := by
    filter_upwards [hzi, hy, hC] with i hi hy hC r hr
    exact ⟨(hi.1.lives.sub hr).deriv.hasDerivWithinAt,
      (hC r hr _ (hy r hr).1 (hy r hr).2).2⟩
  have hp : ∀ r ∈ I, ∃ w : Z, w.1 ∈ K ∧ Tendsto (fun i => y i r) u (𝓝 w) :=
    fun r hr => causal_lim hK (h r hr) (hs r hr) tendsto_const_nhds
      (hy.mono fun _ hi => hi r hr)
  choose! w hw tw using hp
  have sol : (evol g).Sol w I := by
    intro r hr
    have hf : TendsMetricAt 2 u f g (pos r (w r)) := h r hr _ (hw r hr)
    refine ⟨hf.metric, deriv_limit hI hr (hd.mono fun _ hi t ht => (hi t ht).1) tw ?_⟩
    have tj := joint hI hr C hd (tw r hr)
    exact (tendsCAt_rhs (k := 1) hf).tendsto.comp
      (tendsto_fst.prodMk ((tendsto_snd.mono_right nhdsWithin_le_nhds).prodMk_nhds tj))
  have hs' : s ∈ I := left_mem_uIcc
  have e := tendsto_nhds_unique (tw s hs') (tz.congr fun i => (flow_self (f i) s (zi i)).symm)
  rw [← e]
  refine ⟨⟨w, sol, rfl⟩, fun r hr => ?_⟩
  have er : flow g s (w s) r = w r :=
    (evol_good g).eq_of_sol hI.isPreconnected sol hs' hr
  rw [er]
  exact hw r hr

end Compact

public theorem makeCompactAPI [API] [AffAPI] : CompactAPI where
  bound hK h hs := by
    obtain ⟨C, hC, h⟩ := Compact.bound hK h hs
    exact ⟨C, hC, h.mono fun i hi r hr z hz hb => (hi r hr z hz hb).1⟩
  stays_of_tendsto {ι l} _ _ _ _ _ _ _ _ hK h hs tz hzi := by
    let u := Ultrafilter.of l
    have hu : ↑u ≤ l := Ultrafilter.of_le l
    exact Compact.stays hK (fun r hr x hx => (h r hr x hx).filter_mono hu)
      hs (tz.mono_left hu) (hzi.filter_mono hu)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Slope.makeCompactAPI

/-!
## Affine and slope geodesics

This section implements `Slope.GeoAPI`, by direct change of parameter
(valid on closed intervals). If the ray tangent is `vec` in slope
normalization and `h` is the derivative of affine parameter with respect
to slope time, the affine tangent is `h⁻¹ • vec`; `h` satisfies the scalar
equation `h' = h * q`. Conversely, given an affine geodesic with positive
time derivative `v₀`, rescale the tangent by `v₀⁻¹` and reparameterize
to get a solution of the slope equation.
-/

namespace ChangeParam

lemma exists_inverse {I : Set ℝ} {f f' : ℝ → ℝ} (hI : IsPreconnected I)
    (hf : ∀ t ∈ I, HasDerivWithinAt f (f' t) I t) (hp : ∀ t ∈ I, 0 < f' t) :
    ∃ g : ℝ → ℝ, MapsTo g (f '' I) I ∧
      ∀ t ∈ I, g (f t) = t ∧ HasDerivWithinAt g (f' t)⁻¹ (f '' I) (f t) := by
  classical
  have hc : ContinuousOn f I := fun t ht => (hf t ht).continuousWithinAt
  have hm := strictMonoOn_of_hasDerivWithinAt_pos hI.convex hc
    (fun t ht => (hf t (interior_subset ht)).mono interior_subset)
    (fun t ht => hp t (interior_subset ht))
  have := hI.ordConnected
  have := (hI.image f hc).ordConnected
  let e := hm.orderIso f
  let g (y : ℝ) : ℝ := if h : y ∈ f '' I then e.symm ⟨y, h⟩ else 0
  have hg (t : ℝ) (ht : t ∈ I) : g (f t) = t := by
    simp only [g, dite_eq_left (mem_image_of_mem f ht)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨t, ht⟩)
  have hc' : ContinuousOn g (f '' I) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine (continuous_subtype_val.comp e.symm.continuous).congr fun y => ?_
    simp only [domRestrict_apply, g, dite_eq_left y.property]
    rfl
  have hmap : MapsTo g (f '' I) I := by
    rintro _ ⟨t, ht, rfl⟩
    rwa [hg t ht]
  refine ⟨g, hmap, fun t ht => ⟨hg t ht, ?_⟩⟩
  have hi := mem_image_of_mem f ht
  let L := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (f' t) (hp t ht).ne')
  have hL : HasFDerivWithinAt f (L : ℝ →L[ℝ] ℝ) I (g (f t)) := by
    rw [hg t ht]
    exact hf t ht
  refine hL.of_local_left_inverse ((hc' _ hi).tendsto_nhdsWithin hmap) hi ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨s, hs, rfl⟩ := hy
  rw [hg s hs]

variable {g : V 4 → Mat 4 4} {I : Set ℝ} {s t : ℝ} {z : Z}

lemma constancy {f : ℝ → ℝ} (hI : IsPreconnected I)
    (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t) (hs : s ∈ I) (ht : t ∈ I) :
    f t = f s := by
  have := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0)
    (C := 0) hf (fun _ _ => (norm_zero).le) hs ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at this

lemma deriv_scale {v : ℝ → V 4} {h : ℝ → ℝ} {v' : V 4} {h' : ℝ}
    (hv : HasDerivWithinAt v v' I t) (hh : HasDerivWithinAt h h' I t) (hne : h t ≠ 0) :
    HasDerivWithinAt (fun r => (h r)⁻¹ • v r)
      ((h t)⁻¹ • (v' - h' • (h t)⁻¹ • v t)) I t := by
  refine ((hh.inv hne).smul hv).congr_deriv ?_
  rw [smul_sub, sub_eq_add_neg, smul_smul h', smul_smul, ← neg_smul]
  rw [show -h' / h t ^ 2 = -((h t)⁻¹ * (h' * (h t)⁻¹)) by
    rw [div_eq_mul_inv, ← inv_pow]; ring]
  rfl

lemma pos_state (x v : V 4) : pos (x 0) (state x v) = x :=
  tx_sp x

lemma vec_state {v : V 4} (x : V 4) (hne : v 0 ≠ 0) :
    vec (state x v) = (v 0)⁻¹ • v := by
  change tx 1 ((v 0)⁻¹ • sp v) = _
  have h := tx_sp ((v 0)⁻¹ • v)
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne] at h
  exact h

lemma contDiffAt_state {k : ℕ∞ω} {x v : V 4} (hne : v 0 ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry state) (x, v) := by
  have h : ContDiffAt ℝ k (fun p => p.2 0) (x, v) := contDiffAt_pi.mp contDiffAt_snd 0
  exact contDiffAt_fst.sp.prodMk ((h.inv hne).smul contDiffAt_snd.sp)

lemma christ_smul_both (g : V 4 → Mat 4 4) (x : V 4) (r : ℝ) (v : V 4) :
    christApply g x (r • v) (r • v) = r • r • christApply g x v v := by
  rw [christApply_smul_left, christApply_smul_right]

/-! ### From slope to affine -/

lemma toGeo [API] [AffAPI] {r : ℝ → ℝ} {c : ℝ}
    (hI : IsPreconnected I) (hl : ∀ t ∈ I, Lives g s z t)
    (hr : ∀ t ∈ I, HasDerivWithinAt r (c * theta g s z t) I t) (hc : 0 < c) :
    ∃ x v, Geo g x v (r '' I) ∧ ∀ t ∈ I,
      x (r t) = pos t (flow g s z t) ∧
      v (r t) = (c * theta g s z t)⁻¹ • vec (flow g s z t) := by
  let X t := pos t (flow g s z t)
  let U t := vec (flow g s z t)
  let h t := c * theta g s z t
  let V t := (h t)⁻¹ • U t
  have hp (t) : 0 < h t := mul_pos hc (theta_pos ..)
  obtain ⟨f, hf, hf'⟩ := exists_inverse hI (f' := h) hr (fun t _ => hp t)
  refine ⟨X ∘ f, V ∘ f, ?_, fun t ht => ⟨congrArg X (hf' t ht).1, congrArg V (hf' t ht).1⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨he, hd⟩ := hf' t ht
  have l := hl t ht
  simp only [Function.comp_apply, he]
  have dx : HasDerivWithinAt X (U t) I t := l.deriv_pos.hasDerivWithinAt
  refine ⟨l.finish, dx.scomp_of_eq _ hd hf he.symm, ?_⟩
  let Γ := christApply g (X t) (U t) (U t)
  let Q := q g t (flow g s z t)
  have dU : HasDerivWithinAt U (-Γ + Q • U t) I t := l.deriv_vec.hasDerivWithinAt
  have dh : HasDerivWithinAt h (Q * h t) I t := by
    refine ((theta_deriv l).const_mul c).hasDerivWithinAt.congr_deriv ?_
    rw [← mul_assoc]
    exact mul_comm _ Q
  have dV : HasDerivWithinAt V ((h t)⁻¹ • -Γ) I t := by
    refine (deriv_scale dU dh (hp t).ne').congr_deriv ?_
    rw [mul_smul, smul_inv_smul₀ (hp t).ne', add_sub_cancel_right]
  refine (dV.scomp_of_eq _ hd hf he.symm).congr_deriv ?_
  rw [smul_neg, smul_neg, ← christ_smul_both]

/-! ### From affine to slope -/

/-- Pullback of a slope solution by the increasing parameter map `r`.
Here the domain of `r` is in affine time. -/
structure Pullback (g : V 4 → Mat 4 4) (I : Set ℝ) (r h : ℝ → ℝ) (w : ℝ → Z) (t : ℝ) :
    Prop where
  pos_h : 0 < h t
  metric : IsMetricAt 2 g (pos (r t) (w t))
  dr : HasDerivWithinAt r (h t) I t
  dh : HasDerivWithinAt h (-(h t * (h t * q g (r t) (w t)))) I t
  dw : HasDerivWithinAt w (h t • rhs g (r t, w t)) I t

lemma pullback_of_geo {x v : ℝ → V 4} (hg : Geo g x v I)
    (ht : t ∈ I) (hp : 0 < v t 0) :
    Pullback g I (fun s => x s 0) (fun s => v s 0) (fun s => state (x s) (v s)) t := by
  let h s := v s 0
  let r := x t 0
  let z := state (x t) (v t)
  let Γ := gamma g r z
  let Q := q g r z
  let U s := (h s)⁻¹ • v s
  have ex : pos r z = x t := pos_state ..
  have ev : vec z = U t := vec_state _ hp.ne'
  have ev' : h t • vec z = v t := by
    rw [ev]
    exact smul_inv_smul₀ hp.ne' _
  obtain ⟨hm, dx, dv⟩ := hg t ht
  have dv' : HasDerivWithinAt v (-(h t • h t • Γ)) I t := by
    refine dv.congr_deriv ?_
    change _ = -(h t • h t • christApply g (pos r z) (vec z) (vec z))
    rw [← christ_smul_both, ev', ex]
  have dh : HasDerivWithinAt h (-(h t * (h t * Q))) I t :=
    hasDerivWithinAt_pi.mp dv' 0
  refine ⟨hp, ?_, hasDerivWithinAt_pi.mp dx 0, dh, ?_⟩
  · change IsMetricAt 2 g (pos r z)
    rwa [ex]
  have dU : HasDerivWithinAt U (h t • (-Γ + Q • vec z)) I t := by
    refine (deriv_scale dv' dh hp.ne').congr_deriv ?_
    change (h t)⁻¹ • (_ - _ • U t) = _
    rw [← ev, neg_smul, sub_neg_eq_add, mul_smul, mul_smul, ← smul_neg, ← smul_add,
      inv_smul_smul₀ (show h t ≠ 0 from hp.ne'), ← smul_neg, ← smul_add]
  rw [← ev'] at dx
  have d₁ := dx.sp
  have d₂ := dU.sp
  have hsp : sp (vec z) = z.2 := sp_tx 1 z.2
  rw [sp_smul, hsp] at d₁
  rw [sp_smul, sp_add, sp_neg, sp_smul, hsp] at d₂
  exact d₁.prodMk d₂

variable [API] {r h : ℝ → ℝ} {w : ℝ → Z}

lemma stages (hI : IsPreconnected I) (a : ∀ u ∈ I, Pullback g I r h w u)
    (hs : s ∈ I) (ht : t ∈ I) :
    Lives g (r s) (w s) (r t) ∧ flow g (r s) (w s) (r t) = w t := by
  obtain ⟨f, hm, hf⟩ := exists_inverse hI (fun u hu => (a u hu).dr) (fun u hu => (a u hu).pos_h)
  have sol : (evol g).Sol (w ∘ f) (r '' I) := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨he, hd⟩ := hf u hu
    simp only [Function.comp_apply, he]
    exact ⟨(a u hu).metric, ((a u hu).dw.scomp_of_eq _ hd hm he.symm).congr_deriv
      (inv_smul_smul₀ (a u hu).pos_h.ne' _)⟩
  have e (u : ℝ) (hu : u ∈ I) : (w ∘ f) (r u) = w u := congrArg w (hf u hu).1
  rw [← e s hs, ← e t ht]
  have hJ := hI.image r fun u hu => (a u hu).dr.continuousWithinAt
  exact ⟨(evol_good g).lives_of_sol hJ sol (mem_image_of_mem r hs) (mem_image_of_mem r ht),
    (evol_good g).eq_of_sol hJ sol (mem_image_of_mem r hs) (mem_image_of_mem r ht)⟩

variable [AffAPI]

lemma theta_identity (hI : IsPreconnected I) (a : ∀ u ∈ I, Pullback g I r h w u)
    (hs : s ∈ I) (ht : t ∈ I) :
    theta g (r s) (w s) (r t) * h t = h s := by
  let F u := theta g (r s) (w s) (r u) * h u
  have dF (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt F 0 I u := by
    obtain ⟨l, e⟩ := stages hI a hs hu
    have d := theta_deriv l
    rw [e] at d
    refine ((d.comp_hasDerivWithinAt _ (a u hu).dr).mul (a u hu).dh).congr_deriv ?_
    rw [Function.comp_apply]
    ring
  change F t = _
  rw [constancy hI dF hs ht]
  simp only [F, theta_refl, one_mul]

lemma aff_identity (hI : IsPreconnected I) (a : ∀ u ∈ I, Pullback g I r h w u)
    (hs : s ∈ I) (ht : t ∈ I) :
    aff g (r s) (w s) (r t) = h s * (t - s) := by
  let F u := aff g (r s) (w s) (r u) - h s * (u - s)
  have dF (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt F 0 I u := by
    have d := (aff_deriv (stages hI a hs hu).1).comp_hasDerivWithinAt _ (a u hu).dr
    refine (d.sub (((hasDerivWithinAt_id _ _).sub_const s).const_mul (h s))).congr_deriv ?_
    rw [mul_one, theta_identity hI a hs hu, sub_self]
  apply sub_eq_zero.mp
  change F t = 0
  rw [constancy hI dF hs ht]
  simp only [F, aff_refl, sub_self, mul_zero]

end ChangeParam

public theorem makeGeoAPI [API] [AffAPI] : GeoAPI where
  toGeo {g s z I r c} hI hl hr hc := ChangeParam.toGeo hI hl hr hc
  contDiffAt_state := ChangeParam.contDiffAt_state
  pos_state := ChangeParam.pos_state
  vec_state := ChangeParam.vec_state
  toSlope {g x v I s t} hg hI hp := by
    have hg' : Geo g x v (uIcc s t) := by
      intro u hu
      obtain ⟨hm, dx, dv⟩ := hg u (hI hu)
      exact ⟨hm, dx.mono hI, dv.mono hI⟩
    have a := fun u hu => ChangeParam.pullback_of_geo hg' hu (hp u hu)
    obtain ⟨l, e⟩ := ChangeParam.stages isPreconnected_uIcc a left_mem_uIcc right_mem_uIcc
    have ht := ChangeParam.theta_identity isPreconnected_uIcc a left_mem_uIcc right_mem_uIcc
    have ha := ChangeParam.aff_identity isPreconnected_uIcc a left_mem_uIcc right_mem_uIcc
    exact ⟨l, e, (eq_div_iff (hp t right_mem_uIcc).ne').mpr ht, ha⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Slope.makeGeoAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope
