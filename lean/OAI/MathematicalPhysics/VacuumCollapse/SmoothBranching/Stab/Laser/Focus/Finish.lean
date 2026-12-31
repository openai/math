module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Beam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.LowPass
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Classes
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Finishing the focus parametrix

[V] L5.4 (both low and high start), completion of L4–6 given Diffraction.

* `solve_focus` works in radar coordinates. Input can exceed unit D norm
  up to subpower losses, output error nevertheless small. Cut with a
  sufficiently slow power mollification so the hypothesis of local
  response for smooth probes applies. On the high part use the initial
  inversion, a much finer mollification and diffraction.
* `probes`: pulling the Test hypothesis to radar coordinates for
  smooth probes away from the axis.
* `parametrix`: transport the estimate to an Eulerian box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix FilterAll Ultra.Grow

open WJ Ultra
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open scoped Real
variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
local notation "U" => (I → ℝ)
variable {C : Context P I} {W : Scale} {x : Hy X}

open Yard LowPass

variable {Y : Yard W} {D : Rig W C} {α s : Hy ℝ} {f : Hy (X → I → ℝ)}

namespace Venue

variable [DecidableEq I] (m : Venue Y D α)
include m

lemma fit : Fits Y (h W) D.principal D.metric := by
  intro x hx
  have q : Ev (‖D.metric x - D.principal x‖ = ‖D.principal x - D.metric x‖) :=
    .of_forall (norm_sub_rev ..)
  ugrow [q, (m.point hx).principal_diff, rr_ne W x, W.a_sub, h_size W]

variable [RadarAPI] [Diffraction]

theorem high (gain : Saving W s) (hf : Y.Forward f) (lt : dn W f ≲[W.sub] 1)
    (sh : Short W f (s ^ 8)) : Y.Good D.actual f := by
  obtain ⟨u, r⟩ := m.quick hf
  have b : Band Y (h W) := ⟨(h_size W).1, by ugrow [h_size W, Y.large], by ugrow [h_size W]⟩
  have fw := b.forward r.loc
  have diff := b.difference r.loc r.bound
  apply m.by_tax r (by ugrow [lt, W.a_sub, W.a_pos])
  refine m.tax_replace (v := soften (h W) u) ?_ (m.tax gain ?_)
  · ring_maj [diff] with x M d
    intro _; ugrow [d, h_size W, lt, W.a_sub, W.a_pos]
  refine ⟨fw.sm.and fw.cp, fun x ha => ⟨(fw.loc ha).1, b.away ha⟩, fw.causal, ?_, ?_⟩
  · have l : dn W u ≲[W.sub] 1 := by
      ugrow [r.loc.home.d_of_x, r.loc.home.x_energy r.bound, lt]
    exact ⟨_, by ugrow [h_size W], b.crude r.loc l⟩
  ring_maj [b.energy r.loc r.bound, diff, r.loc.x_major W,
    b.box m.quick_motor m.fit r.loc r.bound r.box] with x M a d xw z
  refine ⟨by ugrow [a, lt], by ugrow [a, lt], ?_, ?_⟩
  · change rr W.K x ^ 2 * ‖boxJet (D.metric x) _‖ ≲[W.sub] _
    ugrow [z, lt]
  · vgrow! [xw, r.test sh, d, h_size W, lt, gain.2]
end Venue

namespace Yard
variable {L : Hy (X → LC I ℝ)}

def Trial (Y : Yard W) (L : Hy (X → LC I ℝ)) (f : Hy (X → U)) :=
  ∃ v : Hy (X → U), ∀ x : Hy X, Y.Wide x →
    Ev (ContDiffAt ℝ 2 v x ∧ (Y.time x ≤ 0 → v x = 0)) ∧
      ‖v x‖ ≲[W.poly] 1 ∧ ‖wc L v x - f x‖ ≲ 1

lemma Trial.good (h : Y.Trial L f) : Y.Good L f := by
  obtain ⟨v, hv⟩ := h
  have g : Y.Good L (wc L v) := by
    refine Good.local_wave (fun x hx => (hv x hx).1.left) ?_ ?_
    · exact fun x hx p => filter_all _ => le_of_not_ge
        (fun t => (¡p) ((¡(hv x hx).1.right) t))
    · ring_maj [Y.floor_poly] with x M q
      intro hx; ugrow [q hx.here, (hv x hx.wide).2.1]
  apply g.improve
  ring_maj [Y.floor] with x M q
  intro hx
  vgrow [(hv x hx.wide).2.2, q hx.here, hx.here.rr_le, Y.small, rr_size W x,
    show Ev (‖f x - wc L v x‖ = ‖wc L v x - f x‖) from .of_forall (norm_sub_rev ..)]

def passAt (Y : Yard W) (L : Hy (X → LC I ℝ)) :
    Hy (ℕ → (X → U) → (X → U) → X → Prop) :=
  fun n f v x => ‖x‖ < Y.δ →
    ContDiffAt ℝ 2 v x ∧ (Y.time x ≤ 0 → v x = 0) ∧ ‖v x‖ ≤ W.K^n ∧ ‖wc L v x - f x‖ ≤ n

lemma past_one (W : Scale) : Ev (1 ≤ W.K) := by ugrow [W.K_pos, W.K_sub]

lemma pass_mono (Y : Yard W) (L : Hy (X → LC I ℝ)) :
    Ev (∀ f v x, Monotone fun n => Y.passAt L n f v x) := by
  filter_upwards [past_one W] with _ k
  intro f v x n m le h p
  obtain ⟨a, b, c, d⟩ := h p
  exact ⟨a, b, c.trans (pow_le_pow_right₀ k le), d.trans (Nat.cast_le.mpr le)⟩

lemma trial_iff :
    Y.Trial L f ↔ ∃ n : ℕ, Ev (∃ v, ∀ x, Y.passAt L n f v x) := by
  constructor
  · rintro ⟨v, h⟩
    have a (x : Hy X) : ∃ n : ℕ, Ev (Y.passAt L n f v x) := by
      by_cases hx : Y.Wide x
      · obtain ⟨c, p, r⟩ := h x hx
        obtain ⟨n, q⟩ := W.poly_iff.mp p
        obtain ⟨B, _, s⟩ := r
        simp only [abs_one, abs_norm, mul_one] at q s
        obtain ⟨j, l⟩ := exists_nat_gt B
        refine ⟨max n j, ?_⟩
        filter_upwards [c, q, s, past_one W] with _ cv u z k
        exact fun _ => ⟨cv.1, cv.2, u.trans (pow_le_pow_right₀ k (le_max_left ..)),
          (z.trans l.le).trans (Nat.cast_le.mpr (le_max_right ..))⟩
      · exact ⟨0, ev_imp.mpr fun p => (hx p).elim⟩
    obtain ⟨n, k⟩ := uniformize _ ((Y.pass_mono L).all f |>.all v) a
    exact ⟨n, k.mono fun h => ⟨_, h⟩⟩
  · rintro ⟨n, k⟩
    obtain ⟨v, h⟩ := ev_exists.mp k
    refine ⟨v, fun x hx => ?_⟩
    have p := ev_imp.mp (h.all x) hx
    exact ⟨p.left.and p.right.left, by ugrow [p.right.right, W.Kpow_poly n],
      by ugrow [p.right.right]⟩

lemma trial_under (g : Hy (ℝ → X → U))
    (h : ∀ t : Hy ℝ, Near (𝓝[>] 0) t → Y.Trial L (g t)) :
    ∀ᶠ t in 𝓝[>] 0, Y.Trial L (g t) := by
  obtain ⟨n, s, p, k⟩ := uniformize_near
    (fun n t => ∃ v, ∀ x, Y.passAt L n (g t) v x)
    (filter_all _ => fun t _ _ le ⟨v, h⟩ => ⟨v, fun x =>
      (¡(Y.pass_mono L)) _ _ x le (h x)⟩)
    (fun t near => trial_iff.mp (h t near))
  exact (eventually_mem_set.mpr p).mono fun t ht =>
    trial_iff.mpr ⟨n, k.mono fun q => q t ht⟩

def Probes (Y : Yard W) (L : Hy (X → LC I ℝ)) :=
  ∀ f : Hy (X → U), Y.Forward f →
    (∀ x : Hy X, Active f x →
      SmoothJetAt W.sub 1 f x ∧ 1 ≲[W.sub] radius x) →
    Y.Trial L f

private def threshold (Y : Yard W) : Hy (ℝ → ℝ) :=
  fun t => Y.δ * W.K ^ (-t)

private lemma small_threshold (Y : Yard W) {t : Hy ℝ} (ht : Near (𝓝[>] 0) t) :
    Ev (0 < Y.threshold t) ∧ Y.threshold t ≲ Y.δ ∧ 1 ≲[W.sub] Y.threshold t := by
  have p : Ev (0 < W.K ^ (-t) ∧ W.K ^ (-t) ≤ 1) := by
    have l : Ev (0 < t) := ht.ev self_mem_nhdsWithin
    filter_upwards [W.K_pos, past_one W, l] with _ h k s
    exact ⟨Real.rpow_pos_of_pos h _, Real.rpow_le_one_of_one_le_of_nonpos k
      (neg_nonpos.mpr s.le)⟩
  have q : 1 ≲[W.sub] W.K ^ (-t) := by
    refine W.sub_iff.mpr fun ε hp => ?_
    have e : Ev (t < ε) := ht.ev (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp))
    filter_upwards [p, e, W.K_pos, past_one W] with _ r lt k l
    rw [abs_one, abs_of_pos r.1, ← Real.rpow_add k]
    exact Real.one_le_rpow l (sub_nonneg.mpr lt.le)
  unfold threshold
  exact ⟨filter_all _ => mul_pos ¡Y.pos (¡p).1, by ugrow [p], by ugrow [q, Y.large]⟩

private lemma saving_threshold (Y : Yard W) :
    ∀ᶠ t in 𝓝[>] 0, Saving W (Y.threshold t) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/400)] with t ht
  have p : W.K ^ (-t) ≺[W.sub] 1 := by
    simpa using W.Krpow_sub (neg_neg_of_pos ht.1)
  have q := W.Krpow_sub (show (-1/4 : ℝ) < -t * (100 : ℕ) from by
    push_cast; linarith only [ht.2])
  have r : Ev (W.K ^ (-t * (100 : ℕ)) = (W.K ^ (-t)) ^ 100) :=
    filter_all _ => Real.rpow_mul_natCast (¡W.K_pos).le ..
  unfold Saving threshold
  exact ⟨filter_all _ => mul_pos ¡Y.pos (Real.rpow_pos_of_pos ¡W.K_pos _),
    by ugrow [p, Y.small], by ugrow [q, r, W.a_eq, Y.large]⟩

theorem low (probe : Y.Probes L) (hf : Y.Forward f) (lt : dn W f ≲[W.sub] 1) :
    ∃ s : Hy ℝ, Saving W s ∧ Y.Good L (soften (s ^ 9) f) := by
  have k := trial_under (Y := Y) (L := L)
    (fun t => soften (Y.threshold t ^ 9) f) (by
      intro t ht
      have p := Y.small_threshold ht
      have b : Band Y (Y.threshold t ^ 9) :=
        ⟨filter_all _ => pow_pos (¡p.1) _, by ugrow [p, Y.small], by ugrow [p, W.K_sub]⟩
      refine probe _ (b.forward hf) ?_
      intro x hx
      have a : 1 ≲[W.sub] (Y.threshold t)^9 := by ugrow [p]
      exact ⟨((b.crude hf lt x).sj a a).mono (by ugrow [a]),
        by ugrow [b.away hx, a, b.1]⟩)
  obtain ⟨t, q, g⟩ := (k.and Y.saving_threshold).exists
  exact ⟨_, g, q.good⟩

end Yard

theorem solve_focus [DecidableEq I] [RadarAPI] [Diffraction] (cen : Y.Center)
    (probe : Y.Probes D.actual) (hf : Y.Forward f)
    (lt : dn W f ≲[W.sub] 1) :
    Y.Good D.actual f := by
  obtain ⟨s, g, q⟩ := Yard.low probe hf lt
  have b : Band Y (s ^ 9) :=
    ⟨filter_all _ => pow_pos ¡g.1 _, by ugrow [g.2, Y.large],
      by ugrow [g.2, W.a_pow, W.a_pos]⟩
  have u := b.forward hf
  obtain ⟨α, m⟩ := venue Y cen D
  have p : Y.Good D.actual (fun x => f x - soften (s ^ 9) f x) := by
    refine m.high g (hf.sub u) ?_ (b.short hf lt (by ugrow [g.2, g.1]))
    apply dn_of
    ring_maj [hf.d_major W, u.d_major W] with x M a c
    vgrow [a, c, lt, b.dn_bound hf]
  exact (p.add q).congr fun _ _ => .of_forall (sub_add_cancel ..)

namespace Rig
variable (D : Rig W C) {z : Hy X} {τ : Hy ℝ}

def phys : Hy (X → LC I ℝ) := C.lin D.y D.u

lemma wc_carry [DecidableEq I] (hx : Halo x)
    {v w : Hy (X → U)} (hv : Ev (ContDiffAt ℝ 2 v x))
    (e : Ev (w =ᶠ[𝓝 (D.Z x)] v ∘ D.T)) :
    Ev (wc D.actual v x = D.rho x • wc D.phys w (D.Z x)) := by
  filter_upwards [D.TZ hx, D.push_sm (D.chart_near hx), hv, e] with i a b c d
  rw [wc, wc, j2_congr d, j2_comp (a.symm ▸ c) (b.of_le (by decide)), a]
  exact (LC.smul_resid _ _ _).trans (congrArg _ (LC.resid_push ..))

lemma rho_size (hx : Halo x) : D.rho x ≐ 1 := by
  have h := show 0 < C.rho C.node from D.ok.rho_sm_pos.self_of_nhds.2
  have g := (D.rho_frame hx).close
  simp only [near_nhds_iff, Real.dist_eq] at g
  ugrow [g, h]

open Classical in
def send (f : Hy (X → U)) : Hy (X → U) :=
  fun z => if D.Z (D.T z) = z then (C.rho z)⁻¹ • f (D.T z) else 0

abbrev KeepsTime (Y : Yard W) (τ : Hy ℝ) :=
  Ev (∀ x, Y.time x ≤ 0 ↔ D.Z x 0 ≤ τ)

lemma send_germ (hz : Near (𝓝 C.node) z) :
    Ev (D.send f =ᶠ[𝓝 z] fun y => (C.rho y)⁻¹ • f (D.T y)) :=
  (D.germ_ZT hz).mono fun h => h.mono fun _ e => ite_eq_left e

lemma send_causal (clock : D.KeepsTime Y τ) (hf : Y.Forward f) :
    Ev (∀ z : X, z 0 ≤ τ → D.send f z = 0) := by
  filter_upwards [clock, hf.causal] with i k c z h
  unfold send
  split
  · rename_i e
    dsimp only
    rw [c, smul_zero]
    rwa [k, e]
  · rfl

lemma send_cp (hf : Y.Forward f) :
    Ev (HasCompactSupport (D.send f)) ∧
      ∀ z : Hy X, Active (D.send f) z → Near (𝓝 C.node) z ∧ Active f (D.T z) := by
  have p : Ev (∀ x ∈ tsupport f, ContinuousAt D.Z x ∧ D.T (D.Z x) = x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun a => ?_
    have h := (hf.home.loc a).halo
    exact ((D.chart_sm h).mono fun h => h.continuousAt).and (D.TZ h)
  have k : Ev (HasCompactSupport (D.send f) ∧ tsupport (D.send f) ⊆ D.Z '' tsupport f) := by
    filter_upwards [p, hf.cp] with i h c
    have u := c.image_of_continuousOn (f := D.Z)
      (fun x hx => (h x hx).1.continuousWithinAt)
    refine (fun g => ⟨u.of_isClosed_subset (isClosed_tsupport _) g, g⟩)
      (closure_minimal ?_ u.isClosed)
    intro z hz
    change D.send f z ≠ 0 at hz
    unfold send at hz
    split at hz
    case isFalse => contradiction
    rename_i e
    exact ⟨_, subset_closure (right_ne_zero_of_smul hz), e⟩
  refine ⟨k.left, fun z hz => ?_⟩
  have a : Ev (∃ x ∈ tsupport f, D.Z x = z) :=
    filter_all _ => (¡k.right) ¡hz
  obtain ⟨x, w⟩ := ev_exists.mp a
  refine ⟨(D.chart_near (hf.home.loc w.left).halo).congr w.right, ?_⟩
  filter_upwards [p, w] with i e a
  rw [← a.2, (e x a.1).2]
  exact a.1

lemma probes [DecidableEq I] (test : Test W C.node D.phys) (ht : Near (𝓝 (C.node 0)) τ)
    (clock : D.KeepsTime Y τ) : Y.Probes D.actual := by
  intro f hf sj
  obtain ⟨c, s⟩ := D.send_cp hf
  have jet (z : Hy X) : SmoothJetAt W.sub 1 (D.send f) z := by
    by_cases h : Active (D.send f) z
    · obtain ⟨hz, act⟩ := s z h
      obtain ⟨q, r⟩ := sj _ act
      refine JAt.congr ?_ (D.send_germ hz)
      have a : SmoothJetAt W.sub 1 (fun y => (C.rho y)⁻¹) z :=
        JAt.of_near (D.ok.rho_sm_pos.mono fun _ k => k.1.inv k.2.ne') hz
      have b := (D.push_sj hz (by ugrow [r, rr_radius W (D.T z)])).comp_left q
      exact (a.smul b).mono (by ugrow [])
    · exact JAt.zero.congr (quiet h)
  have sm := (ev_forall.mpr fun z => (jet z).sm).mono fun h => contDiff_iff_contDiffAt.mpr h
  obtain ⟨w, k⟩ := test τ ht _ (sm.and c) (fun z => (jet z).jet)
    (fun z a => (s z a).1) (D.send_causal clock hf)
  refine ⟨fun x => w (D.Z x), fun x hx => ?_⟩
  have h := hx.here.halo
  have near := D.chart_near h
  obtain ⟨a, b, l⟩ := k _ near
  change ‖wc D.phys w (D.Z x) - D.send f (D.Z x)‖ ≲ _ at l
  have d : Ev (ContDiffAt ℝ 2 (fun y => w (D.Z y)) x) :=
    filter_all _ => (¡a).1.comp x ((¡(D.chart_sm h)).of_le (by decide))
  refine ⟨filter_all _ => ⟨¡d, fun g => (¡a).2 (((¡clock) x).mp g)⟩, b, ?_⟩
  have e := D.wc_carry (w := w) h d ((D.germ_ZT near).mono fun p =>
    p.mono fun _ q => congrArg _ q.symm)
  have n := D.rho_size h
  have u : Ev (D.rho x ≠ 0) := by ugrow [n]
  have eq : Ev (wc D.actual (fun y => w (D.Z y)) x - f x =
      D.rho x • (wc D.phys w (D.Z x) - D.send f (D.Z x))) := by
    filter_upwards [D.send_germ (f := f) near, D.TZ h, u, e] with i p t nz e
    rw [e, p.eq_of_nhds, t, smul_sub]
    exact congrArg _ (smul_inv_smul₀ nz _).symm
  vgrow [l, n, eq]

open MeasureTheory Gauge

private lemma mass_bound {s : Set X} (hs : IsCompact s)
    {F G : X → X} {B : ℝ} (h : ∀ x ∈ s,
      ContinuousAt F x ∧ G (F x) = x ∧ DifferentiableAt ℝ G (F x) ∧
      |(fderiv ℝ G (F x)).det| ≤ B) :
    AEMeasurable F (volume.restrict s) ∧
    (volume.restrict s).map F ≤ ENNReal.ofReal B • volume := by
  have c : ContinuousOn F s := fun x hx => (h x hx).1.continuousWithinAt
  have m := c.aemeasurable (μ := volume) hs.measurableSet
  refine ⟨m, Measure.le_iff.mpr fun t ht => ?_⟩
  have k := ht.inter (hs.image_of_continuousOn c).measurableSet
  rw [Measure.map_apply_of_aemeasurable m ht, Measure.restrict_apply' hs.measurableSet]
  have b := addHaar_image_le_lintegral_abs_det_fderiv volume k (f := G)
    (f' := fderiv ℝ G) (by
      rintro _ ⟨_, x, hx, rfl⟩; exact (h x hx).2.2.1.hasFDerivAt.hasFDerivWithinAt)
  refine (measure_mono ?_).trans (b.trans ?_)
  · exact fun x hx => ⟨_, ⟨hx.1, _, hx.2, rfl⟩, (h x hx.2).2.1⟩
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal B) ?_).trans ?_
  · apply (ae_restrict_mem k).mono
    rintro _ ⟨_, x, hx, rfl⟩
    exact ENNReal.ofReal_le_ofReal (h x hx).2.2.2
  · rw [setLIntegral_const]
    exact mul_le_mul_right (measure_mono Set.inter_subset_left) _

variable {p : Hy X → Hy ℝ → Prop} {S : Hy (Set X)}

lemma transfer (F G : Hy (X → X)) (J : Fin 4 → X) (hs : Ev (IsCompact S))
    (h : ∀ x : Hy X, Ev (x ∈ S) →
      Ev (ContinuousAt F x ∧ G (F x) = x ∧ DifferentiableAt ℝ G (F x)) ∧
      Near (𝓝 J) (grad G (F x)))
    (mp : Major volume p) : Major (volume.restrict S) (fun x M => p (F x) M) := by
  obtain ⟨C, k⟩ := (isCompact_closedBall (0 : X →L[ℝ] X) (4*(‖J‖+1))).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  have bm : Ev (AEMeasurable F (volume.restrict S) ∧
      (volume.restrict S).map F ≤ ENNReal.ofReal (max C 0) • volume) := by
    have w : Ev (∀ x ∈ S, ContinuousAt F x ∧ G (F x) = x ∧ DifferentiableAt ℝ G (F x) ∧
        |(fderiv ℝ G (F x)).det| ≤ max C 0) := by
      refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
      have n := h x hx
      filter_upwards [n.1, n.2.ev (gt_mem (J := J))] with i e lt
      refine ⟨e.1, e.2.1, e.2.2, (k _ ?_).trans (le_max_left ..)⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (norm_fderiv_le_sum_pd _ _).trans ?_
      simpa [mul_add] using! Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        (norm_le_pi_norm _ i).trans lt.le
    exact filter_all _ => mass_bound ¡hs ¡w
  obtain ⟨s, w, a, b, l⟩ := mp
  have z := (GBound.of_ball (b := Budget.base) b).lmap_scale
    (.of_forall (le_max_right ..)) bm.left bm.right
  have c : Ev (∀ᵐ x ∂(volume.restrict S), s (F x)) := by
    filter_upwards [bm, a] with i e d
    apply ae_of_ae_map e.1
    apply ae_mono e.2
    rw [mem_ae_iff, Measure.smul_apply, mem_ae_iff.mp d, smul_zero]
  majorize [z.major1, Major.ae c, Major.nonneg] with x M q u v
  exact l _ _ u v (by ugrow [q])
where
  gt_mem {J : Fin 4 → X} : ∀ᶠ K in 𝓝 J, ‖K‖ < ‖J‖ + 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))

lemma via_T (hs : Ev (IsCompact S))
    (near : ∀ z : Hy X, Ev (z ∈ S) → Near (𝓝 C.node) z)
    (mp : Major volume p) : Major (volume.restrict S) (fun z M => p (D.T z) M) :=
  transfer D.T D.Z (grad C.χ 0) hs (fun z hz =>
    let h := near z hz
    let n := D.push_halo h
    ⟨filter_all _ => ⟨(¡(D.push_sm h)).continuousAt,
      ¡(D.ZT h), (¡(D.chart_sm n)).differentiableAt (by decide)⟩,
      D.chart_grad n⟩) mp

lemma via_Z (hs : Ev (IsCompact S))
    (near : ∀ x : Hy X, Ev (x ∈ S) → Halo x)
    (mp : Major volume p) : Major volume (fun x M => Ev (x ∈ S) → p (D.Z x) M) :=
  (Major.restrict_iff (hs.mono fun h => h.measurableSet)).mp
  (transfer D.Z D.T (grad C.κ C.node) hs (fun x hx =>
    let h := near x hx
    let n := D.chart_near h
    ⟨filter_all _ => ⟨(¡(D.chart_sm h)).continuousAt,
      ¡(D.TZ h), (¡(D.push_sm n)).differentiableAt (by decide)⟩,
      D.push_grad n⟩) mp)

def wt : Hy (X → ℝ) := fun z => dw W (D.T z)

lemma wt_cont (hz : Near (𝓝 C.node) z) : Ev (ContinuousAt D.wt z) :=
  filter_all _ => (¡(dw_cont W)).continuousAt.comp (¡(D.push_sm hz)).continuousAt

lemma wt_poly (hz : Near (𝓝 C.node) z) : D.wt z ≐[W.poly] 1 := by
  unfold wt dw; ugrow [unit_of_poly (D.push_halo hz) W, rr_size W (D.T z)]

def receive (Y : Yard W) (f : Hy (X → U)) : Hy (X → U) :=
  fun x => Y.patch x • D.rho x • f (D.Z x)

lemma receive_ok (clock : D.KeepsTime Y τ)
    (sm : Ev (ContDiff ℝ ∞ f)) (causal : Ev (∀ z, z 0 ≤ τ → f z = 0))
    (bound : (fun z => D.wt z • f z) ≲g[L2 volume] 1) :
    Y.Forward (D.receive Y f) ∧ dn W (D.receive Y f) ≲[W.sub] 1 := by
  constructor
  · refine patched le_rfl (fun x hx => ?_) (fun x hx p => ?_)
    · have h := hx.here.halo
      exact filter_all _ => (¡((D.rho_frame h).clear.smAt)).smul
        ((¡sm).contDiffAt.comp x ¡(D.chart_sm h))
    · filter_upwards [p, clock, causal] with i k a b
      exact le_of_not_ge fun t => right_ne_zero_of_smul k (b _ ((a x).mp t))
  unfold dn
  apply wn_of
  majorize [D.via_Z Y.patch_local.cp
    (fun x a => (Y.patch_local.loc a).halo) bound.major] with x M k
  unfold receive
  by_cases h : Active Y.patch x
  · have hx := (Y.patch_local.loc h).halo
    have e : Ev (D.wt (D.Z x) = dw W x) :=
      filter_all _ => congrArg (dw W) ¡(D.TZ hx)
    vgrow [e, k h, (Y.patch_sj x).val, D.rho_size hx]
  · vgrow [hush h]

variable {v : Hy (X → I → ℝ)}

lemma init (clock : D.KeepsTime Y τ) (hv : Loc Y.Future 2 v)
    (hz : Near (𝓝 C.node) z) :
    Ev (z 0 = τ → j1 (v ∘ D.T) z = 0) := by
  filter_upwards [hv.causal, (hv.grad_lower (m := 1) le_rfl).causal, clock,
    hv.cd (D.T z), D.push_sm hz, D.ZT hz] with i a b c r t e p
  have g := (c _).mpr (show D.Z (D.T z) 0 ≤ τ by rw [e, p])
  exact Prod.ext (a _ g)
    ((grad_pull (r.differentiableAt (by decide)) (t.differentiableAt (by decide))).trans
      (by rw [b _ g, map_zero]; rfl))

section
variable [DecidableEq I]

lemma residual (hv : Loc Y.Future 2 v) (hz : Near (𝓝 C.node) z) (core : Y.Core (D.T z)) :
    Ev (wc D.actual v (D.T z) - D.receive Y f (D.T z) =
      D.rho (D.T z) • (wc D.phys (v ∘ D.T) z - f z)) := by
  have e := D.wc_carry (D.push_halo hz) (hv.cd (D.T z)) (.of_forall EventuallyEq.rfl)
  filter_upwards [e, core.one, D.ZT hz] with i p t a
  unfold receive; dsimp only
  rw [p, a, t, one_smul, smul_sub]

lemma approx (hs : Ev (IsCompact (closure S)))
    (near : ∀ z : Hy X, Ev (z ∈ closure S) → Near (𝓝 C.node) z)
    (core : ∀ z : Hy X, Ev (z ∈ closure S) → Y.Core (D.T z))
    (clock : D.KeepsTime Y τ)
    (good : Y.Good D.actual (D.receive Y f)) :
    ∃ w : Hy (X → U), ParaTest.Approx W D.phys D.wt S τ f w := by
  obtain ⟨v, hv, k⟩ := good
  have b := D.via_T hs near k
  have m := Major.restrict_mem (μ := volume) (hs.mono fun h => h.measurableSet)
  have le : Ev (volume.restrict S ≤ volume.restrict (closure S)) :=
    .of_forall (Measure.restrict_mono subset_closure le_rfl)
  refine ⟨v ∘ D.T, ?_, ?_, ?_, ?_⟩
  · refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    exact filter_all _ => (¡(hv.cd (D.T z))).comp z
      ((¡(D.push_sm (near z hz))).of_le (by decide))
  · exact ev_forall.mpr fun z => ev_imp.mpr fun hz => D.init clock hv (near z hz)
  · refine GBound.lmeasure (gbound_major_two.mpr ?_) le
    majorize [m, b] with z M hz q
    have a := core z hz
    simp only [Function.comp_apply]
    ugrow [(q a).1, a.here.rr_poly, rr_size W (D.T z)]
  · refine GBound.lmeasure (gbound_major_two.mpr ?_) le
    majorize [m, b] with z M hz q
    have a := core z hz
    unfold wt dw
    vgrow [(q a).2, D.residual (f := f) hv (near z hz) a, D.rho_size a.here.halo, rr_size W (D.T z)]
end

lemma clock_exists (ht : Near (𝓝 (C.node 0)) τ) :
    ∃ t : Hy (X → ℝ),
      Ev (∀ x, t x ≤ 0 ↔ D.Z x 0 ≤ τ) ∧ (t 0 ≺ 1) ∧
      ∀ x : Hy X, Halo x →
      Ev (ContDiffAt ℝ 1 t x) ∧ Near (𝓝 (tx 1 0)) (grad t x) := by
  obtain ⟨r, p, e⟩ := D.ok.time.self_of_nhds
  rw [tx_zero_zero] at e
  refine ⟨fun x => r⁻¹ • (D.Z x 0 - τ), .of_forall (fun x =>
    (smul_nonpos_iff_nonpos_of_pos_left (inv_pos.mpr p)).trans sub_nonpos), ?_, fun x hx => ?_⟩
  · have n : Halo 0 := halo_iff.mpr (by vgrow [])
    have a := ((D.chart_near n).map (continuous_apply 0).continuousAt).sub ht
    rw [sub_self, near_zero_iff] at a
    simp only [smul_eq_mul]
    ugrow [a]
  constructor
  · filter_upwards [D.chart_sm hx] with i h
    have t := contDiffAt_pi.mp (h.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))) 0
    exact contDiffAt_const.fun_smul (t.sub contDiffAt_const)
  have c : Continuous (fun g : Fin 4 → X => r⁻¹ • fun i => g i 0) := by fun_prop
  have h := (D.chart_grad hx).map c.continuousAt
  have b : (fun i => grad C.χ 0 i 0) = tx r 0 := e
  dsimp only at h
  rw [b, ← tx_smul, inv_mul_cancel₀ p.ne', smul_zero] at h
  apply h.congr
  filter_upwards [D.chart_sm hx] with i k
  rw [grad_const_smul]
  exact congrArg _ (funext fun _ =>
    ((pd_sub_const _).trans (pd_apply (k.differentiableAt (by decide)) 0)).symm)

lemma make_yard (hs : Ev (IsCompact S ∧ S.Nonempty))
    (near : ∀ z : Hy X, Ev (z ∈ S) → Near (𝓝 C.node) z)
    (ht : Near (𝓝 (C.node 0)) τ) :
    ∃ Y : Yard W, D.KeepsTime Y τ ∧ Y.Center ∧
      ∀ z : Hy X, Ev (z ∈ S) → Y.Core (D.T z) := by
  have c : Ev (ContinuousOn D.T S) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (D.push_sm (near z hz)).mono fun h =>
      h.continuousAt.continuousWithinAt
  have e : Ev (∃ z ∈ S, ∀ y ∈ S, ‖D.T y‖ ≤ ‖D.T z‖) :=
    filter_all _ => by
      obtain ⟨z, hz, m⟩ := (¡hs).1.exists_isMaxOn (¡hs).2 (¡c).norm
      exact ⟨z, hz, fun _ h => m h⟩
  obtain ⟨z, hz⟩ := ev_exists.mp e
  obtain ⟨t, clock, g, d⟩ := D.clock_exists ht
  let δ : Hy ℝ := W.L⁻¹ + √|t 0| + √‖D.T z‖
  have p : Ev (0 < δ) := filter_all _ => by
    have := ¡W.L_pos; unfold δ; positivity
  have s : δ ≺ 1 := by unfold δ; ugrow [g, (D.push_halo (near z hz.left)).small, W.L_slim]
  refine ⟨⟨δ, t, p, s, ?_, fun x hx => d x (halo_iff.mpr (by ugrow [hx, s]))⟩,
    clock, ?_, fun y hy => ?_⟩
  · unfold δ; ugrow [W.L_pos, W.L_sub]
  · change t 0 ≺ δ
    unfold δ at *; ugrow [s, p, W.L_pos]
  · change Ev (‖_‖ ≤ δ / _)
    have l := ev_imp.mp (hz.right.all y) hy
    unfold δ at *
    ugrow [l, s, p, W.L_pos]

open ParaTest (region Small)

lemma window {p : X} {a b r : Hy ℝ} (h : Small p a b r) :
    Ev (IsCompact (closure (region p a b r)) ∧ (closure (region p a b r)).Nonempty) ∧
    ∀ z : Hy X, Ev (z ∈ closure (region p a b r)) → Near (𝓝 p) z := by
  have k : Ev (closure (region p a b r) =
      txProd (Set.Icc a b) (Metric.closedBall (sp p) r)) := by
    filter_upwards [h.lt, h.pos] with i l p
    rw [region, closure_txProd, closure_Ioo l.ne, closure_ball _ p.ne']
  constructor
  · filter_upwards [k, h.lt, h.pos] with i e l pos
    rw [e]
    exact ⟨isCompact_txProd isCompact_Icc (isCompact_closedBall ..),
      tx a (sp p), tx_mem_txProd.mpr ⟨⟨le_rfl, l.le⟩, Metric.mem_closedBall_self pos.le⟩⟩
  intro z hz
  have q : Ev ((a ≤ z 0 ∧ z 0 ≤ b) ∧ dist (sp z) (sp p) ≤ r) :=
    filter_all _ => (¡k ▸ ¡hz : z ∈ txProd (Set.Icc a b) (Metric.closedBall (sp p) r))
  have t : Near (𝓝 (p 0)) (z 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h.start h.stop q.left.left q.left.right
  have w : Near (𝓝 (sp p)) (sp z) := by
    rw [near_nhds_iff]
    simp only [dist_eq_norm] at q ⊢
    ugrow [q, h.radius]
  have g := (t.prodMk w).map (txCLE 3).continuous.continuousAt
  simpa only [txCLE_apply, tx_sp] using g

theorem parametrix [RadarAPI] [Diffraction] (test : Test W C.node D.phys) :
    Parametrix W C.node D.phys := by
  classical
  refine ⟨D.wt, fun _ => D.wt_cont, fun _ => D.wt_poly, ?_⟩
  intro a b r small f hf
  obtain ⟨hs, near⟩ := window small
  obtain ⟨Y, clock, cen, core⟩ := D.make_yard hs near small.start
  have k : Ev (∀ z, z 0 ≤ a → f z = 0) :=
    hf.supp.mono fun q z t => by
      by_contra h
      exact (q (subset_closure h)).1.1.not_ge t
  obtain ⟨fw, le⟩ := D.receive_ok clock hf.smooth k hf.bound
  exact D.approx hs.left near core clock
    (solve_focus cen (D.probes test small.start clock) fw le)

end Rig

public theorem theory [RadarAPI] [Diffraction] : Theory where
  bounds := by
    rintro P I _ _ _ _ W C y u z ok ⟨d, h⟩
    exact Rig.bounds (D := (⟨y, u, d, ok, h⟩ : Rig W C))
  parametrix := by
    rintro P I _ _ _ _ W C y u ok ⟨d, h⟩
    exact Rig.parametrix (D := (⟨y, u, d, ok, h⟩ : Rig W C))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Focus.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
