module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorReference
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSlab
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRClassicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds

/-!
# Shared tools for exterior proofs

* The cylinder, fundamental block, zone.
* `JetsBd` (uniform bounds through given order) and `View.Low`.
* `JetsCv` and uniformity via periodicity.
* Tools on the `Reference` bundle.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set Filter Cyl
open Wave (cyl JetsBd JetsCv)
open scoped Real Topology

/-! ## Fundamental block -/

lemma rad_time (x : X 4) (r : ℝ) :
    rad (x + X.cons r 0) = rad x :=
  rad_echo .inner _ _

lemma tube_time {x : X 4} {R r : ℝ} :
    x + X.cons r 0 ∈ tube R ↔ x ∈ tube R := by
  rw [tube_mem, tube_mem, rad_time]

lemma of_block {T : ℝ} (ht : 0 < T) {x : X 4} (hx : x ∈ tube 1) :
    ∃ y ∈ cyl (ball 1) 0 T, ∃ n : ℤ, x = y + X.cons (n*T) 0 := by
  obtain ⟨n, hn⟩ := (PeriodCompact.tube ht 1).slip hx
  refine ⟨_, ⟨hn.2, hn.1⟩, -n, ?_⟩
  rw [Int.cast_neg, neg_mul, add_assoc, ← X.cons_add,
    add_neg_cancel, add_zero, X.cons_zero_zero, add_zero]

lemma pi_gt : 1 < Real.pi := by linarith only [Real.two_le_pi]

lemma tail_mem {x : X 4} (hx : x ∈ tube 1) : ‖X.tail x‖ ≤ 1 :=
  (norm_le_len _).trans hx

lemma fold_near {x : X 4} (hx : x ∈ tube 1) :
    foldX =ᶠ[𝓝 x] id := by
  have h := (tail_mem hx).trans_lt pi_gt
  filter_upwards [X.continuous_tail.norm.continuousAt.eventually
    (gt_mem_nhds h)] with y hy
  exact foldX_of_lt hy

lemma zone_inside [Epoch] [Cur] {C : ℝ} (h : MarkerPointX C)
    {s : Side} {a b : ℝ} (ha : 0.15 ≤ a) (hb : b ≤ 0.01)
    {x : X 4} (hx : x ∈ zoneX s a b) :
    tube 1 ∈ 𝓝 x := by
  rw [← mem_interior_iff_mem_nhds, tube_interior]
  have hg := h.fits s x ((tail_mem hx.1).trans pi_gt.le)
    (ha.trans hx.2.1) (hx.2.2.trans hb)
  exact hg.trans_lt (by norm_num)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem perX_blur {T : ℝ} {u : X 4 → F} (hu : PerX T u)
    [Cur] (K : Scale) (w : BlurWindow 4) (h : ℝ) :
    PerX T (K.blur w h u) :=
  ⟨fun x k => K.blur_periodic w h (fun x => hu.space x k) x,
    K.blur_periodic w h hu.time⟩

theorem low_regular {K : Scale} {f : ℋ (X 4 → F)}
    {S : ℋ (Set (X 4))} {n : ℕ} {d : ℝ}
    (hf : (View.of K S).Low n d f) : Ev (COn n f S) :=
  Ev.forall_imp.mpr fun x hx => hf.uc x hx n le_rfl

/-! ## Uniform finite norms -/

section

variable {S : Scale} {n : ℕ} {d : ℝ} {f : ℋ (X 4 → F)} {D : ℋ (Set (X 4))}

/-- Turn `Low` on `View.all` into ordinary uniform jet bounds of controlled size. -/
theorem global_of_low (h : (View.all S _).Low n d f) :
    ∃ B : ℋ ℝ, S.Bd d B ∧ Ev (0 ≤ B) ∧ Ev (JetsBd n f univ B) := by
  have hs (y : ℋ (X 4)) : S.g.Sym n f y 1 (S.val ^ d) := by
    simpa only [View.all, one_mul] using! h y trivial
  obtain ⟨M, bm, hb⟩ := Gauge.cb_of_sym hs
  refine ⟨M, Scale.Bd.of_dom bm, hb.mono (fun h => h.nonneg), ?_⟩
  evt [hb]
  exact ⟨fun _ _ => hb.reg.contDiffAt,
    fun w hw x _ => hb.bound w (by exact_mod_cast hw) x⟩

theorem low_of_jets {B : ℋ ℝ} (hb : S.Bd d B)
    (h : Ev (JetsBd n f D B)) :
    (View.of S D).Low n d f := by
  refine View.Low.intro ?_ fun w hw => View.bd_of.mpr fun x hx => ?_
  · intro x hx
    change Ev (x ∈ D) at hx
    apply UCAt.of_ev
    evt [h, hx]
    exact h.smooth x hx
  · apply hb.mono_left
    evt [h, hx]
    exact (h.bound w (by exact_mod_cast hw) x hx).trans (le_abs_self _)

theorem low_of_global {B : ℋ ℝ} (hb : S.Bd d B)
    (h : Ev (JetsBd n f univ B)) :
    (View.all S _).Low n d f :=
  fun y _ => low_of_jets hb h y (Ev.all (mem_univ _))

end

/-! ## Jet bounds on the spacetime cover -/

section

variable {D : Set (X 4)} {f g : X 4 → F} {x : X 4} {k l : ℕ∞} {A B : ℝ}

theorem jets_sub (hf : JetsBd k f D A) (hg : JetsBd k g D B) :
    JetsBd k (fun y => f y - g y) D (A+B) := by
  refine ⟨fun y hy => (hf.smooth y hy).sub (hg.smooth y hy), fun w hw y hy => ?_⟩
  rw [pds_sub w ((hf.smooth y hy).lower hw) ((hg.smooth y hy).lower hw)]
  exact (norm_sub_le ..).trans (add_le_add (hf.bound w hw y hy) (hg.bound w hw y hy))

theorem jets_const (c : F) : JetsBd k (fun _ => c) D ‖c‖ := by
  refine ⟨fun _ _ => contDiffAt_const, fun w _ y _ => ?_⟩
  obtain rfl | hw := eq_or_ne w []
  · exact le_rfl
  · rw [pds_const_of_ne_nil w hw, norm_zero]
    exact norm_nonneg _

theorem jets_neg (hf : JetsBd k f D B) :
    JetsBd k (fun x => -f x) D B := by
  simpa using jets_sub (jets_const 0) hf

theorem jets_add (hf : JetsBd k f D A) (hg : JetsBd k g D B) :
    JetsBd k (fun y => f y + g y) D (A+B) := by
  simpa only [sub_neg_eq_add] using jets_sub hf (jets_neg hg)

theorem jets_mono (hf : JetsBd k f D A) (hle : l ≤ k) (hb : A ≤ B) : JetsBd l f D B :=
  ⟨hf.smooth.lower hle, fun w hw y hy => (hf.bound w (hw.trans hle) y hy).trans hb⟩

theorem jets_restrict (hf : JetsBd k f D A) {S : Set (X 4)} (hs : S ⊆ D) :
    JetsBd k f S A :=
  ⟨fun y hy => hf.smooth y (hs hy), fun w hw y hy => hf.bound w hw y (hs hy)⟩

theorem jets_val (hf : JetsBd k f D A) (hx : x ∈ D) : ‖f x‖ ≤ A :=
  hf.bound [] (by simp) x hx

private lemma op_bound (L : X 4 →L[ℝ] F) (h : ∀ i, ‖L (axis _ i)‖ ≤ A) :
    ‖L‖ ≤ 4*A := by
  simpa using norm_le_of_columns h

theorem jets_deriv (hf : JetsBd k f D A) (hk : 1 ≤ k) (hx : x ∈ D) :
    ‖fderiv ℝ f x‖ ≤ 4*A := by
  exact op_bound _ fun i => hf.bound [i] (by simpa) x hx

theorem jets_lip (hf : JetsBd k f univ A) (hk : 1 ≤ k) (x y : X 4) :
    dist (f x) (f y) ≤ 4*A * dist x y := by
  have ha := (norm_nonneg _).trans (jets_val hf (mem_univ x))
  let C : NNReal := ⟨4*A, by positivity⟩
  have lip : LipschitzWith C f := lipschitzWith_of_nnnorm_fderiv_le
    (fun x => (hf.smooth x trivial).diff hk) (fun _ => jets_deriv hf hk trivial)
  exact lip.dist_le_mul x y

private theorem jets_pd (hf : JetsBd k f D B) (i : Fin 4) (hk : l+1 ≤ k) :
    JetsBd l (pd i f) D B := by
  refine ⟨hf.smooth.pd i hk, fun w hw => ?_⟩
  change ∀ x ∈ D, ‖pds w (pds [i] f) x‖ ≤ B
  rw [← pds_append]
  exact hf.bound _ (by simpa using (add_le_add_left hw 1).trans hk)

private theorem jets_slope (hf : JetsBd 2 f univ B) (x y : X 4) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ 16*B*dist x y := by
  rw [show 16*B*dist x y = 4*(4*B*dist x y) by ring]
  refine op_bound _ fun i => ?_
  exact dist_eq_norm_sub (pd i f x) (pd i f y) ▸ jets_lip (jets_pd hf i (by decide)) le_rfl x y

theorem jets_taylor (hf : JetsBd 2 f univ B) (x y : X 4) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ 16*B*‖y-x‖*‖y-x‖ := by
  have hb := (norm_nonneg _).trans (jets_val hf (mem_univ x))
  apply (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
  · exact fun z _ => (hf.smooth z trivial).diff (by decide)
  · exact fun z hz => (jets_slope hf z x).trans
      (mul_le_mul_of_nonneg_left hz (by positivity))
  · exact Metric.mem_closedBall_self (norm_nonneg _)
  · exact le_of_eq (dist_eq_norm_sub _ _)

theorem jets_ord {f : ℋ (X 4 → F)} {D : ℋ (Set (X 4))} {x : ℋ (X 4)}
    (hf : Ev (JetsBd k f D A)) (hx : Ev (x ∈ D)) :
    ordinary.Sym k f x (fun _ => 1) 1 := by
  refine ⟨fun n hn => ?_, fun w hw _ => ⟨A, ?_⟩⟩
  · evt [hf, hx]; exact (hf.smooth x hx).lower hn
  · evt [hf, hx]; simpa using hf.bound w hw x hx

private theorem jets_compact {k : ℕ} (hf : COn k f D) (hc : IsCompact D) :
    ∃ A, JetsBd k f D A := by
  have h : IsCompact (⋃ w ∈ {w : List (Fin 4) | w.length ≤ k}, pds w f '' D) :=
    (List.finite_length_le ..).isCompact_biUnion fun w hw =>
      hc.image_of_continuousOn (hf.pds (l := 0) w (by simpa using hw)).continuousOn
  obtain ⟨A, hA⟩ := h.exists_bound_of_continuousOn continuousOn_id
  exact ⟨A, hf, fun w hw x hx => hA _ (mem_iUnion₂.mpr ⟨w, by simpa using hw, x, hx, rfl⟩)⟩

theorem jets_per {k : ℕ} (hf : COn k f univ)
    {T : ℝ} (ht : 0 < T) (hp : PerX T f) :
    ∃ A, JetsBd k f univ A := by
  obtain ⟨A, hA⟩ := jets_compact (fun x _ => hf x trivial)
    (isCompact_closedBall (0 : X 4) (max T π))
  refine ⟨A, hf, fun w hw x _ => ?_⟩
  let z := foldX x
  obtain ⟨n, hn⟩ := slip_time ht (z 0)
  change ((z + X.cons (n*T) 0 : X 4) 0 ∈ _) at hn
  rw [← (hp.pds w).fold x, ← (hp.pds w).time.int_mul n z]
  apply hA.bound w hw
  rw [Metric.mem_closedBall, dist_zero_right, ← X.cons_tail (z + _),
    X.norm_cons, X.tail_add, X.tail_cons, add_zero, Real.norm_of_nonneg hn.1]
  exact max_le_max hn.2 (foldX_norm x)

theorem band_per (K : Scale) (hf : COn ⊤ f univ)
    {T : ℝ} (ht : 0 < T) (hp : PerX T f) (n : ℕ) :
    (View.all K _).Band n 0 0 f := by
  intro j
  rw [max_self, mul_zero, add_zero]
  obtain ⟨A, hA⟩ := jets_per (k := j) (hf.lower le_top) ht hp
  exact low_of_global (K.const_bd A) (Ev.all hA)

end

/-! ## Cylinder jet convergence -/

section
open StableAttractors.Extensions

variable {T : ℝ} (ht : 0 < T) {x : ℋ (X 4)}
variable {f : ℋ (X 4 → F)} {g : X 4 → F}

/-- From a `MetCmp` or `CertCmp` estimate centered at zero. -/
theorem jets_of_cmp {k : ℕ∞}
    (h : ∀ {t : ℋ ℝ} {t₀ : ℝ} {y : ℋ (X 3)} {y₀ : X 3},
      Cv (t - 0) t₀ → Cv y y₀ → Ev (y ∈ ball 1) →
      CvJet k f (X.cons t y) g (X.cons t₀ y₀)) :
    JetsCv k (tube 1) f g := by
  intro z hz w _ cv
  have ct := cv.post (continuous_apply 0).continuousAt
  simpa only [sub_zero, X.cons_tail] using h (ct.sub_const 0) cv.xtail hz

theorem jetsCv_reg {k : ℕ∞} (hc : JetsCv k (tube 1) f g) :
    COn k g (tube 1) :=
  fun y hy => (hc y (Ev.all hy) y hy tendsto_const_nhds).reg

include ht in
/-- Every jet of the approximating periodic field converges to a limit jet
somewhere in the compact block. -/
theorem wrap_jet {k : ℕ∞} (hc : JetsCv k (tube 1) f g)
    (hp : Ev (Periodic f T)) (hx : Ev (x ∈ tube 1)) :
    ∃ y ∈ Cyl.slab (Icc 0 T), CvJet k f x g y :=
  (PeriodCompact.tube ht 1).jet_limit hp hc hx

include ht in
theorem jetsCv_bd {k : ℕ} (hc : JetsCv k (tube 1) f g)
    (hp : Ev (Periodic f T)) :
    ∃ C : ℝ, Ev (JetsBd k f (tube 1) C) := by
  obtain ⟨C, hC⟩ := jets_compact (fun y h => jetsCv_reg hc y h.1)
    (slab_compact (isCompact_Icc (a := 0) (b := T)))
  have hb : Ev (∀ x ∈ tube 1, CAt k f x ∧
      ∀ w : List (Fin 4), w.length ≤ k → ‖pds w f x‖ ≤ C+1) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨y, hy, hj⟩ := wrap_jet ht hc hp hx
    refine Ev.and_iff.mpr ⟨hj.uc k le_rfl, Ev.forall_words fun w h => ?_⟩
    have hw : (w.length : ℕ∞) ≤ k := by exact_mod_cast h
    exact (hj.cv w hw).norm.eventually
      (ge_mem_nhds ((hC.bound w hw y hy).trans_lt (lt_add_one _)))
  refine ⟨C+1, ?_⟩
  evt [hb]
  exact ⟨fun x hx => (hb x hx).1, fun w hw x hx => (hb x hx).2 w (by exact_mod_cast hw)⟩

end

/-! ## Reference -/

variable [Epoch]

theorem υ_pos : 0 < υX := Epoch.tiny_pos _

theorem width_mag : H.Mag (-υX) widthX := H.pow_mag _

theorem width_pos [Cur] : 0 < widthX := Real.rpow_pos_of_pos H.pos _

theorem width_cv : Cv widthX 0 :=
  width_mag.1.cv_of_neg (neg_neg_of_pos υ_pos)

theorem station_jets (r : Reference) (s : Side) {k : ℕ∞}
    (hk : k ≤ Station.farLevel cfg) :
    JetsCv k (tube 1) (station.g s) (flatStation.g s) := by
  intro x hx y _ cv
  cases s
  · refine (r.cv.inner _ _ cv hx).lower (hk.trans ?_)
    unfold Station.farLevel Station.nearLevel
    exact_mod_cast (by omega : cfg.r/3 ≤ 65*cfg.r/100)
  · exact (r.cv.outer _ _ cv hx).lower hk

theorem station_per (r : Reference) (s : Side) :
    Ev (Periodic (station.g s) Δ) := by
  evt [r.moving, r.moving_period] with h e
  rw [← e]
  exact h.bg.geometry.periodic _

theorem Reference.met (r : Reference) (s : Side) :
    JetsCv (Station.farLevel cfg) (tube 1) (station.G s) (flatStation.G s) := by
  have := r.ready
  exact jets_of_cmp (r.cv.met s)

theorem Reference.side (r : Reference) (s : Side) :
    GoodSide (Station.farLevel cfg) s (flatStation.G s) := by
  have := r.ready
  have h := r.flat.bg.geometry.geo.good.side s
  exact ⟨fun x hx =>
    ⟨jetsCv_reg (r.met s) x hx, (h.good x hx).eventually_temporal⟩, h.rim⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX
