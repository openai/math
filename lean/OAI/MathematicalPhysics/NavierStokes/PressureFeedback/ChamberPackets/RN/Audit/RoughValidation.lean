module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CarriageInMovingCoordinates
public import OAI.Analysis.Fourier.RectangularTorus.Periodize
public import OAI.Analysis.Fourier.RectangularTorus.Lattice
import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.ChamberPersistenceFilm
import OAI.Analysis.Calculus.JetBounds.Basic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.RN.Audit

open Set Function Metric VX Chamber
open scoped ContDiff FastNormed FastVector FastPacket

/-! ## Label geometry -/

/-- Cost of perturbing a known invertible matrix. -/
lemma perturb {A B : Mat 3 3} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (h : ‖A - B‖ * ‖B.inverse‖ ≤ 1 / 2) :
    ‖A.inverse‖ ≤ 2 * ‖B.inverse‖ ∧
    ‖A.inverse - B.inverse‖ ≤ ‖A.inverse‖ * (‖A - B‖ * ‖B.inverse‖) := by
  have hi : ‖A.inverse - B.inverse‖ ≤ ‖A.inverse‖ * (‖A - B‖ * ‖B.inverse‖) := by
    rw [norm_sub_rev]
    have e : B.inverse - A.inverse = A.inverse * ((A - B) * B.inverse) := by
      rw [sub_mul, mat_mul_inverse hb, mul_sub, mul_one, ← mul_assoc, mat_inverse_mul ha, one_mul]
    rw [e]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (norm_mul_le ..) (norm_nonneg _))
  refine ⟨?_, hi⟩
  linarith only [norm_sub_norm_le A.inverse B.inverse,
    hi.trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))]

lemma norm_app_sub (A B : Mat 3 3) (x y : R3) :
    ‖A x - B y‖ ≤ ‖A‖ * ‖x - y‖ + ‖A - B‖ * ‖y‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (A y) _).trans
  rw [← map_sub]
  exact add_le_add (A.le_opNorm _) ((A - B).le_opNorm _)

variable {p : CostBounds}

/-- Common setup. -/
structure Scene (s : Schedule) (c : Camera p) (f : Staff) (W : ℝ) (X : Wind) : Prop where
  model : Model s c f
  voucher : Voucher p W
  fixtures : Fixtures c f W X

variable {s : Schedule} {c : Camera p} {f : Staff} {W : ℝ} {X : Wind}

namespace Scene
variable (g : Scene s c f W X) {x : R3}
include g

lemma mx : Moves X := g.fixtures.moves

lemma dx_close (t x) : ‖dx X t x - dx f.Y₀ t x‖ ≤ discount W := by
  simpa [dx, fderiv_sub (g.mx.good.diff ..) (g.model.moves.good.diff ..)]
    using (g.fixtures.displacement t x trivial).fderiv_le one_pos le_rfl

lemma close (t x) : ‖X t x - f.Y₀ t x‖ ≤ discount W :=
  (g.fixtures.displacement t x trivial).norm_le

lemma inv_y (t) (hx : x ∈ c.work) : ‖(dx f.Y₀ t x).inverse‖ ≤ p.a 879 :=
  ChamberPersistence.F_inv_bound g.model t hx

variable [p.Ready]

lemma dx_norm (t) (hx : x ∈ c.work) : ‖dx X t x‖ ≤ p.a 880 := by
  apply (norm_le_norm_sub_add _ (dx f.Y₀ t x)).trans
  apply (add_le_add (g.dx_close ..)
    ((ChamberPersistence.Y_jet g.model t x hx).fderiv_le one_pos (by decide))).trans
  unfold discount
  spend [g.voucher.low]

lemma pert (t) (hx : x ∈ c.work) :
    ‖(dx X t x).inverse‖ ≤ p.a 880 ∧
    ‖(dx X t x).inverse - (dx f.Y₀ t x).inverse‖ ≤ (W ^ 149)⁻¹ := by
  have hd := g.dx_close t x
  unfold discount at hd
  have hb := g.inv_y t hx
  obtain ⟨h₁, h₂⟩ := perturb (A := dx X t x) (B := dx f.Y₀ t x)
    (g.mx.det_pos ..).ne' (g.model.moves.det_pos ..).ne' (by spend [hd, hb, g.voucher.low])
  constructor <;> spend [hd, hb, g.voucher.low, h₁, h₂]

lemma inv_norm (t) (hx : x ∈ c.work) : ‖(dx X t x).inverse‖ ≤ p.a 880 := (g.pert t hx).1

lemma jet (t) : JetBoundOn 120 1 1 (X t) c.work (p.big 928.601) := by
  rw [← sub_add_cancel (X t) (f.Y₀ t)]
  exact (((g.fixtures.cost t).subset (subset_univ _)).add
    ((ChamberPersistence.Y_jet g.model t).order (by decide))).weaken
    (by unfold budget; spend [])

lemma jet_inv (t) : JetBoundOn 120 1 1 (invFun (X t)) (X t '' c.work) (p.big 928.602) := by
  exact g.mx.jet_inv (g.jet t)
    (fun _ hx => (g.inv_norm t hx).trans (by spend [])) (by spend [])
    (fun _ hx => by
      spend [g.model.ok.radius.1, g.model.ok.radius.2, mem_closedBall_zero_iff.mp hx])

lemma dx_jet (t) : JetBoundOn 119 1 1 (dx X t) c.work (p.big 928.603) :=
  ((g.jet t).fderiv one_pos).weaken (by rw [max_self]; spend [])

lemma dinv_jet (t) : JetBoundOn 119 1 1 (fderiv ℝ (invFun (X t))) (X t '' c.work) (p.big 928.603) :=
  ((g.jet_inv t).fderiv one_pos).weaken (by rw [max_self]; spend [])

lemma invT_jet (t) : JetBoundOn 119 1 1 (invT (dx X) t) c.work (p.big 928.604) := by
  have h := (g.dinv_jet t).comp_unit ((g.jet t).order (by decide)) (mapsTo_image ..)
  simp_rw [g.mx.fderiv_inv_apply] at h
  exact h.weaken (by spend [])

lemma density_jet (t) : JetBoundOn 119 1 1 (density X t) c.work (p.big 928.605) := by
  have h := (g.invT_jet t).det3
  simp_rw [invT, det_inverse] at h
  exact h.weaken (by spend [])

end Scene

/-- Carry the two-form, then periodize. -/
def wrap (s : Schedule) (X u : Wind) : Wind := fun t => periodize s.L (carryTwo X u t)

/-- Carry the one-form (current), then periodize. -/
def post (s : Schedule) (X u : Wind) : Wind := fun t => periodize s.L (carryOne X u t)

variable {u v : Wind}

lemma good_carryOne (h : Moves X) (hu : Good u) : Good (carryOne X u) :=
  (h.good_placed hu).comp h.good_inv

/-! Euclidean support and periodization -/

def Local (s : Schedule) (v : R3 → R3) : Prop :=
  support v ⊆ Metric.closedBall 0 (s.L / 1000)

namespace Local
variable {a b : R3 → R3}

lemma compact (h : Local s a) : HasCompactSupport a :=
  .of_support_subset_isCompact (isCompact_closedBall ..) h

lemma here (h : Local s a) (hL : 0 < s.L) {x} (hx : x ∈ perBox s.L) :
    periodize s.L a x = a x :=
  (eventually_periodize hL (by linarith : s.L / 1000 < s.L / 2) hx).self_of_nhds a h

end Local

namespace Scene
variable (g : Scene s c f W X)
include g

lemma support (hu : c.wall.In 1 u) (t) : Function.support (u t) ⊆ c.work :=
  (hu.weaken g.model.rad (by norm_num [Wall.rim])).support t

/-- X agrees with nominal outside the work ball, so maps
the work ball into the same physical region. -/
lemma workspace_image (t) : X t '' c.work ⊆ workspace c f t := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy⟩ := (g.model.moves.bijective t).2 (X t x)
  refine ⟨y, ?_, hy⟩
  by_contra h
  have hv := (g.fixtures.here.weaken g.model.rad (by norm_num : (1.72:ℝ) ≤ 1.8)).support t
  have e : X t y - f.Y₀ t y = 0 := by by_contra hn; exact h (hv hn)
  have := (g.mx.bijective t).1 ((sub_eq_zero.mp e).trans hy)
  exact h (this.symm ▸ hx)

lemma inside (t) : X t '' c.work ⊆ closedBall 0 (s.L / 1000) :=
  (g.workspace_image t).trans (ChamberPersistence.work_room g.model t)

lemma carryTwo_work (hu : c.wall.In 1 u) (t) : Function.support (carryTwo X u t) ⊆ X t '' c.work :=
  g.mx.carryTwo_support (g.support hu t)

lemma carryTwo_local (hu : c.wall.In 1 u) (t) : Local s (carryTwo X u t) :=
  (g.carryTwo_work hu t).trans (g.inside t)

lemma carryOne_local (hu : c.wall.In 1 u) (t) : Local s (carryOne X u t) :=
  (g.mx.carryOne_support (g.support hu t)).trans (g.inside t)

variable [p.Ready]

lemma half : s.L / 1000 < s.L / 2 := ChamberPersistence.tiny_room g.model

lemma post_add (hu : c.wall.In 1 u) (hv : c.wall.In 1 v) :
    post s X (u + v) = post s X u + post s X v := by
  funext t
  have e : carryOne X (u + v) t = carryOne X u t + carryOne X v t := by
    funext; simp [carryOne, placed]
  rw [post, e]
  exact periodize_add g.model.pos (g.carryOne_local hu t).compact (g.carryOne_local hv t).compact

lemma wrap_add (hu : c.wall.In 1 u) (hv : c.wall.In 1 v) :
    wrap s X (u + v) = wrap s X u + wrap s X v := by
  funext t
  have e : carryTwo X (u + v) t = carryTwo X u t + carryTwo X v t := by
    funext; simp [carryTwo, carry, pullTwo]
  rw [wrap, e]
  exact periodize_add g.model.pos (g.carryTwo_local hu t).compact (g.carryTwo_local hv t).compact

lemma post_sub (hu : c.wall.In 1 u) (hv : c.wall.In 1 v) :
    post s X (u - v) = post s X u - post s X v :=
  eq_sub_of_add_eq (by rw [← g.post_add (hu.sub hv) hv, sub_add_cancel])

variable {I : Set ℝ}

lemma wrap_closed (hu : c.wall.In 1 u) (h : Good u) (hd : ∀ t, coordDivergence (u t) = 0) (t) :
    coordDivergence (wrap s X u t) = 0 := by
  rw [wrap, coordDivergence_periodize g.model.pos g.half (g.carryTwo_local hu t), carryTwo,
    g.mx.divg_carry h t (hd t), periodize_zero]

lemma wrap_cx (hu : c.wall.In 1 u) (hx : SpatialContDiffOn ∞ X (I ×ˢ univ))
    (h : SpatialContDiffOn ∞ u (I ×ˢ univ)) :
    CxPer ∞ s.L (wrap s X u) I :=
  ⟨SpatialContDiffOn.periodize (g.mx.cx_carry hx h) g.model.pos g.half
    (fun t _ => g.carryTwo_local hu t),
    fun _ _ => isPer_periodize _ _⟩

lemma good_post (hu : c.wall.In 1 u) (h : Good u) : Good (post s X u) :=
  (good_carryOne g.mx h).periodize g.model.pos g.half (g.carryOne_local hu)

lemma post_cxR (hu : c.wall.In 1 u) (h : Good u) : CxRPer ∞ s.L (post s X u) I :=
  (CxROn.cxRPer (g.good_post hu h).cxROn g.model.pos
    (fun _ _ => isPer_periodize _ _)).mono (subset_univ _)

/-! Operator costs -/

variable {t A : ℝ}

lemma carried (hu : c.wall.In 1 u) (h : JetBoundOn 100 1 1 (u t) univ A) :
    JetBoundOn 100 1 1 (carryTwo X u t) univ (p.big 928.62 * A) ∧
    JetBoundOn 100 1 1 (carryOne X u t) univ (p.big 928.62 * A) := by
  have hA := h.nonneg univ_nonempty
  obtain ⟨j, k⟩ := g.mx.carry_jet (isCompact_closedBall ..)
    ((g.jet_inv t).order (by decide)) (by spend [])
    ((g.dinv_jet t).order (by decide)) (by spend [])
    (g.support hu t) h ⟨zero_le_one, le_rfl⟩
  exact ⟨j.weaken (by spend [hA]), k.weaken (by spend [hA])⟩

lemma wrap_jet (hu : c.wall.In 1 u) (h : JetBoundOn 100 1 1 (u t) univ A) :
    JetBoundOn 100 1 1 (wrap s X u t) univ (p.big 928.62 * A) :=
  JetBoundOn.periodize (hj := (g.carried hu h).1) g.model.pos g.half (g.carryTwo_local hu t)

lemma post_jet (hu : c.wall.In 1 u) (h : JetBoundOn 100 1 1 (u t) univ A) :
    JetBoundOn 100 1 1 (post s X u t) univ (p.big 928.62 * A) :=
  JetBoundOn.periodize (hj := (g.carried hu h).2) g.model.pos g.half (g.carryOne_local hu t)

lemma wrap_norm (hu : c.wall.In 1 u) (h : ∀ x, ‖u t x‖ ≤ A) (x) :
    ‖wrap s X u t x‖ ≤ p.a 881 * A := by
  have hA := (norm_nonneg _).trans (h 0)
  refine ChamberPersistence.norm_room g.model (g.carryTwo_local hu t) (fun y => ?_) x
  exact (g.mx.carry_norm (g.support hu t)
    (fun _ hz => g.inv_norm t hz) (by spend []) h y).1.trans (by spend [hA])

/-! Comparison to nominal -/

/-- Nearness survives carriage *comparing at moved points*. -/
lemma carry_near (hu : c.wall.In 1 u) (hv : Function.support (v t) ⊆ c.work)
    (x) (hd : ‖u t x - v t x‖ ≤ discount W) (hb : ‖v t x‖ ≤ p.a 918) :
    ‖carryTwo X u t (X t x) - carryTwo f.Y₀ v t (f.Y₀ t x)‖ ≤ (W ^ 145)⁻¹ ∧
    ‖carryOne X u t (X t x) - carryOne f.Y₀ v t (f.Y₀ t x)‖ ≤ (W ^ 145)⁻¹ := by
  rw [g.mx.carryTwo_eq, g.model.moves.carryTwo_eq,
    g.mx.carryOne_eq, g.model.moves.carryOne_eq]
  by_cases hx : x ∈ c.work
  · unfold discount at hd
    refine ⟨(norm_app_sub ..).trans ?_, (norm_app_sub ..).trans ?_⟩
    · have h := norm_adjug₃_sub_le (dx X t x).inverse (dx f.Y₀ t x).inverse
      spend [hd, hb, g.pert t hx, g.inv_y t hx, h, g.voucher.low,
        norm_adjug₃_le (dx X t x).inverse]
    · simp only [← transpCLM_apply, ← map_sub]
      simp only [transpCLM_apply, norm_transp]
      spend [hd, hb, g.pert t hx, g.voucher.low]
  · have e : u t x = 0 := by by_contra h; exact hx (g.support hu t h)
    have e' : v t x = 0 := by by_contra h; exact hx (hv h)
    simpa [e, e'] using (show 0 ≤ (W ^ 145)⁻¹ by spend [g.voucher.low])

/-- For nominal vorticity we can then return cheaply to same-point comparison. -/
lemma near (hu : c.wall.In 1 u) (h : ∀ x, ‖u t x - f.launch x‖ ≤ discount W) (x) :
    ‖wrap s X u t x - s.w t x‖ ≤ (W ^ 140)⁻¹ := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox g.model.pos x
  rw [wrap, ← periodize_perShift _ _ x k, ← (ChamberPersistence.omega_per g.model t).per.perShift x k,
    (g.carryTwo_local hu t).here g.model.pos hk, ChamberPersistence.omega_box g.model hk]
  generalize x + perShift s.L k = y
  obtain ⟨z, rfl⟩ := (g.mx.bijective t).2 y
  have hb := (g.model.woven.jet z trivial).norm_le
  have h₀ := (g.carry_near hu ((ChamberPersistence.launch_strip g.model).work g.model t)
    z (h z) (hb.trans (by spend []))).1
  have d := g.close t z
  unfold discount at d
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ChamberPersistence.castle f t (f.Y₀ t z)) _).trans
  rw [norm_sub_rev (ChamberPersistence.castle _ _ _)]
  exact (add_le_add h₀ ((g.model.castle_jet t).norm_sub_le_unit
    (by decide) convex_univ trivial trivial)).trans (by spend [d, g.voucher.low])

end Scene

/-! ## Current errors

Only on the inner wall do we have approximate trajectories
and therefore tiny density drift. All currents are supported there.
-/

open _root_.MeasureTheory

/-- Spatial jet cost integrating a good time derivative. -/
lemma integrate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b)
    {u v : Film E} (h : HasDtR u v (Icc a b)) (hv : Good v)
    {K : Set R3} {k : ℕ} {C : ℝ} (hK : IsOpen K)
    (hj : ∀ t ∈ Icc a b, JetBoundOn k 1 1 (v t) K C) :
    JetBoundOn k 1 1 (u b - u a) K ((b - a) * C) := by
  have h₀ : (fun y => ∫ t in Ioc a b, v t y) = u b - u a :=
    funext fun y => (intervalIntegral.integral_of_le hab).symm.trans
      ((h y).integral_eq_sub hab (hv.intervalIntegrable y a b))
  rw [← h₀]
  refine (jetOn_integral hK one_pos (integrable_const C)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hj t (Ioc_subset_Icc_self ht))
    (fun x _ => (hv.intervalIntegrable x a b).1.aestronglyMeasurable)).weaken ?_
  simp [sub_nonneg.mpr hab]

variable {Z V : Wind}

/-- Trajectory component of a base preview. -/
structure Track (s : Schedule) (c : Camera p) (X Z V : Wind) : Prop where
  good : Good Z
  dt : HasDtR X Z s.I
  close (t) : JetBoundOn 120 1 1 ((Z - V) t) (Metric.ball 0 (1.70 * c.radius)) (error p)
  drift : Drift X V

structure Label (c : Camera p) (u : Wind) : Prop where
  good : Good u
  compact : c.wall.In 1 u

lemma Label.zero : Label c 0 := ⟨.zero, .zero⟩

lemma Label.add (hu : Label c u) (hv : Label c v) : Label c (u + v) :=
  ⟨hu.good.add hv.good, hu.compact.add hv.compact⟩

/-- Unfreezing or trajectory error. -/
structure Mist (s : Schedule) (c : Camera p) (u : Wind) : Prop extends Label c u where
  jet : ∀ t ∈ s.I, JetBoundOn 100 1 1 (u t) univ (p.x 1.1207)⁻¹

lemma Mist.zero [p.Ready] : Mist s c 0 :=
  ⟨.zero, fun _ _ _ _ => .weaken .zero (by spend [])⟩

abbrev core (c : Camera p) := Metric.ball (0 : R3) (1.70 * c.radius)

/-! Algebra -/

lemma expansion_sub (X : Wind) (hu : Good u) (hv : Good v) :
    expansion X (u - v) = expansion X u - expansion X v := by
  unfold expansion strain
  rw [hu.dx_sub hv, sub_mul]
  funext t x
  exact map_sub (mtraceCLM ℝ) (strain X u t x) (strain X v t x)

lemma tension_sub (h : Moves X) {ρ σ} (ha : Good ρ) (hb : Good σ) (hu : Good u) :
    tension X (ρ - σ) u = tension X ρ u - tension X σ u := by
  have h₁ := h.good.dx.act hu
  unfold tension curlFrame body
  rw [sub_smul, Good.dx_sub (g := ρ • _) (h := σ • _) (ha.smul h₁) (hb.smul h₁)]
  simp_rw [sub_act, wedge_sub, Finset.sum_sub_distrib, act_sub]

lemma drive_sub (X u v j : Wind) :
    drive X (u - v) j = drive X u j - drive X v j := by
  unfold drive; rw [act_sub, sub_wedge]

lemma curlFrame_cost {G : Tensor} {U : Set R3} {t a b : ℝ}
    (hG : JetBoundOn 100 1 1 (G t) U a) (hu : JetBoundOn 101 1 1 (u t) U b) :
    JetBoundOn 100 1 1 (curlFrame G u t) U (3 * ((101 * b) * a)) := by
  have h : JetBoundOn 100 1 1 (dx u t) U (101 * b) := by
    exact (hu.fderiv one_pos).weaken (by norm_num)
  have hi (i : Fin 3) : JetBoundOn 100 1 1
    ((basisV i ⋏₃ dx u ⊡ G ⊡ basisV i) t) U ((101 * b) * a) := by
    refine ((JetBoundOn.const _).cross (h.clm_apply (hG.clm_apply (.const _)))).weaken ?_
    simp
  rw [curlFrame, Finset.sum_apply]
  refine (JetBoundOn.sum (s := Finset.univ) (fun i _ => hi i)).weaken ?_
  simp

namespace Scene
variable (g : Scene s c f W X)
include g

lemma core_work : core c ⊆ c.work :=
  Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by norm_num) g.model.rad.le))

lemma mist {e} (he : Label c e) [p.Ready]
    (hj : ∀ t ∈ s.I, JetBoundOn 100 1 1 (e t) (core c) (p.x 1.1207)⁻¹) : Mist s c e :=
  ⟨he, fun t ht => (hj t ht).global
    ((he.compact.tsupport t).trans (Metric.closedBall_subset_ball
      (mul_lt_mul_of_pos_right (by norm_num [Wall.rim]) g.model.rad)))
    (by spend [])⟩

variable [p.Ready] (h : Track s c X Z V)
include h

lemma drive_mist (hu : Role c u) : Mist s c (drive X (Z - V) u) := by
  refine g.mist ⟨g.mx.good_drive (h.good.sub h.drift.good) hu.good, hu.compact.drive _ _⟩ ?_
  intro t _
  exact ((((g.dx_jet t).adjug3.subset g.core_work).clm_apply ((h.close t).order (by decide))).cross
    (((g.density_jet t).subset g.core_work).smul
      (((hu.cost t).subset (subset_univ _)).order (by decide))) |>.order (by decide)).weaken
      (by unfold error budget; spend [])

lemma expansion_tiny (t) :
    JetBoundOn 119 1 1 (expansion X Z t) (core c) (p.x 1.12098)⁻¹ := by
  have he := expansion_sub X h.good h.drift.good
  rw [g.mx.expansion_zero h.drift, sub_zero] at he
  rw [← he]
  exact (((h.close t).fderiv one_pos).mul
    ((g.invT_jet t).subset g.core_work)).mat_trace.weaken (by rw [max_self]; unfold error; spend [])

lemma density_change {t} (ht : t ∈ s.I) :
    JetBoundOn 119 1 1 (density X t - density X s.a) (core c) (p.x 1.1209)⁻¹ := by
  have hd := g.mx.dt_density h.good h.dt ordConnected_Icc
  have hgood : Good (-(expansion X Z * density X)) :=
    ((g.mx.good_expansion h.good).mul g.mx.good_density).neg
  refine (integrate ht.1 (hd.mono (Icc_subset_Icc_right ht.2)) hgood isOpen_ball (fun u _ =>
    ((g.expansion_tiny h u).mul ((g.density_jet u).subset g.core_work)).neg)).weaken ?_
  have ha : 0 ≤ s.a := (g.model.interval (left_mem_Icc.mpr g.model.ab)).1
  have hle : t - s.a ≤ 2 := sub_le_self t ha |>.trans (g.model.interval ht).2
  spend [hle]

lemma frozen_mist (hu : Role c u) {A : Load} (ha : Mellow s A)
    (hv : ∀ t ∈ s.I, |A.ν t| ≤ 16 * p.S) :
    Mist s c (diffuse s X A u + flux s X u A) := by
  refine g.mist ⟨(g.mx.good_diffuse hu.good ha).add (g.mx.good_flux hu.good ha),
    (hu.compact.diffuse _ _ _).add (hu.compact.flux _ _ _)⟩ ?_
  intro t ht
  let σ : Scalar := fun _ => density X s.a
  have hs : Good σ := .of_contDiff (g.mx.good_density.smooth _)
  have e : diffuse s X A u + flux s X u A =
      visc s A • tension X (density X - σ) u := by
    rw [tension_sub g.mx g.mx.good_density hs hu.good, smul_sub]
    rfl
  rw [e]
  let R := body X (density X - σ) u
  have hx := (g.dx_jet t).subset g.core_work
  have hb : JetBoundOn 119 1 1 (R t) (core c) (p.x 1.1208)⁻¹ :=
    ((g.density_change h ht).smul (hx.clm_apply
      (((hu.cost t).subset (subset_univ _)).order (by decide)))).weaken (by unfold budget; spend [])
  have hvj : JetBoundOn 100 1 1 (visc s A t) (core c) (16 * p.S) :=
    (JetBoundOn.const _).weaken (by rw [Real.norm_eq_abs]; exact hv _ (clip_mem g.model.ab t))
  exact (hvj.smul ((hx.mat_transp.order (by decide)).clm_apply
    (curlFrame_cost (((g.invT_jet t).subset g.core_work).order (by decide))
      (hb.order (by decide))))).weaken (by spend [])

end Scene
end PressureFeedback.ChamberPackets.RN.Audit

end

end OAI.MathematicalPhysics.NavierStokes
