module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.Screen
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Regular
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Panel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CarriageInMovingCoordinates
public import OAI.Analysis.PotentialTheory.BiotSavart.Periodic
public import OAI.Analysis.Fourier.RectangularTorus.Periodize

/-!
# Label-film feedback and placement

For compact wall-label films (`Strip`). Placement (`Cargo.place`)
is their one-form pushforward under the nominal motion; curl
of the placement is pushforward of the curl as a two-form.

* Placement, room and compactness.
* Feedback identities, linearity and model integral equation.
* Placement prices using ordinary jets of the motion.
* Periodizing through curl and matching induced velocity.

Mostly working under just the nominal geometry
(`scene : RN.Model ...`).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPersistence

open ChamberPackets Set _root_.MeasureTheory Chamber
open ChamberPackets.VX (Schedule Movie Loadout)
open ChamberPackets.RN (Wind)
open scoped ContDiff FastVector
open Function Metric
open scoped FastPacket

/-! ## Feedback and strips -/

section

variable {p : CostBounds} (s : Schedule) (c : Camera p) (f : Staff)

/-- Feedback rate on label momentum (no wind). See also `place_kick`. -/
def kick (m : Wind) : Wind := Cargo.drive f 0 m

/-- Volterra feedback, integrating kick (with clipping). -/
def feedback (m : Wind) := prim f.a f.b (kick f m)

/-- Drive from wind only. -/
def gust (h : Wind) : Wind := Cargo.drive f h 0

/-- Right hand side of `residual m = ...`: launch plus integrated gust. -/
def source (π : R3 → R3) (h : Wind) := (fun _ => π) + prim f.a f.b (gust f h)

/-- Display equation: `residual m = D`, the free momentum. -/
def residual (m : Wind) := m - feedback f m

/-! ## Films -/

/-- Launch vorticity pushed forward, before periodizing. -/
def castle (t) := carry (f.Y₀ t) f.launch

variable {s c f} {m n : Wind} (scene : RN.Model s c f)

lemma Strip.zero : Strip c 0 := ⟨.zero, fun _ _ _ => rfl⟩

lemma Strip.add (hm : Strip c m) (hn : Strip c n) : Strip c (m + n) :=
  ⟨hm.good.add hn.good, hm.compact.add hn.compact⟩

lemma Strip.sub (hm : Strip c m) (hn : Strip c n) : Strip c (m - n) :=
  ⟨hm.good.sub hn.good, hm.compact.sub hn.compact⟩

lemma Strip.smul (hm : Strip c m) (r : ℝ) : Strip c (r • m) :=
  ⟨hm.good.const_smul _, fun t x hx => by simp [hm.compact t x hx]⟩

lemma Strip.rot (hm : Strip c m) : Strip c (RN.rot m) :=
  ⟨hm.good.rot, hm.compact.rot⟩

lemma Strip.prim (hm : Strip c m) (a b) : Strip c (prim a b m) :=
  ⟨hm.good.prim .., hm.compact.prim _ _⟩

include scene

lemma launch_strip : Strip c f.η₀ :=
  ⟨scene.launch, scene.launch_kept⟩

lemma Strip.work (hm : Strip c m) (t) : support (m t) ⊆ c.work :=
  (hm.compact.support t).trans (closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right (by norm_num [Wall.rim]) scene.rad.le))

lemma work_room (t) : workspace c f t ⊆ closedBall 0 (s.L / 1000) := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_closedBall_zero_iff.mpr (scene.room _ hx)

lemma Strip.carry_support (hm : Strip c m) (t) :
    support (carry (f.Y₀ t) (m t)) ⊆ workspace c f t :=
  scene.moves.carryTwo_support (hm.work scene t)

lemma castle_good : Good (castle f) :=
  scene.moves.good_carry scene.launch

lemma castle_support (t) : support (castle f t) ⊆ workspace c f t :=
  (launch_strip scene).carry_support scene t

lemma castle_room (t) : support (castle f t) ⊆ closedBall 0 (s.L / 1000) :=
  (castle_support scene t).trans (work_room scene t)

/-! ## Placement -/

lemma place_eq (m : Wind) (t x) :
    Cargo.place f m t (f.Y₀ t x) = transp (m := 3) (n := 3) (f.F₀ t x).inverse (m t x) :=
  scene.moves.carryOne_eq m t x

lemma F_det_ne (t x) : (f.F₀ t x).det ≠ 0 :=
  (scene.moves.det_pos t x).ne'

lemma Strip.place_good (hm : Strip c m) : Good (Cargo.place f m) :=
  (scene.moves.good_placed hm.good).comp scene.moves.good_inv

lemma Strip.place_support (hm : Strip c m) (t) :
    support (Cargo.place f m t) ⊆ workspace c f t :=
  scene.moves.carryOne_support (hm.work scene t)

lemma Strip.place_room (hm : Strip c m) (t) :
    support (Cargo.place f m t) ⊆ closedBall 0 (s.L / 1000) :=
  (hm.place_support scene t).trans (work_room scene t)

lemma Strip.zeta_good (hm : Strip c m) : Good (zeta f m) :=
  (hm.place_good scene).rot

lemma Strip.zeta_eq (hm : Strip c m) (t) :
    zeta f m t = carry (f.Y₀ t) (RN.rot m t) :=
  scene.moves.curl_placed t (hm.good.diff t)

lemma Strip.zeta_support (hm : Strip c m) (t) :
    support (zeta f m t) ⊆ workspace c f t := by
  rw [hm.zeta_eq scene]
  exact hm.rot.carry_support scene t

lemma Strip.zeta_room (hm : Strip c m) (t) :
    support (zeta f m t) ⊆ closedBall 0 (s.L / 1000) :=
  (hm.zeta_support scene t).trans (work_room scene t)

lemma Strip.zeta_compact (hm : Strip c m) (t) : HasCompactSupport (zeta f m t) :=
  .of_support_subset_isCompact (isCompact_closedBall ..) (hm.zeta_room scene t)

/-! ## Feedback

The integrand is a cross product in physical space. -/

lemma pull_kick (t x v) :
    transp (f.F₀ t x) (cross v (castle f t (f.Y₀ t x))) =
      cross ((f.F₀ t x).inverse v) (f.launch x) := by
  rw [castle, scene.moves.carry_apply, ← map_smul]
  change transp (f.F₀ t x) (cross _ (f.F₀ t x _)) = _
  rw [transp_cross_right, adjug_eq_inverse (F_det_ne scene _ _)]
  simp only [smul_apply, ← crossCLM_apply, map_smul]
  rw [inv_smul_smul₀ (F_det_ne scene _ _)]

omit scene in
lemma drive_eq (f : Staff) (h m t x) :
    Cargo.drive f h m t x =
      cross ((f.F₀ t x).inverse (inviscid f h m t (f.Y₀ t x))) (f.launch x) := rfl

omit scene in
lemma kick_eq (f : Staff) (m t x) :
    kick f m t x =
      cross ((f.F₀ t x).inverse (biotSavart 0 (zeta f m t) (f.Y₀ t x))) (f.launch x) := by
  simp [kick, drive_eq, inviscid, induced]

lemma place_drive (h m t y) :
    Cargo.place f (Cargo.drive f h m) t y =
      cross (inviscid f h m t y) (castle f t y) := by
  obtain ⟨x, rfl⟩ := (scene.moves.bijective t).surjective y
  rw [place_eq scene, drive_eq, ← pull_kick scene, ← mul_apply_eq_comp, ← transp_mul,
    mat_mul_inverse (F_det_ne scene _ _), transp_one]
  rfl

lemma place_kick (m t y) :
    Cargo.place f (kick f m) t y =
      cross (biotSavart 0 (zeta f m t) y) (castle f t y) := by
  simp [kick, place_drive scene, inviscid, induced]

lemma drive_kept (h m) : c.wall.In 0 (Cargo.drive f h m) :=
  scene.launch_kept.of_imp fun _ _ hx => by
    simp [Cargo.drive, show f.launch _ = 0 from hx]

section
variable [KernelTheory]

lemma Strip.wind_good (hm : Strip c m) : Good (selfField 0 (zeta f m)) :=
  (hm.zeta_good scene).bs (isCompact_closedBall ..) (hm.zeta_room scene) 0

lemma Strip.drive (hm : Strip c m) {h} (hh : Good h) : Strip c (Cargo.drive f h m) :=
  ⟨(scene.moves.good_matrix.act ((hh.add (hm.wind_good scene)).comp scene.moves.good)).cross
    scene.launch, drive_kept scene _ _⟩

lemma Strip.kick (hm : Strip c m) : Strip c (kick f m) :=
  hm.drive scene .zero

lemma Strip.feedback (hm : Strip c m) : Strip c (feedback f m) :=
  (hm.kick scene).prim _ _

lemma Strip.residual (hm : Strip c m) : Strip c (residual f m) :=
  hm.sub (hm.feedback scene)

end

/-! ## Linearity -/

section
omit scene
variable (f : Staff)

lemma place_zero : Cargo.place f 0 = 0 := by
  funext t x; simp [Cargo.place, placed]

lemma place_smul (r : ℝ) (m) : Cargo.place f (r • m) = r • Cargo.place f m := by
  funext t x; simp [Cargo.place, placed]

lemma place_add (m n) : Cargo.place f (m + n) = Cargo.place f m + Cargo.place f n := by
  funext t x; simp [Cargo.place, placed]

lemma place_sub (m n) : Cargo.place f (m - n) = Cargo.place f m - Cargo.place f n := by
  funext t x; simp [Cargo.place, placed]

lemma zeta_zero : zeta f 0 = 0 := by
  funext t; simp [zeta, place_zero, curl_op.zero]

lemma zeta_smul (r : ℝ) (m) : zeta f (r • m) = r • zeta f m := by
  funext t; simp [zeta, place_smul, curl_op.const_smul_pi]

lemma drive_smul (r : ℝ) (h m) :
    Cargo.drive f (r • h) (r • m) = r • Cargo.drive f h m := by
  funext t x; simp [drive_eq, inviscid, induced, zeta_smul, biotSavart_smul, ← smul_add,
    ← crossCLM_apply]

lemma gust_eq (h t x) :
    gust f h t x = cross ((f.F₀ t x).inverse (h t (f.Y₀ t x))) (f.launch x) := by
  simp [gust, drive_eq, inviscid, induced, zeta_zero, biotSavart_zero]

lemma drive_split (h m) : Cargo.drive f h m = gust f h + kick f m := by
  funext t x; simp [drive_eq, inviscid, induced, gust_eq, kick_eq, ← crossCLM_apply]

lemma gust_sub (h g) : gust f (h - g) = gust f h - gust f g := by
  funext t x; simp [gust_eq, ← crossCLM_apply]

end

section
variable (hm : Strip c m) (hn : Strip c n)
include hm hn

lemma zeta_add : zeta f (m + n) = zeta f m + zeta f n := by
  unfold zeta; rw [place_add]
  exact (hm.place_good scene).rot_add (hn.place_good scene)

lemma zeta_sub : zeta f (m - n) = zeta f m - zeta f n := by
  unfold zeta; rw [place_sub]
  exact (hm.place_good scene).rot_sub (hn.place_good scene)

variable [KernelTheory]

lemma drive_add (h g) :
    Cargo.drive f (h + g) (m + n) = Cargo.drive f h m + Cargo.drive f g n := by
  funext t x
  rw [drive_eq, inviscid, induced, zeta_add scene hm hn, Pi.add_apply (zeta _ _),
    biotSavart_add ((hm.zeta_good scene).smooth t).continuous
      ((hn.zeta_good scene).smooth t).continuous
      (.inr ⟨hm.zeta_compact scene t, hn.zeta_compact scene t⟩)]
  simp [drive_eq, inviscid, induced, ← crossCLM_apply]
  abel

lemma feedback_add : feedback f (m + n) = feedback f m + feedback f n := by
  have e : ChamberPersistence.kick f (m + n) =
    ChamberPersistence.kick f m + ChamberPersistence.kick f n := by
    simpa [kick] using drive_add scene hm hn 0 0
  rw [feedback, e]
  exact (hm.kick scene).good.prim_add (hn.kick scene).good

lemma feedback_sub : feedback f (m - n) = feedback f m - feedback f n := by
  rw [eq_sub_iff_add_eq, ← feedback_add scene (hm.sub hn) hn, sub_add_cancel]

lemma residual_sub : residual f (m - n) = residual f m - residual f n := by
  unfold residual
  rw [feedback_sub scene hm hn]
  abel

end

/-! ## Integrable equation -/

omit scene
section
variable {a b : ℝ}

lemma reelable (h : Good m) (a b) : Reelable a b m :=
  fun x => h.intervalIntegrable x a b

namespace Reelable

lemma thru (hm : Reelable a b m) {t} (ht : t ∈ Icc a b) : Reelable a t m :=
  fun x => (hm x).mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))

lemma congr (hm : Reelable a b m) (hab : a ≤ b) (he : EqOn m n (Icc a b)) :
    Reelable a b n := fun x => (hm x).congr (by
      rw [uIoc_of_le hab]
      exact fun t ht => congrFun (he (Ioc_subset_Icc_self ht)) _)

lemma add (hm : Reelable a b m) (hn : Reelable a b n) : Reelable a b (m + n) :=
  fun x => (hm x).add (hn x)

lemma sub (hm : Reelable a b m) (hn : Reelable a b n) : Reelable a b (m - n) :=
  fun x => (hm x).sub (hn x)

lemma smul (hm : Reelable a b m) (r : ℝ) : Reelable a b (r • m) :=
  fun x => (hm x).smul r

lemma prim_add (hm : Reelable a b m) (hn : Reelable a b n) (hab : a ≤ b) :
    prim a b (m + n) = prim a b m + prim a b n := by
  funext t x
  exact intervalIntegral.integral_add (hm.thru (clip_mem hab t) x) (hn.thru (clip_mem hab t) x)

lemma prim_sub (hm : Reelable a b m) (hn : Reelable a b n) (hab : a ≤ b) :
    prim a b (m - n) = prim a b m - prim a b n := by
  funext t x
  exact intervalIntegral.integral_sub (hm.thru (clip_mem hab t) x) (hn.thru (clip_mem hab t) x)

end Reelable

lemma prim_same (hab : a ≤ b) (he : EqOn m n (Icc a b)) :
    prim a b m = prim a b n := by
  funext t x
  exact intervalIntegral.integral_congr fun _ ht =>
    congrFun (he (uIcc_subset_Icc (left_mem_Icc.mpr hab) (clip_mem hab t) ht)) _

end

variable {π : R3 → R3} {h : Wind}

include scene
variable [KernelTheory]

lemma Strip.drive_reelable (hm : Strip c m) (hh : Reelable f.a f.b (gust f h)) :
    Reelable f.a f.b (Cargo.drive f h m) := by
  rw [drive_split]
  exact hh.add (reelable (hm.kick scene).good _ _)

lemma Strip.deviation (hm : Strip c m) (hh : Reelable f.a f.b (gust f h)) (π) :
    m - (fun _ => π) - ChamberPackets.prim f.a f.b (Cargo.drive f h m) =
      ChamberPersistence.residual f m - source f π h := by
  rw [drive_split, hh.prim_add (reelable (hm.kick scene).good _ _) scene.woven.duration.le,
    ChamberPersistence.residual, ChamberPersistence.feedback, source]
  abel

lemma Played.eq (hm : Played c f π h m) : residual f m = source f π h := by
  have hh : Reelable f.a f.b (gust f h) := by
    simpa [drive_split] using hm.integrable.sub (reelable (hm.strip.kick scene).good _ _)
  rw [← sub_eq_zero, ← hm.strip.deviation scene hh, sub_sub, sub_eq_zero]
  exact hm.eqn

lemma played_of_eq (hm : Strip c m) (hh : Reelable f.a f.b (gust f h))
    (he : residual f m = source f π h) : Played c f π h m := by
  refine ⟨hm, hm.drive_reelable scene hh, ?_⟩
  rw [← sub_eq_zero, ← sub_sub, hm.deviation scene hh, he, sub_self]

lemma Played.add (hm : Played c f π h m) {σ g} (hn : Played c f σ g n) :
    Played c f (π + σ) (h + g) (m + n) := by
  refine ⟨hm.strip.add hn.strip, ?_, ?_⟩
  · rw [drive_add scene hm.strip hn.strip]; exact hm.integrable.add hn.integrable
  rw [drive_add scene hm.strip hn.strip, hm.integrable.prim_add hn.integrable scene.woven.duration.le,
    show (fun _ : ℝ => π + σ) = (fun _ => π) + (fun _ => σ) from rfl, add_add_add_comm,
    ← hm.eqn, ← hn.eqn]

omit scene [KernelTheory] in
lemma Played.smul (hm : Played c f π h m) (r : ℝ) : Played c f (r • π) (r • h) (r • m) := by
  refine ⟨hm.strip.smul r, ?_, ?_⟩
  · rw [drive_smul]; exact hm.integrable.smul r
  rw [drive_smul, prim_smul, show (fun _ : ℝ => r • π) = r • (fun _ => π) from rfl,
    ← smul_add, ← hm.eqn]

omit scene [KernelTheory] in
lemma played_zero : Played c f 0 0 0 := by
  have e : Cargo.drive f 0 0 = 0 := by simpa using drive_smul f 0 0 0
  refine ⟨Strip.zero, ?_, ?_⟩
  · rw [e]; exact reelable .zero _ _
  rw [e, prim_zero, add_zero]
  rfl

/-! ## BRC -/

omit [KernelTheory] in
lemma drive_run (h m) :
    EqOn (Cargo.drive f (RN.run s h) m) (Cargo.drive f h m) f.period := by
  rw [scene.span]
  intro t ht
  funext x
  simp [Cargo.drive, RN.run, clip_eq ht]

lemma reelable_gust [p.Ready] (hh : CxRPer ∞ s.L h s.I) :
    Reelable f.a f.b (gust f h) :=
  (reelable (Strip.zero.drive scene (RN.good_run scene.ab (hh.cxROn scene.pos))).good _ _).congr
    scene.woven.duration.le (drive_run scene ..)

omit [KernelTheory] in
lemma Played.equation_run (hm : Played c f π h m) :
    m = (fun _ => π) + prim f.a f.b (Cargo.drive f (RN.run s h) m) := by
  rw [prim_same scene.woven.duration.le (drive_run scene h m)]
  exact hm.eqn

lemma Played.hasDtR_run [p.Ready] (hm : Played c f π h m) (hh : CxRPer ∞ s.L h s.I) :
    HasDtR m (Cargo.drive f (RN.run s h) m) s.I := by
  have hg := (hm.strip.drive scene (RN.good_run scene.ab (hh.cxROn scene.pos))).good
  rw [← scene.span]
  nth_rw 1 [hm.equation_run scene]
  intro x
  simpa only [zero_add] using! (HasDerivR.const (π x) _).add (hg.hasDtR_prim f.a f.b x)

end

/-!
## Placement estimates

Here we spend ordinary jet estimates on the nominal motion through
the whole work ball.
-/

variable {p : CostBounds} {s : Schedule} {c : Camera p} {f : Staff} (scene : RN.Model s c f)

/-- A derivative bound available up to a level suffices through
the whole ball if the estimated change is below the gap. -/
theorem self_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : R3 → E} {x} {r R B : ℝ}
    (hg : Differentiable ℝ g) (hb : ∀ y, ‖g y‖ ≤ R → ‖fderiv ℝ g y‖ ≤ B)
    (hB : 0 ≤ B) (h : ‖g x‖ + B * r < R) :
    ∀ y ∈ closedBall x r, ‖g y‖ < R := by
  intro y hy
  let s := {z | ‖g z‖ < R}
  have hx : x ∈ s := lt_of_le_of_lt
    (le_add_of_nonneg_right (mul_nonneg hB (dist_nonneg.trans hy))) h
  by_contra hn
  have op : IsOpen s := isOpen_lt hg.continuous.norm continuous_const
  obtain ⟨z, hz, e⟩ := op.isClosed_compl.exists_infDist_eq_dist ⟨y, hn⟩ x
  rw [dist_comm] at e
  have hl : closedBall x (dist z x) ⊆ {z | ‖g z‖ ≤ R} := by
    rw [← e]
    exact (closedBall_infDist_compl_subset_closure hx).trans
      (closure_minimal (fun z h => (show ‖g z‖ < R from h).le)
        (isClosed_le hg.continuous.norm continuous_const))
  have diff := (convex_closedBall x (dist z x)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hg w) (fun w hw => hb w (hl hw))
    (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
  have near : dist z x ≤ r := by
    rw [← e]
    exact (infDist_le_dist_of_mem (show y ∈ sᶜ from hn)).trans ((dist_comm ..).le.trans hy)
  rw [← dist_eq_norm z x] at diff
  apply hz
  change ‖g z‖ < R
  linarith only [h, diff.trans (mul_le_mul_of_nonneg_left near hB), norm_sub_norm_le (g z) (g x)]

include scene

lemma mem_workspace (t) {y} : y ∈ workspace c f t ↔ invFun (f.Y₀ t) y ∈ c.work := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [scene.moves.inv_apply]
  · intro hx
    exact ⟨_, hx, scene.moves.apply_inv _ _⟩

lemma Y_jet (t) : JetBoundOn 800 1 1 (f.Y₀ t) c.work (p.a 879) :=
  scene.woven.panel.jet _ _

lemma Yt_jet (t) : JetBoundOn 800 1 1 (f.Yt₀ t) c.work (p.a 879) :=
  scene.woven.panel.jet_t _ _

lemma F_inv_bound (t) {x} (hx : x ∈ c.work) : ‖(f.F₀ t x).inverse‖ ≤ p.a 879 :=
  scene.woven.panel.inv _ _ hx

variable [p.Ready]

lemma workspace_margin (t) {x} (hx : ‖x‖ ≤ 1.79 * c.radius) :
    closedBall (f.Y₀ t x) (p.a 880)⁻¹ ⊆ workspace c f t := by
  intro y hy
  rw [mem_workspace scene, Camera.work, mem_closedBall_zero_iff]
  apply le_of_lt
  refine self_map (scene.moves.good_inv.diff t) (B := p.a 879) ?_ (by spend []) ?_ y hy
  · intro z hz
    rw [scene.moves.fderiv_inv]
    exact F_inv_bound scene _ (mem_closedBall_zero_iff.mpr hz)
  rw [scene.moves.inv_apply]
  have h := scene.ok.radius.1
  have hb : p.a 879 * (p.a 880)⁻¹ < 0.01 := by spend []
  linarith

lemma Y_inv_jet (t) : JetBoundOn 800 1 1 (invFun (f.Y₀ t)) (workspace c f t) (p.a 880) :=
  scene.moves.jet_inv (Y_jet scene t) (fun _ hx => F_inv_bound scene _ hx) (by spend [])
    (fun _ hx => by spend [scene.ok.radius.1, scene.ok.radius.2, mem_closedBall_zero_iff.mp hx])

lemma dY_inv_jet (t) : JetBoundOn 799 1 1 (fderiv ℝ (invFun (f.Y₀ t))) (workspace c f t) (p.a 881) :=
  ((Y_inv_jet scene t).fderiv (k := 799) one_pos).weaken
    (by rw [max_self, Real.rpow_one]; push_cast; spend [])

/-! ## Placement (through 11 ordinary jets → sharp 10) -/

variable {t : ℝ} {A : ℝ}

private lemma carry_sharp {m} (hm : Strip c m) (ha : Sharp p 11 (m t) A) :
    Sharp p 10 (carry (f.Y₀ t) (m t)) (p.a 885 * A) ∧
    Sharp p 10 (Cargo.place f m t) (p.a 885 * A) := by
  obtain ⟨h, h'⟩ := scene.moves.carry_jet (isCompact_closedBall ..)
    ((Y_inv_jet scene t).order (by decide)) (by spend [])
    ((dY_inv_jet scene t).order (by decide)) (by spend [])
    (hm.work scene t) ha.jetOn (by constructor <;> spend [])
  have ha' := ha.nonneg univ_nonempty
  constructor
  · exact (h.holder convex_univ (by constructor <;> norm_num) (by spend [])).weaken
      (by push_cast; spend [ha'])
  · exact (h'.holder convex_univ (by constructor <;> norm_num) (by spend [])).weaken
      (by push_cast; spend [ha'])

lemma Strip.place_sharp {m} (hm : Strip c m) (ha : Sharp p 11 (m t) A) :
    Sharp p 10 (Cargo.place f m t) (p.a 885 * A) :=
  (carry_sharp scene hm ha).2

lemma Strip.zeta_sharp {m} (hm : Strip c m) (ha : Sharp p 11 (RN.rot m t) A) :
    Sharp p 10 (zeta f m t) (p.a 885 * A) :=
  hm.zeta_eq scene t ▸ (carry_sharp scene hm.rot ha).1

lemma Strip.place_bound {m} (hm : Strip c m) (h : ∀ x, ‖m t x‖ ≤ A) (y) :
    ‖Cargo.place f m t y‖ ≤ p.a 879 * A :=
  (scene.moves.carry_norm (hm.work scene t) (fun _ hx => F_inv_bound scene _ hx)
    (by spend []) h y).2

/-! ## Time continuity -/

section
omit [p.Ready]

lemma Y_cx : SpatialContDiffOn ∞ f.Y₀ (s.I ×ˢ univ) :=
  scene.moves.good.cxOn (fun x => (scene.motion x).cont)

lemma Y_inv_cx : SpatialContDiffOn ∞ (fun t => invFun (f.Y₀ t)) (s.I ×ˢ univ) :=
  scene.moves.cx_inv (Y_cx scene)

lemma castle_cx : SpatialContDiffOn ∞ (castle f) (s.I ×ˢ univ) :=
  scene.moves.cx_carry (Y_cx scene) (scene.launch.cxOn (fun _ => continuousOn_const))

variable {π : R3 → R3} {h m : Wind}

lemma Played.cx (hm : Played c f π h m) : SpatialContDiffOn ∞ m (s.I ×ˢ univ) := by
  apply hm.good.cxOn
  intro x
  rw [hm.eqn, ← scene.span]
  exact continuousOn_const.add
    ((intervalIntegral.continuousOn_primitive_interval' (hm.integrable x) left_mem_uIcc).comp
      continuous_clip.continuousOn
      (fun _ _ => Icc_subset_uIcc (clip_mem scene.woven.duration.le _)))

lemma Played.place_cx (hm : Played c f π h m) :
    SpatialContDiffOn ∞ (Cargo.place f m) (s.I ×ˢ univ) := by
  unfold Cargo.place
  simp_rw [scene.moves.placed_comp_inv]
  unfold pullOne
  simp_rw [jacobian_eq_fderiv, ofRealMat_real]
  have g := Y_inv_cx scene
  exact ((g.fderiv (by simp)).postcomp _ (transpCLM ℝ).contDiff).clm_apply
    ((hm.cx scene).comp g (fun _ hz => ⟨hz.1, trivial⟩))

lemma Played.zeta_cx (hm : Played c f π h m) : SpatialContDiffOn ∞ (zeta f m) (s.I ×ˢ univ) :=
  SpatialContDiffOn.diffOp (hm.place_cx scene) curl_op (by simp)

end

/-! ## Periodizations -/

variable {π : R3 → R3} {h m : Wind}

lemma tiny_room : s.L / 1000 < s.L / 2 := by linarith [scene.pos]

lemma per_room {u : R3 → R3} (hs : support u ⊆ closedBall 0 (s.L / 1000))
    (hu : ContDiff ℝ ∞ u) : SpatiallyPeriodic ∞ s.L (periodize s.L u) :=
  ⟨contDiff_periodize scene.pos (tiny_room scene) hs hu, isPer_periodize _ _⟩

lemma cx_room {u : Wind} (hs : ∀ t, support (u t) ⊆ closedBall 0 (s.L / 1000))
    (hu : SpatialContDiffOn ∞ u (s.I ×ˢ univ)) : CxPer ∞ s.L (fun t => periodize s.L (u t)) s.I :=
  ⟨SpatialContDiffOn.periodize hu scene.pos (tiny_room scene)
    (fun _ _ => hs _), fun _ _ => isPer_periodize _ _⟩

lemma norm_room {u : R3 → R3} (hs : support u ⊆ closedBall 0 (s.L / 1000))
    (hu : ∀ x, ‖u x‖ ≤ A) (x) : ‖periodize s.L u x‖ ≤ A := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox scene.pos x
  rw [(periodize_eventuallyEq_shift scene.pos (tiny_room scene) hk hs).eq_of_nhds]
  exact hu _

lemma bs_room [KernelTheory] {u : R3 → R3} (hs : support u ⊆ closedBall 0 (s.L / 1000))
    {x} (hx : ‖x‖ ≤ s.L / 16) : biotSavart s.L (periodize s.L u) x = biotSavart 0 u x :=
  (biotSavart_periodize_near scene.pos
    (hs.trans (closedBall_subset_closedBall (by linarith [scene.pos])))
    (mem_closedBall_zero_iff.mpr hx)).eq_of_nhds

lemma omega_per (t) : SpatiallyPeriodic ∞ s.L (s.w t) := by
  rw [scene.w]
  exact per_room scene (castle_room scene t) ((castle_good scene).smooth t)

lemma omega_cx : CxPer ∞ s.L s.w s.I := by
  rw [funext scene.w]
  exact cx_room scene (castle_room scene) (castle_cx scene)

lemma omega_box {x} (hx : x ∈ perBox s.L) : s.w t x = castle f t x := by
  rw [scene.w]
  exact (periodize_eventuallyEq scene.pos (tiny_room scene) (castle_room scene t) hx).eq_of_nhds

lemma omega_norm (t x) : ‖s.w t x‖ ≤ p.S ^ (1.10 : ℝ) := by
  rw [scene.w]
  exact norm_room scene (castle_room scene t) (scene.castle t) x

lemma omega_jet (t) : JetBoundOn 800 1 1 (s.w t) univ (p.a 880) := by
  rw [scene.w]
  exact JetBoundOn.periodize (hj := (scene.castle_jet t)) scene.pos
    (tiny_room scene) (castle_room scene t)

lemma omega_bs [KernelTheory] {x} (hx : ‖x‖ ≤ s.L / 16) :
    biotSavart s.L (s.w t) x = biotSavart 0 (castle f t) x := by
  rw [scene.w]; exact bs_room scene (castle_room scene t) hx

lemma Strip.wave_per (hm : Strip c m) (t) : SpatiallyPeriodic ∞ s.L (wave s f m t) :=
  per_room scene (hm.zeta_room scene t) ((hm.zeta_good scene).smooth t)

lemma Played.wave_cx (hm : Played c f π h m) : CxPer ∞ s.L (wave s f m) s.I :=
  cx_room scene (hm.strip.zeta_room scene) (hm.zeta_cx scene)

lemma Strip.wave_box (hm : Strip c m) {x} (hx : x ∈ perBox s.L) :
    wave s f m t x = zeta f m t x :=
  (periodize_eventuallyEq scene.pos (tiny_room scene) (hm.zeta_room scene t) hx).eq_of_nhds

lemma Strip.wave_norm (hm : Strip c m) (h : ∀ x, ‖zeta f m t x‖ ≤ A) (x) :
    ‖wave s f m t x‖ ≤ A :=
  norm_room scene (hm.zeta_room scene t) h x

lemma Strip.whole [KernelTheory] (hm : Strip c m) {x} (hx : ‖x‖ ≤ s.L / 16) :
    incoming s f h m t x = inviscid f h m t x :=
  congrArg (h t x + ·) (bs_room scene (hm.zeta_room scene t) hx)

end PressureFeedback.ChamberPersistence

end

end OAI.MathematicalPhysics.NavierStokes
