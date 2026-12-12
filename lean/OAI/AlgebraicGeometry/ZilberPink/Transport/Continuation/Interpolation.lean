module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.CuspCalibration
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

/-!
Interpolation of rear sweep with straight flight.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable {k : ℝ} {a : ThermalData k} {t : Therm} {W : GridW a t} {C D e : ℝ} {c N : ℕ}
variable {rs rw : ℝ} (b : Bridge Φ m rs rw) {d : ℕ+} {s τ : ℂ}

variable [Current]

def sonar (V : TensorPresentation O L.n) (W : GridW a t) {h} {x : O.Mark}
    (u : Trail φ s τ h x) := color (turn V u) (neon V W x)

lemma raw_direct (f : O.RayLift φ s τ) :
    (V.value f).rawSong W L.R = sonar V W (direct f) := by
  have e : (V.value f).moveZ = V.tr f.route := by
    have g : (V.value f).Regular := ⟨V.positive _,_,rfl⟩
    exact Units.map_injective (Matrix.map_injective
      (FaithfulSMul.algebraMap_injective ℤ_[2] ℚ_[2])) g.move
  rw [sonar,color,turn,direct_route,← map_inv,paint_spool,Smooth.rawSong,e]
  rfl

private lemma join {R S : Type} [CommRing R] [CommRing S] (E : Edge R S)
    {x y z w v a r} (h : E.Runs a x z) (i : E.Runs r y w) (j : E.Runs r y v)
    (p : Route x y) (e : w = v) :
    E.up h j p = (E.up h i p).trans (via (.id _) e) := by
  subst v
  rw [via_id,Site.FPath.trans_refl]

lemma sonar_eq (g : GridTimeBounds V W c C D e N) {h} {x y : O.Mark}
    (u : Trail φ s τ h x) (v : Trail φ s τ h y) :
    sonar V W u = sonar V W v := by
  have s : O.Same x y := fun j =>
    congrArg Sol.toRingHom ((O.B j).open.injective_coord ((u.tip_eq j).trans (v.tip_eq j).symm))
  have e : v.route = u.route.then s.route :=
    funext fun j => join _ (O.a j).runs (u.runs j) (v.runs j) _ (s j)
  unfold sonar turn
  rw [g.neon s, ← color_mul,e,V.tr_then,V.tr_shift,map_mul,_root_.mul_inv_rev]
  exact congrArg (fun k => color k _) (inv_mul_cancel_right _ (imprint L (V.shift s))).symm

omit [Current] in
lemma lift (v : φ ∈ Φ) (b : Bridge Φ m rs rw)
    (hs : ‖s‖ ≤ rs) (w : ‖Puiseux.q τ‖ ≤ rw)
    {h : ℍ → ℂ} (hc : Continuous h) (hw : ∀ z, ‖h z‖ ≤ rw) :
    ∃ x : ℍ → O.Mark, Continuous x ∧ ∀ z, Trail φ s τ (h z) (x z) := by
  have k j z : tip O φ s τ (h z) j ∈ (O.B j).open.good :=
    ((O.B j).good_open _).mpr ⟨b.room v hs (hw z) w j,Puiseux.q_ne _⟩
  let f (j) : C(ℍ,(O.U j).Pt) :=
    ⟨fun z => (O.B j).open.point _ (k j z), by
      apply (O.B j).open.continuous_of_coord
      simp only [(O.B j).open.coord_point,tip]
      exact continuous_splice (by unfold sweep; fun_prop) continuous_const⟩
  choose d r using fun j => (O.U j).mark_properties.2.1 (f j default)
  choose x _ l using fun j =>
    ((O.U j).mark_properties.1.existsUnique_continuousMap_lifts (f j) _ _ (r j)).exists
  refine ⟨fun z j => x j z,continuous_pi fun j => (x j).continuous,
    fun z => ⟨fun j i => b.room v ((radial_size s i).trans hs)
      ((radial_size _ _).trans (hw z)) ((radial_size _ _).trans w) j,
      b.fixed (.inr v),fun j => ?_⟩⟩
  exact (congrArg (O.B j).open.coord (congrFun (l j) z)).trans ((O.B j).open.coord_point _ (k j z))

lemma sonar_dist (g : GridTimeBounds V W c C D e N)
    {h : ℂ → ℂ} (ha : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ h z)
    {x : ℍ → O.Mark} (xc : Continuous x)
    (t : ∀ z : ℍ, Trail φ s τ (h z) (x z))
    {u v : ℍ} (hu : 1/2 ≤ u.im) (hv : 1/2 ≤ v.im) :
    dist (sonar V W (t v)) (sonar V W (t u)) ≤ halfStep k C * dist (v:ℂ) (u:ℂ) := by
  have hc : Continuous (fun z : ℍ => h z) :=
    continuous_iff_continuousAt.mpr fun z =>
      (ha _ z.2).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  let y := x ∘ UpperHalfPlane.ofComplex
  have eq (z : ℍ) : y z = x z := by simp [y]
  unfold sonar turn neon
  rw [Trail.constant V hc xc t u v, (color_iso _).dist_eq, ← eq v, ← eq u]
  refine g.light.near (F:=V.F ∘ y) (fun z hz => ⟨V.positive _,?_⟩) hv hu
  apply V.horizontal y _ (xc.continuousAt.comp (UpperHalfPlane.contMDiffAt_ofComplex (n:=0) hz).continuousAt)
  intro j
  refine hol (P:=(O.B j).open) (fun a => analyticAt_const.congr (.of_forall fun w =>
    (((O.U j).loc (y w j)).commutes a).symm)) (fun i => ?_)
  have a : AnalyticAt ℂ (fun w => tip O φ s τ (h w) j i) z := by
    cases i
    · exact analyticAt_const
    · unfold tip splice sweep
      exact ((analyticAt_const.sub (ha _ hz)).mul analyticAt_const).add
        ((ha _ hz).mul analyticAt_const)
  refine a.congr ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
  rw [show y w = x _ from eq ⟨w,hw⟩]
  exact congrFun ((t ⟨w,hw⟩).tip_eq j).symm i

lemma sonar_swap (g : GridTimeBounds V W c C D e N) {h h'} {x y : O.Mark}
    (u : Trail φ s τ h x) (v : Trail φ s τ h' y) (e : h = h') :
    sonar V W u = sonar V W v := by
  subst h'; exact sonar_eq g u v

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Mission.holds

local notation "ⅈ" => Complex.I

omit [Current] in
private lemma contortion {ζ : ℂ} (sm : ‖ζ‖ ≤ 1/8) :
    ∃ z : ℍ, Vec.aperture z = ζ ∧ 1/2 ≤ z.im ∧ dist (z:ℂ) ⅈ ≤ 4*‖ζ‖ := by
  obtain ⟨z,rfl⟩ := Vec.Mission.rotation.aperture_onto ζ (by linarith)
  have nz : ⅈ + (z:ℂ) ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp at this; linarith [z.im_pos]
  have r := (div_eq_iff (norm_ne_zero_iff.mpr nz)).mp
    (show ‖ⅈ - (z:ℂ)‖ / _ = ‖Vec.aperture z‖ from (norm_div ..).symm)
  have a := norm_add_le (ⅈ + ⅈ) ((z:ℂ) - ⅈ)
  rw [show _ + ((z:ℂ) - ⅈ) = ⅈ + z from by ring,norm_sub_rev] at a
  have d : ‖ⅈ - (z:ℂ)‖ ≤ 4*‖Vec.aperture z‖ := by
    rw [r,mul_comm 4]
    gcongr
    nlinarith [norm_add_le ⅈ ⅈ,Complex.norm_I,norm_nonneg (ⅈ + (z:ℂ))]
  refine ⟨z,rfl,?_,?_⟩
  · have := Complex.im_le_norm (ⅈ - (z:ℂ)); simp at this; linarith
  · rwa [dist_comm,dist_eq_norm]

lemma interpolate (b : Bridge Φ m rs rw)
    (g : GridTimeBounds V W c C D e N)
    (v : φ ∈ Φ) (hs : ‖s‖ ≤ rs) (pos : 0 < rw) (sm : ‖Puiseux.q τ‖ / rw ≤ 1/8)
    {y} (rear : Trail φ s τ (Puiseux.q τ) (y : O.Mark))
    {y₀} (hit : V.Hit φ s τ y₀) :
    dist (sonar V W rear) (y₀.rawSong W L.R) ≤ halfStep k C * (4*(‖Puiseux.q τ‖/rw)) := by
  obtain ⟨f,rfl⟩ := hit
  have r := Vec.Mission.rotation
  let h (z) := Vec.aperture z * rw
  have ha (z : ℂ) (hz : 0 < z.im) : AnalyticAt ℂ h z :=
    (r.aperture_hol hz).1.mul analyticAt_const
  have hc : Continuous (fun z : ℍ => h z) :=
    continuous_iff_continuousAt.mpr fun z =>
      (ha _ z.2).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  have hw (z : ℍ) : ‖h z‖ ≤ rw := by
    rw [show ‖h z‖ = _ from norm_mul ..,Complex.norm_real,norm_of_nonneg pos.le]
    exact mul_le_of_le_one_left pos.le
      (mem_ball_zero_iff.mp (r.aperture_bij.mapsTo z.2)).le
  obtain ⟨x,xc,u⟩ := lift v b hs (by linarith [(div_le_iff₀ pos).mp sm]) hc hw (τ:=τ)
  have size : ‖Puiseux.q τ / rw‖ = ‖Puiseux.q τ‖/rw := by rw [norm_div,Complex.norm_real,norm_of_nonneg pos.le]
  obtain ⟨z,l,p,d⟩ := contortion (size.trans_le sm)
  rw [raw_direct, sonar_swap g rear (u z)
      ((div_eq_iff (by exact_mod_cast pos.ne')).mp l.symm),
    sonar_swap g (direct f) (u UpperHalfPlane.I) (by change 0 = Vec.aperture ⅈ * _; rw [r.center,zero_mul])]
  rw [size] at d
  exact (sonar_dist g ha xc u (by norm_num) p).trans
    (mul_le_mul_of_nonneg_left d (exp_pos _).le)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
