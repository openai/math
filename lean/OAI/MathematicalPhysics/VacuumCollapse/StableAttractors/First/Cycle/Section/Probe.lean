module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Turn
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Ice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Section

set_option autoImplicit false

/-!
# Stationary angular response probes

The paired test of generator drift and rate (`face`; see `Turn`).
Here we prepare it as a smooth probe. It works at general sections;
not yet on actual horizons.

Around a spherical metric, for profiles (radius vs angle) moving at
the expected velocity (`Drive.height`), we obtain:

* The linearized probe `out`: an appropriate equivariant angular
  response operator to use in C7 (`output`).
* A strict-secant linearization result with values in C^k (`secant`).
  Later (`Console`), once we have independent control of the radius,
  this gives the same for actual horizons.
-/

open scoped Accelerate FastAdditive
open Drive Cyl Filter Topology Red

open Extensions

open _root_.DifferentiableAt

public section

variable {k : ℕ∞}

theorem iceBil {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] {d : ℕ} {a : ❄ (E → Mat d)} {v w : ❄ (E → X d)}
    {x : E} (ha : Floe k a x) (hv : Floe k v x) (hw : Floe k w x) :
    Floe k (fun y => (a y).bil (v y) (w y)) x :=
  (ha.prodMk (hv.prodMk hw)).smooth
    ((Mat.smooth_bil.contDiffAt).of_le (by simp))

/-- A smooth (`Floe`) family with a real parameter, with a valid test
at the limit section. Smoothness of `face` in such families is the
workhorse for both continuity and secant results. -/
structure Probe (k : ℕ∞) (s : Side) (g : ❄ (ℝ → Met)) (f : ❄ (ℝ → Profile))
    (n : X 3) : Prop where
  sound : Sound s (@g noon 0) (@f noon 0) n
  profile : Floe (k+1) (fun p : ℝ × X 3 => f p.1 p.2) (0, n)
  metric : Floe (k+1) (fun p : ℝ × X 4 => g p.1 p.2)
    (0, event s (@f noon 0) n)

namespace Probe

variable {s : Side} {g : ❄ (ℝ → Met)} {f : ❄ (ℝ → Profile)} {n : X 3}
variable (p : Probe k s g f n)
include p

private theorem iceAng :
    Floe (k+1) (fun z : ℝ × X 3 => ang z.2) (0, n) :=
  (iceId _ _).snd.smooth (contDiffAt_ang p.sound.ne)

theorem iceEvent :
    Floe (k+1) (fun z : ℝ × X 3 => event s (f z.1) z.2) (0, n) :=
  iceCons (iceC s.sign) (p.profile.smul p.iceAng)

theorem iceSpan :
    Floe k (fun z : ℝ × X 3 => Mat.ofCLM (spanD s (f z.1) z.2)) (0, n) := by
  refine Floe.pi fun i => Floe.pi fun j => ?_
  exact (p.iceEvent.right_pd j).apply i

theorem iceG :
    Floe (k+1) (fun z : ℝ × X 3 => g z.1 (event s (f z.1) z.2)) (0, n) :=
  ((iceId _ _).fst.prodMk p.iceEvent).chain p.metric

theorem iceT :
    Floe k (fun z : ℝ × X 3 => Drive.T s (event s (f z.1) z.2)) (0, n) :=
  (iceC s.sign).smul (p.iceEvent.lower le_self_add)

theorem iceGram :
    Floe k (fun z : ℝ × X 3 => gram s (g z.1) (f z.1) z.2) (0, n) := by
  have h := p.iceAng.lower le_self_add
  exact (((p.iceG.lower le_self_add).prodMk p.iceSpan).smooth
    (Mat.smooth_pull.contDiffAt.of_le (by simp))).add
      (Floe.pi fun i => Floe.pi fun j => (h.apply i).mul (h.apply j))

theorem iceTurn :
    Floe k (fun z : ℝ × X 3 => turn s (g z.1) (f z.1) z.2) (0, n) := by
  have tp := p.iceSpan.smooth (Mat.smooth_tp.contDiffAt.of_le (by simp))
  have b := ((p.iceG.lower le_self_add).prodMk p.iceT).smooth
    (Mat.smooth_mv.contDiffAt.of_le (by simp))
  have c := ((tp.prodMk b).smooth (Mat.smooth_mv.contDiffAt.of_le (by simp))).neg
  exact ((p.iceGram.smooth ((Mat.smoothAt_inv p.sound.det).of_le (by simp))).prodMk c).smooth
    (Mat.smooth_mv.contDiffAt.of_le (by simp))

theorem iceChrist (r : Fin 4) :
    Floe k (fun z : ℝ × X 3 =>
      christ (g z.1) (event s (f z.1) z.2) r) (0, n) := by
  have h i j l := ((((iceId _ _).fst.prodMk (p.iceEvent.lower le_self_add)).chain
    (p.metric.right_pd i)).apply j).apply l
  have a := (p.iceG.lower le_self_add).smooth
    ((Mat.smoothAt_inv p.sound.temporal.isMetric.det).of_le (by simp))
  unfold christ
  simp only [div_eq_mul_inv]
  exact Floe.pi fun i => Floe.pi fun j => Floe.sum _ fun l _ =>
    (((a.apply r).apply l).mul (((h i j l).add (h j i l)).sub (h l i j))).mul (iceC 2⁻¹)

theorem iceRate :
    Floe k (fun z : ℝ × X 3 => rateTest s (g z.1) (f z.1) z.2) (0, n) :=
  (iceBil (p.iceChrist 0) p.iceT p.iceT).sub (iceC s.sign)

theorem iceFace :
    Floe k (fun z : ℝ × X 3 => face s (g z.1) (f z.1) z.2) (0, n) :=
  iceCons p.iceRate (((iceId _ _).snd.smooth (g := fun x => (len x)⁻¹)
    ((contDiffAt_len p.sound.ne).inv (len_pos.mpr p.sound.ne).ne')).smul p.iceTurn)

end Probe

/-! ## Linearization -/

@[expose] def path (s : Side) (g h : Met) (a : ℝ) : Profile :=
  Drive.round + a • height s g h

@[expose] def scan (s : Side) (g h : Met) (z : ℝ × X 3) :=
  face s (g + z.1 • h) (path s g h z.1) z.2

open Classical in
/-- Linearized probe. Set to zero at zero, as for angular fields in `Spin`. -/
@[expose] def out (g h : Met) : Response := fun s n =>
  if n = 0 then 0 else fderiv ℝ (scan s g h) (0, n) (1, 0)

@[simp] theorem out_zero (g h : Met) (s : Side) :
    out g h s 0 = 0 := by simp [out]

variable {g h : Met} (hg : Base g)

include hg

theorem secantIce {s : Side} {A B : ℋ Met} {F G : ℋ Profile} {t : ℋ ℝ}
    (ga : Frost (k+1+1) A g) (fa : Frost (k+1+1) F Drive.round)
    (dg : Frost (k+1+1) (t⁻¹ • (B-A)) h)
    (df : Frost (k+1+1) (t⁻¹ • (G-F)) (height s g h))
    (ct : Cv t 0) (nt : Ev (t ≠ 0))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q : Met → Profile → X 3 → E)
    (ice : ∀ {m f n}, Probe (k+1) s m f n →
      Floe (k+1) (fun z : ℝ × X 3 => q (m z.1) (f z.1) z.2) (0, n)) :
    Frost k (t⁻¹ • (q B G - q A F))
      (fun z => fderiv ℝ (fun p : ℝ × X 3 =>
        q (g + p.1 • h) (path s g h p.1) p.2) (0, z) (1, 0)) := by
  intro n hn y hy
  let m : ❄ (ℝ → Met) := fun a => snow A g + a • snow (t⁻¹ • (B-A)) h
  let f : ❄ (ℝ → Profile) := fun a =>
    snow F Drive.round + a • snow (t⁻¹ • (G-F)) (height s g h)
  have p : Probe (k+1) s m f n := by
    constructor
    · simpa [m, f] using! soundRound hg s hn
    · exact iceLine (f := snow F Drive.round) (g := snow (t⁻¹ • (G-F)) (height s g h))
        (fa _ hn) (df _ hn)
    · exact iceLine (f := snow A g) (g := snow (t⁻¹ • (B-A)) h)
        (ga _ (event_ne_zero _ _ _)) (dg _ (event_ne_zero _ _ _))
  refine (path_secant (ice p) ct nt y hy).congr ?_ ?_
  · evt [nt]
    filter_upwards with z
    change _ = t⁻¹ •
      (q (A + t • t⁻¹ • (B-A)) (F + t • t⁻¹ • (G-F)) z -
       q (A + (0:ℝ) • t⁻¹ • (B-A)) (F + (0:ℝ) • t⁻¹ • (G-F)) z)
    simp [smul_inv_smul₀ nt]
  · exact .rfl

/-- Secants of `face` converge to `out`; secants of `gram` also converge. -/
theorem secant {s : Side} {A B : ℋ Met} {F G : ℋ Profile} {t : ℋ ℝ}
    (ga : Frost (k+1+1) A g) (fa : Frost (k+1+1) F Drive.round)
    (dg : Frost (k+1+1) (t⁻¹ • (B-A)) h)
    (df : Frost (k+1+1) (t⁻¹ • (G-F)) (height s g h))
    (ct : Cv t 0) (nt : Ev (t ≠ 0)) :
    Frost k (t⁻¹ • (face s B G - face s A F)) (out g h s) ∧
    ∃ m, Frost k (t⁻¹ • (gram s B G - gram s A F)) m := by
  refine ⟨?_, _, secantIce hg ga fa dg df ct nt _ Probe.iceGram⟩
  intro n hn y hy
  apply (secantIce hg ga fa dg df ct nt (face s) Probe.iceFace _ hn _ hy).congr
    (by evt []; exact .rfl)
  filter_upwards [eventually_ne_nhds hn] with z hz
  rw [out, ite_eq_right hz]
  rfl

/-! ### The response operator -/

variable (hh : Nice h) (s : Side) {n : X 3}

theorem radial_reg (hn : n ≠ 0) : CAt 11 (Drive.radial s g) n := by
  have d : CAt 11 (fderiv ℝ (scaleNorm s g)) (event s Drive.round n) :=
    (norm_reg (hg.reg _ (event_ne_zero _ _ _)) _).fderiv_right (by decide)
  exact (ContDiffAt.comp n d (event_reg s hn (show CAt 11 Drive.round n from
    contDiffAt_const))).clm_apply (contDiffAt_const.xcons (contDiffAt_ang hn))

include hh

theorem height_reg (hn : n ≠ 0) : CAt 11 (height s g h) n :=
  ((ContDiffAt.comp n ((norm_reg (hh.reg _ (event_ne_zero _ _ _)) s).of_le (by decide))
    (event_reg s hn (show CAt 11 Drive.round n from contDiffAt_const))).neg).div
      (radial_reg hg s hn) (hg.radial _ _ hn)

theorem path_probe (hn : n ≠ 0) :
    Probe 10 s (fun a => g + a • h) (path s g h) n := by
  constructor
  · simpa [path] using! soundRound hg s hn
  · exact iceLine (iceC _) (.fixed (height_reg hg hh s hn))
  · exact iceLine (.fixed ((hg.reg _ (event_ne_zero _ _ _)).of_le (by decide)))
      (.fixed ((hh.reg _ (event_ne_zero _ _ _)).of_le (by decide)))

omit hg hh in
theorem height_ang (g h : Met) (x : X 3) :
    height s g h (ang x) = height s g h x := by
  simp [height, nullTest, Drive.radial, event, Drive.round]

theorem path_sound (hn : n ≠ 0) :
    ∀ᶠ a in 𝓝 0, Sound s (g + a • h) (path s g h a) n := by
  have p := path_probe hg hh s hn
  have cv := (p.iceG.reg.differentiableAt (by decide)).along_left.continuousAt
  have cf := (p.profile.reg.differentiableAt (by decide)).along_left.continuousAt
  filter_upwards [cv.eventually (Temporal.eventually p.sound.temporal),
    cf.eventually (eventually_ne_nhds p.sound.height)] with a temp ht
  exact ⟨hn, (differentiableAt_const _).add
    ((differentiableAt_const a).smul ((height_reg hg hh s hn).differentiableAt (by decide))),
    ht, fun x => by simp [path, Drive.round, height_ang],
    temp ((Nice.plus hg.toNice (Nice.scale hh a)).symm _)⟩

theorem out_deriv (hn : n ≠ 0) :
    HasDerivAt (fun a => face s (g + a • h) (path s g h a) n)
      (out g h s n) 0 := by
  rw [out, ite_eq_right hn]
  exact ((path_probe hg hh s hn).iceFace.reg.differentiableAt (by decide)).along_left

theorem out_reg (hn : n ≠ 0) : CAt 1 (out g h s) n := by
  have d : CAt 10 (scan s g h) (0, n) := (path_probe hg hh s hn).iceFace.reg
  have d' : CAt 1 (fderiv ℝ (scan s g h)) (0, n) := d.fderiv_right (by decide)
  apply ((ContDiffAt.comp n d' (contDiffAt_const.prodMk contDiffAt_id)).clm_apply
    (contDiffAt_const (c := ((1:ℝ), (0:X 3))))).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hn] with z hz
  rw [out, ite_eq_right hz]; rfl

theorem rate_deriv (hn : n ≠ 0) :
    HasDerivAt (fun a => rateTest s (g + a • h) (path s g h a) n)
      (out g h s n 0) 0 := by
  exact (hasDerivAt_pi.mp (out_deriv hg hh s hn)) 0

theorem turn_deriv (hn : n ≠ 0) :
    HasDerivAt (fun a => turn s (g + a • h) (path s g h a) n)
      (len n • (out g h s n).tail) 0 := by
  apply ((out_deriv hg hh s hn).xtail.const_smul (len n)).congr_of_eventuallyEq
  filter_upwards with a
  simp [face, smul_inv_smul₀ (len_pos.mpr hn).ne']

theorem field : Spin.IsField (out g h s) where
  at_zero := out_zero _ _ _
  radial x := by
    by_cases hx : x = 0
    · simp [hx]
    have ha := ne_zero_of_mem_shell (ang_mem hx)
    apply (out_deriv hg hh s ha).unique
    apply (out_deriv hg hh s hx).congr_of_eventuallyEq
    filter_upwards [path_sound hg hh s hx, path_sound hg hh s ha] with _ p q
    exact p.face_ang q
  tan x hx := by
    have nx := ne_zero_of_mem_shell hx
    have d := HasDerivAt.matBil (hasDerivAt_const 0 (Mat.one 3)) (hasDerivAt_const 0 x)
      (turn_deriv hg hh s nx)
    simp [show len x = 1 from hx] at d
    apply d.unique
    apply (hasDerivAt_const 0 0).congr_of_eventuallyEq
    filter_upwards [path_sound hg hh s nx] with _ p
    simpa only [ang_of_mem hx] using p.turns.tan

omit hg hh in
@[simp] theorem path_zero (g h : Met) : path s g h 0 = Drive.round := by simp [path]

/-! ### Silence -/

theorem drag_deriv (hn : n ≠ 0) (v : X 3) :
    HasDerivAt (fun a => drag s (g + a • h) (path s g h a) n v)
      (-(gram s g Drive.round n).bil (len n • (out g h s n).tail) v) 0 := by
  have d := (HasDerivAt.matBil (((path_probe hg hh s hn).iceGram.reg.differentiableAt (by decide)).along_left)
    (turn_deriv hg hh s hn) (hasDerivAt_const 0 v)).neg
  simp [turnRound hg s hn, -Mat.bil_smul_left] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [path_sound hg hh s hn] with a p
  rw [Pi.neg_apply, gram_bil, p.turns.tan, zero_mul, add_zero]
  have e := p.turns.orth v
  rw [Mat.bil_add_left] at e
  exact eq_neg_of_add_eq_zero_left e

omit hg hh in
theorem loc_shift (n : X 3) (a : ℝ) :
    event s (path s g h a) n = event s Drive.round n +
      a • height s g h n • X.cons 0 (ang n) := by
  simp [event, path, add_smul, mul_smul, ← X.cons_smul, ← X.cons_add]

theorem null_deriv (hn : n ≠ 0) :
    HasDerivAt (fun a => nullTest s (g + a • h) (path s g h a) n) 0 0 := by
  let v := height s g h n • X.cons 0 (ang n)
  have ne := event_ne_zero s Drive.round n
  have d := (DifferentiableAt.along_line ((norm_reg (hg.reg _ ne) s).differentiableAt (by decide)) v).add
    ((hasDerivAt_id' (0:ℝ)).mul
      (DifferentiableAt.along_line ((norm_reg (hh.reg _ ne) s).differentiableAt (by decide)) v))
  have z : height s g h n * Drive.radial s g n + scaleNorm s h (event s Drive.round n) = 0 := by
    rw [height, div_mul_cancel₀ _ (hg.radial s _ hn), nullTest, neg_add_cancel]
  unfold Drive.radial at z
  simp only [v, map_smul, smul_eq_mul, one_mul, zero_smul, add_zero, zero_mul, z] at d
  apply d.congr_of_eventuallyEq
  filter_upwards with a
  simp [nullTest, scaleNorm, loc_shift, Mat.add_bil]

theorem silent (z : out g h = 0) : Silent g h where
  nullTest s _ hn := null_deriv hg hh s hn
  drag s _ hn v := by simpa [z] using! drag_deriv hg hh s hn v
  rate s _ hn := by simpa [z] using! rate_deriv hg hh s hn

/-! ### Linearity -/

omit hg hh in
theorem height_add (h' : Met) :
    height s g (h+h') = height s g h + height s g h' := by
  funext n
  simp only [height, nullTest, scaleNorm, Pi.add_apply, Mat.add_bil]
  ring

omit hg hh in
theorem height_smul (c : ℝ) :
    height s g (c • h) = c • height s g h := by
  funext n
  simp only [height, nullTest, scaleNorm, Pi.smul_apply, Mat.smul_bil, smul_eq_mul]
  ring

theorem out_smul (c : ℝ) : out g (c • h) = c • out g h := by
  funext s n
  by_cases hn : n = 0
  · simp [hn]
  apply (out_deriv hg (Nice.scale hh c) s hn).unique
  have d := (out_deriv hg hh s hn).scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).mul_const c) (by simp)
  rw [one_mul] at d
  apply d.congr_of_eventuallyEq
  filter_upwards with a
  simp [path, height_smul, mul_smul]

private theorem fixed_cv {t : ℋ ℝ} (ct : Cv t 0) (nt : Ev (t ≠ 0)) (hn : n ≠ 0) :
    Cv (t⁻¹ • (face s (g + t • h) (path s g h t) n - face s g Drive.round n))
      (out g h s n) := by
  simpa [Function.comp_def] using! (hasDerivAt_iff_tendsto_slope_zero.mp
    (out_deriv hg hh s hn)).comp (tendsto_nhdsWithin_iff.mpr ⟨ct, nt⟩)

omit hg hh in
private theorem lin_aux {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : X d → E} {t : ℋ ℝ}
    (rf : ∀ x ≠ 0, CAt k f x) (rg : ∀ x ≠ 0, CAt k g x)
    (rh : ∀ x ≠ 0, CAt k h x) (ct : Cv t 0) (nt : Ev (t ≠ 0)) :
    Frost k (f + t • g) f ∧
      Frost k (t⁻¹ • ((f + t • (g+h)) - (f + t • g))) h := by
  constructor <;> intro x nx y cy
  · simpa using! (CvJet.fixed (rf x nx) cy).add
      ((CvJet.const ct).smul (CvJet.fixed (rg x nx) cy))
  · refine (CvJet.fixed (rh x nx) cy).congr ?_ .rfl
    evt [nt]
    rw [smul_add, ← add_assoc, add_sub_cancel_left, inv_smul_smul₀ nt]

theorem out_add {h' : Met} (hh' : Nice h') :
    out g (h+h') = out g h + out g h' := by
  funext s n
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨t, ct, nt⟩ := exists_follows ((frequently_gt_nhds (0:ℝ)).mono fun _ => ne_of_gt)
  have a := lin_aux (k := 9+1+1)
    (fun x hx => (hg.reg x hx).of_le (by decide))
    (fun x hx => (hh.reg x hx).of_le (by decide))
    (fun x hx => (hh'.reg x hx).of_le (by decide)) ct nt
  have b := lin_aux (f := Drive.round) (fun _ _ => contDiffAt_const)
    (fun _ => height_reg hg hh s) (fun _ => height_reg hg hh' s) ct nt
  rw [← height_add] at b
  have c := ((secant hg a.1 b.1 a.2 b.2 ct nt).1 _ hn _ cv_const).val
  apply tendsto_nhds_unique (fixed_cv hg (Nice.plus hh hh') s ct nt hn)
  simpa [path, ← smul_add, sub_add_sub_cancel'] using!
    (fixed_cv hg hh s ct nt hn).add c

end

/-! ### Equivariance -/

public section
open Similarity

theorem ang_mv {B : Mat 3} (h : Similarity 1 B) (n : X 3) :
    ang (B.mv n) = B.mv (ang n) := by simp [ang, h.len_mv]

/-- A linear spatial change between sections. This also covers dilation. -/
structure Linked (s : Side) (A B : Mat 3) (g g' : Met) (f f' : Profile) (n : X 3) : Prop where
  det : (P A).det ≠ 0
  rot : Similarity 1 B
  events : (fun x => (P A).mv (event s f x)) =ᶠ[𝓝 n] fun x => event s f' (B.mv x)
  mets : g =ᶠ[𝓝 (event s f n)] pullG A g'
  sound : Sound s g f n
  sound' : Sound s g' f' (B.mv n)
  nice' : Nice g'

namespace Linked
variable {s : Side} {A B : Mat 3} {g g' : Met} {f f' : Profile} {n : X 3}
    (p : Linked s A B g g' f f' n)
include p

theorem loc : (P A).mv (event s f n) = event s f' (B.mv n) :=
  p.events.self_of_nhds

theorem time :
    (P A).mv (Drive.T s (event s f n)) = Drive.T s (event s f' (B.mv n)) := by
  rw [Drive.T, Mat.mv_smul, p.loc]; rfl

theorem span (v : X 3) :
    (P A).mv (spanD s f n v) = spanD s f' (B.mv n) (B.mv v) := by
  have d := p.sound'.diff.hasFDerivAt.comp (f := B.mv) n B.clm.hasFDerivAt
  have e := ((P A).clm.hasFDerivAt.comp n p.sound.diff.hasFDerivAt).unique
    (d.congr_of_eventuallyEq p.events)
  exact DFunLike.congr_fun e v

theorem turn_eq :
    B.mv (turn s g f n) = turn s g' f' (B.mv n) := by
  symm
  apply p.sound'.unique
  constructor
  · rw [ang_mv p.rot, p.rot.dot, p.sound.turns.tan, mul_zero]
  · intro v
    have e := p.sound.turns.orth (B.inv.mv v)
    rw [p.mets.self_of_nhds, pullG, Mat.pull_bil, p.loc, Mat.mv_add, p.time,
        p.span, p.span, Mat.mv_inv_mv p.rot.det_ne] at e
    exact e

theorem rate :
    rateTest s g f n = rateTest s g' f' (B.mv n) := by
  have hg : MetricAt 1 g' ((P A).mv (event s f n)) := by
    rw [p.loc]
    exact ⟨(p.nice'.reg _ (event_ne_zero _ _ _)).of_le (by decide),
      Eventually.of_forall p.nice'.symm, p.sound'.temporal.isMetric.det⟩
  have e := conn_pull (F := (P A).mv) (P A).clm.contDiff.contDiffAt
    (by rw [jac_mat]; exact p.det) hg (Drive.T s (event s f n))
  have eq : pullMetric (P A).mv g' = pullG A g' := by funext; simp [pullMetric, pullG]
  rw [eq, ← conn_congr p.mets.self_of_nhds p.mets.fderiv_eq,
    funext (jac_mat _), p.loc, p.time, fderiv_const_apply, zero_apply,
    zero_add] at e
  have r := congrArg (fun m => Mat.mv m (Drive.T s (event s f n)) 0) e
  unfold rateTest
  simpa [Mat.mm_mv, p.time, P_mv, conn_mv] using r

theorem face_eq :
    (P B).mv (face s g f n) = face s g' f' (B.mv n) := by
  simp [face, P_mv, p.rate, p.rot.len_mv, p.turn_eq]

end Linked

variable {g h : Met} {A : Mat 3}

def Belt (x : X 4) := x 0 < 5 * len x.tail

theorem openBelt : IsOpen {x | Belt x} :=
  isOpen_lt (by fun_prop) (by fun_prop)

theorem round_mv (ha : Similarity 1 A) (s : Side) (n : X 3) :
    (P A).mv (event s Drive.round n) = event s Drive.round (A.mv n) := by
  simp [P_mv, event, Drive.round, ang_mv ha]

theorem norm_pull (s : Side) (g : Met) (A : Mat 3) (x : X 4) :
    scaleNorm s (pullG A g) x = scaleNorm s g ((P A).mv x) := by
  simp [scaleNorm, pullG, Drive.T]

variable (hg : Base g) (ha : Similarity 1 A) (s : Side) {n : X 3}
include hg ha

theorem radial_rot (hn : n ≠ 0) :
    Drive.radial s g n = Drive.radial s g (A.mv n) := by
  have e : scaleNorm s g =ᶠ[𝓝 (event s Drive.round n)]
      scaleNorm s g ∘ (P A).mv := by
    filter_upwards [openBelt.mem_nhds (round_belt s hn)] with x hx
    rw [Function.comp_apply, ← norm_pull, scaleNorm, scaleNorm, hg.rot _ ha x hx]
  have nx : (P A).mv (event s Drive.round n) ≠ 0 := by
    rw [round_mv ha]; exact event_ne_zero _ _ _
  have d := ((norm_reg (hg.reg _ nx) s).differentiableAt (by decide)).hasFDerivAt.comp
    (f := (P A).mv) _ (P A).clm.hasFDerivAt
  unfold Drive.radial
  rw [e.fderiv_eq, d.fderiv, round_mv ha]
  simp [P_mv, ang_mv ha]

theorem height_rot (hn : n ≠ 0) :
    height s g (pullG A h) n = height s g h (A.mv n) := by
  unfold height nullTest
  rw [radial_rot hg ha s hn, norm_pull, round_mv ha]

theorem out_rot (hh : Nice h) (n : X 3) :
    (P A).mv (out g (pullG A h) s n) = out g h s (A.mv n) := by
  by_cases hn : n = 0
  · simp [hn]
  have ha' : A.mv n ≠ 0 := len_pos.mp (by rw [ha.len_mv, one_mul]; exact len_pos.mpr hn)
  have hp := Nice.pull ha hh
  apply ((P A).clm.hasFDerivAt.comp_hasDerivAt 0 (out_deriv hg hp s hn)).unique
  apply (out_deriv hg hh s ha').congr_of_eventuallyEq
  have c := ((path_probe hg hp s hn).iceEvent.reg.differentiableAt (by decide)).along_left.continuousAt
  filter_upwards [path_sound hg hp s hn, path_sound hg hh s ha',
    c.eventually (openBelt.mem_nhds (by simpa using! round_belt s hn))] with a u v b
  exact Linked.face_eq (A := A) (B := A) {
    det := ha.det_p
    rot := ha
    events := by
      filter_upwards [eventually_ne_nhds hn] with x hx
      simp [event, P_mv, path, Drive.round, height_rot hg ha s hx, ang_mv ha]
    mets := by
      filter_upwards [openBelt.mem_nhds b] with x hx
      rw [Pi.add_apply, ← hg.rot _ ha x hx]
      simp [pullG, Mat.add_pull]
    sound := u
    sound' := v
    nice' := Nice.plus hg.toNice (Nice.scale hh a)
  }

omit ha in
theorem output : Output g (out g) where
  field _ hh := field hg hh
  silent _ hh := silent hg hh
  add _ _ hh hh' := out_add hg hh hh'
  smul _ hh := out_smul hg hh
  equivariant h hh q hq s := by
    funext x
    rw [Spin.orbit, ← R_mv, ← out_rot hg (Similarity.spin hq) s hh,
      P_R_mv, ← Spin.actT_mul, Spin.conj_mul_of_mem hq, Spin.actT_one]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Section
