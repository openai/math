module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserNextFare
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Screen
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.WKB.Transport -- half-density calculation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

/-!
# The amplitude propagator

Before the return to darkness the lane traces an actual bicharacteristic.
In the case of long lanes we have a thermal bound on the matrix half-density
propagator on that segment. The amplitude equation differs from it also by
a scalar ray-density factor; its cost is gentle thanks to the lane charts.

This comparison is only for values. `Fare` then recovers the test-based
jet estimate for the amplitude solver.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra _root_.Set _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

abbrev Fiber := Ten ℝ →L[ℝ] Ten ℝ
abbrev Panel := Matrix SymIx SymIx ℝ
public abbrev heatWave (d : Deck) := (d.lc d.ξ d.u).uncurry

@[expose] public def lamp (d : Deck) (x : Sp) : Ten ℝ →L[ℝ] Ten ℝ :=
  Screen.half ((d.heatWave x).phasePot (jCov d.beam.φ x))

variable {d : Deck} {q b : ℕ}

structure Beacon (d : Deck) (q b : ℕ) : Prop where
  firm : d.Firm q b
  period : Function.Periodic d.heatWave d.jump
  cd : ∀ x ∈ closure d.active, ContDiffAt ℝ (q-4 : ℕ) d.heatWave x

namespace Beacon

variable (m : Beacon d q b)
include m

theorem large : 8 ≤ q := le_trans (by decide) m.firm.large

theorem cost_lamp (x : Hy Sp) (hx : Ev (x ∈ d.tube)) :
    JetAt .base (q-4) (d.fare q x 0) d.lamp x := by
  let k := q-4
  have a := m.firm.folds_active.bound m.period m.cd x hx.left
  have ξ : JetAt .base k (d.fare q x 0) (jCov d.beam.φ) x :=
    reads_jCov.jetAt ((m.firm.cost_φ hx).of_le (ev_const.mpr (by have := m.large; dsimp [k]; omega)))
  unfold lamp LC.phasePot
  apply JetAt.map Screen.half
  apply JetAt.add
  · have e : JetAt .base k 1 (fun _ => (1 : Panel)) x := JetAt.const (.const _)
    simpa only [one_mul, mul_one] using!
      (a.fst.bilinear (boxJetL ℝ) ξ.snd (.const k)).smul e (.const k)
  · refine JetAt.sum (f := fun i y => (jCov d.beam.φ y).1 i • (d.heatWave y).b i) fun i _ => ?_
    simpa only [mul_one] using! (ξ.fst.apply i).smul (a.snd.fst.apply i) (.const k)

theorem room : q-4 < q := by have := m.large; omega

theorem fair : d.Fair d.lamp (q-4) where
  firm := ⟨_, _, m.firm, m.room⟩
  pos := by have := m.large; omega
  periodic x := by
    have h : Shifts univ d.jump d.beam.φ := fun y _ => m.firm.road.collar.per_φ y
    unfold lamp
    rw [m.period, h.jCov isOpen_univ x trivial]
  cd x hx := ev_const.mp (m.cost_lamp x (ev_const.mpr hx)).cd

end Beacon

/-! ## Long lanes: thermal data -/

def day (d : Deck) := {y ∈ d.lane | 0 < d.h y}

theorem day_tube (d : Deck) : d.day ⊆ d.tube := fun _ h => d.lane_tube h.1

abbrev glass (d : Deck) := LC.met d.heatWave

structure Sun (d : Deck) (q b : ℕ) : Prop extends Beacon d q b where
  principal {y} : y ∈ d.day → (d.heatWave y).a = d.baseA y
  bound : ∃ C : ℝ, ∀ s t e, s ≤ t → Bichar.Through d.glass d.day s e t →
    ‖LC.transportHalf d.heatWave s e t‖ ≤ C * Real.exp (-(t-s))

theorem Firm.open_day (hd : d.Firm q b) : IsOpen d.day :=
  hd.lane_open.inter (isOpen_lt continuous_const hd.cd_height.continuous)

theorem Beacon.sun (h : Beacon d q b) (r : d.Rated b) : Sun d q b := by
  obtain ⟨K, _, v, hK, _, _, gear, hv, _⟩ := r
  have op : d.day ⊆ sp ⁻¹' interior K := by
    rintro y hy
    refine mem_interior_iff_mem_nhds.mpr ?_
    have hc : Tendsto (tx (y 0)) (𝓝 (sp y)) (𝓝 y) := by
      simpa using (continuousAt_const (y := y 0) |>.tx
        (continuousAt_id (x := sp y))).tendsto
    filter_upwards [hc.eventually (h.firm.open_day.eventually_mem hy)] with z hz
    have : tx (y 0) z ∈ d.shell :=
      ⟨rad_le (subset_closure hz.1.1), hz.2.le⟩
    simpa using hK this
  refine ⟨h, fun {y} hy => (gear.principal y (interior_subset (op hy))).trans
    (Reduced.psym_decode _).symm, ?_⟩
  obtain ⟨C, hC⟩ := gear.thermal
  refine ⟨|C|, fun s t e hst ht => (hC s t e hst (ht.mono op)).trans ?_⟩
  exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr
    (by simpa using mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hst)))
    (Real.exp_pos _).le (abs_nonneg _)

/-- Orient covectors coherently with bichar convention. -/
def σ (d : Deck) (y : Sp) : ℝ := if d.speed y < 0 then 1 else -1

def ψ (d : Deck) (y : Sp) := d.σ y • d.beam.φ y

namespace Sun

variable (h : Sun d q b)
include h
variable {y : Sp} (hy : y ∈ d.day)
include hy

theorem near : ∀ᶠ z in 𝓝 y, z ∈ d.day := h.firm.open_day.eventually_mem hy

theorem sliced : Sliced (d.glass y) := by
  have g := (Reduced.sliced_decode _).mpr (h.firm.good (d.day_tube hy).1)
  rw [glass, LC.met, h.principal hy, baseA, Function.comp_apply, Reduced.psym_decode,
    mat_inv_real_smul, inv_inv, mat_inv_inv g.det_ne]
  exact g.smul (neg_pos.mpr g.inv_neg)

theorem wave2 : ContDiffAt ℝ 2 d.heatWave y :=
  (h.cd _ (d.day_tube hy).1).of_le
    (by exact_mod_cast (show 2 ≤ q-4 from by have := h.toBeacon.large; omega))

theorem regular : Bichar.Regular d.glass y :=
  ⟨(h.wave2 hy).fst.matrix_inv (det_inv_ne_iff.mp (h.sliced hy).det_ne),
    (h.near hy).mono fun _ => h.sliced⟩

theorem φ2 : ContDiffAt ℝ 2 d.beam.φ y :=
  (h.firm.paved (d.day_tube hy)).cd_φ.of_le (by exact_mod_cast h.firm.one_lt)

theorem speed_ne : d.speed y ≠ 0 := h.firm.speed_ne (d.day_tube hy)

theorem dspeed : DifferentiableAt ℝ d.speed y :=
  (contDiffAt_pi.mp (h.firm.ray_cd h.firm.one_lt (d.day_tube hy)) 0).differentiableAt
    (by decide)

theorem ψ_eq : d.ψ =ᶠ[𝓝 y] d.σ y • d.beam.φ := by
  have hc := (h.dspeed hy).continuousAt
  rcases lt_or_gt_of_ne (h.speed_ne hy) with n|n
  · filter_upwards [hc.eventually (gt_mem_nhds n)] with z nz
    simp only [ψ, σ, Pi.smul_apply, ite_eq_left n, ite_eq_left (show d.speed z < 0 from nz)]
  · filter_upwards [hc.eventually (lt_mem_nhds n)] with z nz
    simp only [ψ, σ, Pi.smul_apply, ite_eq_right n.not_gt, ite_eq_right (show 0 < d.speed z from nz).not_gt]

theorem ψ2 : ContDiffAt ℝ 2 d.ψ y :=
  ((h.φ2 hy).const_smul (d.σ y)).congr_of_eventuallyEq (h.ψ_eq hy)

theorem grad_ψ : grad d.ψ y = d.σ y • grad d.beam.φ y := by
  rw [grad_congr (h.ψ_eq hy)]
  exact funext fun _ => pd_const_smul _

theorem mul_ψ : (d.glass y)⁻¹ *ᵥ grad d.ψ y = d.σ y • d.ray y := by
  rw [h.grad_ψ hy, LC.inv_met (h.sliced hy), h.principal hy, Matrix.mulVec_smul]
  rfl

theorem wav : Bichar.Wav (d.glass y) (grad d.ψ y) where
  null := by
    rw [bil, h.mul_ψ hy, h.grad_ψ hy, smul_dotProduct, dotProduct_smul,
      h.firm.orthogonal (d.day_tube hy), smul_zero, smul_zero]
  neg := by
    rw [h.mul_ψ hy, Pi.smul_apply, smul_eq_mul, ← speed]
    rcases lt_or_gt_of_ne (h.speed_ne hy) with n|n
    · simpa only [σ, ite_eq_left n, one_mul] using n
    · simpa only [σ, ite_eq_right n.not_gt, neg_one_mul, neg_lt_zero] using n

end Sun

def velo (d : Deck) (y : Sp) := (d.speed y)⁻¹ • d.ray y

theorem σ_ne (d : Deck) (y : Sp) : d.σ y ≠ 0 := by unfold σ; split <;> norm_num

def token (d : Deck) (y : Sp) : Bichar.Phase := (sp y, sp (grad d.ψ y))

namespace Sun

variable (h : Sun d q b)
include h

section
variable {y : Sp} (hy : y ∈ d.day)
include hy

theorem split : d.speed y • d.velo y = d.ray y := smul_inv_smul₀ (h.speed_ne hy) _

theorem tangent : Bichar.tang (d.glass y) (sp (grad d.ψ y)) = d.velo y := by
  have e := Bichar.raise_wav (h.sliced hy) ((h.wav hy).sp_ne (h.sliced hy))
  unfold Bichar.aff at e
  rw [← (h.wav hy).eq (h.sliced hy), h.mul_ψ hy, Pi.smul_apply, smul_eq_mul, ← speed] at e
  apply smul_right_injective _ (mul_ne_zero (d.σ_ne y) (h.speed_ne hy))
  dsimp only
  rw [← e, mul_smul, h.split hy]

end

variable {P : ℝ → Sp} {u : ℝ} (hy : P u ∈ d.day)
include hy

theorem dtoken (ht : P u 0 = u) (dP : HasDerivAt P (d.velo (P u)) u) :
    (u, d.token (P u)) ∈ Bichar.domain d.glass ∧
    HasDerivAt (fun r => d.token (P r)) (Bichar.field d.glass (u, d.token (P u))) u := by
  have ht' : tx u (sp (P u)) = P u := (congrArg (tx · (sp (P u))) ht).symm.trans (by simp)
  rw [← h.tangent hy] at dP
  simp only [token, Bichar.domain, mem_ofPred_eq, Bichar.field, ht']
  refine ⟨⟨h.regular hy, (h.wav hy).sp_ne (h.sliced hy)⟩, ?_⟩
  have o : ∀ᶠ y in 𝓝 (P u), Bichar.Optical d.glass d.ψ y :=
    (h.near hy).mono fun _ hy => ⟨(h.wav hy).null, (h.wav hy).neg⟩
  rw [← Bichar.optical_force (h.regular hy) (h.ψ2 hy) o, ← Bichar.sp_tang]
  have dg : ContDiffAt ℝ 1 (grad d.ψ) (P u) :=
    contDiffAt_pi.mpr fun i => (h.ψ2 hy).pd i le_rfl
  exact dP.sp.prodMk ((dg.sp.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u dP)

end Sun

/-! ## Half-density factor -/

open SmoothBranching.CPU.Ch.WKB

def Firm.jac (hd : d.Firm q b) := SmoothBranching.CPU.Ch.WKB.jac hd.label

def Firm.fiber (hd : d.Firm q b) (y : Sp) :=
  √|hd.jac y| * √|(d.speed y)⁻¹|

def dose (d : Deck) (y : Sp) :=
  -((2 * d.speed y)⁻¹ * (LC.divA d.heatWave y ⬝ᵥ grad d.beam.φ y +
    boxJet (d.heatWave y).a (hess d.beam.φ y)))

namespace Sun

variable (h : Sun d q b) {y : Sp} (hy : y ∈ d.day)
include h hy

theorem L2 : ContDiffAt ℝ 2 h.firm.label y :=
  (h.firm.paved (d.day_tube hy)).cd_L.of_le (by exact_mod_cast h.firm.one_lt)

theorem jac_eq : h.firm.jac y = (jacmat (Beam.frame h.firm.label) y).det :=
  (jac_full (d2 (h.L2 hy))).symm

theorem jac_ne : h.firm.jac y ≠ 0 := by
  rw [h.jac_eq hy]; exact (h.firm.paved (d.day_tube hy)).det_ne

theorem fiber_pos : 0 < h.firm.fiber y :=
  mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr (h.jac_ne hy)))
    (Real.sqrt_pos.mpr (abs_pos.mpr (inv_ne_zero (h.speed_ne hy))))

theorem dv : DifferentiableAt ℝ d.velo y :=
  ((h.dspeed hy).inv (h.speed_ne hy)).smul
    ((h.firm.ray_cd h.firm.one_lt (d.day_tube hy)).differentiableAt (by decide))

theorem adv : fderiv ℝ (fun z => tx (z 0) (h.firm.label z)) y (d.velo y) = tx 1 0 := by
  have e := (txCLE 3).hasFDerivAt.comp y
    (((ContinuousLinearMap.proj 0 : Sp →L[ℝ] ℝ).hasFDerivAt).prodMk (d2 (h.L2 hy)).hasFDerivAt)
  refine (DFunLike.congr_fun e.fderiv _).trans ?_
  change tx (d.velo y 0) (fderiv ℝ h.firm.label y (d.velo y)) = tx 1 0
  rw [velo, Pi.smul_apply, smul_eq_mul, ← speed, inv_mul_cancel₀ (h.speed_ne hy),
    map_smul, (h.firm.paved (d.day_tube hy)).station, smul_zero]

theorem divergence :
    d.dose y = -((2 * d.speed y)⁻¹ * (fderiv ℝ d.speed y (d.velo y) +
      d.speed y * (jacmat d.velo y).trace)) := by
  rw [dose, diverge (h.φ2 hy) (d2 (h.wave2 hy).fst) (h.dv hy) (h.dspeed hy)
    (l := d.heatWave)]
  filter_upwards [h.near hy] with z hz
  rw [h.principal hz, h.split hz]; rfl

end Sun

theorem Sun.dfiber (h : Sun d q b) {P : ℝ → Sp} {u : ℝ} (hy : P u ∈ d.day)
    (dP : HasDerivAt P (d.velo (P u)) u) :
    HasDerivAt (fun r => h.firm.fiber (P r)) (d.dose (P u) * h.firm.fiber (P u)) u := by
  have j := density (h.L2 hy) (h.dv hy) dP (h.jac_ne hy)
    ((h.near hy).mono fun _ => h.adv)
  have c := (h.dspeed hy).hasFDerivAt.comp_hasDerivAt u dP
  have s := h.speed_ne hy
  have r : HasDerivAt (fun v => (d.speed (P v))⁻¹)
      (-(fderiv ℝ d.speed (P u) (d.velo (P u)) / d.speed (P u)) * (d.speed (P u))⁻¹) u :=
    (c.inv s).congr_deriv (by dsimp only [Function.comp_apply]; ring)
  have p := sqrt_rate (abs_rate r (inv_ne_zero s)) (abs_pos.mpr (inv_ne_zero s))
  refine (j.mul p).congr_deriv ?_
  rw [h.divergence hy]
  unfold Firm.fiber Firm.jac
  field_simp
  ring

def generator (d : Deck) (y : Sp) : Panel :=
  -((2 * d.speed y)⁻¹) • (d.heatWave y).phasePot (jCov d.beam.φ y)

def applyPanel : Panel →L[ℝ] Fiber :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))

theorem apply_one : applyPanel 1 = 1 :=
  ContinuousLinearMap.ext fun x => Matrix.one_mulVec x

theorem apply_mul (A B : Panel) : applyPanel (A * B) = applyPanel A * applyPanel B :=
  ContinuousLinearMap.ext fun x => (Matrix.mulVec_mulVec x A B).symm

theorem load_day {y} (hy : y ∈ d.day) : d.load y = (d.speed y)⁻¹ := by
  rw [load, throttle, Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left hy.2.le),
    one_div]

theorem apply_generator {y} (hy : y ∈ d.day) :
    applyPanel (d.generator y) = (d.wind d.lamp y).2 := by
  rw [generator, map_smul]
  change _ = -(d.load y) • (2 : ℝ)⁻¹ • applyPanel _
  rw [load_day hy, smul_smul, neg_mul, mul_inv_rev]

theorem pos_token {y : Sp} {u : ℝ} (hy : y 0 = u) :
    tx u (d.token y).1 = y := by simp [token, ← hy]

theorem Sun.generator (h : Sun d q b) {y : Sp} (hy : y ∈ d.day) {u : ℝ} (ht : y 0 = u) :
    d.generator y = LC.fiberRate d.heatWave u (d.token y) + d.dose y • 1 := by
  have k : Bichar.cov d.glass u (d.token y) = d.σ y • grad d.beam.φ y := by
    rw [Bichar.cov, pos_token ht, ← h.grad_ψ hy]
    exact ((h.wav hy).eq (h.sliced hy)).symm
  rw [LC.fiberRate, pos_token ht, k, LC.rate_smul _ _ _ _ (d.σ_ne y)]
  have e : ((d.heatWave y).a *ᵥ grad d.beam.φ y) 0 = d.speed y := by
    rw [h.principal hy]; rfl
  simp only [Deck.generator, dose, LC.phasePot, LC.rate, e, neg_smul, mul_smul,
    add_smul, smul_add, smul_sub, jCov]
  abel

/-! ## Forward propagator in positive time -/

structure Segment (d : Deck) (P : ℝ → Sp) (s t : ℝ) : Prop where
  day {u} : u ∈ uIcc s t → P u ∈ d.day
  time {u} : u ∈ uIcc s t → P u 0 = u
  deriv {u} : u ∈ uIcc s t → HasDerivAt P (d.velo (P u)) u

def Firm.send (hd : d.Firm q b) (P : ℝ → Sp) (s u : ℝ) : Fiber :=
  applyPanel ((hd.fiber (P u) / hd.fiber (P s)) •
    LC.transportHalf d.heatWave s (d.token (P s)) u)

namespace Sun

variable (h : Sun d q b) {P : ℝ → Sp} {s t u : ℝ} (p : Segment d P s t)
include h p

theorem through (hu : u ∈ uIcc s t) :
    Bichar.Through d.glass d.day s (d.token (P s)) u ∧
    Bichar.ray d.glass s (d.token (P s)) u = d.token (P u) := by
  have sub := uIcc_subset_uIcc_left hu
  refine Bichar.followsThrough (c := fun v => d.token (P v)) ?_ rfl ?_
  · intro v hv
    obtain ⟨a, b⟩ := h.dtoken (p.day (sub hv)) (p.time (sub hv)) (p.deriv (sub hv))
    exact ⟨a, b.hasDerivWithinAt⟩
  · intro v hv; rw [pos_token (p.time (sub hv))]; exact p.day (sub hv)

theorem send_self : h.firm.send P s s = 1 := by
  rw [Firm.send, div_self (h.fiber_pos (p.day left_mem_uIcc)).ne',
    one_smul, LC.transportHalf_self, apply_one]

theorem send_deriv (hu : u ∈ uIcc s t) :
    HasDerivWithinAt (h.firm.send P s)
      ((d.wind d.lamp (P u)).2 * h.firm.send P s u) (uIcc s t) u := by
  have along {v} (hv : v ∈ uIcc s t) : LC.Along d.heatWave s (d.token (P s)) v :=
    (h.through p hv).1.mono (fun _ hy => (h.wave2 hy).snd.fst.continuousAt)
  have M := (along hu).derivWithin.mono (show uIcc s t ⊆ _ from fun _ => along)
  have D := ((h.dfiber (p.day hu) (p.deriv hu)).div_const (h.firm.fiber (P s))).hasDerivWithinAt
    (s := uIcc s t)
  unfold Firm.send
  rw [← apply_generator (p.day hu), ← apply_mul]
  refine applyPanel.hasFDerivAt.comp_hasDerivWithinAt u ((D.smul M).congr_deriv ?_)
  rw [(h.through p hu).2, h.generator (p.day hu) (p.time hu), add_mul, mul_smul_comm,
    smul_mul_assoc, one_mul, smul_smul, ← mul_div_assoc]

end Sun

def lampPath (d : Deck) (x : Sp) (u : ℝ) := (d.past d.lamp x (x 0-u)).1

def Firm.lampTest (hd : d.Firm q b) (x : Sp) (t s : ℝ) :=
  hd.send (d.lampPath x) (x 0-t) (x 0-s)

structure Clear (d : Deck) (x : Sp) (t : ℝ) : Prop where
  lane : x ∈ d.lane
  nonneg : 0 ≤ t
  end' : 0 < d.h (d.past d.lamp x t).1

namespace Clear

variable {x : Sp} {t : ℝ} (c : Clear d x t) (h : Sun d q b)
include c

theorem forward : MapsTo (fun s => x 0-s) (Icc 0 t) (uIcc (x 0-t) (x 0)) := by
  rw [uIcc_of_le (sub_le_self _ c.nonneg)]
  exact fun _ hs => ⟨sub_le_sub_left hs.2 _, sub_le_self _ hs.1⟩

theorem back : MapsTo (fun u => x 0-u) (uIcc (x 0-t) (x 0)) (Icc 0 t) := by
  rw [uIcc_of_le (sub_le_self _ c.nonneg)]
  exact fun _ hu => ⟨sub_nonneg.mpr hu.2, sub_le_comm.mp hu.1⟩

include h

theorem day {s} (hs : s ∈ Icc 0 t) : (d.past d.lamp x s).1 ∈ d.day :=
  ⟨h.toBeacon.fair.lane c.lane hs.1, h.toBeacon.fair.bright c.lane c.end' hs⟩

theorem segment : Segment d (d.lampPath x) (x 0-t) (x 0) where
  day hu := c.day h (c.back hu)
  time hu := (h.toBeacon.fair.time c.lane (c.back hu).1
    (c.day h (c.back hu)).2.le).trans (sub_sub_cancel ..)
  deriv {u} hu := by
    refine ((h.toBeacon.fair.grad_past c.lane (c.back hu).1).scomp u
      ((hasDerivAt_id' u).const_sub (x 0))).congr_deriv ?_
    rw [neg_one_smul, backward, load_day (c.day h (c.back hu)), neg_smul, neg_neg]
    rfl

theorem test : JetAt.KernelTest t
    (fun s => (d.wind d.lamp (d.past d.lamp x s).1).2) (h.firm.lampTest x t) where
  terminal := h.send_self (c.segment h)
  ode s hs := by
    refine ((h.send_deriv (c.segment h) (c.forward hs)).scomp s
      ((hasDerivAt_id' s).const_sub (x 0)).hasDerivWithinAt c.forward).congr_deriv ?_
    rw [neg_one_smul, lampPath, sub_sub_cancel]
    rfl

end Clear

namespace Sun
open scoped SmoothBranching.Ultra.Grow

theorem root {a r : Hy ℝ} (hr : 1 ≲[.base] r) (ha : a ≲[.base] r) :
    √|a| ≲[.base] r :=
  .trans (.of_le (.of_forall (Real.sqrt_nonneg _))
    (.of_forall (show √|a| ≤ 1 + |a| from by
      nlinarith [Real.sq_sqrt (abs_nonneg a), sq_nonneg (√|a| - 1)])))
    (hr.add (by ugrow [ha]))

variable (h : Sun d q b)
include h

theorem fiber_cost {y : Hy Sp} (hy : Ev (y ∈ d.day)) :
    h.firm.fiber y ≲[.base] d.fare q y 2 ∧
    (h.firm.fiber y)⁻¹ ≲[.base] d.fare q y 2 := by
  have hy' := hy.mono fun hy => d.day_tube hy
  have p := h.firm.ladder hy'
  constructor
  · exact ((root (p.one _) (.trans (.of_ev_eq (hy.mono h.jac_eq)) (h.firm.cost_det hy'))).mul
      (root (p.one _) ((h.firm.cost_time_inv hy').trans (p.mono zero_le_one)))).trans (p.mul 1)
  · simp only [Firm.fiber, mul_inv, ← Real.sqrt_inv, ← abs_inv, inv_inv]
    exact ((root (p.one _) (.trans (.of_ev_eq (hy.mono fun hy => congrArg Inv.inv (h.jac_eq hy)))
      (h.firm.cost_det_inv hy'))).mul
      (root (p.one _) (h.firm.cost_speed hy'))).trans ((p.mul 0).trans (p.mono (by decide)))

theorem test_cost {x : Hy Sp} {t s : Hy ℝ} (c : Ev (Clear d x t)) (hs : Ev (s ∈ Icc 0 t)) :
    ‖h.firm.lampTest x t s‖ ≲[.base] Real.exp (-1*(t-s)) * d.fare q x 5 := by
  have hx := c.mono Clear.lane
  have ht := c.mono Clear.nonneg
  have p := h.firm.ladder (hx.mono fun hx => d.lane_tube hx)
  let M : Hy Panel := LC.transportHalf d.heatWave (x 0-t)
    (d.token (d.lampPath x (x 0-t))) (x 0-s)
  obtain ⟨C, hC⟩ := h.bound
  have m : ‖M‖ ≲[.base] Real.exp (-1*(t-s)) := by
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
      ((Budget.Bound.const C).mul_left .rfl)
    filter_upwards [c, hs] with i c hs
    simpa only [sub_sub_sub_cancel_left, neg_one_mul] using!
      hC _ _ _ (sub_le_sub_left hs.2 _) (h.through (c.segment h) (c.forward hs)).1
  have ys : Ev ((d.past d.lamp x s).1 ∈ d.day) := by
    filter_upwards [c, hs] with i c hs using c.day h hs
  have yt : Ev ((d.past d.lamp x t).1 ∈ d.day) :=
    c.mono fun c => c.day h ⟨c.nonneg, le_rfl⟩
  let a : Hy ℝ := h.firm.fiber (d.lampPath x (x 0-s)) / h.firm.fiber (d.lampPath x (x 0-t))
  have ha : a ≲[.base] d.fare q x 5 := by
    simp only [a, lampPath, sub_sub_cancel, div_eq_mul_inv]
    exact (((h.fiber_cost ys).1.trans (h.toBeacon.fair.cheaper hx hs.left _ _)).mul
      ((h.fiber_cost yt).2.trans (h.toBeacon.fair.cheaper hx ht _ _))).trans
      ((p.mul 2).trans (p.mono (by decide)))
  change ‖applyPanel (a • M)‖ ≲[.base] _
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (applyPanel.le_opNorm _))) ?_
  simp only [norm_smul]
  ugrow [m, ha]

end Sun

public theorem Firm.chilly_lamp (hd : d.Firm q b)
    (per : Function.Periodic (d.lc d.ξ d.u).uncurry d.jump)
    (cd : ∀ x ∈ closure d.active, ContDiffAt ℝ (q-4 : ℕ) (d.lc d.ξ d.u).uncurry x) :
    d.Chilly q (q-4) d.lamp 1 := by
  have m : Beacon d q b := ⟨hd, per, cd⟩
  rcases hd.climate with short|r
  · exact m.fair.chilly_short hd m.room short.1
  have h := m.sun r
  refine m.fair.chilly hd m.room m.cost_lamp ?_
  intro x hx t ht he
  have c : Ev (Clear d x t) := by
    filter_upwards [hx, ht, he] with i hx ht he using ⟨hx, ht, he⟩
  exact ⟨hd.lampTest x t, c.mono (fun c => c.test h), fun _ => h.test_cost c⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
