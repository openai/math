module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Clock.ClockFace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailTipBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTransportFormula
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.SecondTailIndicial
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pool.PoolAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeDeskAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoundedProp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Lead
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Flux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Stereo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI

/-!
# The axial generator

[V] H5/K2. Set A equal to the indicial matrix from the deck-tip model.
The unit transport generator M for the amplitude is, deep down the
rig, close to R (A in the sliding frame), whose evolution is conjugate
to that of A.

The approximation is shown by testing on time-only
lab profiles. Each test admits an identity in terms of a commutator,
with the optical function, of the mismatch between the weighted wave
operator on the station metric and its indicial model. The mixed
derivative of the phase contributes a small error. Both mismatches
are small by indicial estimates.

We use a deck tip with base settings; in the commutator, the only
frozen data entering are the auxiliary field, agreeing with the one
of the actual station near the deep rig (channels away from axis).

Finally we pull back the TT law to get the lift and its evolution
and check compatibility with polarization constraints in the deep
limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Clock.Site

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Accelerate FastAdditive
open ER Wedge Cyl
open Source (Config)

variable {c : Config}

open Focus Veil

open scoped PD
variable (a : Site c)

/-! ## The sliding frame: evolution and bounds -/

abbrev lab := a.B.G
abbrev desk := a.s.tip
abbrev wave := a.desk.eWave a.lab
abbrev ind := a.desk.eAxis a.lab
def A (t : ℝ) := Source.indicialL a.s.v (a.ind t)

variable [c.Ready]

lemma axial (t : ℋ ℝ) : Jets t 1 a.A := a.deck.axial_bound t

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {f g : ℋ (E → Endom)} {x : ℋ E} {s : ℋ ℝ}

private lemma mulR (hf : Jets x s f) (hg : Jets x 1 g) : Jets x s (fun y => f y * g y) := by
  simpa only [mul_one] using hf.mul hg

private lemma mulL (hf : Jets x 1 f) (hg : Jets x s g) : Jets x s (fun y => f y * g y) := by
  simpa only [one_mul] using hf.mul hg
end

/-- The axial generator in the sliding frame. -/
def R (t : ℝ) : Endom := (pd () a.J₀ t + a.J₀ t * a.A t) * a.K₀ t

lemma conjugacy (t : ℝ) : a.R t * a.J₀ t = pd () a.J₀ t + a.J₀ t * a.A t := by
  have e : a.K₀ t * a.J₀ t = 1 := ContinuousLinearMap.ext (a.left _)
  rw [R, mul_assoc, e, mul_one]

lemma bound (t : ℋ ℝ) : Jets t 1 a.R :=
  mulR ((diff () (a.J₀_bd t)).add (mulR (a.J₀_bd t) (a.axial t))) (a.K₀_bd t)

lemma evolve {H : ℝ → Ten ℝ} {t : ℝ} (h : HasDerivAt H (a.A t (H t)) t) :
    HasDerivAt (fun u => a.J₀ u (H u)) (a.R t (a.J₀ t (H t))) t := by
  rw [← mul_apply_eq_comp, a.conjugacy, pd_real]
  exact ((a.J₀_reg t).diff le_top).hasDerivAt.clm_apply h

private lemma isCoeff {F : ℝ → Endom} (h : ∀ t : ℋ ℝ, Jets t 1 F) (t u : ℝ) : Ode.Coeff F t u :=
  fun v _ => Ev.const_iff.mp ((h v).uc 0 le_top)

lemma prop_eq (t u : ℝ) : Ode.prop a.R t u = a.J₀ u * (Ode.prop a.A t u * a.K₀ t) := by
  refine ContinuousLinearMap.ext fun v => ?_
  let f := fun x => a.J₀ x (Ode.prop a.A t x (a.K₀ t v))
  have hf : f t = v := by unfold f; rw [Ode.prop_self]; exact a.right _ _
  exact (congrArg (Ode.prop a.R t u) hf.symm).trans ((isCoeff a.bound t u).eq_prop_apply
    (f := f) (fun x _ => (a.evolve ((isCoeff a.axial t x).hasDerivAt_apply _)).hasDerivWithinAt)).symm

lemma forward : ∃ C : ℝ, ∀ t u : ℝ, t ≤ u →
    ‖Ode.prop a.R t u‖ ≤ C * Real.exp (a.D.b.κ * a.j.m * (u-t)) := by
  let r (p : ℝ × ℝ) := Real.exp (a.D.b.κ * a.j.m * (p.2-p.1))
  have h (p : ℋ (ℝ × ℝ)) (hp : Ev (p.1 ≤ p.2)) :
      ordinary.Dom (Ode.prop a.R p.1 p.2) (r p) := by
    have hA : ordinary.Dom (Ode.prop a.A p.1 p.2) (r p) := by
      unfold r
      rw [a.deck.nest.rates]
      exact a.deck.growth_e _ _ (hp.and (Ev.all trivial))
    simp only [a.prop_eq]
    simpa only [mul_one, one_mul] using
      (a.J₀_bd p.2).val.mul (hA.mul (a.K₀_bd p.1).val)
  obtain ⟨C, _, hh⟩ := Gauge.Dom.uniform
    (x := fun p : ℝ × ℝ => Ode.prop a.R p.1 p.2) (a := r) (p := fun p => p.1 ≤ p.2) h
  refine Ev.const_iff.mp (hh.mono fun hc => ⟨C, fun t u hu => ?_⟩)
  simpa only [r, Real.abs_exp] using hc.2 (t, u) hu

/-! ## A test, the mismatch, and the commutator identity

Compare the operators by commuting with multiplication by the phase,
on time-only lab profiles H. The quantity called test collects the
principal output of that commutator: see `identity` below.
-/

def op := Pool.lhs a.wave

/-- Model term of the weighted lab operator, in comoving coordinates. -/
def model (H : TenF) : TenF :=
  pd 1 (fun p => pd 0 H p - a.A (head p) (H p))

def coeff (p : Pt) : ℝ := a.d p / Source.crossCoeff (a.ind (head p))

/-- Mismatch of the weighted lab operator and its indicial model. -/
def miss (H : TenF) (p : Pt) :=
  a.coeff p • a.op H (a.comov p) - a.model (H ∘ a.comov) p

/-- Normalization in front of the time derivative. -/
def U (y : Pt) :=
  a.coeff (a.Y y) * normalizer (a.g (a.χ y)) * a.speed y

/-- Discrepancy in the zeroth order coefficient of the test.
For U = ω this would be U times the defect of J₁ in intertwining
the transports. -/
def disc (y : Pt) : Endom :=
  a.U y • (pd 0 a.J₁ y - a.M y * a.J₁ y) + a.ω y • (a.J₁ y * a.A (head y))

def test (H : ℝ → Ten ℝ) (y : Pt) :=
  a.disc y (H (head y)) + (a.U y - a.ω y) • a.J₁ y (deriv H (head y))

private lemma host : a.B.Host := a.deck.host

lemma lab_temporal {x} (hx : x ∈ a.D.wedge) : Temporal (unpack (a.lab x)) :=
  a.host.solves.sol.ok.temporal _ ⟨x, ⟨hx, trivial⟩, rfl⟩

private lemma clothed {x} (hx : x ∈ a.D.wedge) : a.desk.Clothed a.lab x := by
  have ht : a.B.phi x ∈ tube 1 := (a.charts.phi_tube (by norm_num)).mpr (a.host.stage.small hx)
  have haux : CAt ⊤ a.B.par.base.a (a.B.phi x) := Ports.base_a a.host.settings.base ht
  exact ⟨(a.charts.pose_reg _).lower le_top, a.charts.pose_valid _, haux.lower le_top,
    (a.lab_reg hx).chain ((a.charts.phi_reg _).lower le_top), a.lab_temporal hx⟩

private def AuxEq (x : Pt) :=
  a.B.frozen.a (a.B.phi x) = a.B.par.base.a (a.B.phi x)

private lemma same_center (t : ℝ) : ∀ᶠ x in 𝓝 (a.center t), a.AuxEq x := by
  have hm : a.B.law.Mist (a.B.phi (a.center t)) := by
    rw [center, a.deck.sound.center]
    exact a.host.settings.mist a.host.solves.periodic.slots t
  filter_upwards [(a.charts.phi_reg _).continuousAt.eventually hm.ev] with x hx
  exact hx.a _

private lemma same_echo (n : ℤ) (x : Pt) :
    a.AuxEq (a.j.echo n x) ↔ a.AuxEq x := by
  have hp := a.host.settings.periodic
  have hg : ER.Match univ (n * a.B.L) a.B.g a.B.g :=
    .of_eq (funext (a.host.solves.periodic.g.int_mul n))
  have hf : ∀ y, a.B.frozen.a (y + X.cons (n * a.B.L) 0) = a.B.frozen.a y :=
    congrFun ((hp.move 0 a.host.stage.pos n).freeze hg).a.shift_eq
  have hb : ∀ y, a.B.par.base.a (y + X.cons (n * a.B.L) 0) = a.B.par.base.a y :=
    congrFun (hp.base n).a.shift_eq
  unfold AuxEq
  rw [show a.B.phi (a.j.echo n x) = _ from a.charts.phi_shift n x, hf, hb]

omit [c.Ready] in
private lemma ice_agreement {x} (hx : a.AuxEq x) :
    a.B.ice.a x = (pullFrozen a.desk.phi a.desk.f).a x := by
  change pullAux a.B.phi a.B.frozen.a x = pullAux a.B.phi a.B.par.base.a x
  unfold AuxEq at hx
  unfold pullAux pullCov pullConn pullVec
  simp only [Function.comp_apply, hx]

omit [c.Ready] in
lemma lab_pull : a.g = fun x => a.J x (a.lab x) := funext (pullTen_eq a.B.phi a.B.g)

private lemma lab_front {x} (hx : x ∈ a.D.wedge) (he : a.AuxEq x)
    (hp : CAt 2 a.φ x) {H} (hH : CAt 2 H x) :
    normalizer (a.g x) • a.B.ice.front a.g a.φ (fun p => a.J p (H p)) x =
    a.J x (a.op (a.φ • H) x - a.φ x • a.op H x) := by
  have hc := a.clothed hx
  have ha : a.desk.Aligned x := ⟨hc.pose.lower (by decide), hc.valid⟩
  have h₁ := hc.front hp hH
  rw [ha.linF hc.temporal (hp.smul hH), ha.linF hc.temporal hH] at h₁
  rw [Frozen.front, a.ice_agreement he, a.lab_pull]
  exact h₁

lemma head_reg (x : Pt) : CAt ⊤ head x := contDiffAt_pi.mp contDiffAt_id _

lemma pd_head {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : Pt} (hf : CAt 1 f (head x)) (i : Fin 4) :
    pd i (f ∘ head) x = if 0 = i then pd () f (head x) else 0 :=
  pd_comp_proj (x := x) (j := 0) i hf.diff1.hasDerivAt

lemma model_comm {p : Pt} {F : ScalF} (hp : CAt 2 F p) {H : ℝ → Ten ℝ} (hH : CAt 2 H (head p)) :
    a.model (F • (H ∘ head)) p - F p • a.model (H ∘ head) p =
      pd 1 (pd 0 F) p • H (head p) +
      pd 1 F p • (deriv H (head p) - a.A (head p) (H (head p))) := by
  let G := H ∘ head
  let B := a.A ∘ head
  have hg : CAt 2 G p := hH.chain ((head_reg _).lower le_top)
  have ha : CAt 1 a.A (head p) := Ev.const_iff.mp ((a.axial (head p)).uc 1 le_top)
  have hb : CAt 1 B p := ha.chain ((head_reg _).lower le_top)
  have h₀ : pd 0 G p = deriv H (head p) := by
    rw [pd_head (hH.lower (by decide)), ite_eq_left rfl, pd_real]
  have h₁ : pd 1 G p = 0 := by
    rw [pd_head (hH.lower (by decide)), ite_eq_right (by decide)]
  rw [← h₀]
  change pd 1 (fun y => pd 0 (F • G) y - B y ((F • G) y)) p -
    F p • pd 1 (fun y => pd 0 G y - B y (G y)) p =
    _ • G p + _ • (pd 0 G p - B p (G p))
  pdiff
  simp only [h₁, Pi.smul_apply', map_add, map_smul, smul_sub, smul_add, map_zero, smul_zero]
  abel

section
variable {a} {H : ℝ → Ten ℝ} {y : Pt}

private lemma actual_comm (hy : a.At y) (he : a.AuxEq (a.χ y)) (hH : CAt 2 H (head y)) :
    let x := a.χ y
    let t := head y
    a.J₁ y (a.op (a.φ • (H ∘ head)) x - a.φ x • a.op (H ∘ head) x) =
    normalizer (a.g x) • a.speed y •
      (pd 0 a.J₁ y (H t) + a.J₁ y (deriv H t) - a.M y (a.J₁ y (H t))) := by
  have hh : CAt 2 (H ∘ head) (a.χ y) :=
    (show CAt 2 H (head (a.χ y)) from hH).chain ((head_reg _).lower le_top)
  have hj : CAt 1 (fun x => a.J x ((H ∘ head) x)) (a.χ y) :=
    ((a.J_reg _).lower le_top).clm_apply (hh.lower (by decide))
  have hj₁ : CAt 1 a.J₁ y := ((a.J_reg _).chain hy.flyCat).lower le_top
  have hh₁ : CAt 1 (H ∘ head) y :=
    (hH.lower (by decide)).chain ((head_reg _).lower le_top)
  have hd : pd 0 (fun y => a.J₁ y ((H ∘ head) y)) y =
      pd 0 a.J₁ y (H (head y)) + a.J₁ y (deriv H (head y)) := by
    rw [pd_eval 0 hj₁.diff1 hh₁.diff1, pd_head (hH.lower (by decide)), ite_eq_left rfl, pd_real]
    rfl
  dsimp only
  refine (a.lab_front hy.arena.1 he (hy.phase.lower le_top) hh).symm.trans ?_
  rw [hy.front hj, ← hd]
  rfl

private lemma miss_comm {p : Pt} (hp : CAt 2 a.optical p) (hH : CAt 2 H (head p)) :
    a.miss (a.φ • (H ∘ head)) p - a.optical p • a.miss (H ∘ head) p +
        pd 1 (pd 0 a.optical) p • H (head p) =
    a.coeff p •
      (a.op (a.φ • (H ∘ head)) (a.comov p) - a.optical p • a.op (H ∘ head) (a.comov p)) -
        pd 1 a.optical p • (deriv H (head p) - a.A (head p) (H (head p))) := by
  rw [miss, miss,
    show (a.φ • (H ∘ head)) ∘ a.comov = a.optical • (H ∘ head) from rfl,
    show (H ∘ head) ∘ a.comov = H ∘ head from rfl,
    sub_eq_iff_eq_add.mp (a.model_comm hp hH),
    smul_sub (a.optical p), smul_sub (a.coeff p), smul_comm (a.optical p) (a.coeff p)]
  abel

private lemma identity (hy : a.At y) (he : a.AuxEq (a.χ y))
    (hH : CAt 2 H (head y)) :
    a.test H y = a.J₁ y (
      a.miss (a.φ • (H ∘ head)) (a.Y y) - a.optical (a.Y y) • a.miss (H ∘ head) (a.Y y) +
        pd 1 (pd 0 a.optical) (a.Y y) • H (head y)) := by
  have hp : CAt 2 a.optical (a.Y y) := by
    have hφ : CAt 2 a.φ (a.comov (a.Y y)) := by
      rw [a.comov_Y]; exact hy.phase.lower le_top
    exact hφ.chain ((com_reg _ _ _ _).lower le_top)
  refine Eq.trans ?_ (congrArg (a.J₁ y) (miss_comm hp hH)).symm
  rw [a.comov_Y, show a.optical (a.Y y) = a.φ (a.χ y) from congrArg a.φ (a.comov_Y y),
    show head (a.Y y) = head y from rfl,
    show pd 1 a.optical (a.Y y) = a.ω y from rfl,
    map_sub, map_smul, map_smul, actual_comm hy he hH]
  rw [smul_smul, smul_smul]
  simp only [test, disc, U, add_apply, smul_apply, sub_apply, mul_apply_eq_comp, map_sub,
    smul_sub, sub_smul, smul_add]
  abel

end

/-! ## The test is small

Both profiles in the test (`v` and `φ • v`) have bounded jets after
composition with the comoving map, so both mismatches are small
by the tip-model estimate on a pool spot. The other error from the
identity is a mixed derivative of the optical function, small
by the phase limit estimate (`mixed`).
-/

namespace Deep

variable {a} {z : ℋ Pt} (h : a.Deep z)

private def spot : (a.s.pool a.D).Spot where
  ref := 0
  x := a.Y z
  pos := h.Y_cv.dom
  lit := by
    have hz := (a.sound.packed h.ζ (interior_subset (a.sound.patch _ h.patch))).1
    exact Cv.lower_dom ((h.Y_cv.post (X.tailL 2).continuous.continuousAt).norm)
      (norm_ne_zero_iff.mpr hz)
  cold := by
    change ¬ ordinary.Dom _ (depth a.s.v 0 (z 0))
    rw [← a.deck.nest.rates]
    exact fun hx => cv_zero_iff.mp h.cv_d hx.abs_right
  time := Ev.all trivial

private abbrev shell := h.spot.soft

omit [c.Ready] in
private lemma map : com focus a.s.v 0 = a.comov := by
  unfold comov
  rw [← a.deck.nest.rates, a.deck.sound.center]

private lemma closed : h.spot.Closed := by
  change Ev (com focus a.s.v 0 (a.Y z) ∈ a.D.wedge)
  simp only [map, a.comov_Y]
  exact h.all.mono fun hz => hz.arena.1

omit [c.Ready] in
private lemma op_eq (v : TenF) :
    a.miss v = Shell.mismatch a.s.v 0 a.ind v (a.op v) := by
  funext p
  have d : a.d p = depth a.s.v 0 (head p) := by rw [← a.deck.nest.rates]; rfl
  rw [miss, coeff, d]
  unfold Shell.mismatch
  rw [map]
  rfl

private lemma small_gain : ordinary.Dom (1 * h.shell.gain) (a.ε z) := by
  change ordinary.Dom (1 * depth a.s.v 0 (z 0) ^ (0.4 * αs a.s.v 0)) _
  simp only [one_mul, ← a.deck.nest.rates]
  exact h.gain (by linarith only [a.sail_bonus, Job.Venue.Wind.bonusPos c])

include h

lemma miss_small (v : ℋ TenF) (hv : Jets (a.Y z) 1 (v ∘ a.comov)) :
    Jets (a.Y z) (a.ε z) (a.miss v) := by
  have hu : h.shell.At ⊤ (fun _ => v) 1 := by
    have hc : Jets (a.Y z) 1 (v ∘ com focus a.s.v 0) := by simpa only [map] using hv
    exact hc.liftRight.mask (by intro _ _; trivial)
  have hcap : h.shell.G.Dom h.shell.cap 1 := (cv_const (a := (1 : Pt))).dom
  obtain ⟨_, _, hl⟩ := a.deck.models_e h.spot h.closed
  have hm := hl.mismatch (Pool.Spot.cradle a.deck.pool_good _) hcap hu
  simp only [op_eq]
  exact (Gauge.Sym.onFiber hm).mono h.small_gain

private lemma same : Ev (∀ᶠ x in 𝓝 (a.χ z), a.AuxEq x) := by
  refine (h.event_cv.ev (a.same_center h.τ).eventually_nhds).mono ?_
  intro i hi
  have hc : Continuous (a.j.echo h.n) := continuous_id.add continuous_const
  filter_upwards [hc.continuousAt.eventually hi] with x hx
  exact (a.same_echo h.n x).mp hx

lemma tested (V : ℋ (ℝ → Ten ℝ)) (hV : Jets (head z) 1 V) :
    Jets z (a.ε z) (a.test V) := by
  have hh : Jets (a.Y z) 1 (V ∘ head) :=
    (show Jets (head (a.Y z)) 1 V from hV).comp head_fit
  have huv := (h.miss_small (V ∘ head) hh).comp h.Y_drift.fits_one
  have hp := times (h.optical.comp h.Y_drift.fits_one) huv
  have hw := (h.miss_small (a.φ • (V ∘ head)) (times h.optical hh)).comp h.Y_drift.fits_one
  have hm := times' h.mixed (hV.comp head_fit)
  refine (act h.J₁_bd ((hw.sub hp).add hm)).congr ?_
  refine ((h.rigmem.and h.same).and (hV.uc 2 le_top)).mono ?_
  rintro i ⟨⟨hr, hs⟩, hd⟩
  filter_upwards [region hr, (point hr).flyCat.continuousAt.eventually hs,
    (head_reg z).continuousAt.eventually (hd.eventually (by simp))] with y hy he hd
  exact identity hy he hd

/-! ## Result of testing -/

/-- Constant probes. -/
lemma disc_small : Jets z (a.ε z) a.disc := by
  refine Gauge.Sym.of_columns fun i => ?_
  refine (h.tested _ (cst (axis (Ten ℝ) i))).congr (Ev.all (.of_forall fun y => ?_))
  simp [test]

/-- Linear probes (after removing the zeroth-order term and undoing J₁). -/
lemma normalization : Jets z (a.ε z) (a.U - a.ω) := by
  let v : Ten ℝ := fun _ => 1
  have hx : Jets (head z) 1 (fun t => t - head z) := by
    refine (Gauge.Drift.id.sub (.const _)).sym ?_
    simp only [sub_self]
    exact .zero
  have hv := times hx (cst v)
  have ht := (h.tested _ hv).sub (act' h.disc_small (hv.comp head_fit))
  refine ((act h.K₁_bd ht).apply default).congr (Ev.all (.of_forall fun y => ?_))
  dsimp only
  have hd : deriv (fun t => (t-head z) • v) (head y) = v := by
    simpa using (((hasDerivAt_id' (head y)).sub_const (head z)).smul_const v).deriv
  have e : a.K₁ y (a.J₁ y v) = v := a.left _ _
  rw [test, Function.comp_apply, add_sub_cancel_left, hd, map_smul, e]
  exact (mul_one _).symm

lemma U_cv : Cv (a.U z) h.L :=
  perturb h.ω_cv (h.normalization.val.cv_zero h.small)

lemma U_bd : Jets z 1 a.U :=
  h.absorb h.normalization h.ω_bd

lemma U_inv : Jets z 1 (fun y => (a.U y)⁻¹) :=
  h.U_bd.drift.post_smooth_cv (f := Inv.inv) h.U_cv (contDiffAt_id.inv h.L_pos.ne')

lemma nonzero : Ev (∀ᶠ y in 𝓝 z, a.U y ≠ 0) :=
  ((h.U_bd.uc.ev_one le_top).and (h.U_cv.ev (eventually_ne_nhds h.L_pos.ne'))).mono
    fun ⟨hu, hn⟩ => hu.continuousAt.eventually_ne hn

end Deep

/-- Defect of J₁ in intertwining evolutions. -/
def lag (y : Pt) : Endom := pd 0 a.J₁ y + a.J₁ y * a.A (head y) - a.M y * a.J₁ y

section
variable {a} {z : ℋ Pt}

lemma Deep.lag_small (h : a.Deep z) : Jets z (a.ε z) a.lag := by
  have ha := mulR h.J₁_bd ((a.axial (head z)).comp head_fit)
  refine (times h.U_inv (h.disc_small.add (times' h.normalization ha))).congr
    (h.nonzero.mono fun hy => hy.mono fun x hx => ?_)
  change a.lag x = (a.U x)⁻¹ • (a.disc x + (a.U x - a.ω x) • (a.J₁ x * a.A (head x)))
  rw [eq_inv_smul_iff₀ hx, lag, disc, sub_smul (a.U x) (a.ω x) (a.J₁ x * a.A (head x))]
  simp only [smul_sub, smul_add]
  abel

lemma At.dot_diff {x : Pt} (hx : a.At x) :
    pd 0 (a.J₁ - a.J₀ ∘ head) x = pd 0 a.J₁ x - pd () a.J₀ (head x) := by
  have h₁ : CAt ⊤ a.J₁ x := (a.J_reg _).chain hx.flyCat
  have h₀ : CAt ⊤ a.J₀ (head x) := a.J₀_reg _
  refine (pd_sub 0 (h₁.diff le_top) ((h₀.chain (head_reg x)).diff le_top)).trans ?_
  exact congrArg (_ - ·) ((pd_head (h₀.lower le_top) _).trans (ite_eq_left rfl))

/-- Compare M to R using J₁, the lag, and J₁-J₀. -/
lemma At.remainder {x : Pt} (hx : a.At x) :
    let t := head x
    let e := a.J₁ - a.J₀ ∘ head
    a.M x - a.R t =
      (pd 0 e x + e x * a.A t - a.R t * e x - a.lag x) * a.K₁ x := by
  have r : a.J₁ x * a.K₁ x = 1 := ContinuousLinearMap.ext (a.right _)
  dsimp only [Pi.sub_apply]
  rw [show (a.J₀ ∘ head) x = a.J₀ (head x) from rfl]
  refine Eq.trans (show _ = (a.M x - a.R (head x)) * a.J₁ x * a.K₁ x by rw [mul_assoc, r, mul_one]) ?_
  congr 1
  rw [hx.dot_diff, lag, sub_mul, sub_mul, mul_sub, a.conjugacy]
  abel

end

/-- Running generator ≈ indicial generator in the sliding frame. -/
lemma approx (z : ℋ Pt) (hz : Ev (z ∈ a.rig)) :
    Jets z (a.ε z) (a.M - a.R ∘ head) := by
  have hr := (a.bound (head z)).comp head_fit
  rcases dichotomy hz with ⟨y, hy, hc⟩ | ⟨⟨h⟩⟩
  · -- Away from the deep end: compactness.
    have hp : 0 < a.d y := Real.exp_pos _
    exact ((CvJet.fixed (point hy).gen_reg hc).sym.sub hr).mono
      (Cv.lower_dom ((d_limit hc).rpow_const (.inl hp.ne')) (Real.rpow_pos_of_pos hp _).ne')
  · have he := h.J_error
    have h₁ := (diff 0 he).add (mulR he ((a.axial (head z)).comp head_fit))
    have h₂ := (h₁.sub (mulL hr he)).sub h.lag_small
    exact (mulR h₂ h.K₁_bd).congr
      (hz.mono fun hy => (region hy).mono fun _ hx => hx.remainder)

/-! ## The lift of rotating TT data

The band's root columns in the lab satisfy the axial equation after
rotation and depth multiplication; we pull through the sliding frame.
-/

def unit (k : Fin 2) : X 2 := Pi.single k 1
def lift (k : Fin 2) (t : ℝ) := raise a.B t t (unit k)
def scale (t : ℝ) := depth a.D.b 0 t ^ a.j.m

omit [c.Ready] in
lemma scale_pos (t : ℝ) : 0 < a.scale t := Real.rpow_pos_of_pos (Real.exp_pos _) _

open Source.Conductor

private abbrev r := a.s.bandleader

private lemma plays (t : ℝ) : ∀ᶠ u in 𝓝 t, a.r.Plays u :=
  Eventually.of_forall a.deck.bandleader_plays

private lemma mu (t : ℝ) : a.r.mu t = 0 := by
  simpa only [show a.r.amp t = 1 from rfl, mul_one] using
    (a.deck.bandleader_plays t).amp.unique (hasDerivAt_const t (1 : ℝ))

private lemma metric (t : ℝ) : a.r.metric t = a.B.g (a.B.ray t) := by
  change a.B.g (a.B.phi (a.B.psi (a.B.ray t))) = _
  rw [a.charts.phi_psi]

private lemma centered (t : ℝ) : a.g (a.center t) = a.J₀ t (a.r.metric t) := by
  rw [a.lab_pull, a.metric, J₀, Function.comp_apply, center, a.deck.sound.center]
  rfl

private def col (t : ℝ) : X 2 →L[ℝ] Ten ℝ :=
  ((a.J₀ t).comp ((a.r.lift_linear t).mk' _).toContinuousLinearMap)

private def turn (θ : ℝ) (k : Fin 2) : X 2 := Source.rot θ (unit k)

private def TT (k : Fin 2) (t : ℝ) := a.r.liftTT t (turn (2 * a.r.v.ω * t) k)

private lemma lifting (k : Fin 2) (t : ℝ) :
    a.lift k t = a.J₀ t (a.scale t • a.TT k t) := by
  rw [map_smul, scale, a.deck.nest.rates, TT, liftTT, a.metric, J₀,
    Function.comp_apply, center, a.deck.sound.center, lift, raise]
  simp only [← pullSym_apply]
  rfl

lemma lift_deriv (k : Fin 2) (t : ℝ) :
    HasDerivAt (a.lift k) (a.R t (a.lift k t)) t := by
  rw [funext (a.lifting k)]
  refine a.evolve (H := fun u => a.scale u • a.TT k u) ?_
  unfold scale
  rw [a.deck.nest.rates]
  simpa only [sub_zero] using! column_derivative (a.plays t) (a.mu t) (unit k) 0

private lemma col_cont : Continuous a.col := by
  refine continuous_clm_apply.mpr fun v => continuous_iff_continuousAt.mpr fun t => ?_
  have h := liftTT_deriv (a.plays t) (hasDerivAt_const t v)
  exact (a.J₀_reg t).continuousAt.clm_apply h.continuousAt

private lemma col_echo (t : ℝ) (n : ℤ) : a.col (t + n * a.s.L) = a.col t := by
  let u := t + n * a.s.L
  have hJ : a.J₀ u = a.J₀ t := by simp only [u, J₀, Function.comp_apply, a.center_shift, a.J_echo]
  have hm : a.r.metric u = a.r.metric t := by
    have h : a.g (a.center u) = a.g (a.center t) := by
      simp only [u, a.center_shift, a.metric_periodic]
    rw [a.centered, a.centered, hJ] at h
    exact (a.left (a.center t) _).symm.trans ((congrArg (a.K₀ t) h).trans (a.left _ _))
  have hs : a.r.s u = a.r.s t := a.host.solves.periodic.slots.int_mul n t
  apply ContinuousLinearMap.ext; intro v
  change a.J₀ u (a.r.liftTT u v) = a.J₀ t (a.r.liftTT t v)
  simp only [liftTT, hm, hs, hJ]

private lemma turn_compact : IsCompact (range turn) := by
  have hp : Function.Periodic turn (2 * Real.pi) := by
    intro t; funext k
    simp only [turn, Source.rot, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [← hp.image_Icc (by positivity) 0]
  refine isCompact_Icc.image (continuous_pi fun k => ?_)
  unfold turn Source.rot
  fun_prop

private lemma lift_limit {t : ℋ ℝ} {τ : ℝ} {n : ℋ ℤ}
    (h : Cv (t + n * a.s.L) τ) :
    ∃ θ, ∀ k, Cv ((a.scale t)⁻¹ • a.lift k t) (a.col τ (turn θ k)) := by
  let u : ℋ (Fin 2 → X 2) := turn (2 * a.r.v.ω * t)
  have hu : Ev (u ∈ range turn) := Ev.all ⟨_, rfl⟩
  obtain ⟨_, ⟨θ, rfl⟩, hc⟩ := exists_cv_mem turn_compact hu
  have hp : Cv (a.col t) (a.col τ) := by
    simpa only [col_echo] using h.post a.col_cont.continuousAt
  refine ⟨θ, fun k => ?_⟩
  refine (Cv.congr_ev (hp.clm_apply (hc.post (continuous_apply k).continuousAt)) (Ev.all ?_))
  intro
  rw [lifting, map_smul, inv_smul_smul₀ (a.scale_pos _).ne']
  rfl

private lemma lift_val (t : ℋ ℝ) (k : Fin 2) :
    ordinary.Dom (a.lift k t) (a.scale t) := by
  obtain ⟨n, τ, h⟩ := a.reduce t
  obtain ⟨_, hc⟩ := a.lift_limit h
  have hs : ordinary.Dom (a.scale t) (a.scale t) := .refl
  simpa only [smul_inv_smul₀ (a.scale_pos _).ne', mul_one] using hs.smul (hc k).dom

lemma lift_bound (t : ℋ ℝ) (k : Fin 2) : Jets t (a.scale t) (a.lift k) := by
  -- Evolution over the degenerate time interval; gives jets in endpoint.
  have hp := Ode.sym_prop_bounded (A := fun (_ : ℝ) => a.R) (p := 0) (c := 1)
    (s := t) (t := t) (by simp only [sub_self]; exact .zero)
    (fun r _ => (a.bound r).liftRight.mask (by intro _ _; trivial))
    (fun r _ => (a.bound r).val)
  have h : Jets t 1 (Ode.prop a.R t) := hp.curryR.curryR
  refine (act h (.const (a.lift_val t k))).congr (Ev.all (.of_forall fun u => ?_))
  exact (isCoeff a.bound t u).eq_prop_apply (fun x _ => (a.lift_deriv k x).hasDerivWithinAt)

/-! ## Polarization

The limiting pair in the deep rig is exactly an axial stereo pair.
Pull back the lab pair: the lab ray covector pulls to a multiple of the
second basis vector. -/

open Carve

private lemma ortho (θ : ℝ) (i l : Fin 2) :
    turn θ i ⬝ᵥ turn θ l = if i = l then 1 else 0 := by
  have rot (v w : X 2) : Source.rot θ v ⬝ᵥ Source.rot θ w = v ⬝ᵥ w := by
    simp only [Source.rot, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (v 0 * w 0 + v 1 * w 1) * Real.sin_sq_add_cos_sq θ
  simp [turn, rot, unit, Pi.single_apply, eq_comm]

omit [c.Ready] in
private lemma lab_pair {m : Ten ℝ} {z : Source.Slots c}
    (hv : z.Valid) (ht : Temporal (unpack m)) (θ : ℝ) :
    Stereo m (z.1.cov m) (fun i => Source.liftColumn m z (turn θ i)) := by
  let k := (z.1.density m)⁻¹
  have hp := Source.Frame.density_pos hv ht
  have hk : 0 < k := inv_pos.mpr hp
  have read (u : X 2) :
      Raw.readTT (z.1.screen m) (Source.liftColumn m z u) = k • u := by
    conv_rhs => rw [← Source.project_liftColumn hv ht u]
    exact (inv_smul_smul₀ hp.ne' _).symm
  have hz := fun i => Source.symC_liftColumn hv ht (turn θ i)
  refine ⟨hz, 2 * (k * k), mul_pos zero_lt_two (mul_pos hk hk), fun i l => ?_⟩
  rw [Raw.deWitt_screen (invTen_isInv_temporal ht) (Source.Frame.pair hv ht)
    (Source.Frame.screen_cov hv ht) (hz i) (hz l), read, read, smul_dotProduct,
    dotProduct_smul, ortho]
  split <;> simp

private lemma axis_pair (t θ L : ℝ) :
    Stereo (a.g (a.center t)) (L • axis Pt 1) (fun i => a.col t (turn θ i)) := by
  have h := runs_of_plays (a.plays t)
  have hv : (a.r.s t).Valid := h.valid
  have hp : Stereo (a.r.metric t) (a.r.cov t) (fun i => a.r.liftTT t (turn θ i)) :=
    lab_pair hv h.temporal θ
  have he : (jac a.B.phi (a.center t)).tp.mv (a.r.cov t) = -axis Pt 1 := by
    rw [center, a.deck.sound.center, show a.B.phi = a.r.phi from rfl, h.cov_phi]
    funext i
    fin_cases i <;> first | exact (neg_zero (G := ℝ)).symm | rfl
  have hm := (hp.pull (a.chart_det (a.center t))).scale (-L)
  rw [he, neg_smul, smul_neg, neg_neg] at hm
  rw [a.centered]
  exact hm

lemma Deep.close {z : ℋ Pt} (h : a.Deep z) :
    ∃ v : ℋ (Fin 2 → Ten ℝ),
      Ev (Stereo (a.g (a.χ z)) (grad4 a.φ (a.χ z)) v) ∧
      (∀ k, Cv ((a.scale (z 0))⁻¹ • a.lift k (z 0) - v k) 0) ∧
      ordinary.Dom (1 : ℋ ℝ) (Raw.deWitt (invTen (a.g (a.χ z))) (v 0) (v 0)) := by
  obtain ⟨θ, hl⟩ := a.lift_limit h.shift
  have hp : Stereo h.limitG h.limitQ (fun i => a.col h.τ (turn θ i)) :=
    a.axis_pair h.τ θ h.L
  have ht : Ev (Temporal (unpack (a.g (a.χ z)))) := h.all.mono fun hx => hx.temporal
  obtain ⟨v, _, hv, hc, hd, hw⟩ :=
    hp.perturb h.temporal h.transverse h.metric_cv h.q_cv ht
  refine ⟨v, hv.mono ?_, ?_, Cv.lower_dom hw hd.ne'⟩
  · intro i hi
    have he := hi.scale (a.d z)⁻¹
    rwa [q, inv_smul_smul₀ (show a.d z ≠ 0 from (Real.exp_pos _).ne')] at he
  · intro k
    simpa only [sub_self] using! (hl k).sub (hc k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Clock.Site
