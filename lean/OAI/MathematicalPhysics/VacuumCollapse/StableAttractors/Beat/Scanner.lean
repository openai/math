module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Needle

-- begin internal
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Z
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI

-- end internal

/-!
# The weak scanner lemma (cf. [V] J4)

Public theorem: `Beat.scanner` (at end).

Tests centered on a spatial frequency become vertically nonstationary when transported
away from the central time. At past infinity in the forward argument
this remains true uniformly in the comoving chart, by rank at infinity.
This allows us to start the Scanner transport arbitrarily far in the past
with vanishing signal (`early`).

Next, we differentiate the demodulated signal along the arc, pairing
against pulled tests to avoid any required pointwise estimates or
convergence of the underlying fields. On the arc away from the central
resonance, nonconjugacy lets us exploit the assumed nonstationary
decay; near resonance we change to frequency-scaled time. The signal
then measures exactly the integrated resonant source in the limit.
Since the signal vanishes at both ends, we obtain the scanner identity.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Set Filter Topology ER Weak

-- begin internal

namespace Scanner
open Beat.Extensions

open MeasureTheory Ray
open scoped Accelerate

variable {c : Source.Config} {s : Station c} {z : Z} {t : ℝ} {φ : ScalF}

/-- Time shift along trajectory. -/
def slide (s : Station c) (t : ℝ) (z : Z) : Z :=
  z.atTime s.glass (z.time + t)

abbrev OpenAt (s : Station c) (t : ℝ) (z : Z) : Prop :=
  z.can s.glass s.clear (z.time + t)

@[local simp] lemma time_slide : (slide s t z).time = z.time + t := Z.time_atTime

lemma slide_zero : slide s 0 z = z := by simp [slide]

section
variable (h : OpenAt s t z)
include h

lemma OpenAt.rev : OpenAt s (-t) (slide s t z) := by
  rw [OpenAt, time_slide, add_neg_cancel_right]
  exact h.joins.symm.can

lemma OpenAt.back : slide s (-t) (slide s t z) = z := by
  rw [slide, time_slide, add_neg_cancel_right]
  exact h.joins.symm.lands

omit h in
private lemma reg_aux :
    CAt ⊤ (fun a : ℝ × Z => (a.2, a.2.time + a.1)) (t, z) := by
  unfold CAt Z.time
  fun_prop

lemma OpenAt.smooth : CAt ⊤ (fun a => slide s a.1 a.2) (t, z) :=
  (reg_aux (t := t) (z := z)).thenPost (h.reg clear_reg)

lemma OpenAt.local : ∀ᶠ a in 𝓝 (t, z), OpenAt s a.1 a.2 :=
  (reg_aux (t := t) (z := z)).continuousAt.eventually (h.near isOpen_interior)

end

def pack : ℝ × Phase 3 →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap
  { toFun := fun x => Z.ofPhase x.1 x.2
    map_add' := fun _ _ => Prod.ext (X.cons_add ..) rfl
    map_smul' := fun _ _ => Prod.ext (X.cons_smul ..) rfl }

lemma OpenAt.deriv (h : OpenAt s t z) :
    HasDerivAt (fun r => slide s r z) ((slide s t z).ray s.glass) t :=
  h.hasDerivAt.comp_const_add z.time t

/-! ## Vertical tests after a symplectic slide

For a map of extended phase space which is symplectic at fixed time,
motion along a final momentum coordinate pulls back to the (negative)
Hamiltonian field of the corresponding final position coordinate.
Use both at finite times, and to integrate by parts uniformly at infinity.
-/

def emb : Phase 3 →L[ℝ] Z :=
  pack.comp ((0 : Phase 3 →L[ℝ] ℝ).prod (.id ..))

lemma emb_mom (p : X 3) : emb (0, p) = (0, p) := Prod.ext X.cons_zero_zero rfl

def hammer : (Z →L[ℝ] ℝ) →L[ℝ] Phase 3 :=
  let eval (v : Phase 3) := ContinuousLinearMap.apply ℝ ℝ (emb v)
  .prod (.pi (fun i => -eval (axis _ (.inr i))))
    (.pi (fun i => eval (axis _ (.inl i))))

lemma omega_hammer (A : Z →L[ℝ] ℝ) (v : Phase 3) :
    omega v (hammer A) = -A (emb v) := by
  let L := -A.comp emb
  have e : hammer A = hamil L 0 := by
    simp only [hamil, pd, L.fderiv]
    exact Prod.ext rfl (funext fun _ => (neg_neg _).symm)
  rw [e, omega_hamil, L.fderiv]
  rfl

def wind (P : Z → X 3) (i : Fin 3) (z : Z) : Z :=
  emb (hammer (fderiv ℝ (fun w => P w i) z))

variable {P : Z → X 3} {M : Z → Z}

lemma wind_moves {T : Phase 3 → Phase 3}
    (dP : DifferentiableAt ℝ P z)
    (dM : DifferentiableAt ℝ M z)
    (dT : DifferentiableAt ℝ T z.phase)
    (hp : ∀ q, P (Z.ofPhase z.time q) = (T q).1)
    (hm : ∀ q, M (Z.ofPhase z.time q) = Z.ofPhase t (T q))
    (hs : ∀ v w, omega (fderiv ℝ T z.phase v) (fderiv ℝ T z.phase w) = omega v w)
    (i : Fin 3) :
    Moves M z (wind P i z) (M z) (axis Z (.inr i)) := by
  have start v : Moves (Z.ofPhase z.time) z.phase v z (emb v) :=
    (((Moves.const _ _ z.time).pair (.id z.phase v)).map pack).change Z.ofPhase_phase rfl
  let A := fderiv ℝ (fun w => P w i) z
  have vel : fderiv ℝ T z.phase (hammer A) = (0, Pi.single i 1) := by
    apply omega_ext
    intro b
    obtain ⟨v, rfl⟩ := (bijective_of_symplectic hs).2 b
    have de : A (emb v) = (fderiv ℝ T z.phase v).1 i :=
      ((start v).trans (.of_diff ((Moves.of_diff (v := emb v) dP).apply i).diff)).eq
        ((Moves.of_diff dT).fst.apply i)
        (.of_forall fun q => congrFun (hp q) i)
    rw [hs, omega_hammer, de]
    simp [omega, taut]
  refine (Moves.of_diff dM).change rfl ?_
  have e := ((start (hammer A)).trans (.of_diff dM)).eq
    (((Moves.const _ _ t).pair (.of_diff dT)).map pack) (.of_forall hm)
  rw [vel] at e
  exact e.trans (emb_mom _)

def lift (φ : ScalF) (z : Z) : ℝ := φ z.1

def Oblique (φ : ScalF) (z : Z) : Prop :=
  ∀ c : ℝ, X.tail (grad4 φ z.1) ≠ c • z.2

-- Nonconjugacy: the component above of an oblique spatial frequency cannot vanish.

lemma angle_nonzero (dφ : DifferentiableAt ℝ φ z.1) (hφ : Oblique φ z)
    (dP : DifferentiableAt ℝ P z)
    (hn : z.2 ≠ 0)
    (hhom : ∀ c : ℝ, 0 < c → P (z.stretch c) = P z)
    (hr : Cyl.SkyRank (fun p => P (z.1, p)) z.2) :
    ∃ i, fderiv ℝ (lift φ) z (wind P i z) ≠ 0 := by
  let p := X.tail (grad4 φ z.1)
  let L := fderiv ℝ (fun p => P (z.1, p)) z.2
  have mv := ((Moves.const z.2 p z.1).pair (.id _ _)).trans (.of_diff dP)
  have n : L p ≠ 0 := by
    intro e
    have h0 := Station.Good.sky_zero mv.diff hhom
    obtain ⟨c, hc⟩ := (Station.Good.sky_kernel hn h0).mp hr p e
    exact hφ c hc
  obtain ⟨i, hi⟩ : ∃ i, L p i ≠ 0 := not_forall.mp (mt funext n)
  have eq (v) : fderiv ℝ (lift φ) z (emb v) = omega (0, p) v := by
    refine ((Moves.id z (emb v)).fst.trans (.of_diff dφ)).velocity.trans ?_
    rw [fderiv_eq_sum]
    change X.cons 0 v.1 ⬝ᵥ grad4 φ z.1 = _
    rw [X.dot_tail]
    simp [omega, taut, dotProduct_comm, p]
  refine ⟨i, ?_⟩
  rw [wind, eq, omega_hammer, emb_mom, neg_ne_zero]
  rw [((Moves.of_diff dP).apply i).velocity, ← mv.velocity]
  exact hi

lemma OpenAt.smooth_slice (h : OpenAt s t z) :
    CAt ⊤ (slide s t) z :=
  h.smooth.bafter (contDiffAt_const.prodMk contDiffAt_id) rfl

/-- Finite separation. -/
lemma tilt (h : OpenAt s t z) (dφ : DifferentiableAt ℝ φ z.1) (hφ : Oblique φ z)
    (hr : Cyl.SkyRank
      (fun p => (flow s.glass 0 z.time (z.time + t) (z.phase.1, p)).1) z.2) :
    Tilted (lift φ ∘ slide s (-t)) (slide s t z) := by
  let P w := X.tail (slide s t w).1
  have dm := h.smooth_slice.differentiableAt (by decide)
  have dp : DifferentiableAt ℝ P z :=
    (Moves.of_diff (v := 0) dm).fst.tail.diff
  have hom c (hc : 0 < c) : P (z.stretch c) = P z := by
    simp [P, slide, h.time_stretch hc]
  have rank : Cyl.SkyRank (fun p => P (z.1, p)) z.2 := by
    simpa [P, slide, Z.atTime, Z.ofPhase, event] using hr
  obtain ⟨i, hi⟩ := angle_nonzero dφ hφ dp h.ne hom rank
  have df := h.seg.flows
  have em q : slide s t (Z.ofPhase z.time q) =
      Z.ofPhase (z.time + t) (flow s.glass 0 z.time (z.time + t) q) := by
    simp [slide, Z.atTime]
  have mv := wind_moves dp dm df.differentiableAt
    (fun q => by simp only [P, em]; rfl) em df.symplectic i
  have dg : DifferentiableAt ℝ (lift φ) z := dφ.comp z differentiableAt_fst
  have d := (h.back.symm ▸ dg : DifferentiableAt ℝ (lift φ) (slide s (-t) (slide s t z))).comp _
    (h.rev.smooth_slice.differentiableAt (by decide))
  refine ⟨i, ?_⟩
  have e := (mv.trans (.of_diff d)).eq (.of_diff dg)
    (((continuousAt_const.prodMk continuousAt_id).eventually h.local).mono
      fun w hw => congrArg (lift φ) hw.back)
  exact ne_of_eq_of_ne e hi

/-! ## Vertical tests at infinity -/

section Tail
open Wedge

/-- Shift then switch to comoving variables. -/
def sample (s : Station c) (t : ℝ) (z : Z) : Z :=
  Beat.moving s (slide s t z)

@[local simp] lemma sample_time : (sample s t z).time = z.time + t := by
  simp [sample, Beat.moving]

/-- Comoving position. -/
def ice (s : Station c) (t : ℝ) (z : Z) : X 3 :=
  (s.frost z.time z.phase (z.time + t)).1

lemma cot_symp {q : Phase 3} {F : X 4 → X 4}
    (h : ChartAt ⊤ F (X.cons t q.1)) (v w : Phase 3) :
    omega (fderiv ℝ (cot F t) q v) (fderiv ℝ (cot F t) q w) = omega v w := by
  refine lift_omega ?_ ?_ v w
  · unfold slice
    have d : CAt 2 F (X.cons t q.1) := h.reg.of_le (by decide)
    unfold CAt at *
    fun_prop
  · rw [jac_slice (h.reg.differentiableAt (by decide)), h.slice_det]
    exact h.det

lemma moving_reg (s : Station c) (z : Z) : CAt ⊤ (Beat.moving s) z := by
  have d := Z.reg_in z
  unfold Beat.moving
  simp_rw [← cot_uncom]
  have e := d.thenPost (chart_uncom (k := ⊤) Cyl.focus s.v 0 _).cot_reg
  exact (Z.reg_out _).bafter (d.fst.prodMk e) rfl

lemma OpenAt.sample_reg (h : OpenAt s t z) : CAt ⊤ (sample s t) z :=
  h.smooth_slice.thenPost (moving_reg _ _)

lemma ice_eq : ice s t z = (sample s t z).phase.1 := by
  rw [ice, sample, Beat.moving, Z.phase_ofPhase, time_slide, slide, Z.phase_atTime]
  rfl

lemma OpenAt.ice_both (h : OpenAt s t z) :
    CAt ⊤ (fun a => ice s a.1 a.2) (t, z) := by
  simp_rw [ice_eq]
  exact ((h.smooth.thenPost (moving_reg _ _)).thenPost (Z.reg_in _)).snd.fst

lemma OpenAt.ice_reg (h : OpenAt s t z) : CAt ⊤ (ice s t) z :=
  CAt.thenPost (f := fun w => (t, w)) (contDiffAt_const.prodMk contDiffAt_id) h.ice_both

lemma OpenAt.wind (h : OpenAt s t z) (i : Fin 3) :
    Moves (sample s t) z (wind (ice s t) i z) (sample s t z) (axis Z (.inr i)) := by
  let r := z.time + t
  let C := cot (uncom Cyl.focus s.v 0) r
  let T := flow s.glass 0 z.time r
  have e q : sample s t (Z.ofPhase z.time q) = Z.ofPhase r (C (T q)) := by
    rw [sample, Beat.moving, time_slide, slide, Z.phase_atTime, Z.phase_ofPhase, Z.time_ofPhase, ← cot_uncom]
  have hp q : ice s t (Z.ofPhase z.time q) = (C (T q)).1 := by
    rw [ice_eq, e, Z.phase_ofPhase]
  have hh := chart_uncom (k := ⊤) Cyl.focus s.v 0 (event r (T z.phase))
  have dc : DifferentiableAt ℝ C (T z.phase) :=
    (hh.cot_reg.bafter (contDiffAt_const.prodMk contDiffAt_id) rfl).differentiableAt (by decide)
  have dt : DifferentiableAt ℝ T z.phase := h.seg.flows.differentiableAt
  refine wind_moves (h.ice_reg.differentiableAt (by decide))
    (h.sample_reg.differentiableAt (by decide)) (dc.comp _ dt) hp e ?_ i
  intro v w
  rw [fderiv_comp _ dc dt]
  exact (cot_symp hh _ _).trans (h.seg.flows.symplectic _ _)

/-- Limit of comoving position as trajectory time goes to −∞. -/
def frozen (s : Station c) (z : Z) : X 3 :=
  (s.flake z.time z.phase).1

structure Air (s : Station c) (z : Z) : Prop where
  good : s.Good
  pilot : s.Pilot z.time z.phase
  fair : s.airLabel z.time z.phase ∉ s.poles

namespace Air

variable [c.Ready] (h : Air s z)
include h

lemma openAt (ht : t ≤ 0) : OpenAt s t z :=
  h.pilot.before h.good ((add_le_of_nonpos_right ht).trans_lt (h.pilot.time_gt h.good))

lemma frozen_reg : CAt ⊤ (frozen s) z :=
  ((Z.reg_in z).thenPost (h.pilot.flake_reg h.good h.fair)).fst

lemma angled (dφ : DifferentiableAt ℝ φ z.1) (hφ : Oblique φ z)
    (hr : Cyl.PastRank s.G s.H z.time (s.euler z.time z.phase)) :
    ∃ i, fderiv ℝ (lift φ) z (wind (frozen s) i z) ≠ 0 := by
  have d := h.frozen_reg.differentiableAt (by decide)
  refine angle_nonzero dφ hφ d h.pilot.ne ?_ ?_
  · intro c hc
    have e := congrArg Prod.fst (h.good.flake_dil (h.pilot.tube_mem h.good) h.pilot.ne h.fair hc)
    exact e
  intro v hp hv
  refine (h.pilot.flake_rank h.good h.fair).mp hr v hp ?_
  have g := ((Moves.const z.2 v z.1).pair (.id _ _)).trans (.of_diff d)
  rw [g.velocity] at hv
  exact g.tail.velocity.trans (hv ▸ X.tail_zero)

lemma ice_cv {τ : ℋ ℝ} {w : ℋ Z} (ht : Follows τ atBot) (hw : Cv w z) :
    CvJet ⊤ (ice s τ) w (frozen s) z := by
  have l := CvJet.fixed (Z.reg_in z) hw
  have u : Follows (w.time + τ) atBot := l.fst.val.add_atBot ht
  have err := h.pilot.frost_error h.good h.fair l.val u
  have dr := l.sym.drift
  let d : ℋ ℝ := depth s.v 0 (w.time + τ) ^ (αs s.v 0 / 5)
  have hd : Cv d 0 := Station.Pilot.cvpow (Station.Pilot.cv_depth h.good u)
    (div_pos (h.good.source.weights 0).1 (by norm_num))
  have ee : ordinary.Sym ⊤ (fun a => ice s τ a - frozen s a) w 1 d := by
    have g := ((dr.fst.add (Gauge.Drift.const τ)).prodMk dr).fits_one
    exact (err.comp (f := fun y : Z => (y.time + τ, y.time, y.phase)) g).fst
  exact (CvJet.fixed h.frozen_reg hw).perturb_sym ee hd

lemma ice_bounded {τ : ℋ ℝ} {w : ℋ Z} (ht : Ev (τ ≤ 0)) (hw : Cv w z) :
    ∃ F, CvJet ⊤ (ice s τ) w F z := by
  by_cases hu : Follows τ atBot
  · exact ⟨_, h.ice_cv hu hw⟩
  rw [Follows, tendsto_atBot] at hu
  obtain ⟨b, hb⟩ := not_forall.mp hu
  have hc : Ev (b ≤ τ) := (Ev.not_iff.mpr hb).mono le_of_not_ge
  obtain ⟨u, hm, hu⟩ := exists_cv_mem isCompact_Icc (hc.and ht)
  exact ⟨_, ((CvJet.const hu).prodMk (.id hw)).smooth (h.openAt hm.2).ice_both⟩

end Air

/-! ## Integrating by parts along the wind -/

def slope (Φ : Z → ℝ) (v : Z → Z) (z : Z) :=
  fderiv ℝ Φ z (v z)

variable {Φ : Z → ℝ} {i : Fin 3}

lemma wind_cv {w : ℋ Z} {Q : ℋ (Z → X 3)}
    (h : CvJet ⊤ Q w P z) (i : Fin 3) :
    CvJet ⊤ (wind Q i) w (wind P i) z :=
  ((((h.apply i).fderivJet le_top).clm hammer).clm emb)

lemma slope_cv {w : ℋ Z} {v : ℋ (Z → Z)} {v' : Z → Z}
    (hv : CvJet ⊤ v w v' z) (hw : Cv w z) (hd : CAt ⊤ Φ z) :
    CvJet ⊤ (slope Φ v) w (slope Φ v') z :=
  ((CvJet.fixed hd hw).fderivJet le_top).eval hv

lemma angle_limit [c.Ready] (h : Air s z) (i : Fin 3) (hd : CAt ⊤ Φ z) :
    Tendsto (fun a => slope Φ (wind (ice s a.1) i) a.2) (atBot ×ˢ 𝓝 z)
      (𝓝 (slope Φ (wind (frozen s) i) z)) :=
  tendsto_of_follows fun _ ha =>
    (slope_cv (wind_cv (h.ice_cv ha.fst ha.snd) i) ha.snd hd).val

variable {S : Set Z}

section

variable {a g : Z → ℂ} {v : Z → Z}

abbrev Dir := Fin 4 ⊕ Fin 3

def flux (v : Z → Z) (a : Z → ℂ) (i : Dir) (z : Z) : ℂ := Axes.coord i (v z) • a z

def spill (v : Z → Z) (a : Z → ℂ) : Z → ℂ := ∑ i, pd i (flux v a i)

lemma flux_test (hv : COn ⊤ v S) (ha : Test S a) (i : Dir) :
    Test S (flux v a i) :=
  ha.smul (fun z hz => (Axes.coord i).contDiff.contDiffAt.comp z (hv z hz))

lemma spill_test (hv : COn ⊤ v S) (ha : Test S a) : Test S (spill v a) :=
  Test.sum fun i _ => (flux_test hv ha i).pd i

lemma spill_eq (hv : COn ⊤ v S) (ha : Test S a) (hg : COn ⊤ g S) :
    (∫ z, a z * fderiv ℝ g z (v z)) = -∫ z, spill v a z * g z := by
  have e z : a z * fderiv ℝ g z (v z) = ∑ i, flux v a i z * pd i g z := by
    simp_rw [fderiv_eq_sum, Finset.mul_sum, mul_smul_comm, flux, smul_mul_assoc]
  simp_rw [e, spill, Finset.sum_apply, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [cPair_fixed, smul_eq_mul] using (valid_fixed hg).cPair_pd i (flux_test hv ha i)
  · exact fun i _ => (((flux_test hv ha i).pd i).mul hg).integrable
  · exact fun i _ => ((flux_test hv ha i).mul (hg.pd i le_top)).integrable

def lighten (Φ : Z → ℝ) (v : Z → Z) (a : Z → ℂ) (z : Z) :=
  (slope Φ v z)⁻¹ • a z

lemma lighten_test (hd : COn ⊤ Φ S) (hv : COn ⊤ v S)
    (hn : ∀ z ∈ S, slope Φ v z ≠ 0) (ha : Test S a) :
    Test S (lighten Φ v a) :=
  ha.smul fun z hz =>
    (((hd z hz).fderiv_right (by decide)).clm_apply (hv z hz)).inv (hn z hz)

def band (Φ : Z → ℝ) (k : ℝ) (g : Z → ℂ) (z : Z) :=
  chirp (-k) (Φ z) * g z

def tone (Φ : Z → ℝ) (k : ℝ) (a g : Z → ℂ) :=
  ∫ z, a z * band Φ k g z

lemma chirp_deriv (k x : ℝ) :
    HasDerivAt (chirp k) (chirp k x * (k * Complex.I)) x := by
  simpa [chirp] using! (((hasDerivAt_id' x).ofReal_comp.const_mul (k : ℂ)).mul_const Complex.I).cexp

lemma chirp_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k f : E → ℝ} {x : E} (hk : CAt ⊤ k x) (hf : CAt ⊤ f x) :
    CAt ⊤ (fun y => chirp (k y) (f y)) x := by
  have e {a : E → ℝ} (ha : CAt ⊤ a x) : CAt ⊤ (fun y => (a y : ℂ)) x :=
    ha.thenPost Complex.ofRealCLM.contDiff.contDiffAt
  exact (((e hk).mul (e hf)).mul contDiffAt_const).cexp

lemma band_reg (hd : COn ⊤ Φ S) (hg : COn ⊤ g S) (k : ℝ) :
    COn ⊤ (band Φ k g) S := by
  exact fun z hz => (chirp_reg contDiffAt_const (hd z hz)).mul (hg z hz)

lemma ibp {g' : Z → ℂ}
    (hd : COn ⊤ Φ S) (hv : COn ⊤ v S) (hn : ∀ z ∈ S, slope Φ v z ≠ 0)
    (ha : Test S a) (hg : COn ⊤ g S) (hg' : COn ⊤ g' S)
    (h : ∀ z ∈ S, fderiv ℝ g z (v z) = g' z) (k : ℝ) :
    (k * Complex.I) * tone Φ k a g =
      tone Φ k (lighten Φ v a) g' + tone Φ k (spill v (lighten Φ v a)) g := by
  have hb := lighten_test hd hv hn ha
  have e := spill_eq hv hb (band_reg hd hg k)
  unfold tone
  rw [← sub_eq_iff_eq_add', ← neg_inj, neg_sub, ← e,
    ← integral_const_mul,
    ← integral_sub ((hb.mul (band_reg hd hg' k)).integrable)
      ((ha.mul (band_reg hd hg k)).integrable.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : a z = 0
  · simp [lighten, hz]
  have hz := ha.mem hz
  have mv := (Moves.of_diff (v := v z) ((hd z hz).differentiableAt (by decide))).deriv
    (chirp_deriv (-k) (Φ z))
  have nz : (↑(slope Φ v z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hn z hz)
  dsimp only
  unfold band lighten
  rw [fderiv_fun_mul mv.diff ((hg z hz).differentiableAt (by decide))]
  simp only [Complex.real_smul, Complex.ofReal_inv, add_apply, smul_apply,
    h z hz, smul_eq_mul, mv.velocity, Complex.ofReal_neg]
  unfold slope at nz ⊢
  field_simp
  ring

end

variable {K : Scale}

section

structure Soft (S : Set Z) (a : ℋ (Z → ℂ)) : Prop where
  test : Ev (Test S a)
  cv {z : Z} {w : ℋ Z} : z ∈ S → Ev (w ∈ S) → Cv w z → ∃ b, CvJet ⊤ a w b z

/-- Uniformly smooth nonstationary direction (on a compact `S`). -/
structure Breeze (S : Set Z) (Φ : Z → ℝ) (v : ℋ (Z → Z)) : Prop where
  phase : COn ⊤ Φ S
  reg : Ev (COn ⊤ v S)
  nonzero : Ev (∀ z ∈ S, slope Φ v z ≠ 0)
  cv {z : Z} {w : ℋ Z} : z ∈ S → Ev (w ∈ S) → Cv w z →
    ∃ b, CvJet ⊤ v w b z ∧ slope Φ b z ≠ 0

lemma soft {a : Z → ℂ} (ha : Test S a) : Soft S a where
  test := Ev.all ha
  cv _ _ h := ⟨_, CvJet.fixed ha.smooth.contDiffAt h⟩

variable {a : ℋ (Z → ℂ)} {v : ℋ (Z → Z)} {R : ℋ ℝ}

lemma Breeze.light (hv : Breeze S Φ v) (ha : Soft S a) :
    Soft S (lighten Φ v a) where
  test := by
    evt [hv.reg, hv.nonzero, ha.test] with r n t
    exact lighten_test hv.phase r n t
  cv hz hw h := by
    obtain ⟨b, j⟩ := ha.cv hz hw h
    obtain ⟨u, j', n⟩ := hv.cv hz hw h
    exact ⟨lighten Φ u b, ((slope_cv j' h (hv.phase _ hz)).smooth
      (contDiffAt_id.inv n)).smul j⟩

lemma Breeze.out (hv : Breeze S Φ v) (ha : Soft S a) :
    Soft S (spill v a) where
  test := (hv.reg.and ha.test).mono fun h => spill_test h.1 h.2
  cv hz hw h := by
    obtain ⟨b, j⟩ := ha.cv hz hw h
    obtain ⟨u, j', _⟩ := hv.cv hz hw h
    refine ⟨spill u b, ?_⟩
    simp_rw [spill, Finset.sum_fn]
    exact CvJet.sum _ (fun i _ => ((j'.clm (Axes.coord i)).smul j).pd i le_top)

lemma tone_dom {g : ℋ (Z → ℂ)}
    (hc : IsCompact S) (ha : Soft S a) (hd : COn ⊤ Φ S)
    (hg : Ev (COn ⊤ g S)) (hb : ∀ w : ℋ Z, Ev (w ∈ S) → K.g.Dom (g w) R) :
    K.g.Dom (tone Φ K.val a g) R := by
  have t : Ev (Test S (fun z => a z * band Φ K.val g z)) :=
    (ha.test.and hg).mono fun h => h.1.mul (band_reg hd h.2 _)
  refine (Gauge.MassDom.of_support (G := K.g) (Ev.all hc.measurableSet)
    (Ev.all hc.measure_lt_top.ne)
    (t.mono (·.integrable.aestronglyMeasurable))
    (t.mono (fun h _ => h.mem)) (r := R) ?_).dom.trans ?_
  swap
  · simpa only [one_mul] using
      (Gauge.Dom.const (G := K.g) (volume.real S)).mul_right R
  intro w hw
  obtain ⟨z, hz, h⟩ := exists_cv_mem hc hw
  obtain ⟨b, j⟩ := ha.cv hz hw h
  have e : K.g.Dom (chirp (-K.val) (Φ w)) 1 :=
    .of_le (Ev.all (by intro; simp [chirp, Complex.norm_exp]))
  simpa only [one_mul] using! j.val.dom.of_ordinary.mul (e.mul (hb w hw))

/-- Rapid decay of test pairings by iterated IBP. No cost (in the `R` bound)
for differentiating the input `g 0` along the breeze. -/
lemma gust {g : ℕ → ℋ (Z → ℂ)}
    (hc : IsCompact S) (ha : Soft S a) (hv : Breeze S Φ v)
    (hd : ∀ j, Ev (COn ⊤ (g j) S))
    (hb : ∀ j (w : ℋ Z), Ev (w ∈ S) → K.g.Dom (g j w) R)
    (hstep : ∀ j, Ev (∀ z ∈ S, fderiv ℝ (g j) z (v z) = g (j+1) z))
    (j n : ℕ) :
    K.g.Dom ((K.val * Complex.I)^n * tone Φ K.val a (g j)) R := by
  induction n generalizing j a with
  | zero =>
    simpa using tone_dom hc ha hv.phase (hd j) (hb j)
  | succ n ih =>
    refine ((ih (hv.light ha) (j + 1)).add
      (ih (hv.out (hv.light ha)) j)).congr ?_
    evt [ha.test, hv.reg, hv.nonzero, hd j, hd (j+1), hstep j] with ha r nz d d' e
    rw [pow_succ, mul_assoc, ibp hv.phase r nz ha d d' e, mul_add]

end

/-! ## Differentiating the signal -/

def echo (s : Station c) (Y : Z → ℂ) (t : ℝ) :=
  Y ∘ slide s t

def source (s : Station c) (Y : Z → ℂ) (z : Z) :=
  fderiv ℝ Y z (z.ray s.glass)

variable {Y : Z → ℂ}

lemma echo_deriv (h : OpenAt s t z) (hy : CAt ⊤ Y (slide s t z)) :
    HasDerivAt (fun u => echo s Y u z) (echo s (source s Y) t z) t :=
  (hy.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t h.deriv

lemma echo_reg (h : OpenAt s t z) (hy : CAt ⊤ Y (slide s t z)) :
    CAt ⊤ (echo s (source s Y) t) z :=
  h.smooth_slice.thenPost ((hy.fderiv_right (by decide)).clm_apply
    (Z.reg_ray (clear_temporal h.rev.start) h.rev.ne))

variable {a : Z → ℂ}

lemma tone_deriv (hc : IsCompact S) (ha : Test S a) (hd : COn ⊤ Φ S)
    (ho : ∀ z ∈ S, OpenAt s t z) (hy : ∀ z ∈ S, CAt ⊤ Y (slide s t z)) (k : ℝ) :
    HasDerivAt (fun u => tone Φ k a (echo s Y u))
      (tone Φ k a (echo s (source s Y) t)) t := by
  have j : IntJet ⊤ volume (fun u z => a z * band Φ k (echo s Y u) z) t := by
    refine intJet_compact_support hc (fun z hz => ?_)
      (.of_forall fun u z hn => ha.mem (left_ne_zero_of_mul hn))
    exact (ha.smooth.contDiffAt.bafter contDiffAt_id.snd rfl).mul
      ((chirp_reg contDiffAt_const ((hd z hz).bafter contDiffAt_id.snd rfl)).mul
        ((ho z hz).smooth.thenPost (hy z hz)))
  have e := j.pds [()] le_top
  refine (j.reg.differentiableAt (by decide)).hasDerivAt.congr_deriv (e.trans ?_)
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases h : a z = 0
  · simp [h]
  exact (((echo_deriv (ho z (ha.mem h)) (hy z (ha.mem h))).const_mul
    (chirp (-k) (Φ z))).const_mul (a z)).deriv

lemma compare {a b : ℝ} {f f' : ℝ → ℂ} {g g' : ℝ → ℝ}
    (h : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hb : ∀ x ∈ Icc a b, ‖f' x‖ ≤ g' x) :
    ‖f b - f a‖ ≤ g b - g a :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x hx => ((hf x hx).sub_const (f a)).continuousAt.continuousWithinAt)
    (fun x hx => ((hf x (Ico_subset_Icc_self hx)).sub_const _).hasDerivWithinAt)
    (by simp) (fun x => (hg x).sub_const (g a))
    (fun x hx => hb x (Ico_subset_Icc_self hx)) (right_mem_Icc.mpr h)

lemma exp_compare {b μ C : ℝ} {f f' : ℝ → ℂ}
    (hm : 0 < μ) (hl : Tendsto f atBot (𝓝 0))
    (hf : ∀ t ≤ b, HasDerivAt f (f' t) t)
    (hb : ∀ t ≤ b, ‖f' t‖ ≤ Real.exp (μ*t) * C) :
    ‖f b‖ ≤ Real.exp (μ*b) * (C/μ) := by
  have d t : HasDerivAt (fun x => Real.exp (μ*x) * (C/μ)) (Real.exp (μ*t) * C) t :=
    ((((hasDerivAt_id' t).const_mul μ).exp).mul_const _).congr_deriv (by field_simp)
  have hg := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hm)
  have e := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hl).norm
    (tendsto_const_nhds.sub (hg.mul_const (C/μ)))
    ((eventually_le_atBot b).mono fun _ h => compare h (fun x hx => hf x hx.2) d
      (fun x hx => hb x hx.2))
  simpa using e

/-- An exponentially decaying signal derivative gives the signal bound by comparison.
For the starting value (zero), also use the pointwise bounds before integrating. -/
lemma endpoint_bound {b μ C D k : ℝ} {m : ℂ}
    (hc : IsCompact S) (ha : Test S a) (hd : COn ⊤ Φ S) (hm : 0 < μ)
    (ho : ∀ t ≤ b, ∀ z ∈ S, OpenAt s t z)
    (hy : ∀ t ≤ b, ∀ z ∈ S, CAt ⊤ Y (slide s t z))
    (hl : ∀ z ∈ S, Tendsto (fun t => echo s Y t z) atBot (𝓝 0))
    (hb : ∀ t ≤ b, ∀ z ∈ S, ‖echo s (source s Y) t z‖ ≤ Real.exp (μ*t) * C)
    (hp : ∀ t ≤ b, ‖m * tone Φ k a (echo s (source s Y) t)‖ ≤ Real.exp (μ*t) * D) :
    ‖m * tone Φ k a (echo s Y b)‖ ≤ Real.exp (μ*b) * (D/μ) := by
  refine exp_compare hm ?_ (fun t ht =>
    (tone_deriv hc ha hd (ho t ht) (hy t ht) k).const_mul m) hp
  suffices h : Tendsto (fun t => tone Φ k a (echo s Y t)) atBot (𝓝 0) by
    simpa using h.const_mul m
  have he := ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hm)).mul_const
    (C/μ)).const_mul (∫ z, ‖a z‖)
  rw [zero_mul, mul_zero] at he
  apply squeeze_zero_norm' _ he
  filter_upwards [eventually_le_atBot b] with t ht
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (ha.integrable.norm.mul_const _) (ae_of_all _ fun z => ?_)
  simp only [band, norm_mul, show ∀ t x, ‖chirp t x‖ = 1 by simp [chirp, Complex.norm_exp], one_mul]
  by_cases h : a z = 0
  · simp [h]
  have hz := ha.mem h
  exact mul_le_mul_of_nonneg_left (exp_compare hm (hl z hz)
    (fun u hu => echo_deriv (ho u (hu.trans ht) z hz) (hy u (hu.trans ht) z hz))
    (fun u hu => hb u (hu.trans ht) z hz)) (norm_nonneg _)

/-! ## Starting in the far past -/

def flowWeight (K : Scale) [Cur] (μ A t : ℝ) : ℝ := Real.exp (μ*t) * K.val ^ A
def gain (K : Scale) (n : ℕ) : ℋ ℂ := (K.val * Complex.I) ^ n

structure Window (s : Station c) (K : Scale) (U S : Set Z) (t₀ μ A b : ℝ)
    (Y F : ℋ (Z → ℂ)) (Φ : Z → ℝ) (i : Fin 3) : Prop where
  tail : Decaying s K U t₀ μ A Y F
  rate : 0 < μ
  early : b ≤ 0
  time : ∀ z ∈ S, z.time + b ≤ t₀
  compact : IsCompact S
  sub : S ⊆ U
  phase : COn ⊤ Φ S
  air : ∀ z ∈ S, Air s z
  angle : ∃ d : ℝ, 0 < d ∧ ∀ t ≤ b, ∀ z ∈ S,
    d ≤ |slope Φ (wind (ice s t) i) z|

namespace Window

variable {U : Set Z} {t₀ μ A b : ℝ}
  {Y F : ℋ (Z → ℂ)}
  (h : Window s K U S t₀ μ A b Y F Φ i)
  {τ : ℋ ℝ} {w : ℋ Z}

include h

lemma tube (ht : t ≤ b) (hz : z ∈ S) : slide s t z ∈ tailTube s U t₀ :=
  ⟨z, h.sub hz, _, (add_le_add le_rfl ht).trans (h.time z hz), rfl⟩

lemma drift (hw : Ev (w ∈ S)) (τ : ℋ ℝ) :
    K.g.Dom (flowWeight K μ A (w.time+τ)) (flowWeight K μ A τ) := by
  obtain ⟨z, _, hw⟩ := exists_cv_mem h.compact hw
  have ht := (CvJet.fixed (Z.reg_in z) hw).fst.val
  simpa only [flowWeight, mul_add, Real.exp_add, mul_assoc, one_mul] using
    ((Cv.dom (ht.const_mul μ).rexp).of_ordinary (G := K.g)).mul_right (flowWeight K μ A τ)

omit h in
lemma gain_mag (K : Scale) (n : ℕ) : K.Mag n (gain K n) := by
  apply Scale.Mag.of_norm
  simpa [gain] using K.val_mag.norm.pow n

open Gauge

lemma error (ht : Ev (τ ≤ b)) (hw : Ev (w ∈ S)) (n : ℕ) :
    K.g.Dom (gain K n * echo s (tailError s Y F) τ w) (flowWeight K μ A τ) := by
  have d := h.tail.error (slide s τ w) ((ht.and hw).mono fun g => h.tube g.1 g.2)
  simp only [time_slide] at d
  have r := (gain_mag K n).bd.modt.mul_negl d
  refine (Dom.refl.smul ((r A).dom) |>.congr ?_).trans (h.drift hw τ)
  evt []
  rw [Complex.real_smul]
  have e := Complex.ofReal_ne_zero.mpr (Real.exp_pos (μ * (w.time+τ))).ne'
  field_simp
  rfl

def fiber (i : Fin 3) (F : Z → ℂ) (j : ℕ) (z : Z) :=
  pds (List.replicate j i) (fun p => F (z.1, p)) z.2

omit h in
lemma fiber_reg {G : Z → ℂ} (h : CAt ⊤ G z) (j : ℕ) :
    CAt ⊤ (fiber i G j) z := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.pd_snd i le_top

def plume (s : Station c) (i : Fin 3) (F : Z → ℂ) (t : ℝ) (j : ℕ) (z : Z) :=
  fiber i F j (sample s t z)

lemma plume_bound (ht : Ev (τ ≤ b)) (hw : Ev (w ∈ S)) (j : ℕ) :
    K.g.Dom (plume s i F τ j w) (flowWeight K μ A τ) := by
  have r := h.tail.source (sample s τ w) ((ht.and hw).mono fun g =>
    mem_image_of_mem _ (h.tube g.1 g.2))
  refine Dom.trans ?_ (h.drift hw τ)
  simpa [flowWeight] using! (r.bound (List.replicate j i) le_top)

omit h in
lemma decomposes {Y F : Z → ℂ} (s : Station c) (i : Fin 3) (t : ℝ) (z : Z) :
    echo s (source s Y) t z =
      plume s i F t 0 z + echo s (tailError s Y F) t z :=
  (add_sub_cancel _ _).symm

lemma crude (ht : Ev (τ ≤ b)) (hw : Ev (w ∈ S)) :
    K.g.Dom (echo s (source s Y) τ w) (flowWeight K μ A τ) :=
  ((h.plume_bound ht hw 0).add (h.error ht hw 0)).congr (Ev.all (by
    intro
    rw [gain, pow_zero, one_mul]
    exact (decomposes s i _ _).symm))

variable [c.Ready]

lemma open_t (t) (ht : t ≤ b) (z) (hz : z ∈ S) : OpenAt s t z :=
  (h.air z hz).openAt (ht.trans h.early)

lemma plumes (ht : Ev (τ ≤ b)) (j : ℕ) :
    Ev (COn ⊤ (plume s i F τ j) S ∧ ∀ z ∈ S,
      fderiv ℝ (plume s i F τ j) z (wind (ice s τ) i z) = plume s i F τ (j+1) z) := by
  evt [ht, h.tail.smooth] with ht hf
  have r z (hz : z ∈ S) : CAt ⊤ (fiber i F j) (sample s τ z) :=
    fiber_reg (hf.2 _ (mem_image_of_mem _ (h.tube ht hz))) j
  refine ⟨fun z hz => (h.open_t _ ht z hz).sample_reg.thenPost (r z hz), fun z hz => ?_⟩
  have d := (r z hz).differentiableAt (by decide)
  refine (((h.open_t _ ht z hz).wind i).trans (.of_diff d)).velocity.trans ?_
  exact (fderiv_right d _).symm

lemma breeze (ht : Ev (τ ≤ b)) : Breeze S Φ (wind (ice s τ) i) := by
  obtain ⟨d, hd, H⟩ := h.angle
  refine ⟨h.phase, ?_, ht.mono (fun hb z hz =>
    abs_pos.mp (hd.trans_le (H _ hb _ hz))), ?_⟩
  · evt [ht]
    intro z hz
    unfold wind
    have g : CAt ⊤ (fun z => ice s τ z i) z :=
      (h.open_t _ ht _ hz).ice_reg.thenPost (g := fun p => p i) (by unfold CAt; fun_prop)
    exact (CAt.thenPost (g.fderiv_right (by decide)) hammer.contDiff.contDiffAt).thenPost
      emb.contDiff.contDiffAt
  · intro z w hz hw e
    obtain ⟨P, j⟩ := (h.air z hz).ice_bounded (ht.mono (·.trans h.early)) e
    have b := wind_cv j i
    exact ⟨_, b, abs_pos.mp (hd.trans_le (ge_of_tendsto
      (slope_cv b e (h.phase z hz)).val.abs
      ((ht.and hw).mono (fun h => H _ h.1 _ h.2))))⟩

omit h [c.Ready] in
lemma residual (k : ℝ) (d : ℂ)
    {g f : Z → ℂ}
    (ha : Test S a) (hd : COn ⊤ Φ S) (hg : COn ⊤ g S) (hf : COn ⊤ f S) :
    d * tone Φ k a g =
      d * tone Φ k a f + tone Φ k a (fun z => d * (g z - f z)) := by
  unfold tone
  rw [← sub_eq_iff_eq_add', ← mul_sub, ← integral_sub
    (ha.mul (band_reg hd hg k)).integrable (ha.mul (band_reg hd hf k)).integrable,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp [band]
  ring

/-- Apply `gust` to the plumes: the tail source encountered along the slide (mod
rapidly decaying errors), differentiated in the wind direction. -/
lemma rapid (ht : Ev (τ ≤ b)) (ha : Test S a) (n : ℕ) :
    K.g.Dom (gain K n * tone Φ K.val a (echo s (source s Y) τ))
      (flowWeight K μ A τ) := by
  let g : ℋ (Z → ℂ) := echo s (source s Y) τ
  let f (j) : ℋ (Z → ℂ) := plume s i F τ j
  have hg : Ev (COn ⊤ g S) := by
    evt [ht, h.tail.smooth] with ht hy
    exact fun z hz => echo_reg (h.open_t _ ht _ hz) (hy.1 _ (h.tube ht hz))
  have hf j : Ev (COn ⊤ (f j) S) := (h.plumes ht j).mono And.left
  have gp := gust h.compact (soft ha) (h.breeze ht) hf
    (fun j w hw => h.plume_bound ht hw j)
    (fun j => (h.plumes ht j).mono And.right) 0 n
  let r : ℋ (Z → ℂ) := fun z => gain K n * (g z - f 0 z)
  have hr : Ev (COn ⊤ r S) := by
    evt [hg, hf 0] with g f
    exact fun z hz => contDiffAt_const.mul ((g z hz).sub (f z hz))
  refine (gp.add (tone_dom h.compact (soft ha) h.phase hr ?_)).congr ?_
  · intro w hw
    refine (h.error ht hw n).congr ?_
    evt []
    dsimp only [r, g, f]
    rw [decomposes (F := F) s i, add_sub_cancel_left]
  · evt [hg, hf 0] with hg hf
    exact (residual _ _ ha h.phase hg hf).symm

lemma gain_bound (ha : Test S a) (n : ℕ) :
    K.Bd A (gain K n * tone Φ K.val a (echo s Y b)) := by
  obtain ⟨C, _, hc⟩ := Dom.uniform
    (x := fun p : ℝ × Z => echo s (source s Y) p.1 p.2)
    (p := fun p => p.1 ≤ b ∧ p.2 ∈ S) (a := fun p => flowWeight K μ A p.1)
    (fun p hp => h.crude (hp.mono And.left) (hp.mono And.right))
  obtain ⟨D, hD, hd⟩ := Dom.uniform
    (x := fun t => gain K n * tone Φ K.val a (echo s (source s Y) t))
    (p := fun t => t ≤ b) (a := flowWeight K μ A)
    (fun _ ht => h.rapid ht ha n)
  refine Scale.Bd.of_dom (Dom.apply (hD.const_mul (Real.exp (μ*b) / μ)) ?_)
  evt [hc, hd, h.tail.smooth, h.tail.limit] with hc hd hy hl
  have pos : 0 < K.val ^ A := Real.rpow_pos_of_pos K.pos _
  have e (t x : ℝ) : x * |flowWeight K μ A t| = Real.exp (μ*t) * (x * K.val ^ A) := by
    rw [flowWeight, abs_of_pos (mul_pos (Real.exp_pos _) pos)]
    ring
  have bound := endpoint_bound h.compact ha h.phase h.rate h.open_t
    (fun _ ht _ hz => hy.1 _ (h.tube ht hz))
    (fun z hz => (hl z (h.sub hz)).comp (tendsto_const_nhds.add_atBot tendsto_id))
    (fun t ht z hz => (hc.2 (t, z) ⟨ht, hz⟩).trans_eq (e ..))
    (fun t ht => (hd.2 t ht).trans_eq (e ..))
  rw [abs_of_pos pos]
  convert bound using 1
  ring

lemma quiet (ha : Test S a) :
    K.Negl (tone Φ K.val a (echo s Y b)) := by
  intro d
  obtain ⟨n, hn⟩ := exists_nat_gt (A-d)
  have : A - n ≤ d := sub_le_comm.mp hn.le
  refine (((h.gain_bound ha n).div (gain_mag K n).lo).mono this).congr ?_
  evt [(gain_mag K n).lo.ne_zero] with hg
  exact mul_div_cancel_left₀ _ hg

end Window

def signal (s : Station c) (Φ : Z → ℝ) (k : ℝ) (a : Z → ℂ)
    (B : 𝒲 (Z → ℂ)) (t : ℝ) : ℂ :=
  wlim (tone Φ k a (echo s B t))

def Silent (s : Station c) (K : Scale) (Φ : Z → ℝ) (z : Z)
    (B : ℋ (𝒲 (Z → ℂ))) (b : ℝ) : Prop :=
  ∃ S ∈ 𝓝 z, ∀ a, Test S a → K.Negl (signal s Φ K.val a B b)

lemma lift_reg (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (z : Z) :
    CAt ⊤ (lift φ) z :=
  hφ.contDiffAt.comp z contDiffAt_id.fst

lemma early [c.Ready] {δ : ℋ ℝ} {v : ℋ (Cube Dark)} {R : ℝ} {u : Dark}
    (hs : StageOK s R .forward u) (hz : ForwardSky s R z)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (ho : Oblique φ z)
    (ht : TailOK s K δ v z) :
    ∀ᶠ b in atBot, Silent s K (lift φ) z (mixedPhase δ v) b := by
  have air : ∀ᶠ z' in 𝓝 z, Air s z' :=
    (hz.near hs.good hs.lobby).mono fun _ h =>
      ⟨hs.good, (h.flying hs.good hs.lobby).pilot, h.fair hs.good hs.lobby⟩
  obtain ⟨U, hu, t₀, μ, A, hm, Y, F, he, hf⟩ := ht
  obtain ⟨i, hi⟩ := air.self_of_nhds.angled
    ((hg.differentiable (by decide)) _) ho (hs.past rfl _ hz)
  obtain ⟨d, hd, hlt⟩ := exists_between (abs_pos.mpr hi)
  have g : ∀ᶠ p in (atBot : Filter ℝ) ×ˢ 𝓝 z,
      d ≤ |slope (lift φ) (wind (ice s p.1) i) p.2| ∧
      p.2.time + p.1 ≤ t₀ :=
    ((angle_limit air.self_of_nhds i (lift_reg hg z)).abs.eventually
      (le_mem_nhds hlt)).and
      ((((Z.reg_in z).continuousAt.fst.tendsto.comp tendsto_snd).add_atBot tendsto_fst).eventually
        (eventually_le_atBot _))
  obtain ⟨L, hL, V, hV, e⟩ := mem_prod_iff.mp g
  obtain ⟨t, et⟩ := mem_atBot_sets.mp hL
  obtain ⟨S, ⟨hs, hc⟩, es⟩ := (compact_basis_nhds z).mem_iff.mp
    (inter_mem hu (inter_mem hV air))
  filter_upwards [eventually_le_atBot t, eventually_le_atBot 0] with b bt hb
  have w : Window s K U S t₀ μ A b Y F (lift φ) i :=
    ⟨hf, hm, hb,
      fun z hz => (e (show (b, z) ∈ L ×ˢ V from ⟨et b bt, (es hz).2.1⟩)).2,
      hc, fun _ hz => (es hz).1, fun z _ => lift_reg hg z, fun _ hz => (es hz).2.2,
      d, hd, fun t' ht' z hz =>
        (e (show (t', z) ∈ L ×ˢ V from ⟨et t' (ht'.trans bt), (es hz).2.1⟩)).1⟩
  refine ⟨S, hs, fun a ha => (w.quiet ha).congr ?_⟩
  evt [he]
  symm
  apply wlim_eq
  exact tendsto_const_nhds.congr (fun n => by
    let : Tick := ⟨n⟩
    change _ = tone _ _ _ (echo _ (mixedPhase δ v) b)
    rw [he])

end Tail

/-! ## Moving tests

We work in a small patch about $(t, \operatorname{slide}(t, z))$
on which to pull tests by the backward flow. -/

structure Patch (s : Station c) (z : Z) (t : ℝ) where
  V : Set ℝ
  L : Set ℝ
  D : Set Z
  C : Set Z
  S : Set Z
  openTime : IsOpen V
  nearTime : L ∈ 𝓝 t
  compactTime : IsCompact L
  sub : L ⊆ V
  openBox : IsOpen D
  compactCore : IsCompact C
  core : C ⊆ D
  near : S ∈ 𝓝 z
  compact : IsCompact S
  go ⦃u⦄ : u ∈ V → ∀ ⦃w⦄, w ∈ S → OpenAt s u w ∧ slide s u w ∈ C
  returnAt ⦃u⦄ : u ∈ V → ∀ ⦃w⦄, w ∈ D → OpenAt s (-u) w

lemma flip_reg {w : Z} :
    CAt ⊤ (fun x : ℝ × Z => (-x.1, x.2)) (t, w) :=
  contDiffAt_fst.neg.prodMk contDiffAt_snd

lemma OpenAt.patch (h : OpenAt s t z)
    {V : Set ℝ} {D : Set Z} (hv : V ∈ 𝓝 t) (hd : D ∈ 𝓝 (slide s t z)) :
    ∃ p : Patch s z t, p.V ⊆ V ∧ p.D ⊆ D := by
  have hr : ∀ᶠ x in 𝓝 (t, slide s t z), OpenAt s (-x.1) x.2 :=
    flip_reg.continuousAt.eventually h.rev.local
  obtain ⟨A, ha, B, hb, hr⟩ := mem_nhds_prod_iff.mp hr
  obtain ⟨U, hbu, huo, hun⟩ := mem_nhds_iff.mp (inter_mem hb hd)
  obtain ⟨C, ⟨hcn, hcc⟩, hcu⟩ := (compact_basis_nhds _).mem_iff.mp (huo.mem_nhds hun)
  obtain ⟨A', ha', S', hs', hg⟩ :=
    mem_nhds_prod_iff.mp (h.local.and (h.smooth.continuousAt hcn))
  obtain ⟨W, hw, hwo, hwn⟩ := mem_nhds_iff.mp (inter_mem (inter_mem ha ha') hv)
  obtain ⟨L, ⟨hln, hlc⟩, hl⟩ := (compact_basis_nhds _).mem_iff.mp (hwo.mem_nhds hwn)
  obtain ⟨S, ⟨hsn, hsc⟩, hs⟩ := (compact_basis_nhds _).mem_iff.mp hs'
  refine ⟨⟨W, L, U, C, S, hwo, hln, hlc, hl, huo, hcc, hcu, hsn, hsc, ?_, ?_⟩,
    fun _ h => (hw h).2, fun _ h => (hbu h).2⟩
  · exact fun u hu w hw' => @hg (u, w) ⟨(hw hu).1.2, hs hw'⟩
  · exact fun u hu w hw' => @hr (u, w) ⟨(hw hu).1.1, (hbu hw').1⟩

lemma det_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : E →L[ℝ] E) : CAt ⊤ ContinuousLinearMap.det M := by
  let b := Module.finBasis ℝ E
  change CAt ⊤ (fun L : E →L[ℝ] E => LinearMap.det L.toLinearMap) M
  simp only [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => ?_)
  exact ((b.coord (σ i)).toContinuousLinearMap.comp
    (ContinuousLinearMap.apply ℝ E (b i))).contDiff.contDiffAt

lemma OpenAt.jacobian (h : OpenAt s t z) :
    CAt ⊤ (fun x => |(fderiv ℝ (slide s x.1) x.2).det|) (t, z) := by
  have e : slide s (-t) ∘ slide s t =ᶠ[𝓝 z] id :=
    ((continuousAt_const.prodMk continuousAt_id).eventually h.local).mono fun _ h => h.back
  have de := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (h.rev.smooth_slice.differentiableAt (by simp))
    (h.smooth_slice.differentiableAt (by simp)), fderiv_id] at de
  have dq := congrArg ContinuousLinearMap.det de
  change LinearMap.det (LinearMap.comp _ _) = LinearMap.det LinearMap.id at dq
  rw [LinearMap.det_comp, LinearMap.det_id] at dq
  have dn : (fderiv ℝ (slide s t) z).det ≠ 0 := right_ne_zero_of_mul_eq_one dq
  have reg : CAt ⊤ (fun x => fderiv ℝ (slide s x.1) x.2) (t, z) := by
    refine ContDiffAt.fderiv (n := ↑(⊤ : ℕ∞)) (f := fun x : ℝ × Z => slide s x.1)
      ?_ contDiffAt_snd (by simp)
    have p : CAt ⊤ (fun x => (x.1.1, x.2)) ((t, z), z) := contDiffAt_fst.fst.prodMk contDiffAt_snd
    exact p.thenPost h.smooth
  exact (reg.thenPost (det_reg _)).norm ℝ dn

open Classical in
/-- Pushforward by the slide. Keep the Jacobian explicit: we only need its smoothness. -/
def pad (s : Station c) (a : Z → ℂ) (x : ℝ × Z) :=
  if OpenAt s (-x.1) x.2 then
    |(fderiv ℝ (slide s (-x.1)) x.2).det| • a (slide s (-x.1) x.2)
  else 0

lemma pad_zero {a : Z → ℂ} (h : OpenAt s 0 z) : pad s a (0, z) = a z := by
  have e : slide s 0 = id := funext fun _ => slide_zero
  simp [pad, h, e, ContinuousLinearMap.det]

namespace Patch

variable (p : Patch s z t) {a : Z → ℂ} {w : Z} {u : ℝ}

lemma support (ha : Test p.S a) (hu : u ∈ p.V)
    (hne : pad s a (u, w) ≠ 0) : w ∈ p.C := by
  simp only [pad] at hne
  split_ifs at hne with h; swap
  · contradiction
  have g := (p.go hu (ha.mem (right_ne_zero_of_smul hne))).2
  simpa only [show slide s u (slide s (-u) w) = w by simpa using h.back] using g

end Patch

section Families
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {D : Set Z} {f g : E × Z → ℂ}

lemma family_of (hv : IsOpen V) (hf : COn ⊤ f (V ×ˢ D))
    {C : Set Z} (hc : IsCompact C) (hd : C ⊆ D)
    (hs : ∀ t ∈ V, ∀ z, f (t, z) ≠ 0 → z ∈ C) : TestFamily V D f := by
  refine ⟨?_, C, hc, hd, hs⟩
  rintro ⟨t, z⟩ ⟨ht, _⟩
  by_cases hz : z ∈ C
  · exact hf _ ⟨ht, hd hz⟩
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    exact ((hv.prod hc.isClosed.isOpen_compl).eventually_mem ⟨ht, hz⟩).mono
      fun _ h => not_ne_iff.mp fun hn => h.2 (hs _ h.1 _ hn)

lemma family_mul (hv : IsOpen V) (hf : TestFamily V D f) (hg : COn ⊤ g (V ×ˢ D)) :
    TestFamily V D (fun x => f x * g x) := by
  obtain ⟨C, hc, hd, hs⟩ := hf.supp
  exact family_of hv (fun _ h => (hf.smooth _ ⟨h.1, trivial⟩).mul (hg _ h)) hc hd
    (fun _ ht _ hn => hs _ ht _ (left_ne_zero_of_mul hn))

end Families

namespace Patch
variable (p : Patch s z t) {a : Z → ℂ} {w : Z} {u : ℝ}

lemma family (ha : Test p.S a) : TestFamily p.V p.D (pad s a) := by
  refine family_of p.openTime ?_ p.compactCore p.core (fun u hu _ => p.support ha hu)
  rintro ⟨u, w⟩ ⟨hu, hw⟩
  have h := p.returnAt hu hw
  have aj := h.jacobian.smul (h.smooth.thenPost ha.smooth.contDiffAt)
  refine (flip_reg.thenPost aj).congr_of_eventuallyEq ?_
  exact (flip_reg.continuousAt.eventually h.local).mono fun _ hx => ite_eq_left hx

end Patch

variable {Φ : Z → ℝ}

def back (s : Station c) (Φ : Z → ℝ) (x : ℝ × Z) := -Φ (slide s (-x.1) x.2)

lemma back_reg (hg : ∀ z, CAt ⊤ Φ z) (h : OpenAt s (-t) z) :
    CAt ⊤ (back s Φ) (t, z) :=
  (flip_reg.thenPost (h.smooth.thenPost (hg _))).neg

/-- Pushforward of the demodulating test. -/
def horn (s : Station c) (Φ : Z → ℝ) (k : ℝ) (a : Z → ℂ) (x : ℝ × Z) :=
  pad s a x * chirp k (back s Φ x)

namespace Patch

variable (p : Patch s z t) {a : Z → ℂ} {u : ℝ} (ha : Test p.S a)
include ha

lemma horn_family (hg : ∀ z, CAt ⊤ Φ z) (k : ℝ) :
    TestFamily p.V p.D (horn s Φ k a) :=
  family_mul p.openTime (p.family ha) fun _ h =>
    chirp_reg contDiffAt_const (back_reg hg (p.returnAt h.1 h.2))

lemma tone_eq (hu : u ∈ p.V) (Φ : Z → ℝ) (k : ℝ) (B : Z → ℂ) :
    tone Φ k a (echo s B u) = ∫ w, horn s Φ k a (u, w) • B w := by
  have he : LeftInvOn (slide s u) (slide s (-u)) p.D := by
    intro w hw
    simpa using (p.returnAt hu hw).back
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := p.D) ?_)
  swap
  · intro w hw
    have hpad := not_ne_iff.mp fun hn => hw (p.core (p.support (w := w) ha hu hn))
    rw [horn, hpad, zero_mul, zero_smul]
  rw [tone, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := slide s (-u) '' p.D)]
  swap
  · intro w hw
    have hw' : a w = 0 := by
      by_contra ne
      obtain ⟨h, g⟩ := p.go hu (ha.mem ne)
      exact hw ⟨_, p.core g, h.back⟩
    rw [hw', zero_mul]
  have := IsAxesVolume.haar (E := Z)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume p.openBox.measurableSet
    (fun w hw => ((p.returnAt hu hw).smooth_slice.differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) he.injOn]
  refine setIntegral_congr_fun p.openBox.measurableSet fun w hw => ?_
  simp [band, horn, echo, he hw, pad, p.returnAt hu hw, back, chirp, mul_assoc]

lemma signal_eq (hu : u ∈ p.V) (Φ : Z → ℝ) (k : ℝ) (B : 𝒲 (Z → ℂ)) :
    signal s Φ k a B u = cPair B (fun w => horn s Φ k a (u, w)) := by
  simp only [signal, p.tone_eq ha hu, cPair]

variable (hg : ∀ z, CAt ⊤ Φ z)
include hg

-- Differentiate in transported coordinates ...

lemma rate {B : 𝒲 (Z → ℂ)} (hb : Valid p.D B) (hu : u ∈ p.V) (k : ℝ) :
    HasDerivAt (signal s Φ k a B)
      (cPair B (fun w => pd () (fun t => horn s Φ k a (t, w)) u)) u := by
  have f := p.horn_family ha hg k
  rw [← hb.cAction.pd_test p.openTime f hu]
  have d := hb.cAction.smooth_test p.openTime f u hu
  exact (d.differentiableAt (by simp)).hasFDerivAt.hasDerivAt.congr_of_eventuallyEq
    ((p.openTime.eventually_mem hu).mono fun _ hu' => p.signal_eq ha hu' Φ k B)

-- ... and at prelimit also in the original coordinates to identify the derivative.

lemma pre_rate {B : Z → ℂ} (hb : COn ⊤ B p.D) (hu : u ∈ p.V) (k : ℝ) :
    (∫ w, pd () (fun t => horn s Φ k a (t, w)) u • B w) =
    ∫ w, horn s Φ k a (u, w) • source s B w := by
  have d := p.rate ha hg (valid_fixed hb) hu k
  simp only [show signal s Φ k a B = fun t => tone Φ k a (echo s B t) from
    funext fun _ => wlim_eq tendsto_const_nhds] at d
  have e := tone_deriv p.compact ha (fun _ _ => hg _) (fun _ hw => (p.go hu hw).1)
    (fun _ hw => hb _ (p.core (p.go hu hw).2)) k
  rw [← p.tone_eq ha hu, ← d.unique e]
  exact (wlim_eq tendsto_const_nhds).symm

end Patch

def sweep (s : Station c) (Φ : Z → ℝ) (x : ℝ × Z) := back s Φ x + Φ x.2

/-- The demodulated source pairing in offset-time. -/
def reading (s : Station c) (Φ : Z → ℝ) (k : ℝ) (a : Z → ℂ)
    (B : 𝒲 (Z → ℂ)) (u : ℝ) :=
  cPair (Freq s Φ k B) (fun w => pad s a (u, w) * chirp k (sweep s Φ (u, w)))

/-- Compare the two rates. -/
lemma Patch.listen (p : Patch s z t) {a : Z → ℂ} (ha : Test p.S a)
    (hg : ∀ z, CAt ⊤ Φ z) {B : 𝒲 (Z → ℂ)} (hb : Valid p.D B) {u : ℝ} (hu : u ∈ p.V)
    {k : ℝ} (hk : 0 < k) :
    HasDerivAt (signal s Φ k a B) (Complex.I * k * reading s Φ k a B u) u := by
  have f := ((p.horn_family ha hg k).pd p.openTime ()).test hu
  suffices e : (Complex.I * k)⁻¹ •
      cPair B (fun w => pd () (fun t => horn s Φ k a (t, w)) u) = reading s Φ k a B u by
    have ne := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne')
    rw [← e, smul_eq_mul, mul_inv_cancel_left₀ ne]
    exact p.rate ha hg hb hu k
  rw [← hb.cPair_test_smul f]
  unfold reading cPair
  congr 1
  funext tick
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have e := p.pre_rate ha hg hb.smooth hu k
  simp only [smul_eq_mul] at e
  rw [integral_const_mul, e, ← integral_const_mul]
  congr 1
  funext w
  have ch : chirp k (back s Φ (u, w)) =
      chirp k (sweep s Φ (u, w)) * chirp k (-Φ w) := by
    simp [chirp, sweep, ← Complex.exp_add, mul_add, add_mul]
  rw [horn, ch, source, Freq]
  ring

/-! ## The near phase

At the central time the sweep degenerates to zero; take out the
factor of time. -/

def nearPhase (s : Station c) (Φ : Z → ℝ) (x : ℝ × Z) :=
  slopeAt (back s Φ) (0, x.2) (1, 0) x.1

lemma sweep_eq : sweep s Φ (t, z) = t * nearPhase s Φ (t, z) := by
  simpa [nearPhase, back, sweep, slide_zero] using
    (smul_slopeAt (back s Φ) (0, z) (1, 0) t).symm

section
variable (hg : ∀ z, CAt ⊤ Φ z)
include hg

lemma near_zero (h : OpenAt s 0 z) : nearPhase s Φ (0, z) = Dr s Φ z := by
  have h0 : OpenAt s (-0) z := by simpa
  have d := h0.deriv.scomp (0 : ℝ) (hasDerivAt_id' _).neg
  have e := (((hg _).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 d).neg
  have dp := (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ z)
  have d' := ((back_reg hg h0).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t => (t, z)) (0 : ℝ) dp
  simpa [nearPhase, slopeAt_zero, slide_zero, Dr] using d'.unique e

lemma near_reg (h : OpenAt s (-t) z) (h0 : OpenAt s (-0) z) :
    CAt ⊤ (nearPhase s Φ) (t, z) := by
  refine contDiffAt_slopeAt (contDiffAt_const.prodMk contDiffAt_snd)
    contDiffAt_const contDiffAt_fst ?_ ?_
  · simpa using back_reg hg h0
  · simpa using back_reg hg h

lemma near_spin (h : OpenAt s 0 z) (ht : Tilted (Dr s Φ) z) :
    Spun (nearPhase s Φ) 0 z := by
  have h0 : OpenAt s (-0) z := by simpa
  constructor
  · filter_upwards [flip_reg.continuousAt.eventually h0.local,
      (continuousAt_const.prodMk continuousAt_snd).eventually h0.local] with _ hr hr0
    exact near_reg hg hr hr0
  · have e : (fun w => nearPhase s Φ (0, w)) =ᶠ[𝓝 z] Dr s Φ :=
      ((continuousAt_const.prodMk continuousAt_id).eventually h.local).mono fun _ h => near_zero hg h
    simpa only [Tilted, pd, e.fderiv_eq] using ht

end

lemma Patch.bound (p : Patch s z t) {a : Z → ℂ} (ha : Test p.S a)
    (K : Scale) {τ : ℋ ℝ} (ht : Ev (τ ∈ p.L)) :
    Bound K univ 0 0 (fun w => pad s a (τ, w)) := by
  have fam := p.family ha
  have sm : Ev (COn ⊤ (fun w => pad s a (τ, w)) univ) :=
    ht.mono fun h _ _ => (fam.test (p.sub h)).smooth.contDiffAt
  refine ⟨sm, fun x _ => ⟨?_, ?_⟩⟩
  · intro n hn
    exact sm.mono fun h => (h x trivial).of_le (by exact_mod_cast hn)
  · intro w _ _
    obtain ⟨C, h⟩ := fam.cb_bound p.compactTime p.sub w.length
    apply Gauge.Dom.of_const (C := C)
    evt [ht]
    simpa using (h _ ht).bound w le_rfl x

/-! ## Detuning and decay

For tests supported sufficiently near `z`, the reading tracks a fixed profile `melody`
at the detuning `r = K*t`. Measure errors times the weight `(1 + |r|)²`; this
lets us use uniform bounds rather than dominated convergence later.
-/

/-- "For all sufficiently localized tests" -/
def tests (z : Z) : Filter (Z → ℂ) where
  sets := {A | ∃ U ∈ 𝓝 z, ∀ a, Test U a → a ∈ A}
  univ_sets := ⟨_, univ_mem, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨U, hu, h⟩ g
    exact ⟨U, hu, fun _ ha => g (h _ ha)⟩
  inter_sets := by
    rintro _ _ ⟨U, hu, h⟩ ⟨V, hv, g⟩
    exact ⟨_, inter_mem hu hv, fun _ ha =>
      ⟨h _ (ha.mono inter_subset_left), g _ (ha.mono inter_subset_right)⟩⟩

variable {K : Scale}

lemma high (K : Scale) : Tendsto (fun _ : Cur => K.val) curU atTop :=
  tendsto_atTop.2 K.large

lemma speed {L : Set ℝ} (hc : IsCompact L) {τ : ℋ ℝ} (ht : Ev (τ ∈ L)) (K : Scale) :
    K.Bd 1 (K.val * τ) := by
  obtain ⟨t, _, h⟩ := exists_cv_mem hc ht
  have b : K.Bd 0 τ := Scale.Bd.zero_iff.mpr h.dom.of_ordinary
  simpa using K.val_mag.bd.mul b

lemma vanishes {a : ℝ} {x : ℋ ℂ} (h : K.Bd a x) (ha : a < 0) : Cv x 0 := by
  rw [Cv, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε he
  apply (h.ev_lt (K.const_mag he.ne').lo ha).mono
  intro _ h
  simpa [abs_of_pos he] using h

def Large (x : ℋ ℝ) := Tendsto (fun _ : Cur => |x|) curU atTop

lemma Large.or_cv (x : ℋ ℝ) : Large x ∨ ∃ t, Cv x t := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  rw [Large, tendsto_atTop] at hn
  obtain ⟨C, h⟩ := not_forall.mp hn
  have h : ¬Ev (C ≤ |x|) := h
  obtain ⟨t, _, h⟩ := exists_cv_mem isCompact_Icc
    ((Ev.not_iff.mpr h).mono fun h => abs_le.mp (not_le.mp h).le)
  exact ⟨t, h⟩

lemma large_far {L : Set ℝ} (hc : IsCompact L) (hn : 0 ∉ L)
    {τ : ℋ ℝ} (ht : Ev (τ ∈ L)) (K : Scale) : Large (K.val * τ) := by
  obtain ⟨t, hL, h⟩ := exists_cv_mem hc ht
  have p : 0 < |t| := abs_pos.mpr (ne_of_mem_of_not_mem hL hn)
  unfold Large
  refine ((high K).atTop_mul_pos p h.abs).congr fun _ => ?_
  rw [abs_mul, abs_of_pos K.pos]

def weight (r : ℝ) := (1 + |r|)^2

lemma Large.tiny {x : ℋ ℝ} (h : Large x) {y : ℋ ℂ} {C : ℝ}
    (hy : Ev ((1 + |x|)^3 * ‖y‖ ≤ C)) : Cv (weight x • y) 0 := by
  have top : Tendsto (fun _ : Cur => 1 + |x|) curU atTop :=
    tendsto_atTop_add_const_left _ _ h
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := C) |>.div_atTop top)
  change Ev (‖weight x • y‖ ≤ C / (1 + |x|))
  evt [hy]
  rw [norm_smul, Real.norm_eq_abs, weight, abs_of_nonneg (sq_nonneg _),
    le_div_iff₀ (by positivity), mul_right_comm, ← pow_succ]
  exact hy

lemma negligible {x : ℋ ℝ} {y : ℋ ℂ} (hx : K.Bd 1 x) (hy : K.Negl y) :
    Cv (weight x • y) 0 := by
  have b : K.Bd 1 (1 + |x|) := ((K.const_bd (1 : ℝ)).mono zero_le_one).add hx.norm
  exact vanishes ((b.pow 2).smul (hy (-3))) (by norm_num)

structure Sweet (J : ℝ → ℂ) : Prop where
  continuous : Continuous J
  tail {x : ℋ ℝ} : Large x → Cv (weight x • J x) 0

/-- Compare a detuned profile with its value at the center by splitting into bounded
and unbounded detuning. -/
lemma profile_estimate {H : ℝ × ℝ → ℂ} {J : ℝ → ℂ} {L : Set ℝ} (h0 : 0 ∈ L)
    (hc : ∀ r, ContinuousAt H (0, r)) (he : ∀ r, H (0, r) = J r)
    {C : ℝ} (hb : ∀ t ∈ L, ∀ r, (1 + |r|)^3 * ‖H (t, r)‖ ≤ C)
    (K : Scale) :
    Sweet J ∧ ∀ τ : ℋ ℝ, Ev (τ ∈ L) →
      Cv (weight (K.val * τ) • (H (τ, K.val * τ) - J (K.val * τ))) 0 := by
  have c : Continuous J := by
    rw [← funext he]
    exact continuous_iff_continuousAt.mpr fun r =>
      (hc r).comp (continuousAt_const.prodMk continuousAt_id)
  have sweet : Sweet J := by
    refine ⟨c, fun h => h.tiny (C := C) ?_⟩
    evt []
    rw [← he]
    exact hb _ h0 _
  refine ⟨sweet, fun τ ht => ?_⟩
  rcases Large.or_cv (K.val * τ) with h | ⟨r, h⟩
  · have hd : Cv (weight (K.val * τ) • H (τ, K.val * τ)) 0 :=
      h.tiny (ht.mono fun h => hb _ h _)
    simpa only [sub_zero, ← smul_sub] using hd.sub (sweet.tail h)
  · have ht0 : Cv τ 0 := (h.div_atTop (high K)).congr fun _ => by
      rw [mul_div_cancel_left₀ _ K.pos.ne']
    have hw : ContinuousAt weight r := by unfold weight; fun_prop
    have d := ((hc r).tendsto.comp (ht0.prodMk_nhds h)).sub (h.post c.continuousAt)
    simpa only [Function.comp_apply, he, sub_self, smul_zero, Cv] using (h.post hw).smul d

def profile (s : Station c) (Φ : Z → ℝ) (f : 𝒲 (Z → ℂ)) (a : Z → ℂ)
    (x : ℝ × ℝ) :=
  cPair f (fun w => pad s a (x.1, w) * chirp x.2 (nearPhase s Φ (x.1, w)))

def melody (s : Station c) (Φ : Z → ℝ) (f : 𝒲 (Z → ℂ)) (a : Z → ℂ) (r : ℝ) :=
  cPair f (fun w => a w * chirp r (Dr s Φ w))

variable {f : 𝒲 (Z → ℂ)} {a : Z → ℂ}

namespace Patch

lemma center (p : Patch s z t) : t ∈ p.L := mem_of_mem_nhds p.nearTime

variable (p : Patch s z 0) (ha : Test p.S a) (hg : ∀ z, CAt ⊤ Φ z)
include ha hg

lemma profile_zero (f : 𝒲 (Z → ℂ)) (r : ℝ) :
    profile s Φ f a (0, r) = melody s Φ f a r := by
  apply congrArg (cPair f)
  funext w
  dsimp only
  by_cases h : OpenAt s 0 w
  · rw [pad_zero h, near_zero hg h]
  · have hz := not_ne_iff.mp fun hn => h (p.go (p.sub p.center) (ha.mem hn)).1
    simp [hz, pad, h]

lemma profile_continuous (hf : Valid p.D f) (r : ℝ) :
    ContinuousAt (profile s Φ f a) (0, r) := by
  let V := p.V ×ˢ (univ : Set ℝ)
  let reindex (x : (ℝ × ℝ) × Z) := (x.1.1, x.2)
  have hr (x) : CAt ⊤ reindex x := contDiffAt_fst.fst.prodMk contDiffAt_snd
  have base : TestFamily V p.D (pad s a ∘ reindex) :=
    ⟨fun x h => (hr x).thenPost ((p.family ha).smooth _ ⟨h.1.1, trivial⟩),
      p.C, p.compactCore, p.core, fun _ h _ => p.support ha h.1⟩
  have osc : COn ⊤ (fun x => chirp x.1.2 (nearPhase s Φ (reindex x))) (V ×ˢ p.D) :=
    fun x h => chirp_reg contDiffAt_fst.snd ((hr x).thenPost (near_reg hg
      (p.returnAt h.1.1 h.2) (p.returnAt (p.sub p.center) h.2)))
  have op : IsOpen V := p.openTime.prod isOpen_univ
  exact (hf.cAction.smooth_test op (family_mul op base osc) _ ⟨p.sub p.center, trivial⟩).continuousAt

end Patch

/-! ## Local error bounds -/

structure Tracker (s : Station c) (Φ : Z → ℝ) (K : Scale)
    (B : ℋ (𝒲 (Z → ℂ))) (f : 𝒲 (Z → ℂ)) (a : Z → ℂ) (τ : ℋ ℝ) : Prop where
  deriv : Ev (HasDerivAt (signal s Φ K.val a B)
    (Complex.I * K.val * reading s Φ K.val a B τ) τ)
  error : Cv (weight (K.val * τ) •
    (reading s Φ K.val a B τ - melody s Φ f a (K.val * τ))) 0

def Tempo (s : Station c) (Φ : Z → ℝ) (K : Scale)
    (B : ℋ (𝒲 (Z → ℂ))) (f : 𝒲 (Z → ℂ)) (a : Z → ℂ) (L : Set ℝ) : Prop :=
  ∀ τ : ℋ ℝ, Ev (τ ∈ L) → Tracker s Φ K B f a τ

variable {B : ℋ (𝒲 (Z → ℂ))}

/-- Near zero: the reading tracks `profile` by `Leads` after factoring
the phase; the latter tracks `melody` by `Bright`. -/
lemma near_tempo (h : OpenAt s 0 z) (hg : ∀ z, CAt ⊤ Φ z)
    (ht : Tilted (Dr s Φ) z)
    {U : Set Z} (hu : U ∈ 𝓝 z) (hb : Ev (Valid U B))
    (hf : Bright f z) (hl : Leads K (Freq s Φ K.val B) f z) :
    ∃ L ∈ 𝓝 (0 : ℝ), ∀ᶠ a in tests z,
      Sweet (melody s Φ f a) ∧ Tempo s Φ K B f a L := by
  have spin := near_spin hg h ht
  obtain ⟨D, hD, vf⟩ := hf.valid
  obtain ⟨D₁, d₁, V₁, v₁, rap⟩ := hf.rapid spin
  obtain ⟨m, C, rap⟩ := rap 3
  obtain ⟨D₂, d₂, V₂, v₂, lead⟩ := hl _ _ spin
  obtain ⟨p, v, d⟩ := h.patch (inter_mem v₁ v₂)
    (D := (U ∩ D) ∩ (D₁ ∩ D₂)) (by
      rw [slide_zero]
      exact inter_mem (inter_mem hu hD) (inter_mem d₁ d₂))
  refine ⟨_, p.nearTime, _, p.near, fun a ha => ?_⟩
  have fam := p.family ha
  obtain ⟨b, bd⟩ := fam.cb_bound p.compactTime p.sub m
  obtain ⟨sweet, est⟩ := profile_estimate p.center
    (p.profile_continuous ha hg (vf.mono (fun _ h => (d h).1.2))) (p.profile_zero ha hg f)
    (C := C*b) (fun t ht => rap _ ((fam.test (p.sub ht)).mono (fun _ h => (d h).2.1))
      _ (bd t ht) _ (v (p.sub ht)).1) K
  refine ⟨sweet, fun τ ht => ⟨?_, ?_⟩⟩
  · evt [ht, hb]
    exact p.listen ha hg (hb.mono (fun _ h => (d h).1.1)) (p.sub ht) K.pos
  have low := lead τ _ (ht.mono fun h => (v (p.sub h)).2) (speed p.compactTime ht K) _
    (ht.mono fun h => (fam.test (p.sub h)).mono (fun _ h => (d h).2.2)) (p.bound ha K ht)
  have close : Cv (weight (K.val * τ) •
      (reading s Φ K.val a B τ - profile s Φ f a (τ, K.val * τ))) 0 := by
    simp only [reading, sweep_eq, profile]
    simpa only [weight, chirp, Complex.ofReal_mul, mul_assoc] using vanishes low (by norm_num)
  simpa only [add_zero, ← smul_add, sub_add_sub_cancel] using close.add (est τ ht)

/-- Away from zero: vanishing reading by `Fades`; the melody is vanishing anyway. -/
lemma far_tempo (h : OpenAt s t z) (hn : t ≠ 0) (hg : ∀ z, CAt ⊤ Φ z)
    (spin : Spun (sweep s Φ) t (slide s t z))
    {U : Set Z} (hu : U ∈ 𝓝 (slide s t z)) (hb : Ev (Valid U B))
    (hf : Fades K (Freq s Φ K.val B) (fun _ => 0) (slide s t z))
    (f : 𝒲 (Z → ℂ)) :
    ∃ L ∈ 𝓝 t, ∀ᶠ a in tests z,
      Sweet (melody s Φ f a) → Tempo s Φ K B f a L := by
  obtain ⟨D, hD, V, hV, fade⟩ := hf _ _ spin
  obtain ⟨p, v, d⟩ := h.patch (inter_mem hV (compl_singleton_mem_nhds hn)) (inter_mem hu hD)
  refine ⟨_, p.nearTime, _, p.near, fun a ha sweet τ ht => ⟨?_, ?_⟩⟩
  · evt [ht, hb]
    exact p.listen ha hg (hb.mono (fun _ h => (d h).1)) (p.sub ht) K.pos
  have small := fade τ (ht.mono fun h => (v (p.sub h)).1) _
    (ht.mono fun h => ((p.family ha).test (p.sub h)).mono (fun _ h => (d h).2)) (p.bound ha K ht)
  have zero (a) : cPair (fun _ : Z => (0 : ℂ)) a = 0 := by
    simp only [cPair, smul_eq_mul, mul_zero, integral_zero]
    exact wlim_eq tendsto_const_nhds
  simp only [zero, sub_zero] at small
  have big := large_far p.compactTime (fun h => (v (p.sub h)).2 rfl) ht K
  simpa only [reading, sub_zero, ← smul_sub] using
    (negligible (speed p.compactTime ht K) small).sub (sweet.tail big)

/-- At an endpoint compare the full signal to a vanishing reference. -/
lemma at_end (h : OpenAt s t z)
    (spin : Spun (back s Φ) t (slide s t z))
    {Y : ℋ (𝒲 (Z → ℂ))} (hy : Silent s K Φ z Y t)
    (hf : Fades K B Y (slide s t z)) : Silent s K Φ z B t := by
  obtain ⟨S, hS, quiet⟩ := hy
  obtain ⟨D, hD, V, hV, fade⟩ := hf _ _ spin
  obtain ⟨p, v, d⟩ := h.patch hV hD
  have tv := p.sub p.center
  refine ⟨_, inter_mem p.near hS, fun a ha => ?_⟩
  have q := quiet a (ha.mono inter_subset_right)
  have test := ha.mono inter_subset_left
  have diff : K.Negl (signal s Φ K.val a B t - signal s Φ K.val a Y t) := by
    simp only [p.signal_eq test tv]
    refine fade t ?_ _ ?_ (p.bound test K (τ := t) ?_)
    · evt []; exact v tv
    · evt []; exact ((p.family test).test tv).mono d
    · evt []; exact p.center
  simpa only [sub_add_cancel] using diff.add q

lemma silent_zero : Silent s K Φ z (fun _ => 0) t := by
  have h (a k) : signal s Φ k a (fun _ => 0) t = 0 := by
    simp only [signal, tone, band, echo, Function.comp_apply, mul_zero, integral_zero]
    exact wlim_eq tendsto_const_nhds
  exact ⟨_, univ_mem, fun a _ => by simp only [h]; exact Scale.Negl.zero⟩

/-- Shrink test support enough to keep up the tempo on an entire arc. -/
lemma tempo_cover {L : Set ℝ} (hc : IsCompact L)
    (h : ∀ t ∈ L, ∃ V ∈ 𝓝 t, ∀ᶠ a in tests z, Tempo s Φ K B f a V) :
    ∀ᶠ a in tests z, Tempo s Φ K B f a L := by
  refine hc.induction_on ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ τ ht => by
      obtain ⟨_, he⟩ := (show ∀ᶠ _ : Cur in curU, τ ∈ (∅ : Set ℝ) from ht).exists
      exact he.elim
  · exact fun _ _ sub g => g.mono fun _ ga τ ht => ga τ (ht.mono fun h => sub h)
  · exact fun _ _ g f => (g.and f).mono fun _ ga τ ht =>
      (Ev.or_iff.mp ht).elim (ga.1 τ) (ga.2 τ)
  · intro t ht
    obtain ⟨V, hv, g⟩ := h t ht
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hv, g⟩

/-! ## Integrated error

Compare a primitive of the target profile with the signal on a rescaled
interval. We need no integrability of the measured readings themselves.
-/

lemma score {a b k ε : ℝ} {J P S : ℝ → ℂ} (hab : a ≤ b) (hk : 0 < k) (he : 0 ≤ ε)
    (hj : Continuous J)
    (hd : ∀ t ∈ Icc a b, HasDerivAt S (Complex.I * k * P t) t ∧
      ‖weight (k*t) • (P t - J (k*t))‖ ≤ ε) :
    ‖-Complex.I * (S b - S a) - ∫ r in k*a..k*b, J r‖ ≤ ε * Real.pi := by
  let F r := -Complex.I * S (r/k) - ∫ x in k*a..r, J x
  have ht r (hr : r ∈ Icc (k*a) (k*b)) : r/k ∈ Icc a b :=
    ⟨(le_div_iff₀' hk).mpr hr.1, (div_le_iff₀' hk).mpr hr.2⟩
  have df r (hr : r ∈ Icc (k*a) (k*b)) : HasDerivAt F (P (r/k) - J r) r := by
    refine HasDerivAt.sub ?_ (intervalIntegral.integral_hasDerivAt_right
      (hj.intervalIntegrable _ _) (hj.stronglyMeasurableAtFilter _ _) hj.continuousAt)
    have d := ((hd _ (ht r hr)).1.scomp r ((hasDerivAt_id' r).div_const k)).const_mul (-Complex.I)
    have e : -Complex.I * ((1/k) • (Complex.I * k * P (r/k))) = P (r/k) := by
      rw [Complex.real_smul]
      push_cast
      have ne := Complex.ofReal_ne_zero.mpr hk.ne'
      field_simp
      simp
    rwa [e] at d
  have bd r (hr : r ∈ Icc (k*a) (k*b)) :
      ‖P (r/k) - J r‖ ≤ ε * (1 + r^2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    have h := (hd _ (ht r hr)).2
    rw [mul_div_cancel₀ _ hk.ne', norm_smul, Real.norm_eq_abs, weight,
      abs_of_nonneg (sq_nonneg _)] at h
    exact le_trans (mul_le_mul_of_nonneg_right
      (by linarith only [sq_abs r, abs_nonneg r]) (norm_nonneg _)) h
  have comp := compare (mul_le_mul_of_nonneg_left hab hk.le) df
    (fun r => (Real.hasDerivAt_arctan' r).const_mul ε) bd
  rw [show -Complex.I * (S b - S a) - (∫ r in k*a..k*b, J r) = F (k*b) - F (k*a) by
    simp only [F, mul_div_cancel_left₀ _ hk.ne', intervalIntegral.integral_same]
    ring]
  refine comp.trans ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ he
  linarith only [Real.arctan_lt_pi_div_two (k*b), Real.neg_pi_div_two_lt_arctan (k*a)]

lemma finish_song {l r : ℝ} (hl : l < 0) (hr : 0 < r)
    (hj : Sweet (melody s Φ f a))
    (ht : Tempo s Φ K B f a (Icc l r))
    (hs : K.Negl (signal s Φ K.val a B l))
    (he : K.Negl (signal s Φ K.val a B r)) :
    (∫ x, melody s Φ f a x) = 0 := by
  let J := melody s Φ f a
  let S : ℋ (ℝ → ℂ) := signal s Φ K.val a B
  let P : ℋ (ℝ → ℂ) := reading s Φ K.val a B
  -- `Blank` doesn't require integrability; in applications the profile decays rapidly.
  by_cases hi : Integrable J
  swap
  · exact integral_undef hi
  have cint : Cv (∫ x in K.val*l..K.val*r, J x) (∫ x, J x) :=
    (intervalIntegral_tendsto_integral hi
      (tendsto_id.atTop_mul_const_of_neg hl) (tendsto_id.atTop_mul_const hr)).comp (high K)
  have cend : Cv (S r - S l) 0 := vanishes ((he.sub hs) (-1)) (by norm_num)
  have c : Cv ‖-Complex.I * (S r - S l) - ∫ x in K.val*l..K.val*r, J x‖ ‖∫ x, J x‖ := by
    simpa using ((cend.const_mul (-Complex.I)).sub cint).norm
  apply norm_le_zero_iff.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : Ev (∀ t ∈ Icc l r, HasDerivAt S (Complex.I * K.val * P t) t ∧
      ‖weight (K.val*t) • (P t - J (K.val*t))‖ ≤ ε / Real.pi) := by
    refine Ev.forall_iff.mpr fun τ => Ev.imp_iff.mpr fun hw => ?_
    have tr := ht τ hw
    exact tr.deriv.and (tr.error.norm.eventually (ge_mem_nhds (by simpa using div_pos hε Real.pi_pos)))
  rw [zero_add]
  refine c.mem_closed (s := Iic ε) isClosed_Iic ?_
  evt [hd]
  have e := score (hl.trans hr).le K.pos (by positivity) hj.continuous hd
  rw [div_mul_cancel₀ _ Real.pi_ne_zero] at e
  exact e

/-! ## Assemble along an itinerary -/

lemma lift_vertical (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (z : Z) (i : Fin 3) :
    pd (.inr i) (lift φ) z = 0 := by
  have d := ((hg.differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  rw [pd, show lift φ = φ ∘ Prod.fst from rfl, d.fderiv]
  simp

lemma both_spin (h : OpenAt s t z) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (ht : Tilted (lift φ ∘ slide s (-t)) (slide s t z)) :
    Spun (back s (lift φ)) t (slide s t z) ∧ Spun (sweep s (lift φ)) t (slide s t z) := by
  have r := lift_reg hg
  have loc := flip_reg.continuousAt.eventually h.rev.local
  obtain ⟨i, hi⟩ := ht
  have ne : pd (.inr i) (fun w => back s (lift φ) (t, w)) (slide s t z) ≠ 0 := by
    unfold back
    rw [pd_neg]
    exact neg_ne_zero.mpr hi
  refine ⟨⟨loc.mono (fun _ h => back_reg r h), i, ne⟩,
    loc.mono (fun _ h => (back_reg r h).add ((r _).comp _ contDiffAt_snd)), i, ?_⟩
  unfold sweep
  have db := h.rev.smooth_slice.thenPost (r _)
  rw [pd_add, lift_vertical hg, add_zero]
  · exact ne
  · exact db.neg.differentiableAt (by simp)
  · exact (r _).differentiableAt (by simp)

lemma finale {l r : ℝ} (hs : 0 ∈ uIoo l r)
    (hj : ∀ᶠ a in tests z, Sweet (melody s Φ f a))
    (ht : ∀ᶠ a in tests z, Tempo s Φ K B f a (uIcc l r))
    (hl : Silent s K Φ z B l) (hr : Silent s K Φ z B r) :
    Blank f (Dr s Φ) z := by
  change (∀ᶠ a in tests z, K.Negl (signal s Φ K.val a B l)) at hl
  change (∀ᶠ a in tests z, K.Negl (signal s Φ K.val a B r)) at hr
  change ∀ᶠ a in tests z, (∫ x, melody s Φ f a x) = 0
  filter_upwards [hj, ht, hl, hr] with a hj ht hl hr
  rw [uIoo_eq_union] at hs
  rcases hs with h | h
  · rw [uIcc_of_le (h.1.trans h.2).le] at ht
    exact finish_song h.1 h.2 hj ht hl hr
  · rw [uIcc_of_ge (h.1.trans h.2).le] at ht
    exact finish_song h.1 h.2 hj ht hr hl

variable {r : Trip} {m : Mode} {R T : ℝ} {u : Dark} {δ : ℋ ℝ} {v : ℋ (Cube Dark)}

lemma passage (hs : StageOK s R m u) (hi : r.Itinerary s s.clear R m T)
    (hspan : 0 ∈ uIoo (r.T - r.time) (T - r.time))
    (ht : T ∈ r.times m T)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : Tilted (Dr s (lift φ)) r.z)
    (ho : Oblique φ r.z)
    (hp : Play s r m T (lift φ) K δ v B f)
    (he : m = .forward → Silent s K (lift φ) r.z (mixedPhase δ v) (T - r.time)) :
    Blank f (Dr s (lift φ)) r.z := by
  let arc := uIcc (r.T - r.time) (T - r.time)
  -- Parametrize the listening arc by offset time.
  have hz : 0 ∈ arc := uIoo_subset_uIcc_self hspan
  have shift {t} (h : t ∈ arc) : r.time + t ∈ uIcc r.T T := by
    simpa only [mem_uIcc, sub_le_iff_le_add', le_sub_iff_add_le', arc] using h
  have os : OrdConnected (r.times m T) := by
    cases m
    · exact ordConnected_Iic
    · exact ordConnected_Icc
  have frame {t} (h : t ∈ arc) : r.time + t ∈ r.times m T :=
    os.uIcc_subset hi.lobby_mem ht (shift h)
  have away {t} (h : t ∈ arc) : OpenAt s t r.z := by
    simpa only [inter_self] using hi.can (frame h)
  -- Tilt at every noncentral time, by nonconjugacy.
  have band {t} (h : t ∈ arc) : Band s R m (slide s t r.z) :=
    (hi.listen _ (frame h)).band
  have bz := band hz
  rw [slide_zero] at bz
  have spin {t} (h : t ∈ arc) (n : t ≠ 0) := by
    have ne : r.z.time ≠ (slide s t r.z).time := by simp [n]
    have rank := hs.nonconj _ _ bz (band h) (away h).joins ne
    rw [time_slide] at rank
    exact both_spin (away h) hg (tilt (away h) (hg.differentiable (by simp) _) ho rank)
  have valid {t} (h : t ∈ arc) : ∃ U ∈ 𝓝 (slide s t r.z), Ev (Valid U B) := by
    obtain ⟨U, ou, xu, f⟩ := get_patch (hp.valid _ (shift h))
    exact ⟨U, ou.mem_nhds xu, f⟩
  -- Use the different listening regimes.
  obtain ⟨U, xu, hb⟩ := valid hz
  rw [slide_zero] at xu
  obtain ⟨L, hL, near⟩ := near_tempo (away hz) (lift_reg hg) hc xu hb hp.bright hp.near
  have eq (t) : slide s (t - r.time) r.z = r.listen s t := by
    simp [slide, Trip.listen, Trip.time]
  refine finale (K := K) (B := B) hspan (near.mono fun _ h => h.1) (tempo_cover isCompact_uIcc ?_) ?_ ?_
  · intro t h
    by_cases n : t = 0
    · subst t
      exact ⟨L, hL, near.mono fun _ h => h.2⟩
    obtain ⟨U, xu, hb⟩ := valid h
    obtain ⟨V, hV, far⟩ := far_tempo (away h) n (lift_reg hg) (spin h n).2 xu hb
      (hp.far _ (shift h)) f
    exact ⟨V, hV, (far.and near).mono fun _ h => h.1 h.2.1⟩
  · have l : r.T - r.time ∈ arc := left_mem_uIcc
    have n := (ne_of_mem_of_not_mem hspan left_notMem_uIoo).symm
    apply at_end (away l) (spin l n).1 silent_zero
    rw [eq]
    exact hp.end₁
  · have l : T - r.time ∈ arc := right_mem_uIcc
    have n := (ne_of_mem_of_not_mem hspan right_notMem_uIoo).symm
    have b := (spin l n).1
    cases m
    · apply at_end (away l) b (he rfl)
      rw [eq]
      exact hp.end₃ rfl
    · apply at_end (away l) b silent_zero
      rw [eq]
      exact hp.end₂ rfl

end Scanner
open Scanner

-- end internal

@[expose] public section

/-- Listen to the beat on a sufficiently long arc. The
resonant test identity. -/
theorem scanner {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ} {u : Dark} {m : Mode}
    (hs : StageOK s R m u)
    {r : Trip} (hr : r.Valid s R m) {F : ℝ} (he : m = .adjoint → r.Far s F)
    {K : Scale} {δ : ℋ ℝ} {v : ℋ (Cube Dark)}
    (ht : m = .forward → TailOK s K δ v r.z)
    {φ : ScalF} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφ : Tilted (Dr s (fun z => φ z.1)) r.z)
    (hsp : ∀ c : ℝ, X.tail (grad4 φ r.z.1) ≠ c • r.z.2)
    (d : ℝ) :
    ∃ T', (m = .forward → T' < d) ∧ (m = .adjoint → T' = F) ∧
    ∀ (B : ℋ (𝒲 (Z → ℂ))) (f : 𝒲 (Z → ℂ)),
      Play s r m T' (fun z => φ z.1) K δ v B f →
      Blank f (Dr s (fun z => φ z.1)) r.z := /-impl-/ by
  cases m
  · have p : r.time < r.T := hr.pass.1
    have sky : ForwardSky s R r.z := ⟨r.T, hr.pass, hr.inlet rfl⟩
    have e := early hs sky hg hsp (ht rfl)
    obtain ⟨b, hb, h0, hd⟩ := (e.and ((eventually_lt_atBot 0).and
      (eventually_lt_atBot (d - r.time)))).exists
    refine ⟨b + r.time, fun _ => lt_sub_iff_add_lt.mp hd, by simp, fun B f hp => ?_⟩
    exact passage hs (hr.clear_itinerary hs.good hs.lobby (by simp))
      (mem_uIoo_of_gt (by simpa) (sub_pos.mpr p))
      (show b + r.time ≤ r.T from ((add_lt_of_neg_left _ h0).trans p).le)
      hg hφ hsp hp (fun _ => by simpa)
  · have it := hr.clear_itinerary hs.good hs.lobby he
    exact ⟨F, by simp, fun _ => rfl, fun B f hp =>
      passage hs it (mem_uIoo_of_lt (sub_neg.mpr hr.pass.1) (sub_pos.mpr (he rfl).1))
        (it.far_mem rfl) hg hφ hsp hp (by simp)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
