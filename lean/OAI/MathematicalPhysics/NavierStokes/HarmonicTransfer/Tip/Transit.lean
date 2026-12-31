module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Route
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Command
import OAI.Analysis.Harmonic.SolidHarmonic.EvalBounds
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.OpenImage
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Following the imposed chart

Path geometry along the placed command of the Tip program.
Use the direct chart for a solution near the side anchor. Use its
inverse for ambient stability: build the SAM geometric chart route,
including the cumulative endpoint costs.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Metric
open scoped Matrix Matrix.Norms.Elementwise FastCol FastMatrix

/-- Side transit through the nominal command. -/
public class HasLayover [Scale] [Params] [Cmd] : Prop where
  canLayover : Return.CanLayover BufferedCylinder.tEnd Slot.flip (fun t => VJet.ceval (Cmd.wave 0 t))

namespace SlotAssembly

/-!
## Transit on the side

During each traversal the imposed chart at normalized time sends
a point near the side anchor to the same radius in sharp norm.
At endpoints it's the identity there. So on this region we have
a path through the whole stage, simply by using each traversal's
chart (without composition).
-/

section
variable [Scale] [Params]

/-- The incident velocity in slot units, for the given trim. -/
public abbrev incident [Cmd] (u : Ctrl) (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  VJet.ceval (Cmd.wave u t)

def forward [Layout] [Calendar] [Routes] (u : Ctrl) (i : Hyper ℕ) (t : 𝓡) :=
  (row u i).p (phase i t)

end

section

wvariable DatesOK RoutesOK

variable {u : Ctrl} (hu : u.Good) {i : Hyper ℕ} (hi : i < dates.n)
include hu hi

theorem pose (t) : Pose (rate i) (forward u i t) :=
  (suits hi hu).pose _

theorem right : forward u i (dates.t (i + 1)) = id := by
  rw [forward, phase_right hi]
  exact (suits hi hu).start le_rfl

theorem exterior_left {x} (hx : 1 < ‖x‖) : forward u i (dates.t i) x = x := by
  rw [forward, phase_left]
  exact (suits hi hu).support x hx

wvariable Routed FarApart
variable [HarmCol]

public theorem incident_pulse {t} (ht : t ∈ thicken Slot.tiny (dates.seg i)) :
    incident u t = d⁻¹ • VJet.ceval ((row u i).cmd (phase i t)) := by
  funext x
  rw [incident, wave_near hu hi ht, pulse, VJet.ceval_smul]
  rfl

theorem forward_deriv {t} (ht : t ∈ thicken Slot.tiny (dates.seg i)) {x}
    (hx : ‖forward u i t x‖ ≤ PrescribedStep.cabin) :
    HasDerivAt (fun s => forward u i s x) (incident u t (forward u i t x)) t := by
  rw [incident_pulse hu hi ht]
  have hp : HasDerivAt (phase i) d⁻¹ t := by
    rw [funext (phase_affine hi)]
    simpa using (((hasDerivAt_id' t).const_mul d⁻¹).const_add (phase i 0))
  exact ((suits hi hu).wave _ x hx).scomp _ hp

end

section

open TwoRegionControl TwoRegionControl.Assembly

variable [Scale] [Params] [FarApart]

theorem side_width : ‖rSide‖ ≤ PrescribedStep.cabin := by trop []

theorem side {x : AsymptoticVector3} (hx : ‖x‖ < 1) :
    1 < ‖pSide + x‖ ∧ ‖pSide + x‖ ≤ PrescribedStep.cabin :=
  side_norm hx ▸ ⟨norm_rSide, side_width⟩

wvariable DatesOK RoutesOK

def transferPath (u : Ctrl) (t : 𝓡) (x : AsymptoticVector3) :=
  forward u (dates.idx t) t (pSide + x)

variable {u : Ctrl} (hu : u.Good)
include hu

theorem path_seam {j : Hyper ℕ} (hj : j + 1 < dates.n) {x : AsymptoticVector3} (hx : ‖x‖ < 1) :
    forward u j (dates.t (j + 1)) (pSide + x) =
    forward u (j + 1) (dates.t (j + 1)) (pSide + x) := by
  rw [right hu (Hyper.hsucc_le_iff.mp hj.le), exterior_left hu hj (side hx).1]
  rfl

theorem path_seg {i} (hi : i < dates.n) {t} (ht : t ∈ dates.seg i)
    {x : AsymptoticVector3} (hx : ‖x‖ < 1) :
    transferPath u t x = forward u i t (pSide + x) :=
  dates.glue_eq (f := fun i t => forward u i t (pSide + x)) (fun _ hj => path_seam hu hj hx) hi ht

theorem path_ni :
    NearlyInternalOn (Function.uncurry (transferPath u)) (dates.span ×ˢ ball 0 1) := by
  apply dates.niOn_idx (f := fun i p => forward u i p.1
    (pSide + p.2)) NearlyInternalOn.id.fst (fun _ h => h.1)
  · exact (tracks hu).app NearlyInternalOn.id.fst
      (ni_phase NearlyInternalOn.id.fst NearlyInternalOn.id.snd.fst (fun _ h => h.1))
      ((NearlyInternalOn.const pSide).add NearlyInternalOn.id.snd.snd) (fun _ h => h.1)
  · rintro j hj ⟨t, x⟩ hp e
    change t = _ at e
    subst t
    exact path_seam hu hj (by simpa using hp.2)

theorem path_far (t) {x : AsymptoticVector3} (hx : ‖x‖ < 1) :
    ‖transferPath u t x‖ = ‖rSide‖ := by
  rw [transferPath,
    (pose hu (dates.idx_lt t) t).outer_norm (side hx).1, side_norm hx]

theorem path_jet (t) {x : AsymptoticVector3} (hx : ‖x‖ < 1) :
    JetBound (closedBall 0 (e 175)⁻¹) (transferPath u t) x (e 175) := by
  have h : ‖pSide + x‖ ≤ e 175 := by trop [side_norm hx]
  exact JetBound.comp_affine pSide (.id 𝓡 _)
    ((pose hu (dates.idx_lt t) t).outer_jet h (Real.exp_le_exp.mpr (by separate)))
    (mapsTo_id _)

wvariable Routed
variable [HarmCol]

theorem path_traj {x : AsymptoticVector3} (hx : ‖x‖ < 1) :
    CTraj (incident u) (fun t => transferPath u t x) dates.span where
  ni := (path_ni hu).holdRight (by simpa using hx)
  deriv t ht := by
    apply dates.hasDerivWithinAt subset_rfl ht
    intro i hi hs
    have g := path_seg hu hi hs hx
    have hf := forward_deriv hu hi (t := t) (x := pSide + x)
      ⟨t, hs, by simpa using fits.pos⟩ (by rw [← g, path_far hu _ hx]; exact side_width)
    rw [← g] at hf
    exact hf.hasDerivWithinAt.congr (fun _ h => path_seg hu hi h.2 hx) g

theorem layover : Return.CanLayover BufferedCylinder.tEnd Slot.flip (incident u) := by
  rw [← DatesOK.start, ← DatesOK.stop]
  exact ⟨_, {
    start := by
      intro x hx
      refine (path_seg hu dates.pos (dates.left_mem dates.pos) hx).trans ?_
      exact exterior_left hu dates.pos (side hx).1
    ni := path_ni hu
    reg := by
      intro t _
      have p := pose hu (dates.idx_lt t) t
      exact p.reg.after ((RegularOn.const _).add .id)
    jet t _ _ hx := path_jet hu t hx
    det t _ x _ := by
      unfold transferPath
      rw [jacobianWithin_comp_add_left]
      exact (pose hu (dates.idx_lt t) t).det _
    loc _ _ _ hx := (path_far hu _ hx).le
    traj _ hx := path_traj hu hx
    stop := by
      intro x hx
      have hi := dates.last_lt
      unfold Timeline.stop
      rw [← dates.last_add, path_seg hu hi (dates.right_mem hi) hx, right hu hi]
      rfl
    far _ _ _ hx := path_far hu _ hx
  }⟩
end

public theorem hasLayover [HarmCol] [CtrlAPI] :
    WStep (DatesOK RoutesOK Routed FarApart) (: HasLayover) := by
  filter_upwards with p
  intros
  exact ⟨layover CtrlAPI.box.zero⟩

/-!
## The moving frame for in-step stability

Use the inverse of the imposed chart as coordinates. On the SAM
workspace these preserve sharp-norm radius above 1. Spatial derivatives
are controlled by the coarse program estimates. Here we don't need
to recover full jet bounds through the inverse, just differentiate
the adjugate formula.
-/

open HyperfiniteJoining

section

variable [Scale] [Params]

/-- Coarse cost within one step. -/
public abbrev fee := de (1 / 100)

end

section

theorem radii [Params] [FarApart] : 1 < outskirts ∧ outskirts < PrescribedStep.cabin :=
  ⟨Real.one_lt_exp_iff.mpr (by separate), Real.exp_lt_exp.mpr (by separate)⟩

wvariable DatesOK RoutesOK

public def back (u : Ctrl) (i : Hyper ℕ) (t : 𝓡) := Function.invFun (forward u i t)

variable {u : Ctrl} (hu : u.Good) {i : Hyper ℕ} (hi : i < dates.n)
include hu hi

theorem bijective (t) : Function.Bijective (forward u i t) :=
  (pose hu hi t).bijective

theorem leftInv (t) : Function.LeftInverse (back u i t) (forward u i t) :=
  Function.leftInverse_invFun (bijective hu hi t).injective

theorem rightInv (t) (x) : forward u i t (back u i t x) = x :=
  Function.rightInverse_invFun (bijective hu hi t).surjective x

theorem back_regular : Regular (Function.uncurry (back u i)) := by
  have h : RegularOn (Function.uncurry (forward u i)) (univ ×ˢ univ) :=
    (suits hi hu).reg.after (((regular_phase i).after RegularOn.id.fst).prod RegularOn.id.snd)
  simpa only [univ_prod_univ] using! h.invFun_fiber OpenRep.univ (fun t _ => bijective hu hi t)
    (by
      intro t _ y
      have g := pose hu hi t
      exact bijective_fderiv_of_det (by rw [g.det]; exact one_ne_zero))

theorem reg_slice (t) (x) : RegularAt (back u i t) x :=
  (back_regular hu hi).atPoint.holdLeft

def A (u : Ctrl) (i : Hyper ℕ) (t : 𝓡) (x : AsymptoticVector3) :=
  (jacobianWithin univ (forward u i t) x).adjugate

theorem jac_formula (t) :
    jacobianWithin univ (back u i t) = A u i t ∘ back u i t := by
  have p := pose hu hi t
  funext x
  rw [Function.comp_apply, A, ← inv_of_det_one (p.det _)]
  symm
  apply Matrix.inv_eq_right_inv
  rw [← jacobianWithin_comp p.reg.atPoint.diff (reg_slice hu hi t x).diff,
    show forward u i t ∘ back u i t = id from funext (rightInv hu hi t), jacobianWithin_id]

theorem det (t) (x) : (jacobianWithin univ (back u i t) x).det = 1 := by
  have p := pose hu hi t
  rw [jac_formula hu hi, Function.comp_apply, A, Matrix.det_adjugate, p.det, one_pow]

theorem back_left {x} (hx : 1 < ‖x‖) : back u i (dates.t i) x = x := by
  have h := leftInv hu hi (dates.t i) x
  rwa [exterior_left hu hi hx] at h

theorem back_right (x) : back u i (dates.t (i + 1)) x = x := by
  have h := leftInv hu hi (dates.t (i + 1)) x
  rw [right hu hi] at h
  exact h

theorem back_radial (t) (x) :
    max 1 ‖back u i t x‖ = max 1 ‖x‖ := by
  rw [← (pose hu hi t).radial, rightInv hu hi]

wvariable FarApart

theorem within (t) (x) :
    forward u i t x ∈ outskirtsBall ↔ x ∈ outskirtsBall := by
  have e := (pose hu hi t).radial x
  simp only [outskirtsBall, mem_closedBall_zero_iff]
  constructor <;> intro g <;> trop [e, g, radii.1]

theorem bijOn (t) : BijOn (forward u i t) outskirtsBall outskirtsBall := by
  have e : (forward u i t) ⁻¹' outskirtsBall = outskirtsBall :=
    Set.ext (within hu hi t)
  nth_rw 1 [← e]
  exact (bijective hu hi t).bijOn_preimage

theorem jet_A (t) {x} (hx : x ∈ outskirtsBall) :
    JetBound (closedBall 0 (te 1)⁻¹) (A u i t) (back u i t x) (te 4) := by
  have m := (within hu hi t (back u i t x)).mp (by rwa [rightInv hu hi])
  have g := (mem_closedBall_zero_iff.mp m).trans
    (show outskirts ≤ te 1 from Real.exp_le_exp.mpr (by separate))
  have j := (pose hu hi t).outer_jet g le_rfl
  refine (j.cjac (inv_pos.mpr (Real.exp_pos _)) subset_rfl).adjugate.mono ?_
  trop []

theorem jac (t) {x} (hx : x ∈ outskirtsBall) :
    ‖jacobianWithin univ (back u i t) x‖ ≤ te 4 := by
  rw [jac_formula hu hi]
  exact (jet_A hu hi t hx).norm

theorem paid (t) {x} (hx : x ∈ outskirtsBall) :
    ‖jacobianWithin univ (back u i t) x‖ ≤ fee :=
  (jac hu hi t hx).trans (Real.exp_le_exp.mpr (by separate))

theorem hess (t) {x} (hx : x ∈ outskirtsBall) (v) :
    ‖dirDerivWithin univ v (jacobianWithin univ (back u i t)) x‖ ≤ fee * ‖v‖ := by
  have j := jet_A hu hi t hx
  rw [jac_formula hu hi]
  unfold Function.comp
  rw [j.reg.cdr.dirDerivWithin_after (reg_slice hu hi t x).cdr, ← jacobianWithin_mulVec]
  refine (j.dirDerivWithin_ball (inv_pos.mpr (Real.exp_pos _)) _).norm.trans ?_
  trop [norm_mulVec_le (jacobianWithin univ (back u i t) x) v, jac hu hi t hx]

wvariable Routed
variable [HarmCol]

theorem chart {w : 𝓡}
    (h : ∀ x ∈ outskirtsBall, cmag (jacobianWithin univ (back u i (dates.t i)) x) ≤ w / 100) :
    HyperfiniteJoining.Chart (dates.t i) (dates.t (i + 1)) (incident u) (back u i) 1 fee w where
  lyap := Lyap.from_inv isOpen_thicken
    (IsUltrametricDist.isOpen_closedBall _ (Real.exp_pos _).ne')
    ((back_regular hu hi).mono (subset_univ _))
    (fun _ _ _ _ => (VJet.regular_ceval_at_jetNorm _).atPoint)
    (fun t _ => ⟨bijOn hu hi t, fun _ _ => leftInv hu hi t _⟩)
    (fun t ht _ hx => forward_deriv hu hi ht
      ((mem_closedBall_zero_iff.mp ((within hu hi t _).mpr hx)).trans radii.2.le))
  radial t _ x _ := back_radial hu hi t x
  det t _ x _ := det hu hi t x
  jac t _ _ hx := paid hu hi t hx
  hess t _ _ hx := hess hu hi t hx
  cost := h
  stop _ _ := back_right hu hi _

end

/-!
## Budgeting the chart endpoint costs

During each stretch we have geometric weights for cumulative endpoint
costs. Through the trim we can use a coarse cost at each step (only
standard finitely many). Put these on a single scale and turn back
to increasing slot time.
-/

section
variable [Scale] [Params]

/-- Required cost if the coarse bound holds. This condition simplifies
assembly: we can budget a fixed rate through trim using just the coarse
bound, then specialize to actual steps. -/
def bill (a : PrescribedStep) (r : 𝓡) : Prop :=
  ∀ x : AsymptoticVector3,
    ‖jacobianWithin univ (Function.invFun (a.p 1)) x‖ ≤ fee →
    cmag (jacobianWithin univ (Function.invFun (a.p 1)) x) ≤ r / 100

/-- Paying rates in solving order. -/
def Budget (n : Hyper ℕ) (a : Hyper ℕ → PrescribedStep) (C : ℝ) : Prop :=
  ∃ w : Hyper ℕ → 𝓡, w 0 = 1 ∧ NearlyInternalOn w (Iic n) ∧
    (∀ i, i ≤ n → 1 ≤ w i ∧ ‖w i‖ ≤ C) ∧
    ∀ i, i < n → bill (a i) (w (i + 1) / w i)

theorem append_budget {m n} {a b} {C D}
    (ha : Budget m a C) (hb : Budget n b D) :
    Budget (m + n) (append m a b) (C * D) := by
  obtain ⟨u, hu, nu, su, cu⟩ := ha
  obtain ⟨v, hv, nv, sv, cv⟩ := hb
  let w i := u (min i m) * v (i - m)
  have lo {i} (hi : i ≤ m) : w i = u i := by
    unfold w
    rw [min_eq_left hi, tsub_eq_zero_of_le hi, hv, mul_one]
  refine ⟨w, (lo (Hyper.zero_le_nat _)).trans hu, ?_, ?_, ?_⟩
  · exact (nu.comp (show NearlyInternalOn (fun i => min i m) _ from by ni_hyper)
      (fun i _ => min_le_right i m)).mul
      (nv.comp (show NearlyInternalOn (fun i => i - m) _ from by ni_hyper)
        (fun _ hi => mem_Iic.mpr (tsub_le_iff_left.mpr hi)))
  · intro i hi
    have s := su (min i m) (min_le_right _ _)
    have t := sv _ (tsub_le_iff_left.mpr hi)
    unfold w
    rw [norm_mul]
    exact ⟨one_le_mul_of_one_le_of_one_le s.1 t.1,
      mul_le_mul s.2 t.2 (norm_nonneg _) ((norm_nonneg _).trans s.2)⟩
  · intro i hi
    rcases lt_or_ge i m with h | h
    · rw [append, ite_eq_left h, lo h.le, lo (Hyper.hsucc_le h)]
      exact cu i h
    · have ne : u m ≠ 0 := (lt_of_lt_of_le zero_lt_one (su m le_rfl).1).ne'
      unfold w
      rw [append, ite_eq_right h.not_gt, min_eq_right h, min_eq_right (h.trans (Hyper.le_hsucc i)),
        mul_div_mul_left _ _ ne, ← tsub_add_eq_add_tsub h]
      exact cv _ (tail_lt hi h.not_gt)

theorem stretch_budget {g : Seg} {a} (h : g.Good) (p : g.Plays a) :
    Budget g.n a (de 10000) := by
  refine ⟨_, h.weight_zero, h.ni_weight.mono (subset_univ _), ?_, ?_⟩
  · intro i hi
    refine ⟨?_, h.weight_max hi⟩
    rcases (Hyper.zero_le_nat i).eq_or_lt with e | pos
    · rw [← e, h.weight_zero]
    · exact (show 1 ≤ 100 * g.weight 0 by rw [h.weight_zero]; norm_num).trans
        (h.weight_geo pos hi)
  · intro i hi x _
    have t := h.maps (i := i) (j := i + 1) (Hyper.le_hsucc i) (Hyper.hsucc_le hi)
    rw [p.endpoint hi, Function.invFun_eq_of_injective_of_rightInverse t.left.injective t.right]
    exact (h.step hi).cost_back x

theorem trim_budget [FarApart] (a : Hyper ℕ → PrescribedStep) (k : ℕ) :
    Budget (Hyper.std k) a (de k) := by
  let b (i : Fin (k + 1)) := ds 1 ^ i.val
  let w := expand b
  have e (i : ℕ) (hi : i ≤ k) : w (Hyper.std i) = ds 1 ^ i :=
    expand_std b ⟨i, by omega⟩
  have nb : 1 < ‖ds 1‖ := by rw [ds, norm_cpowN, Real.one_lt_exp_iff]; separate
  have base : 1 ≤ ds 1 := (col_lt (cpowN_pos _).le (norm_one.trans_lt nb)).le
  refine ⟨w, (e 0 (by omega)).trans (pow_zero _), ?_, ?_, ?_⟩
  · let := Model.discrete (Fin (k + 1))
    exact (ni_discrete .mv b).after (ni_stdIndex.mono
      (fun _ hi => hi.trans_lt (Hyper.std_nat_strictMono (Nat.lt_succ_self _))))
  · intro i hi
    obtain ⟨j, rfl⟩ := Hyper.std_of_le_std hi
    have jk := Hyper.std_nat_strictMono.le_iff_le.mp hi
    rw [e _ jk, norm_pow]
    refine ⟨one_le_pow₀ base, (pow_le_pow_right₀ nb.le jk).trans ?_⟩
    rw [ds, norm_cpowN, ← Real.exp_nat_mul, de, mul_one, mul_comm]
  · intro i hi x hx
    obtain ⟨j, rfl⟩ := Hyper.std_of_le_std hi.le
    have jk := Hyper.std_nat_strictMono.lt_iff_lt.mp hi
    rw [show Hyper.std j + 1 = Hyper.std (j + 1) from rfl,
      e _ jk, e _ jk.le, pow_succ,
      mul_div_cancel_left₀ _ (pow_ne_zero j (cpowN_pos _).ne')]
    refine (col_lt (div_nonneg (cpowN_pos _).le (by norm_num)) ?_).le
    rw [norm_div, norm_ofNat_col, div_one, norm_cpowN, norm_cmag]
    exact hx.trans_lt (Real.exp_lt_exp.mpr (by separate))

/-- Rates after placing the steps (ratios reversed). -/
def Funded (n : Hyper ℕ) (a : Hyper ℕ → PrescribedStep) : Prop :=
  ∃ w : Hyper ℕ → 𝓡, NearlyInternalOn w (Iic n) ∧
    (∀ i, i ≤ n → 1 ≤ w i ∧ ‖w i‖ ≤ gear) ∧
    ∀ i, i < n → bill (a i) (w i / w (i + 1))

theorem funded_reverse {n} {a} {C} (h : Budget n a C) (c : C ≤ gear) :
    Funded n (reverse n a) := by
  obtain ⟨u, _, nu, s, b⟩ := h
  refine ⟨fun i => u (n - i), nu.comp (by ni_hyper) (fun _ _ => mem_Iic.mpr tsub_le_self),
    fun i _ => ⟨(s _ tsub_le_self).1, (s _ tsub_le_self).2.trans c⟩, ?_⟩
  intro i hi
  beta_reduce
  rw [rev_succ hi]
  exact b _ (rev_lt hi)

end

section
wvariable LayoutOK DatesOK RoutesOK FarApart

theorem funded (u : Ctrl) : Funded dates.n (row u) := by
  rw [DatesOK.n]
  refine funded_reverse (append_budget
    (stretch_budget LayoutOK.good.horizontal.toGood RoutesOK.horizontal)
    (append_budget (trim_budget _ numTiers)
      (stretch_budget LayoutOK.good.vertical.toGood RoutesOK.vertical))) ?_
  unfold de gear numTiers
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  separate

wvariable Routed
variable [HarmCol]

public theorem route {u : Ctrl} (hu : u.Good) :
    ∃ w, HyperfiniteJoining.Route dates (incident u) (back u) w 1 fee := by
  obtain ⟨w, n, s, b⟩ := funded u
  have c {i} (hi : i < dates.n) := chart hu hi (w := w i / w (i + 1)) (by
    intro x hx
    have p := paid hu hi (dates.t i) hx
    rw [back, forward, phase_left] at p ⊢
    exact b _ hi x p)
  exact ⟨w, {
    fits := fits
    small := by rw [DatesOK.n]; exact count_small
    lower := le_rfl
    upper := Real.one_le_exp_iff.mpr (by separate)
    cost_lower := Real.one_le_exp_iff.mpr (by separate)
    cost_upper := Real.exp_le_exp.mpr (by separate)
    ni := n
    weight := s
    step i h := by
      have hi : i < dates.n := Hyper.hsucc_le_iff.mp h.le
      exact ⟨c hi, fun _ _ hx => back_left hu hi hx⟩
    last i h := c (Hyper.hsucc_le_iff.mp h.le)
  }⟩

end

end SlotAssembly

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
