module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Dilation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Jacobi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalREmitter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tip.Windows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# Emission, crushing, profile

Contents:
* Derivative growth for the full ray phase along the model orbit
* Shadowing the marked orbit, with C¹ dependence on amplitude
* Forward growth bound on phase variations of emitters
* Profile computation (abstract)
* Affine speed and Kretschmann on emitters
* Flights to the tip in affine parametrization
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tip

set_option autoImplicit false
open scoped Accelerate

@[expose] public section

/-!
## Derivative growth for the full ray phase along the model orbit

From the bound in directions, by triangular structure (remaining
radial mode neutral for the return with momentum normalized).
-/

section

open Set Filter Topology

open Ray hiding tick

/-! ### Radial fibers -/

/-- If a map is constant along one radial fiber its derivative there
factors through the derivative of the direction map. -/
private theorem factor {F : State → State} {y : State} (hy : 0 < freq y)
    (hF : DifferentiableAt ℝ F y) (he : ∀ r > 0, F (dil r y) = F y) :
    ∃ S : State →L[ℝ] State, fderiv ℝ F y = S ∘L fderiv ℝ dir y := by
  let G (q : ℝ × State) := F (dil q.1 q.2)
  let L := fderiv ℝ G (freq y, dir y)
  have hL : HasFDerivAt G L (freq y, dir y) := by
    apply DifferentiableAt.hasFDerivAt
    refine DifferentiableAt.comp (f := Function.uncurry dil) _ ?_
      ((dil_reg _ _).differentiableAt (by decide))
    rw [Function.uncurry, dil_dir]
    exact hF
  have erad : L ∘L ContinuousLinearMap.inl ℝ ℝ State = 0 := by
    have hi : HasFDerivAt (fun a => (a, dir y))
        (ContinuousLinearMap.inl ℝ ℝ State) (freq y) :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const ..)
    apply (hL.comp (freq y) hi).unique
    apply (hasFDerivAt_const (F y) (freq y)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with a ha
    change F (dil a (dir y)) = F y
    rw [dir, ← dil_mul, he _ (mul_pos ha (inv_pos.mpr hy))]
  have hyn := freq_pos.mp hy
  have hu := ((freq_reg hyn).differentiableAt (by decide)).hasFDerivAt.prodMk
    (((dir_reg hyn).differentiableAt (by decide)).hasFDerivAt)
  have hi := hL.comp y hu
  rw [show G ∘ (fun z => (freq z, dir z)) = F by funext z; exact congrArg F (dil_dir z)] at hi
  refine ⟨L ∘L ContinuousLinearMap.inr .., ?_⟩
  rw [hi.fderiv]
  apply DFunLike.ext; intro v
  let a := fderiv ℝ freq y v
  let b := fderiv ℝ dir y v
  change L (a, b) = L (0, b)
  have er : L (a, 0) = 0 := DFunLike.congr_fun erad a
  rw [show ((a, b) : ℝ × State) = (a, 0)+(0, b) by simp, map_add, er, zero_add]

/-! ### Model returns -/

namespace Seed

variable (p : Seed)

/-- Normalized return from `d` to 0. -/
def loop (d : ℝ) (z : State) := flow p.g 0 d 0 (dil (w p.k d) z)

/-- Derivative of the normalized return at the model orbit. -/
def lin (d : ℝ) := fderiv ℝ (p.loop d) (p.orb.p 0)

structure Shift (d : ℝ) : Prop where
  orb (x : ℝ) : p.orb.p (d+x) = dil (w p.k d) (p.orb.p x)
  periodic (a b : ℝ) : flow p.g 0 (d+a) (d+b) = flow p.g 0 a b

variable {p} {D d : ℝ}

theorem Shift.home (hd : p.Shift d) : p.orb.p d = dil (w p.k d) (p.orb.p 0) := by
  simpa only [add_zero] using hd.orb 0

theorem Shift.neg (hd : p.Shift d) : p.Shift (-d) := by
  constructor
  · intro x
    conv_rhs =>
      arg 2
      rw [← add_neg_cancel_left d x, hd.orb]
    rw [← dil_mul, ← w_time_add, neg_add_cancel, w_time_zero, dil_one]
  · intro a b
    rw [← hd.periodic, add_neg_cancel_left, add_neg_cancel_left]

namespace OK

variable (h : p.OK)
include h

theorem shift (n : ℕ) : p.Shift (tick p.L n) := by
  refine ⟨h.orb_echo n, fun a b => ?_⟩
  simpa only [h.echo, mul_zero] using!
    (flow_zoom_base (g := p.g) (m := 0) (h := tick p.L n) (a := a) (b := b)
      (w_pos p.c (tick p.L n))).symm

theorem loop_orb (hd : p.Shift d) : p.loop d (p.orb.p 0) = p.orb.p 0 := by
  rw [loop, ← hd.home, h.orb_flow]

private theorem starts (hd : p.Shift d) (t : ℝ) :
    Flows p.g 0 d t (dil (w p.k d) (p.orb.p 0)) := by
  rw [← hd.home]
  exact h.orb_flows ..

private theorem starts_near (hd : p.Shift d) (t : ℝ) :
    ∀ᶠ z in 𝓝 (p.orb.p 0), Flows p.g 0 d t (dil (w p.k d) z) :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
    (dilL (w p.k d)).continuous.continuousAt)).eventually (h.starts hd t).eventually

theorem loop_has (hd : p.Shift d) :
    HasFDerivAt (p.loop d) (p.lin d) (p.orb.p 0) :=
  ((h.starts hd 0).differentiableAt.comp _ (dilL _).differentiableAt).hasFDerivAt

private theorem loop_add (hD : p.Shift D) (hd : p.Shift d) (h' : p.Shift (D+d)) :
    p.loop D ∘ p.loop d =ᶠ[𝓝 (p.orb.p 0)] p.loop (D+d) := by
  filter_upwards [h.starts_near h' 0, h.starts_near h' D, h.starts_near hd 0]
    with z h₁ h₂ h₃
  dsimp only [Function.comp_apply, loop]
  have he := hD.periodic d 0
  rw [add_zero] at he
  rw [← h₂.flow_change h₁, he, w_time_add, dil_mul,
    h₃.flow_dil (w_pos ..)]

private theorem lin_add (hD : p.Shift D) (hd : p.Shift d) (h' : p.Shift (D+d)) :
    p.lin (D+d) = p.lin D ∘L p.lin d := by
  apply (h.loop_has h').unique
  apply HasFDerivAt.congr_of_eventuallyEq _ (h.loop_add hD hd h').symm
  apply HasFDerivAt.comp _ _ (h.loop_has hd)
  rw [h.loop_orb hd]
  exact h.loop_has hD

/-- Radial mode is neutral. -/
private theorem diff_factor (hD : p.Shift D) :
    ∃ S : State →L[ℝ] State, p.lin D - ContinuousLinearMap.id ℝ State =
      S ∘L fderiv ℝ dir (p.orb.p 0) := by
  have hf := (h.loop_has hD).sub (hasFDerivAt_id _)
  rw [← hf.fderiv]
  refine factor (h.orb_freq 0) hf.differentiableAt fun r hr => ?_
  dsimp
  rw [h.loop_orb hD, loop, ← dil_mul, mul_comm, dil_mul,
    (h.starts hD 0).flow_dil hr, ← loop, h.loop_orb hD, sub_self, sub_self]

/-- Intertwining with derivative in directions. -/
private theorem project (hd : p.Shift d) :
    fderiv ℝ dir (p.orb.p 0) ∘L p.lin d =
      fderiv ℝ (dflow p.g d 0) (dir (p.orb.p d)) ∘L fderiv ℝ dir (p.orb.p 0) := by
  have eq_dir : dir (p.orb.p d) = dir (p.orb.p 0) := by
    rw [hd.home, dir_dil (w_pos ..)]
  have hda : DifferentiableAt ℝ (dflow p.g d 0) (dir (p.orb.p 0)) := by
    rw [← eq_dir]
    exact ((h.orb_flows d 0).to_dir.dreg.differentiableAt (by decide)).comp
      (f := fun z => (d, 0, z)) _ ((differentiableAt_const _).prodMk
        ((differentiableAt_const _).prodMk differentiableAt_id))
  have hyr := ((dir_reg (freq_pos.mp (h.orb_freq 0))).differentiableAt (by decide)).hasFDerivAt
  rw [eq_dir]
  symm; apply (hda.hasFDerivAt.comp _ hyr).unique
  apply HasFDerivAt.congr_of_eventuallyEq (f := dir ∘ p.loop d)
  · apply HasFDerivAt.comp _ _ (h.loop_has hd)
    rw [h.loop_orb hd]
    exact hyr
  · filter_upwards [h.starts_near hd 0] with z hz
    have he := hz.dflow_dir
    rw [dir_dil (w_pos ..)] at he
    exact he

omit h in
private theorem via_steps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L γ u C : ℝ} (hL : 0 < L) (hγ : 0 < γ) (hu : u < γ)
    {M : ℕ → E} (hM : ∀ n, ‖M (n+1) - M n‖ ≤ C * Real.exp (u * tick L n)) :
    Tendsto (fun n => w γ (tick L n) • M n) atTop (𝓝 0) := by
  obtain ⟨v, hv, hv'⟩ := exists_between (max_lt hu hγ)
  have hv0 := (max_lt_iff.mp hv).2
  have hvL := Real.one_lt_exp_iff.mpr (mul_pos hv0 hL)
  let D := max ‖M 0‖ (C / (Real.exp (v*L) - 1))
  have hb (n : ℕ) : ‖M n‖ ≤ D * Real.exp (v * tick L n) := by
    induction n with
    | zero =>
      rw [tick_zero, mul_zero, Real.exp_zero, mul_one]
      exact le_max_left ..
    | succ n ih =>
      calc
        _ ≤ ‖M (n+1) - M n‖ + ‖M n‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := add_le_add (hM n) ih
        _ ≤ (D * (Real.exp (v*L) - 1)) * Real.exp (v * tick L n) +
            D * Real.exp (v * tick L n) := by
          gcongr
          · exact (div_le_iff₀ (sub_pos.mpr hvL)).mp (le_max_right ..)
          · unfold tick; positivity
          · exact (max_lt_iff.mp hv).1.le
        _ = _ := by
          rw [tick_add, show tick L 1 = L by simp [tick], mul_add, Real.exp_add]
          ring
  have ht := ((tendsto_w (sub_pos.mpr hv')).comp (tendsto_tick hL)).const_mul D
  rw [mul_zero] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  rw [norm_smul, Real.norm_of_nonneg (w_pos ..).le, Function.comp_apply,
    show w (γ-v) (tick L n) = w γ (tick L n) * Real.exp (v * tick L n) by
      rw [w, w, ← Real.exp_add, sub_mul, neg_sub', sub_eq_add_neg, neg_neg],
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb n) (w_pos ..).le

private theorem growth {γ u B : ℝ} (hγ : 0 < γ) (hu : u < γ)
    (d : ℕ → ℝ) (hadd : ∀ n, d (n+1) = d 1 + d n) (hd : ∀ n, p.Shift (d n))
    (hr : ∀ n, ‖fderiv ℝ (dflow p.g (d n) 0) (dir (p.orb.p (d n)))‖ ≤
      B * Real.exp (u * tick p.L n)) :
    Tendsto (fun n => w γ (tick p.L n) • p.lin (d n)) atTop (𝓝 0) := by
  obtain ⟨S, hS⟩ := h.diff_factor (hd 1)
  refine via_steps (M := fun n => p.lin (d n))
    (C := ‖S‖ * B * ‖fderiv ℝ dir (p.orb.p 0)‖) h.hL hγ hu (fun n => ?_)
  have he : p.Shift (d 1 + d n) := hadd n ▸ hd (n+1)
  open ContinuousLinearMap in
  calc
    _ = ‖(p.lin (d 1) - ContinuousLinearMap.id ℝ State) ∘L p.lin (d n)‖ := by
      rw [sub_comp, id_comp, hadd, h.lin_add (hd 1) (hd n) he]
    _ ≤ ‖S‖ * (B * Real.exp (u * tick p.L n) * ‖fderiv ℝ dir (p.orb.p 0)‖) := by
      rewrite [hS, comp_assoc, h.project (hd n)]
      let A := fderiv ℝ (dflow p.g (d n) 0) (dir (p.orb.p (d n)))
      let T := fderiv ℝ dir (p.orb.p 0)
      refine (S.opNorm_comp_le (A ∘L T)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (A.opNorm_comp_le T).trans (mul_le_mul_of_nonneg_right (hr n) (norm_nonneg _))
    _ = _ := by ring

theorem backward {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n => w γ (tick p.L n) • p.lin (tick p.L n)) atTop (𝓝 0) := by
  obtain ⟨u, hu, B, hB⟩ := h.rep.backward
  refine h.growth (B := B) hγ (hu.trans hγ) (tick p.L)
    (fun n => by rw [tick_add, add_comm]) h.shift fun n => ?_
  have hn := mul_nonneg (Nat.cast_nonneg n) h.hL.le
  simpa only [sub_zero] using hB 0 (tick p.L n) hn

theorem forward :
    Tendsto (fun n => w (p.c/4) (tick p.L n) • p.lin (-tick p.L n)) atTop (𝓝 0) := by
  obtain ⟨u, hu, B, hB⟩ := h.rep.forward
  have hu' : u < p.c/4 := by linarith only [hu, h.hc]
  refine h.growth (B := B) (div_pos h.hc (by norm_num)) hu' (fun n => -tick p.L n)
    (fun n => by rw [tick_add, neg_add_rev]) (fun n => (h.shift n).neg) fun n => ?_
  have hn := neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) h.hL.le)
  simpa only [zero_sub, neg_neg] using hB (-tick p.L n) 0 hn

end OK
end Seed
end

/-!
## Shadowing the marked orbit, with C¹ dependence on amplitude

Solve simultaneously for timelike and null emitters.
-/

section

open Set Filter Topology

/-! ### Emission condition -/

open Ray hiding tick

namespace Scene

variable (s : Scene)

/-- Momentum scale on window with origin `h`. -/
def tone (a h : ℝ) := a * w s.k h

/-- Window parameter for `run`: metric and mass-squared. -/
def param (m a h : ℝ) := (w s.η h, eff (s.scale h) (s.tone a h) m)

theorem tone_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < s.tone a t := mul_pos ha (w_pos ..)

theorem tone_add (a h d : ℝ) : s.tone a (h+d) = s.tone a h * w s.k d := by
  rw [tone, w_time_add, ← mul_assoc, tone]

/-- Emission condition: stays and, in late windows, after
normalizing momentum using the amplitude `a`, tracks the marked state
at an exponential rate `η`. -/
structure Emits (m a : ℝ) (Z : ℝ → State) : Prop extends Stays s.G m Z 0 where
  amp : 0 < a
  close {n : ℋ ℕ} {t : ℋ ℝ} {x : ℝ} (hn : Follows n atTop) (ht : Cv t x) :
    Near (w s.η (tick s.L n))
      (dil (s.tone a (tick s.L n))⁻¹ (Z (tick s.L n+t))) (s.orb.p t) (s.orb.p x)

end Scene

/-! ### Division lemma with parameters -/

section

variable {P E F : Type*} [TopologicalSpace P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ∞} {p : P} {x v : E} {f : P → E → F}

private theorem joint_slopeMap (hf : Joint (k+1) f p x) :
    Joint k (fun i => slopeMap (f i)) p (x, 0) := by
  simp only [show (fun i => slopeMap (f i)) =
    (fun i q => ∫ t in (0 : ℝ)..1, fderiv ℝ (f i) (q.1 + t • q.2)) by
      funext i q; exact slopeMap_def ..]
  refine joint_intervalIntegral (f := fun i t (q : E × E) => fderiv ℝ (f i) (q.1 + t • q.2))
    (fun t _ => ?_)
  have ht : Joint k (fun (i : P × ℝ) (q : E × E) => i.2) (p, t) (x, 0) :=
    joint_const_space (Eventually.of_forall (fun _ => continuousAt_snd))
  refine Joint.comp (g := fun i => fderiv ℝ (f i.1)) ?_
    (joint_id.fst.add (ht.smul joint_id.snd))
  rw [smul_zero, add_zero]
  exact (hf.fderiv le_rfl).param' (g := Prod.fst) (q := (p, t)) continuous_fst

private theorem joint_slopeAt (hf : Joint (k+1) f p x) (v : E) :
    Joint k (fun i q => slopeAt (f i) q.1 q.2.1 q.2.2) p (x, v, 0) := by
  have h := joint_slopeMap hf
  rw [← zero_smul ℝ v] at h
  have hi : Joint k (fun i q => slopeMap (f i) (q.1, q.2.2 • q.2.1) q.2.1) p (x, v, (0 : ℝ)) :=
    (h.comp (joint_id.fst.prodMk (joint_id.snd.snd.smul joint_id.snd.fst))).clm_apply
      joint_id.snd.fst
  refine hi.congr ?_
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    ((hf.of_le (show 1 ≤ k+1 from le_add_self)).eventually (by decide))
  obtain ⟨r, hr, hV⟩ := Metric.mem_nhds_iff.mp hV
  have hr' := Metric.ball_mem_nhds x hr
  have hends : Tendsto (fun z => z.2.1 + z.2.2.2 • z.2.2.1) (𝓝 (p, x, v, (0 : ℝ))) (𝓝 x) := by
    nth_rw 2 [← show x + (0 : ℝ) • v = x by simp]
    exact (continuousAt_snd.fst.add (continuousAt_snd.snd.snd.smul
      continuousAt_snd.snd.fst)).tendsto
  filter_upwards [continuousAt_fst.eventually hU, continuousAt_snd.fst.eventually hr',
    hends.eventually hr'] with z hz ha hb
  symm
  refine slopeMap_eq_slopeAt (fun s hs => (hUV (a := (z.1, _)) ⟨hz, hV ?_⟩).contDiffAt)
  rw [uIcc_of_le zero_le_one] at hs
  convert (convex_ball x r) ha hb (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel ..) using 1
  rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]

end

/-! ### Interpolation on windows -/

namespace Scene

variable (s : Scene)

/-- Effective mass-squared divided by the error scale. -/
def ratio (m : ℝ) (n : ℕ∞) (a : ℝ) :=
  step (2*(s.c-s.k)-s.η) s.L n * ((s.C/a)^2 * m)

theorem ratio_top (m a : ℝ) : s.ratio m ⊤ a = 0 := zero_mul _

theorem eff_ratio (m a : ℝ) (n : ℕ) :
    eff (s.scale (tick s.L n)) (s.tone a (tick s.L n)) m =
      w s.η (tick s.L n) * s.ratio m n a := by
  let t := tick s.L n
  rw [eff, scale, tone, ratio]
  change _ = w s.η t * (w _ t * _)
  rw [← mul_assoc (w s.η t), ← w_add, add_sub_cancel,
    show w (2*(s.c-s.k)) t = w (s.c-s.k) t ^ 2 by rw [w_pow]; norm_num, w_sub,
    mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv]
  dsimp [t]
  ring

namespace OK

variable {s} (h : s.OK)
include h

theorem step_ratio_cont : Continuous (step (2*(s.c-s.k)-s.η) s.L) := by
  refine step_cont ?_ h.hL
  linarith only [h.kc, h.ηc, h.hc]

theorem ratio_joint (m : ℝ) : Joint 2 (s.ratio m) ⊤ 1 :=
  (joint_const_space (Eventually.of_forall
    (fun _ => h.step_ratio_cont.continuousAt))).mul
      (joint_const_param (((contDiffAt_const.div contDiffAt_id
        (show (1 : ℝ) ≠ 0 from one_ne_zero)).pow 2).mul contDiffAt_const))

theorem near_step {n : ℋ ℕ} (hn : Follows n atTop) :
    Near (w s.η (tick s.L n)) (w s.η (tick s.L n)) 0 0 := by
  refine ⟨cv_w_zero (tick_follows h.hL hn) h.hη, cv_const, ?_⟩
  simp only [sub_zero]
  exact .refl

theorem near_eff {n : ℋ ℕ} (hn : Follows n atTop) (m a : ℝ) :
    Near (w s.η (tick s.L n))
      (eff (s.scale (tick s.L n)) (s.tone a (tick s.L n)) m) 0 0 := by
  refine Near.of_err (h.near_step hn).left cv_const ?_
  have hc : Continuous (fun i => s.ratio m i a) :=
    h.step_ratio_cont.mul continuous_const
  have hd := ((cv_enat hn).post hc.continuousAt).dom.mul_left (w s.η (tick s.L n))
  simpa only [mul_one, sub_zero, s.eff_ratio] using hd

theorem near_param {n : ℋ ℕ} (hn : Follows n atTop) (m a : ℝ) :
    Near (w s.η (tick s.L n)) (s.param m a (tick s.L n)) (0, 0) (0, 0) :=
  (h.near_step hn).prod (h.near_eff hn m a)

end OK

/-! ### Hopping between grids

One window hop, at displacement `D`. The window is centered at echo time `t`;
the input state is at `t+D`, normalized using that time's momentum scale.
Output is at `t+y` (often `y=0`), normalized using the scale at `t`.

This will serve both for backwards shooting (positive D) and for variation
bounds (negative D). At either sign, putting metric/mass parameters at zero
and `y=0` gives the model's `loop D`.
-/

/-- Normalize using the momentum scale at t. -/
def divide (a t : ℝ) := dilL (n := 3) (s.tone a t)⁻¹

/-- Window hop, as a function of ((metric/mass parameters, y), input). -/
def hop (D : ℝ) (n : ℕ∞) (q : ((ℝ × ℝ) × ℝ) × State) :=
  s.run n (q.1.1, D, q.1.2, dil (w s.k D) q.2)

theorem hop_loop (D u : ℝ) (z : State) :
    s.hop D ⊤ (((u, 0), 0), z) = s.toSeed.loop D z := s.run_top ..

namespace OK

variable {s} (h : s.OK) {D : ℝ}
include h

theorem hop_model (hd : s.toSeed.Shift D) (n : ℕ∞) (y : ℝ) :
    s.hop D n (((0, 0), y), s.orb.p 0) = s.orb.p y := by
  rw [hop, run_zero, ← hd.home, h.orb_flow]

theorem hop_joint (hd : s.toSeed.Shift D) (y : ℝ) :
    Joint 2 (s.hop D) ⊤ (((0, 0), y), s.orb.p 0) := by
  unfold hop
  refine Joint.comp (g := s.run) (f := fun _ (q : ((ℝ × ℝ) × ℝ) × State) =>
    (q.1.1, D, q.1.2, dil (w s.k D) q.2)) ?_
    (joint_id.fst.fst.prodMk (joint_const.prodMk
      (joint_id.fst.snd.prodMk (joint_id.snd.post' (dilL (w s.k D)).contDiff))))
  rw [← hd.home]
  exact h.run_joint (h.orb_segment ..)

/-- Intertwining hop and actual flow. -/
theorem hop_nat {m a y : ℝ} {n : ℕ} {z : State} (ha : 0 < a)
    (hf : Flows s.G (mass m) (tick s.L n + D) (tick s.L n + y) z) :
    s.hop D n ((s.param m a (tick s.L n), y), s.divide a (tick s.L n + D) z) =
      s.divide a (tick s.L n) (flow s.G (mass m) (tick s.L n + D) (tick s.L n + y) z) := by
  rw [hop, divide, dilL_apply, ← dil_mul, tone_add, mul_inv_rev,
    mul_inv_cancel_left₀ (w_ne _ _)]
  exact h.run_nat (s.tone_pos ha _) hf

end OK

/-! ### Smooth backwards map -/

/-- Endpoint at window time zero, solving backwards from `D`, with
interpolation parameter `u` (actual is the weight) and displacement
variable `v` (actual is weight at window center times unknown `W` next step). -/
def endpoint (m D : ℝ) (n : ℕ∞) (q : ℝ × ℝ × State) :=
  s.hop D n (((q.2.1, q.2.1 * s.ratio m n q.1), 0), s.orb.p 0 + w s.η D • q.2.2)

theorem endpoint_top (m D : ℝ) :
    s.endpoint m D ⊤ = s.toSeed.loop D ∘
      (fun q => s.orb.p 0 + w s.η D • q.2.2) := by
  funext q
  rw [endpoint, ratio_top, mul_zero, hop_loop]; rfl

/-- Divided difference, giving the backwards map for `W`. -/
private def pull (m D : ℝ) (n : ℕ∞) (q : ℝ × State) :=
  slopeAt (s.endpoint m D n) (q.1, 0, 0) (0, 1, q.2) (step s.η s.L n)

namespace OK

variable {s} (h : s.OK) {D : ℝ} (hd : s.toSeed.Shift D)
include h hd

theorem endpoint_zero (m a : ℝ) (n : ℕ∞) :
    s.endpoint m D n (a, 0, 0) = s.orb.p 0 := by
  rw [endpoint, zero_mul, smul_zero, add_zero, h.hop_model hd]

theorem endpoint_joint (m : ℝ) : Joint 2 (s.endpoint m D) ⊤ (1, 0, 0) := by
  have hi := joint_id (k := 2) (p := (⊤ : ℕ∞))
    (x := ((1 : ℝ), (0 : ℝ), (0 : State)))
  have hr := hi.snd.fst.mul ((h.ratio_joint m).comp hi.fst)
  refine Joint.comp (g := s.hop D) (f := fun n (q : ℝ × ℝ × State) =>
    (((q.2.1, q.2.1 * s.ratio m n q.1), 0), s.orb.p 0 + w s.η D • q.2.2)) ?_
    (((hi.snd.fst.prodMk hr).prodMk joint_const).prodMk
      (joint_const.add (joint_const.smul hi.snd.snd)))
  rw [zero_mul, smul_zero, add_zero]
  exact h.hop_joint hd 0

private theorem pull_joint (m : ℝ) : Joint 1 (s.pull m D) ⊤ (1, 0) := by
  have hi := joint_id (k := 1) (p := (⊤ : ℕ∞)) (x := ((1 : ℝ), (0 : State)))
  exact (joint_slopeAt (k := 1) (h.endpoint_joint hd m) (0, 1, 0)).comp
    (f := fun n (q : ℝ × State) =>
      ((q.1, (0 : ℝ), (0 : State)), ((0 : ℝ), (1 : ℝ), q.2), step s.η s.L n))
    ((hi.fst.prodMk joint_const).prodMk
      ((joint_const.prodMk (joint_const.prodMk hi.snd)).prodMk
        (joint_const_space (Eventually.of_forall
          (fun _ => (step_cont h.hη h.hL).continuousAt)))))

private theorem pull_top (m a : ℝ) (v : State) :
    s.pull m D ⊤ (a, v) = (w s.η D • s.toSeed.lin D) v := by
  rw [Scene.pull, show step s.η s.L ⊤ = 0 from rfl, slopeAt_zero, endpoint_top]
  let L : (ℝ × ℝ × State) →L[ℝ] State :=
    w s.η D • ((ContinuousLinearMap.snd ℝ ℝ State).comp (ContinuousLinearMap.snd ..))
  have hf : HasFDerivAt (fun q => s.orb.p 0 + w s.η D • q.2.2) L (a, 0, 0) :=
    L.hasFDerivAt.const_add _
  have hg : HasFDerivAt (s.toSeed.loop D) (s.toSeed.lin D)
      (s.orb.p 0 + w s.η D • 0) := by
    rw [smul_zero, add_zero]
    exact h.toOK.loop_has hd
  rw [(hg.comp (f := fun q : ℝ × ℝ × State => s.orb.p 0 + w s.η D • q.2.2) (a, 0, 0) hf).fderiv,
    smul_apply, ← map_smul]
  rfl

private theorem pull_eq (m a : ℝ) (n : ℕ) (v : State) :
    let t := tick s.L n
    s.hop D n ((s.param m a t, 0), s.orb.p 0 + w s.η (t+D) • v) =
    s.orb.p 0 + w s.η t • s.pull m D n (a, v) := by
  rw [Scene.pull]
  change _ = s.orb.p 0 + step s.η s.L n • _
  rw [smul_slopeAt, h.endpoint_zero hd, add_sub_cancel, Scene.endpoint]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, mul_zero,
    add_zero, zero_add, smul_eq_mul, mul_one]
  rw [param, eff_ratio, w_time_add, mul_comm _ (w s.η D), mul_smul]
  rfl

end OK

/-! ### Grid states -/

private def mark (a t : ℝ) (v : State) :=
  dil (s.tone a t) (s.orb.p 0 + w s.η t • v)

private theorem divide_mark {a : ℝ} (ha : 0 < a) (t : ℝ) (v : State) :
    s.divide a t (s.mark a t v) = s.orb.p 0 + w s.η t • v := by
  rw [divide, mark, dilL_apply, undil (s.tone_pos ha t)]

namespace OK

variable {s} (h : s.OK) {a m : ℝ}
include h

theorem tick_nonneg (n : ℕ) : 0 ≤ tick s.L n :=
  mul_nonneg (Nat.cast_nonneg _) h.hL.le

private theorem mark_late :
    ∀ᶠ n in atTop, ∀ (v : State), ‖v‖ ≤ 1 → ∀ a > 0,
      Core (s.mark a (tick s.L n) v) ∧ 0 < freq (s.mark a (tick s.L n) v) := by
  have hr : len (s.orb.p 0).1 < 0.45 := by
    rw [← Cyl.rad_cons 0]
    exact (h.rep.clearance 0).2.trans (by norm_num)
  have hn : ∀ᶠ z in 𝓝 (s.orb.p 0), Core z ∧ 0 < freq z :=
    ((continuous_len.comp continuous_fst).continuousAt.eventually (ge_mem_nhds hr)).and
      (continuous_freq.continuousAt.eventually (lt_mem_nhds (h.orb_freq 0)))
  obtain ⟨r, hr', hr⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [((tendsto_w h.hη).comp (tendsto_tick h.hL)).eventually
    (gt_mem_nhds hr')] with n hsmall
  intro v hv a ha
  have hmem : s.orb.p 0 + w s.η (tick s.L n) • v ∈ Metric.ball (s.orb.p 0) r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (w_pos ..).le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (w_pos ..).le hv) hsmall
  obtain ⟨hc, hf⟩ := hr hmem
  have hp := s.tone_pos ha (tick s.L n)
  refine ⟨hc.dil _, ?_⟩
  rw [mark, freq_dil hp.le]
  exact mul_pos hp hf

private theorem mark_flow (ha : 0 < a) {D : ℝ} (hd : s.toSeed.Shift D) (n : ℕ) (v : State)
    (hf : Flows s.G (mass m) (tick s.L n+D) (tick s.L n) (s.mark a (tick s.L n+D) v)) :
    flow s.G (mass m) (tick s.L n+D) (tick s.L n) (s.mark a (tick s.L n+D) v) =
      s.mark a (tick s.L n) (s.pull m D n (a, v)) := by
  have he := h.hop_nat (m := m) (D := D) (n := n) (y := 0)
    (z := s.mark a (tick s.L n+D) v) ha (by rwa [add_zero])
  rw [add_zero, s.divide_mark ha, h.pull_eq hd] at he
  conv_rhs => rw [mark]
  rw [he, divide, dilL_apply, ← dil_mul, mul_inv_cancel₀ (s.tone_pos ha _).ne', dil_one]

omit h in
private theorem residue {d : ℕ} (hd : 0 < d) (n : ℋ ℕ) :
    ∃ r < d, Ev (r + d*(n/d) = n) := by
  obtain ⟨r, hr, hc⟩ := exists_cv_mem (s := Iio d) (x := n % d) (finite_Iio d |>.isCompact)
    (by evt []; exact Nat.mod_lt _ hd)
  refine ⟨r, hr, ?_⟩
  evt [hc.ev (show ∀ᶠ x in 𝓝 r, x = r by simp [nhds_discrete])] with he
  rw [← he]
  exact Nat.mod_add_div ..

omit h in
private theorem gap (N d : ℕ) (hd : 0 < d) (n : ℋ ℕ) :
    ∃ (k : ℕ) (j : ℋ ℕ), Ev (N+d*j = n+k) := by
  obtain ⟨r, hr, he⟩ := residue hd n
  refine ⟨N+(d-r), n/d+1, ?_⟩
  evt [he]
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem emits_of_grid {Z : ℝ → State} (hz : Stays s.G m Z 0) (ha : 0 < a)
    {N d : ℕ} (hd : 0 < d) (W : ℕ → State) (hb : ∀ j, ‖W j‖ ≤ 1)
    (he : ∀ j, Z (tick s.L (N+d*j)) = s.mark a (tick s.L (N+d*j)) (W j)) :
    s.Emits m a Z := by
  refine ⟨hz, ha, ?_⟩
  intro n t x hn ht
  obtain ⟨k, j, hj⟩ := gap N d hd n
  let D := tick s.L k
  have hbase : Near (w s.η (tick s.L n))
      (s.orb.p 0 + w s.η (tick s.L n+D) • W j) (s.orb.p 0) (s.orb.p 0) := by
    refine Near.of_err (h.near_step hn).left cv_const ?_
    simp only [add_sub_cancel_left]
    exact .of_le (by
      evt []
      rw [norm_smul, Real.norm_of_nonneg (w_pos ..).le, w_time_add]
      refine le_trans (mul_le_of_le_one_right
        (mul_nonneg (w_pos ..).le (w_pos ..).le) (hb j)) ?_
      rw [abs_of_pos (w_pos ..)]
      refine mul_le_of_le_one_right (w_pos ..).le (Real.exp_le_one_iff.mpr ?_)
      exact neg_nonpos.mpr (mul_nonneg h.hη.le (h.tick_nonneg k)))
  have hinput := ((h.near_param hn m a).prod (Near.same ht)).prod hbase
  have hout := hinput.joint ((h.hop_joint (h.shift k) x).of_le (by decide)) (cv_enat hn)
  simp only [h.hop_model (h.shift k)] at hout
  refine hout.congr ?_ (by evt []; rfl)
  have hl : Follows (tick s.L n+t) atTop := (tick_follows h.hL hn).atTop_add ht
  evt [hj, hl.ev (eventually_ge_atTop 0)] with hj ht'
  have hx : 0 ≤ tick s.L n+D := add_nonneg (h.tick_nonneg n) (h.tick_nonneg k)
  have hj' := he j
  rw [hj, tick_add] at hj'
  rw [← s.divide_mark ha, ← hj', h.hop_nat ha (hz.flows hx ht'), hz.flow_eq hx ht']
  rfl

/-- Stitch actual trajectories from solution of the recurrence. -/
private theorem stitch (hm : 0 ≤ m) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ N in atTop, ∀ a > 0, ∀ W : ℕ → State,
      (∀ j, ‖W j‖ ≤ 1 ∧
        W j = s.pull m (tick s.L d) ↑(N+d*j) (a, W (j+1))) →
      ∃ Z, s.Emits m a Z ∧ Z (tick s.L N) = s.mark a (tick s.L N) (W 0) := by
  filter_upwards [eventually_forall_ge_atTop.mpr h.mark_late] with N hN
  intro a ha W hW
  let t (j : ℕ) := tick s.L (N+d*j)
  have htt : Tendsto t atTop atTop := by
    apply (tendsto_tick h.hL).comp (f := fun j => N+d*j)
    exact tendsto_atTop_mono (f := id) (fun j =>
      (Nat.le_mul_of_pos_left j hd).trans (Nat.le_add_left ..)) tendsto_id
  have ht (j : ℕ) : 0 ≤ t j := h.tick_nonneg _
  let x (j : ℕ) := s.mark a (t j) (W j)
  have hx (j : ℕ) := hN (N+d*j) (Nat.le_add_right ..) _ (hW j).1 a ha
  have hc (j : ℕ) : Core (x j) := (hx j).1
  have hg (j : ℕ) : Ray.Good s.G (mass m) (t j) (x j) :=
    h.trap.good (ht j) (hc j) hm (.inr (hx j).2)
  obtain ⟨Z, hz, he⟩ := h.trap.stitch hm ht htt hc hg (by
    intro j
    have ht' : t (j+1) = t j + tick s.L d := by
      dsimp [t]; rw [Nat.mul_add, Nat.mul_one, ← add_assoc, tick_add]
    have hle : t j ≤ t (j+1) := ht' ▸ le_add_of_nonneg_right (h.tick_nonneg d)
    have hf := (h.trap.back hle (fun _ hu => (ht j).trans hu.1) (hc _) hm (hg _)).1
    refine ⟨hf, ?_⟩
    dsimp only [x] at hf ⊢
    rw [ht'] at hf ⊢
    rw [(hW j).2]
    exact h.mark_flow ha (h.shift d) (N+d*j) (W (j+1)) hf)
  refine ⟨Z, h.emits_of_grid (N := N) hz ha hd W (fun j => (hW j).1) he, ?_⟩
  simpa only [x, t, Nat.mul_zero, Nat.add_zero] using he 0

/-- Existence of emitters, with C¹ dependence of the launch state on
amplitude. -/
theorem family (hm : 0 ≤ m) :
    ∃ x : ℝ → State, ContDiffAt ℝ 1 x 1 ∧
      ∀ᶠ a in 𝓝 1, ∃ Z, s.Emits m a Z ∧ Z 0 = x a := by
  -- Long step for contraction.
  obtain ⟨d, hsmall, hd⟩ := ((h.backward h.hη).eventually
    (Metric.ball_mem_nhds 0 zero_lt_one) |>.and (eventually_gt_atTop 0)).exists
  let B := w s.η (tick s.L d) • s.toSeed.lin (tick s.L d)
  have hc : ‖B‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg _, mem_ball_zero_iff.mp hsmall⟩
  have hn (v : State) : ‖s.pull m (tick s.L d) ⊤ (1, v)‖ ≤ ‖B‖ * ‖v‖ := by
    rw [h.pull_top (h.shift d)]
    exact B.le_opNorm v
  -- Solve recurrence and stitch.
  obtain ⟨N, hN, W, hW, hrec⟩ := ((h.stitch hm hd).and
    (shadow (h.pull_joint (h.shift d) m) hc hn d)).exists
  let t := tick s.L N
  have ht : 0 ≤ t := h.tick_nonneg _
  let y (a : ℝ) := s.mark a t (W a 0)
  have he : ∀ᶠ a in 𝓝 1, ∃ Z, s.Emits m a Z ∧ Z t = y a := by
    filter_upwards [lt_mem_nhds zero_lt_one, hrec] with a ha hr
    exact hN a ha (W a) hr
  -- Regularity of initial state.
  have hy : ContDiffAt ℝ 1 y 1 := by
    unfold y mark
    let i (a : ℝ) := (s.tone a t, s.orb.p 0 + w s.η t • W a 0)
    exact ((dil_reg (i 1).1 (i 1).2).of_le (by decide)).comp (f := i) 1
      ((contDiffAt_id.mul contDiffAt_const).prodMk (contDiffAt_const.add
        ((contDiffAt_const (c := w s.η t)).smul hW)))
  refine ⟨fun a => flow s.G (mass m) t 0 (y a), ?_, ?_⟩
  · obtain ⟨Z, hz, hzy⟩ := he.self_of_nhds
    have hf := hz.flows ht le_rfl
    rw [hzy] at hf
    exact hf.reg.comp (f := fun a => (t, 0, y a)) 1
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk hy))
  · filter_upwards [he] with a ha
    obtain ⟨Z, hz, hzy⟩ := ha
    exact ⟨Z, hz, by rw [← hzy, hz.flow_eq ht le_rfl]⟩

omit h in
private theorem readout {Z : ℝ → State} (hz : s.Emits m a Z)
    {n : ℋ ℕ} (hn : Follows n atTop) :
    Cv (freq (Z (tick s.L n)) / w s.k (tick s.L n)) (a * freq (s.orb.p 0)) := by
  have hc := (hz.close hn (cv_const (a := 0))).left.post continuous_freq.continuousAt
  have hc' : Cv (a * freq (dil (s.tone a (tick s.L n))⁻¹ (Z (tick s.L n+0))))
      (a * freq (s.orb.p 0)) := hc.const_mul _
  apply hc'.congr_ev
  evt []
  rw [add_zero, freq_dil (inv_pos.mpr (s.tone_pos hz.amp _)).le, tone, mul_inv,
    mul_assoc, mul_inv_cancel_left₀ hz.amp.ne', div_eq_inv_mul]

theorem amplitude_unique {Z Z' : ℝ → State} {b : ℝ} (hz : s.Emits m a Z)
    (hz' : s.Emits m b Z') (he : Z 0 = Z' 0) : a = b := by
  have he' (n : ℕ) : Z (tick s.L n) = Z' (tick s.L n) := by
    rw [← hz.flow_eq le_rfl (h.tick_nonneg _), he, hz'.flow_eq le_rfl (h.tick_nonneg _)]
  have hc := readout hz follows_n
  simp only [he'] at hc
  exact mul_right_cancel₀ (h.orb_freq 0).ne'
    (tendsto_nhds_unique hc (readout hz' follows_n))

end OK
end Scene
end

/-!
## Forward growth bound on phase variations of emitters
-/

section

open Set Filter Topology

open Ray hiding tick

namespace Scene

variable (s : Scene)

/-- Solves the variational problem around `Z`, at least on a tail. -/
def Variation (m : ℝ) (Z Y : ℝ → State) : Prop :=
  ∃ T, ∀ x y, T ≤ x → T ≤ y →
    Y y = fderiv ℝ (flow s.G (mass m) x y) (Z x) (Y x)

/-- Normalize using the momentum and growth allowance at t. -/
def weighted (a t : ℝ) (z : State) := w (s.c/4) t • s.divide a t z

namespace OK

variable {s} (h : s.OK) {D m a : ℝ} {Z Y : ℝ → State}
include h

/-- Differentiate the hop intertwining. -/
private theorem hop_var {n : ℕ} {y : ℝ} {z : State} (ha : 0 < a)
    (hf : Flows s.G (mass m) (tick s.L n+D) (tick s.L n+y) z)
    {L : State →L[ℝ] State}
    (hd : HasFDerivAt (fun v => s.hop D n ((s.param m a (tick s.L n), y), v)) L
      (s.divide a (tick s.L n+D) z))
    (v : State) :
    s.weighted a (tick s.L n) (fderiv ℝ (flow s.G (mass m) (tick s.L n+D) (tick s.L n+y)) z v) =
      (w (s.c/4) (-D) • L) (s.weighted a (tick s.L n+D) v) := by
  let f := flow s.G (mass m) (tick s.L n+D) (tick s.L n+y)
  let A := s.divide a (tick s.L n)
  let B := s.divide a (tick s.L n+D)
  have he : A ∘L fderiv ℝ f z = L ∘L B := by
    apply (A.hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt).unique
    apply (hd.comp z B.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [(tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually hf.eventually] with u hu
    exact (h.hop_nat ha hu).symm
  rw [smul_apply, weighted, weighted, map_smul, ← mul_smul, mul_comm, ← w_time_add,
    add_neg_cancel_right]
  exact congrArg (_ • ·) (DFunLike.congr_fun he v)

variable (hz : s.Emits m a Z) (hy : s.Variation m Z Y)
include hz hy

/-- Weighted transport converges to the derivative of the model hop,
weighted by the step factor. Input at window time D, output at y. -/
private theorem transfer {n : ℋ ℕ} {y : ℋ ℝ} {y₀ : ℝ}
    (hd : s.toSeed.Shift D) (hn : Follows n atTop) (hc : Cv y y₀) :
    ∃ L : ℋ (State →L[ℝ] State),
      Cv L (w (s.c/4) (-D) •
        fderiv ℝ (fun v => s.hop D ⊤ (((0, 0), y₀), v)) (s.orb.p 0)) ∧
      Ev (s.weighted a (tick s.L n) (Y (tick s.L n+y)) =
        L (s.weighted a (tick s.L n+D) (Y (tick s.L n+D)))) := by
  let q : ℋ (ℕ∞ × (ℝ × ℝ) × ℝ) := (n, s.param m a (tick s.L n), y)
  let q₀ : ℕ∞ × (ℝ × ℝ) × ℝ := (⊤, (0, 0), y₀)
  let t : ℋ ℝ := tick s.L n
  let z : ℋ State := s.divide a (t+D) (Z (t+D))
  let f (p : ℕ∞ × (ℝ × ℝ) × ℝ) (v : State) := s.hop D p.1 (p.2, v)
  have hj : Joint 2 f q₀ (s.orb.p 0) :=
    ((h.hop_joint hd y₀).param' (q := q₀) continuous_fst).comp
      (f := fun p v => (p.2, v)) (x := s.orb.p 0)
      ((joint_const_space (Eventually.of_forall fun _ => continuousAt_snd)).prodMk joint_id)
  have hq : Cv q q₀ :=
    (cv_enat hn).prodMk_nhds ((h.near_param hn m a).left.prodMk_nhds hc)
  have hz' : Cv z (s.orb.p 0) := by
    simp only [z, divide, dilL_apply, tone_add, mul_inv_rev, dil_mul]
    have hl := (hz.close hn (cv_const (a := D))).left.post
      (dilL (w s.k D)⁻¹).continuous.continuousAt
    rw [hd.home, dilL_apply, undil (w_pos ..)] at hl
    exact hl
  have hl := cv_joint (hj.fderiv (j := 1) (by decide)) hq hz'
  refine ⟨w (s.c/4) (-D) • fderiv ℝ (f q) z, hl.const_smul (w (s.c/4) (-D)), ?_⟩
  obtain ⟨T, hT⟩ := hy
  have ht : Follows t atTop := tick_follows h.hL hn
  evt [(hq.prodMk_nhds hz').eventually (hj.eventually (by decide)),
    (ht.atTop_add (cv_const (a := D))).eventually (eventually_ge_atTop (max T 0)),
    (ht.atTop_add hc).eventually (eventually_ge_atTop (max T 0))] with hj hu hv
  rw [max_le_iff] at hu hv
  rw [hT _ _ hu.1 hv.1]
  exact h.hop_var hz.amp (hz.flows hu.2 hv.2)
    (hj.contDiffAt.differentiableAt (by decide)).hasFDerivAt _

omit h hz hy in
private theorem converges (x : ℕ → State) {d : ℕ} (hd : 0 < d)
    (h : ∀ᶠ n in atTop, ‖x (n+d)‖ ≤ (1/2) * ‖x n‖) :
    Tendsto x atTop (𝓝 0) := by
  apply tendsto_of_follows
  intro n hn
  obtain ⟨r, _, he⟩ := residue hd n
  have ht : Tendsto (fun j => r+d*j) atTop atTop :=
    tendsto_atTop_mono (fun _ =>
      (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_left ..)) tendsto_id
  have hs : Summable (fun j => x (r+d*j)) := by
    refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
    simpa only [Nat.mul_add, Nat.mul_one, ← add_assoc] using ht.eventually h
  have ht' : Tendsto (fun j => j/d) atTop atTop := (map_div_atTop_eq_nat d hd).le
  exact (hs.tendsto_atTop_zero.comp (ht'.comp hn)).congr'
    (he.mono (fun e => congrArg x e))

private theorem growth_grid :
    Tendsto (fun n => s.weighted a (tick s.L n) (Y (tick s.L n))) atTop (𝓝 0) := by
  obtain ⟨d, hsmall, hd⟩ := (h.forward.eventually
    (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1/2 by norm_num)) |>.and (eventually_gt_atTop 0)).exists
  rw [dist_zero_right] at hsmall
  refine converges _ hd (eventually_of_follows fun n hn => ?_)
  have hn' : Follows (n+d) atTop := tendsto_atTop_mono (fun _ => Nat.le_add_right ..) hn
  obtain ⟨L, hc, he⟩ := h.transfer hz hy (h.shift d).neg hn' (cv_const (a := 0))
  simp only [neg_neg, hop_loop] at hc
  evt [he, hc.norm.eventually (ge_mem_nhds hsmall)] with he hL
  rw [add_zero, show tick s.L (n+d) + -tick s.L d = tick s.L n by
    rw [tick_add, add_neg_cancel_right]] at he
  rw [he]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- Growth estimate in windows. -/
theorem growth {n : ℋ ℕ} {y : ℋ ℝ} {y₀ : ℝ}
    (hn : Follows n atTop) (hc : Cv y y₀) :
    Cv (s.weighted a (tick s.L n) (Y (tick s.L n+y))) 0 := by
  have hd : s.toSeed.Shift 0 := by simpa only [tick_zero] using h.shift 0
  obtain ⟨L, hL, he⟩ := h.transfer hz hy hd hn hc
  simp only [add_zero] at he
  have hv := Cv.post (hL.prodMk_nhds ((h.growth_grid hz hy).comp hn))
    (continuousAt_fst.clm_apply continuousAt_snd)
  rw [map_zero] at hv
  exact Cv.congr_ev hv (he.mono Eq.symm)

end OK
end Scene

/-! ### Small determinants -/

/-- Rest-space or screen Gram pairing in terms of spatial projections.
A small slice term plus one rank-one term. -/
def rest (g : Mat 4) (p : X 3) (m : ℝ) (x y : X 3) :=
  g.bil (X.cons 0 x) (X.cons 0 y) + m⁻¹ * (x ⬝ᵥ p) * (y ⬝ᵥ p)

/-- Applies also for null tangent (`m=0`). -/
theorem rest_eq {g : Mat 4} (hg : g.Symm) {m : ℝ} {p : X 3} {v : X 4}
    (hv : g.bil v v = -m) (hp : X.tail (g.mv v) = p)
    {x y : X 3} {u w : X 4} {α β : ℝ}
    (hx : X.cons 0 x = u - α • v) (hy : X.cons 0 y = w - β • v)
    (hu : g.bil u v = 0) (hw : g.bil w v = 0) :
    rest g p m x y = g.bil u w := by
  have he (z : X 3) : z ⬝ᵥ p = g.bil (X.cons 0 z) v := by
    rw [Mat.bil_eq_dot, ← X.cons_tail (g.mv v), X.dot_cons, zero_mul, zero_add, hp]
  rw [rest, he, he, hx, hy]
  simp only [Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_smul_left, Mat.bil_smul_right,
    hu, hg.bil v w, hw, hv, smul_eq_mul]
  by_cases hm : m = 0
  · rw [hm]
    ring
  · field_simp
    ring

/-- Determinant estimate by smoothness after removing a rank-one term. -/
private theorem det_cv {d : ℕ} (hd : d ≤ 4)
    {r : ℋ ℝ} (hr : Cv r 0) (hr' : Ev (r ≠ 0))
    {A B G : ℋ (Mat d)}
    (hA : Cv A 0) (hB : Cv B 0) (hB' : Ev (B.det = 0))
    (he : Ev (r^2 • G = B + r^8 • A)) :
    Cv G.det 0 := by
  -- Divide by the eighth power.
  have hdet : ContDiff ℝ 1 (Mat.det (d := d)) :=
    Mat.smooth_det.of_le (by decide)
  have hs : ContinuousAt (fun q : Mat d × Mat d × ℝ => slopeAt Mat.det q.1 q.2.1 q.2.2)
      (0, 0, 0) :=
    (contDiffAt_slopeAt (k := 0) contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd
      hdet.contDiffAt hdet.contDiffAt).continuousAt
  have hr8 : Cv (r^8) 0 := by simpa using hr.pow 8
  have hc : Cv (slopeAt Mat.det B A (r^8)) 0 := by
    simpa only [slopeAt_zero, map_zero] using Cv.post (hB.prodMk_nhds (hA.prodMk_nhds hr8)) hs
  have hc' := (hr.pow (8-2*d)).mul hc
  rw [mul_zero] at hc'
  refine Cv.congr_ev hc' ?_
  evt [hr', he, hB'] with hr he hB
  apply mul_left_cancel₀ (pow_ne_zero (2*d) hr)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (show 2*d ≤ 8 by omega),
    ← smul_eq_mul, smul_slopeAt, hB, sub_zero, ← he, Mat.det_smul, pow_mul]

private theorem rest_cv {d : ℕ} (hd : 2 ≤ d) (hd' : d ≤ 4)
    {r : ℋ ℝ} (hr : Cv r 0) (hr' : Ev (r ≠ 0))
    {g : ℋ (Mat 4)} {g₀ : Mat 4} (hg : Cv g g₀)
    {p : ℋ (X 3)} (hp : Cv p 0) (m : ℝ)
    {x : ℋ (Fin d → X 3)} (hx : ∀ i : Fin d, Cv (r • x i) 0) :
    Cv (Mat.det fun i j => rest (r^8 • g) p m (x i) (x j)) 0 := by
  let v : ℋ (X d) := fun i => (r • x i) ⬝ᵥ p
  let A : ℋ (Mat d) := fun i j => g.bil (X.cons 0 (r • x i)) (X.cons 0 (r • x j))
  let B : ℋ (Mat d) := fun i j => m⁻¹ * v i * v j
  have hu (i : Fin d) : Cv (X.cons 0 (r • x i)) 0 := by
    have hcons := (X.consEquiv 3).continuous.continuousAt (x := 0)
    rw [← map_zero (X.consEquiv 3)]
    exact Cv.post (cv_const.prodMk_nhds (hx i)) hcons
  have hv (i : Fin d) : Cv (v i) 0 := by
    simpa only [zero_dotProduct] using! Cv.post ((hx i).prodMk_nhds hp)
      (continuous_fst.dotProduct continuous_snd).continuousAt
  refine det_cv hd' hr hr' (A := @A) (B := @B) ?_ ?_ ?_ ?_
  · refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => ?_))
    simpa only [Mat.bil_zero_left] using! Cv.post
      (hg.prodMk_nhds ((hu i).prodMk_nhds (hu j))) Mat.smooth_bil.continuous.continuousAt
  · refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => ?_))
    simpa only [mul_zero] using! ((hv i).const_mul m⁻¹).mul (hv j)
  · evt []
    let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
    exact Matrix.det_vecMulVec (fun i => m⁻¹ * v i) v
  · evt []
    funext i j
    have hs (z : X 3) : X.cons 0 (r • z) = r • X.cons 0 z := by
      rw [← X.cons_smul, mul_zero]
    simp only [Pi.smul_apply, Pi.add_apply, B, A, v, rest, hs, Mat.smul_bil, Mat.bil_smul_left,
      Mat.bil_smul_right, smul_dotProduct, smul_eq_mul]
    ring

namespace Scene.OK

variable {s : Scene} (h : s.OK)
  {m a : ℝ} {Z : ℝ → State} (hz : s.Emits m a Z)
include h hz

/-- Vanishing areas and volumes of Jacobi variations, in slice description. -/
theorem crush {d : ℕ} (hd : 2 ≤ d) (hd' : d ≤ 4)
    {Y : Fin d → ℝ → State} (hy : ∀ i, s.Variation m Z (Y i)) :
    Tendsto (fun t => Mat.det (fun i j => rest (s.G (event t (Z t))) (Z t).2 m
      (Y i t).1 (Y j t).1)) atTop (𝓝 0) := by
  apply tendsto_of_follows
  intro t ht
  obtain ⟨n, u, u₀, hn, hu, rfl⟩ := tick_split h.hL ht
  let t : ℋ ℝ := tick s.L n+u
  let r : ℋ ℝ := w (s.c/4) (tick s.L n)
  have hr : Cv r 0 := cv_w_zero (tick_follows h.hL hn) (div_pos h.hc (by norm_num))
  have hc := (hz.close hn hu).left
  have he : Cv (event u (Z t)) (s.orb.x u₀) :=
    Cv.post (hu.prodMk_nhds hc) (event_smooth (k := 0)).continuous.continuousAt
  have hg := h.view_cv hn (h.orb_x_mem _) he
  have hp : Cv (Z t).2 0 :=
    squeeze_zero_norm (fun _ => norm_le_len _) ((h.freq_zero hz.toStays).comp ht)
  have hx (i : Fin d) : Cv (r • (Y i t).1) 0 :=
    Cv.post (h.growth hz (hy i) hn hu) continuousAt_fst
  have hl := rest_cv hd hd' hr (by evt []; exact w_ne _ _)
    (hg.const_smul (s.C^2)) hp m (x := fun i => (Y i t).1) hx
  refine Cv.congr_ev hl ?_
  evt []
  have hscale : r^8 * s.C^2 = s.scale (tick s.L n)^2 := by
    dsimp only [r, Scene.scale]
    rw [mul_comm, mul_pow, w_pow, w_pow,
      show (↑(8 : ℕ) : ℝ)*(s.c/4) = ↑(2 : ℕ)*s.c by push_cast; ring]
  rw [← mul_smul, hscale, Scene.view, zoom, event_add,
    smul_inv_smul₀ (pow_ne_zero _ (h.scale_pos _).ne')]

end Scene.OK
end

/-!
## Profile computation (abstract)

Follows the Profile chapter (Theorem B(2)).
The model supplies scalar data (`Pattern`). Here `v` is affine speed
(ds/dτ) and `K` is Kretschmann, along the marked null geodesic.
Prove the common-record assertion given exponential tracking of
these data along actual emitters.
-/

section

open Set Filter Topology

structure Pattern where
  L : ℝ
  z : ℝ -- 2c−k
  q : ℝ -- 4c
  v : ℝ → ℝ
  K : ℝ → ℝ

namespace Pattern

variable (p : Pattern)

structure Good : Prop where
  hL : 0 < p.L
  hz : 0 < p.z
  hq : 2*p.z < p.q
  vpos (t : ℝ) : 0 < p.v t
  vCont : Continuous p.v
  smooth : ContDiff ℝ 1 p.K
  high : ∃ t, 0 < p.K t
  low : ∃ t, p.K t < 0
  vEcho (n : ℕ) (t : ℝ) : p.v (tick p.L n + t) = w p.z (tick p.L n) * p.v t
  kEcho (n : ℕ) (t : ℝ) : w p.q (tick p.L n) * p.K (tick p.L n + t) = p.K t

/-- Tracking actual speed `V` and Kretschmann `K`, allowing
constant rescalings, with errors exponentially small (rate η)
after scaling to windows. -/
structure Match (η d b : ℝ) (V K : ℝ → ℝ) : Prop extends p.Good where
  hη : 0 < η
  hd : 0 < d
  hb : 0 < b
  vNear {n : ℋ ℕ} {t : ℋ ℝ} {x : ℝ} (hn : Follows n atTop) (ht : Cv t x) :
    Near (w η (tick p.L n)) (V (tick p.L n + t) / w p.z (tick p.L n)) (d*p.v t) (d*p.v x)
  kNear {n : ℋ ℕ} {t : ℋ ℝ} {x : ℝ} (hn : Follows n atTop) (ht : Cv t x) :
    Near (w η (tick p.L n)) (w p.q (tick p.L n) * K (tick p.L n + t)) (b*p.K t) (b*p.K x)

/-- Remaining time. By echoing we only need an integral over one period. -/
def r (t : ℝ) := (∫ s in t..t+p.L, p.v s) / (1 - w p.z p.L)

def phase (t : ℝ) := -Real.log (p.r t)

def wave (t : ℝ) := p.r t ^ (p.q/p.z) * p.K t

def record : Record := ⟨p.q/p.z, fun x => p.wave (Function.invFun p.phase (-x))⟩

namespace Good

variable {p} (h : p.Good)

include h

theorem qpos : 0 < p.q := (mul_pos zero_lt_two h.hz).trans h.hq

private theorem denom : 0 < 1 - w p.z p.L :=
  sub_pos.mpr (w_lt_one h.hz h.hL)

theorem rpos (t : ℝ) : 0 < p.r t := div_pos
  (intervalIntegral.intervalIntegral_pos_of_pos (h.vCont.intervalIntegrable ..)
    h.vpos (lt_add_of_pos_right _ h.hL))
  h.denom

theorem rEcho (n : ℕ) (t : ℝ) :
    p.r (tick p.L n + t) = w p.z (tick p.L n) * p.r t := by
  rw [r, r, add_assoc, ← intervalIntegral.integral_comp_add_left]
  simp only [h.vEcho, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem rDeriv (t : ℝ) : HasDerivAt p.r (-p.v t) t := by
  have hs : HasDerivAt (fun s => ∫ x in s..s+p.L, p.v x) (1*p.v (t+p.L) - 1*p.v t) t :=
    (intervalIntegral.integral_hasFDerivAt (h.vCont.intervalIntegrable t (t+p.L))
      (h.vCont.stronglyMeasurableAtFilter ..) (h.vCont.stronglyMeasurableAtFilter ..)
      h.vCont.continuousAt h.vCont.continuousAt).comp_hasDerivAt
        (f := fun x => (x, x+p.L)) t
        ((hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).add_const p.L))
  have he : p.v (t+p.L) = w p.z p.L * p.v t := by
    rw [add_comm]
    simpa only [tick, Nat.cast_one, one_mul] using h.vEcho 1 t
  have hd : (1*p.v (t+p.L) - 1*p.v t) / (1-w p.z p.L) = -p.v t := by
    rw [he, one_mul, one_mul, div_eq_iff h.denom.ne']
    ring
  rw [← hd]
  exact hs.div_const _

theorem rSmooth : ContDiff ℝ 1 p.r := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (h.rDeriv t).differentiableAt, ?_⟩
  have : deriv p.r = fun t => -p.v t := funext fun t => (h.rDeriv t).deriv
  rw [this]
  exact h.vCont.neg

theorem rZero : Tendsto p.r atTop (𝓝 0) := by
  refine tendsto_of_follows fun τ hτ => ?_
  obtain ⟨n, t, x, hn, ht, rfl⟩ := tick_split h.hL hτ
  simpa only [h.rEcho, zero_mul] using
    (cv_w_zero (tick_follows h.hL hn) h.hz).mul (ht.post h.rSmooth.continuous.continuousAt)

private theorem phaseSmooth : ContDiff ℝ 1 p.phase :=
  (h.rSmooth.log fun t => (h.rpos t).ne').neg

private theorem phaseDeriv (t : ℝ) : 0 < deriv p.phase t := by
  have hd : HasDerivAt p.phase (-(-p.v t / p.r t)) t :=
    ((h.rDeriv t).log (h.rpos t).ne').neg
  rw [hd.deriv, neg_div, neg_neg]
  exact div_pos (h.vpos t) (h.rpos t)

private theorem phaseMono : StrictMono p.phase := strictMono_of_deriv_pos h.phaseDeriv

private theorem phaseEcho (n : ℕ) (t : ℝ) :
    p.phase (tick p.L n + t) = p.z * tick p.L n + p.phase t := by
  rw [phase, phase, h.rEcho, Real.log_mul (w_ne _ _) (h.rpos _).ne', log_w, neg_add, neg_neg]

private theorem phaseOnto : Function.Surjective p.phase := by
  intro x
  obtain ⟨n, hn⟩ := (((tendsto_tick h.hL).const_mul_atTop h.hz).eventually
    (eventually_ge_atTop (max (p.phase 0-x) (x-p.phase 0)))).exists
  obtain ⟨hn, hn'⟩ := max_le_iff.mp hn
  refine intermediate_value_univ (-(tick p.L n)) (tick p.L n+0)
    h.phaseSmooth.continuous ⟨?_, ?_⟩
  · have he := h.phaseEcho n (-(tick p.L n))
    rw [add_neg_cancel] at he
    rw [he] at hn
    exact (add_le_add_iff_left _).mp (sub_le_iff_le_add.mp hn)
  · rw [h.phaseEcho]
    exact sub_le_iff_le_add.mp hn'

private theorem invSmooth : ContDiff ℝ 1 (Function.invFun p.phase) := by
  let e := (h.phaseMono.orderIsoOfSurjective p.phase h.phaseOnto).toHomeomorph
  exact e.contDiff_symm_deriv (fun t => (h.phaseDeriv t).ne')
    (fun t => (h.phaseSmooth.differentiable one_ne_zero t).hasDerivAt) h.phaseSmooth

private theorem waveSmooth : ContDiff ℝ 1 p.wave :=
  (h.rSmooth.rpow contDiff_const (fun t => (h.rpos t).ne')).mul h.smooth

theorem recordSmooth : ContDiff ℝ 1 p.record.F :=
  h.waveSmooth.comp (h.invSmooth.comp contDiff_id.neg)

theorem wν (t : ℝ) : w p.z t ^ p.record.ν = w p.q t := by
  rw [w_rpow, show p.record.ν*p.z = p.q from div_mul_cancel₀ _ h.hz.ne']

theorem recordPhase (t : ℝ) : p.record.F (-p.phase t) = p.wave t := by
  change p.wave (Function.invFun p.phase (- - _)) = _
  rw [neg_neg, Function.leftInverse_invFun h.phaseMono.injective]

theorem recordLog (t : ℝ) :
    p.record.F (Real.log (p.r t)) = p.r t ^ p.record.ν * p.K t := by
  simpa only [phase, neg_neg] using! h.recordPhase t

private theorem waveEcho (n : ℕ) (t : ℝ) :
    p.wave (tick p.L n + t) = p.wave t := by
  rw [wave, wave, h.rEcho, Real.mul_rpow (w_pos ..).le (h.rpos _).le, w_rpow,
    div_mul_cancel₀ _ h.hz.ne', mul_comm _ (p.r t ^ _), mul_assoc, h.kEcho]

theorem recordEcho (n : ℕ) : Function.Periodic p.record.F (-(p.z * tick p.L n)) := by
  intro x
  obtain ⟨t, ht⟩ := h.phaseOnto (-x)
  rw [show x = -p.phase t from by rw [ht, neg_neg], add_comm, ← neg_add, ← h.phaseEcho,
    h.recordPhase, h.recordPhase, h.waveEcho]

theorem recordGood : p.record.Good := by
  refine ⟨(lt_div_iff₀ h.hz).mpr h.hq,
    ⟨p.z * tick p.L 1, mul_pos h.hz (tick_pos h.hL one_pos), ?_⟩, h.recordSmooth, ?_, ?_⟩
  · simpa only [neg_neg] using (h.recordEcho 1).neg
  · obtain ⟨t, ht⟩ := h.high
    refine ⟨Real.log (p.r t), ?_⟩
    rw [h.recordLog]
    exact mul_pos (Real.rpow_pos_of_pos (h.rpos t) _) ht
  · obtain ⟨t, ht⟩ := h.low
    refine ⟨Real.log (p.r t), ?_⟩
    rw [h.recordLog]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (h.rpos t) _) ht

end Good

/-- Target residual, given `X = (remaining, curvature)`. -/
private def err (d b : ℝ) (X : ℝ × ℝ) :=
  X.1 ^ p.record.ν * X.2 - (d ^ p.record.ν * b) * p.record.F (Real.log X.1 + -Real.log d)

namespace Good

variable {p} (h : p.Good)
include h

private theorem errSmooth (d b : ℝ) {X : ℝ × ℝ} (hX : X.1 ≠ 0) :
    ContDiffAt ℝ 1 (p.err d b) X :=
  ((contDiffAt_fst.rpow contDiffAt_const hX).mul contDiffAt_snd).sub
    (contDiffAt_const.mul (h.recordSmooth.contDiffAt.comp _
      ((contDiffAt_fst.log hX).add contDiffAt_const)))

private theorem errZero {d b : ℝ} (hd : 0 < d) (t : ℝ) :
    p.err d b (d*p.r t, b*p.K t) = 0 := by
  dsimp only [err]
  rw [Real.mul_rpow hd.le (h.rpos _).le, Real.log_mul hd.ne' (h.rpos _).ne',
    add_right_comm, add_neg_cancel, zero_add, h.recordLog, mul_mul_mul_comm, sub_self]

/-- Scale to a window. -/
private theorem errEcho (d b : ℝ) (n : ℕ) {r k : ℝ} (hr : 0 < r) :
    p.err d b (r / w p.z (tick p.L n), w p.q (tick p.L n) * k) =
      p.err d b (r, k) := by
  dsimp only [err]
  rw [Real.div_rpow hr.le (w_pos ..).le, h.wν, ← mul_assoc,
    div_mul_cancel₀ _ (w_ne _ _), Real.log_div hr.ne' (w_ne _ _), log_w,
    sub_add_eq_add_sub, (h.recordEcho n).sub_eq]

end Good

namespace Match

variable {p} {V K : ℝ → ℝ} {η d b : ℝ} (h : p.Match η d b V K)
include h

theorem speed_decay : Decays p.z V := by
  apply decays_of_windows h.hL
  intro n t x hn ht
  have hv := (h.vNear hn ht).left.dom.mul_right (w p.z (tick p.L n))
  simpa only [div_mul_cancel₀ _ (w_ne _ _), one_mul] using hv

private theorem speed_error : Decays (η+p.z) (fun t => V t - d*p.v t) := by
  apply decays_of_windows h.hL
  intro n t x hn ht
  simp only [h.vEcho, w_add]
  refine ((h.vNear hn ht).err.mul_right _).congr (Ev.all ?_)
  intro
  rw [sub_mul, div_mul_cancel₀ _ (w_ne _ _), mul_right_comm, mul_assoc]

section

variable {R : ℝ → ℝ} (hR : Tendsto R atTop (𝓝 0))
    (hR' : ∀ᶠ t in atTop, HasDerivAt R (-V t) t)

include hR hR'

private theorem remaining_error : Decays (η+p.z) (fun t => R t - d*p.r t) := by
  let f t := d*p.r t - R t
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using ((h.toGood.rZero.const_mul d).sub hR)
  have hd : ∀ᶠ t in atTop, HasDerivAt f (V t - d*p.v t) t := by
    filter_upwards [hR'] with t ht
    simpa only [mul_neg, neg_sub_neg] using!
      (((h.toGood.rDeriv t).const_mul d).sub ht)
  simpa only [zero_sub, f, neg_sub] using
    tail_decay (add_pos h.hη h.hz) hd hf h.speed_error

private theorem remaining_near {n : ℋ ℕ} {t : ℋ ℝ} {x : ℝ}
    (hn : Follows n atTop) (ht : Cv t x) :
    Near (w η (tick p.L n)) (R (tick p.L n + t) / w p.z (tick p.L n))
      (d*p.r t) (d*p.r x) := by
  have hn' := tick_follows h.hL hn
  refine Near.of_err (cv_w_zero hn' h.hη)
    ((ht.post h.toGood.rSmooth.continuous.continuousAt).const_mul d) ?_
  apply Gauge.Dom.mul_cancel_right (c := w p.z (tick p.L n)) _ (Ev.all (w_ne _ _))
  simp only [sub_mul, div_mul_cancel₀ _ (w_ne _ _), ← w_add]
  refine ((h.remaining_error hR hR').shift hn' ht).congr (Ev.all ?_)
  intro
  rw [h.toGood.rEcho, ← mul_assoc, mul_right_comm]

/-- Profile error. Put ρ = actual remaining time. -/
theorem estimate (hpos : ∀ᶠ t in atTop, 0 < R t) :
    ∃ A > 0, ∃ B : ℝ, ∃ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ t in atTop,
      |R t ^ p.record.ν * K t - A * p.record.F (Real.log (R t) + B)| ≤ C * R t ^ ε := by
  refine ⟨_, mul_pos (Real.rpow_pos_of_pos h.hd p.record.ν) h.hb, -Real.log d,
    _, div_pos h.hη h.hz, ?_⟩
  let ε := η/p.z
  suffices ∃ C > 0, ∀ᶠ t in atTop, ‖p.err d b (R t, K t)‖ ≤ C * R t ^ ε by
    obtain ⟨C, -, hC⟩ := this
    exact ⟨C, hC⟩
  refine bound_of_dom (hpos.mono fun _ ht => Real.rpow_nonneg ht.le _) ?_
  intro τ hτ
  obtain ⟨n, t, x, hn, ht, rfl⟩ := tick_split h.hL hτ
  have hr := h.remaining_near hR hR' hn ht
  have hx := mul_pos h.hd (h.toGood.rpos x)
  have hk := h.kNear hn ht
  apply Gauge.Dom.trans (a := w η (tick p.L n))
  · -- On this window the residual is smooth and vanishes on model data.
    refine ((hr.prod hk).map (h.toGood.errSmooth d b hx.ne')).err.congr ?_
    evt [hτ.ev hpos] with hpos
    rw [h.toGood.errZero h.hd, sub_zero, h.toGood.errEcho d b n hpos]
  · -- w η ≍ R^ε.
    apply Gauge.Dom.mul_cancel_right (c := (w η (tick p.L n))⁻¹) _
      (Ev.all (inv_ne_zero (w_ne _ _)))
    simp only [mul_inv_cancel₀ (w_ne _ _), ← div_eq_mul_inv]
    refine Cv.lower_dom ?_ (Real.rpow_pos_of_pos hx ε).ne'
    refine Cv.congr_ev (hr.left.rpow_const (Or.inl hx.ne')) ?_
    evt [hτ.ev hpos] with hpos
    rw [Real.div_rpow hpos.le (w_pos ..).le, w_rpow, show ε*p.z = _ from div_mul_cancel₀ _ h.hz.ne']

end

theorem peaksHigh (C : ℝ) : ∃ᶠ t in atTop, C < K t := by
  obtain ⟨x, hx⟩ := h.high
  have hn := tick_follows h.hL follows_n
  apply (hn.atTop_add (cv_const (a := x))).frequently
  apply Eventually.frequently
  evt [((cv_w_zero hn h.toGood.qpos).mul_const C).eventually_lt
    (h.kNear follows_n (cv_const (a := x))).left (by rw [zero_mul]; exact mul_pos h.hb hx)]
    with h
  exact (mul_lt_mul_iff_right₀ (w_pos ..)).mp h

theorem peaksLow (C : ℝ) : ∃ᶠ t in atTop, K t < C := by
  obtain ⟨x, hx⟩ := h.low
  have hn := tick_follows h.hL follows_n
  apply (hn.atTop_add (cv_const (a := x))).frequently
  apply Eventually.frequently
  evt [(h.kNear follows_n (cv_const (a := x))).left.eventually_lt
    ((cv_w_zero hn h.toGood.qpos).mul_const C)
    (by rw [zero_mul]; exact mul_neg_of_pos_of_neg h.hb hx)] with h
  exact (mul_lt_mul_iff_right₀ (w_pos ..)).mp h

end Match
end Pattern
end

/-!
## Affine speed and Kretschmann on emitters
-/

section

open Set Filter Topology

open Ray hiding tick
open Cyl (GField)

theorem kretsch_add (g : GField) (a x : X 4) :
    kretsch (fun y => g (y+a)) x = kretsch g (x+a) := by
  have hc : christ (fun y => g (y+a)) = fun y => christ g (y+a) := by
    funext y
    unfold christ pd
    simp only [fderiv_comp_add_right]
  unfold kretsch riem curvature pd
  simp only [hc, fderiv_comp_add_right]

theorem kretsch_zoom (g : GField) (h : ℝ) {l : ℝ} (hl : 0 < l) (x : X 4) :
    kretsch (zoom g h l) x = l ^ 4 * kretsch g (x + X.cons h 0) := by
  change kretsch ((l^2)⁻¹ • fun y => g (y + X.cons h 0)) x = _
  rw [← inv_pow, kretsch_scale (inv_ne_zero hl.ne'), Pi.smul_apply,
    kretsch_add, inv_inv, smul_eq_mul]

namespace Seed

/-- The affine echo pattern of the marked model ray. -/
def pattern (p : Seed) : Pattern where
  L := p.L
  z := 2*p.c - p.k
  q := 4*p.c
  v t := pace p.g 0 t (p.orb.p t)
  K t := kretsch p.g (p.orb.x t)

namespace OK

variable {p : Seed} (h : p.OK)
include h

theorem orb_det (t : ℝ) : (p.g (p.orb.x t)).det ≠ 0 :=
  (h.orb_good t).metric.metricAt.det

theorem pattern_good : p.pattern.Good := by
  have he : ContDiff ℝ 1 p.orb.x :=
    (event_smooth (k := 1)).comp (contDiff_id.prodMk h.orb_smooth)
  refine ⟨h.hL, h.two_sub, ?_, fun t => (h.orb_good t).tick_pos, ?_, ?_,
    h.high, h.low, ?_, ?_⟩
  · change 2 * (2*p.c-p.k) < 4*p.c
    linarith only [h.hk]
  · exact continuous_iff_continuousAt.mpr (fun t =>
      (h.orb_good t).reg_tick.continuousAt.comp (f := fun t => (t, p.orb.p t))
        (continuous_id.prodMk h.orb_smooth.continuous).continuousAt)
  · refine contDiff_iff_contDiffAt.mpr fun t => ?_
    exact (kretsch_jet.cAt (k := 1) (h.reg _ (h.orb_x_mem t)) (h.orb_det t)).comp
      (f := p.orb.x) t he.contDiffAt
  · intro n t
    let d := tick p.L n
    have hv := pace_zoom (g := p.g) (h := d) (m := 0) (a := t)
      (z := p.orb.p (d+t)) (w_pos p.c d) (w_pos p.k d)
    rw [eff, mul_zero, mul_zero, h.echo n, h.orb_echo n, undil (w_pos ..)] at hv
    dsimp only [pattern]
    rw [h.orb_echo, hv, w_sub,
      show w (2*p.c) d = w p.c d ^2 by rw [w_pow]; norm_num,
      ← mul_assoc, div_mul_div_comm, mul_comm (w p.c d ^2) _, div_self, one_mul]
    exact mul_ne_zero (w_ne _ _) (pow_ne_zero _ (w_ne _ _))
  · intro n t
    let d := tick p.L n
    have he : p.orb.x (d+t) = p.orb.x t + X.cons d 0 := by
      change event (d+t) _ = event _ _ + _
      rw [h.orb_echo n, event_add]
      rfl
    dsimp only [pattern]
    rw [he, show w (4*p.c) d = w p.c d^4 by rw [w_pow]; norm_num,
      ← kretsch_zoom _ _ (w_pos ..), h.echo]

end OK
end Seed

/-! ### Jet operators with joint parameters -/

section

variable {P E F H ι : Type} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : P → ℝ → E → F} {p : P} {x : ℝ × E} {k : ℕ∞}

private theorem joint_pds (v : List ι)
    (hf : Joint (k+v.length) (fun q z => f q z.1 z.2) p x) :
    Joint k (fun q z => pds v (f q z.1) z.2) p x := by
  induction v generalizing k with
  | nil => exact hf.of_le le_self_add
  | cons i v ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1, ← add_assoc] at hf
    obtain ⟨_, he, hj⟩ := joint_succ_iff.mp (ih hf)
    have h : Joint k (fun q => pd (Sum.inr i) (fun z : ℝ × E => pds v (f q z.1) z.2)) p x :=
      hj.clm_apply joint_const
    refine h.congr ?_
    filter_upwards [he] with z hz
    exact (pd_inr i hz).symm

private theorem joint_jet [Fintype ι] {n : ℕ} {U : Set F} {J : (E → F) → E → H}
    (h : IsJetOp n U J) (hf : Joint (k+n) (fun q z => f q z.1 z.2) p x)
    (hx : f p x.1 x.2 ∈ U) :
    Joint k (fun q z => J (f q z.1) z.2) p x := by
  have hj : Joint k (fun q z => tape n (f q z.1) z.2) p x :=
    joint_pi.mpr fun v => joint_pds v.val (hf.of_le
      (add_le_add le_rfl (Nat.cast_le.mpr v.property)))
  refine (hj.post (CAt.lower (h.reg (j := tape n (f p x.1) x.2) hx) le_top)).congr ?_
  filter_upwards [(hf.of_le (show (n : ℕ∞) ≤ k+n from le_add_self)).eventually (by simp),
    hf.continuousAt.eventually (h.isOpen.mem_nhds hx)] with z hz hx
  refine (h.lift_tape ?_ hx).symm
  exact hz.contDiffAt.comp (f := fun y => (z.2.1, y)) z.2.2
    (contDiffAt_const.prodMk contDiffAt_id)

end

private theorem near_mul {s x y : ℋ ℝ} {a : ℝ}
    (h : Near s x y a) (c : ℝ) : Near s (c*x) (c*y) (c*a) :=
  h.map (f := fun r => c*r) (contDiffAt_const.mul contDiffAt_id)

namespace Scene.OK

variable {s : Scene} (h : s.OK) {m a : ℝ} {Z : ℝ → State} (hz : s.Emits m a Z)

include h in
theorem joint_curv {x : X 4} (hx : x ∈ Cyl.tube 0.45) :
    Joint 1 (fun q z => kretsch (s.frame q z.1) z.2) ⊤ (0, x) := by
  refine joint_jet kretsch_jet (h.frame_joint hx 0) ?_
  rw [frame_top]
  have ht := h.model.temp (mem_univ (x 0)) (x := X.tail x) hx
  rw [X.cons_tail] at ht
  exact ht.metricAt.det

include h in
/-- Curvature scaling on late windows, with tracking rate. -/
theorem near_kretsch {n : ℋ ℕ} (hn : Follows n atTop) {x : X 4}
    (hx : x ∈ Cyl.tube 0.45)
    {y z : ℋ (X 4)} (hnear : Near (w s.η (tick s.L n)) y z x) :
    Near (w s.η (tick s.L n))
      (w (4*s.c) (tick s.L n) * kretsch s.G (y + X.cons (tick s.L n) 0))
      ((s.C^4)⁻¹ * kretsch s.g z) ((s.C^4)⁻¹ * kretsch s.g x) := by
  have hk := ((h.near_step hn).prod hnear).joint (h.joint_curv hx) (cv_enat hn)
  simp only [frame_zero, frame_view] at hk
  refine (near_mul hk _).congr ?_ (by evt []; rfl)
  evt []
  rw [view, kretsch_zoom _ _ (h.scale_pos _), scale, mul_pow,
    mul_assoc (s.C^4) _ _, inv_mul_cancel_left₀ (pow_ne_zero _ h.hC.ne'), w_pow]
  norm_num

section

variable {n : ℋ ℕ} {t : ℋ ℝ} {x : ℝ} (hn : Follows n atTop) (ht : Cv t x)
include hz hn ht

theorem near_event :
    Near (w s.η (tick s.L n)) (event t (Z (tick s.L n+t))) (s.orb.x t) (s.orb.x x) :=
  ((Near.same ht).prod (hz.close hn ht)).map event_smooth.contDiffAt

include h

private theorem near_speed :
    Near (w s.η (tick s.L n))
      (pace s.G m (tick s.L n+t) (Z (tick s.L n+t)) / w (2*s.c-s.k) (tick s.L n))
      (s.C^2/a * pace s.g 0 t (s.orb.p t)) (s.C^2/a * pace s.g 0 x (s.orb.p x)) := by
  have hj := h.frame_joint (h.orb_x_mem x) 0
  have hg := ((h.near_step hn).prod (near_event hz hn ht)).joint
    (hj.of_le (by decide)) (cv_enat hn)
  simp only [frame_zero, frame_view] at hg
  have hi := hg.prod ((h.near_eff hn m a).prod ((hz.close hn ht).map contDiffAt_snd))
  have hb := h.orb_good x
  have hc : CAt 1 (fun q => clock q.1 q.2.1 q.2.2)
      (s.g (s.orb.x x), 0, (s.orb.p x).2) :=
    CAt.lower (clock_reg hb.metric.temporal hb.rad) le_top
  refine (near_mul (hi.map hc) _).congr ?_ (by evt []; rfl)
  evt []
  change _ * pace (s.view n) _ t (dil (s.tone a (tick s.L n))⁻¹ _) = _
  rw [view, pace_zoom (h.scale_pos _) (s.tone_pos hz.amp _),
    scale, tone, mul_pow, w_sub, show w (2*s.c) (tick s.L n) = w s.c (tick s.L n)^2 by
      rw [w_pow]; norm_num]
  rw [← mul_assoc, mul_div_mul_comm, ← mul_assoc, div_mul_div_cancel₀ hz.amp.ne',
    div_self (pow_ne_zero _ h.hC.ne'), one_mul, mul_comm, div_eq_mul_inv _ (_/_), inv_div]

end

include h hz

theorem reading :
    s.toSeed.pattern.Match s.η (s.C^2/a) (s.C^4)⁻¹ (fun t => pace s.G m t (Z t))
      (fun t => kretsch s.G (event t (Z t))) := by
  refine ⟨h.pattern_good, h.hη, div_pos (pow_pos h.hC _) hz.amp, inv_pos.mpr (pow_pos h.hC _),
    fun hn ht => h.near_speed hz hn ht, fun hn ht => ?_⟩
  simpa only [event_add] using! h.near_kretsch hn (h.orb_x_mem _) (near_event hz hn ht)

end Scene.OK
end

/-!
## Flights to the tip in affine parametrization

A `Flight` bundles a ray solution staying in the core from time T
onwards. Its clock `r` has range [0, life); inverting gives `τ` and
an affinely parametrized coordinate geodesic.

This file also converts Jacobi crushing to that parametrization.
-/

open Set Filter Topology

open Ray hiding tick

/-- A ray staying in the core from time T onwards. -/
structure Flight (s : Scene) (m T : ℝ) where
  Z : ℝ → State
  ok : s.OK
  stays : Stays s.G m Z T

namespace Flight

variable {s : Scene} {m T u v t : ℝ} (f : Flight s m T)

/-- Affine clock; unlike `Pattern.r`, this one's increasing. -/
def r (t : ℝ) := affine s.G (mass m) T t (f.Z T)
def life := limUnder atTop f.r
def τ := sliceTime s.G (mass m) T (f.Z T)

theorem deriv (ht : T ≤ t) : HasDerivAt f.r (pace s.G m t (f.Z t)) t := by
  rw [← f.stays.flow_eq (s := T) le_rfl ht]
  exact (f.stays.flows le_rfl ht).affine_hasDerivAt

theorem deriv_ev : ∀ᶠ t in atTop, HasDerivAt f.r (pace s.G m t (f.Z t)) t :=
  (eventually_ge_atTop _).mono fun _ => f.deriv

theorem tendsto : Tendsto f.r atTop (𝓝 f.life) := by
  obtain ⟨b, hb, _⟩ := tail f.ok.hc f.deriv_ev (f.ok.pace_decay f.stays)
  rwa [life, hb.limUnder_eq]

theorem mono : StrictMonoOn f.r (Ici T) :=
  affine_mono.mono fun _ h => f.stays.flows le_rfl h

theorem start : f.r T = 0 := affine_self

theorem lt (ht : T ≤ t) : f.r t < f.life := by
  obtain ⟨u, hu⟩ := exists_gt t
  refine (f.mono ht (ht.trans hu.le) hu).trans_le (ge_of_tendsto f.tendsto ?_)
  filter_upwards [eventually_ge_atTop u] with v hv
  exact f.mono.monotoneOn (ht.trans hu.le) (ht.trans (hu.le.trans hv)) hv

def span : Set ℝ := Ico 0 f.life

theorem r_mem (ht : T ≤ t) : f.r t ∈ f.span :=
  ⟨f.start ▸ (f.mono.monotoneOn self_mem_Ici ht ht), f.lt ht⟩

theorem life_pos : 0 < f.life := f.start ▸ f.lt le_rfl
theorem zero_mem : 0 ∈ f.span := ⟨le_rfl, f.life_pos⟩
theorem left : f.span ∈ 𝓝[<] f.life := Ico_mem_nhdsLT f.life_pos

theorem tendsto_left : Tendsto f.r atTop (𝓝[<] f.life) :=
  tendsto_nhdsWithin_iff.mpr ⟨f.tendsto, (eventually_ge_atTop _).mono fun _ => f.lt⟩

theorem τ_r (ht : T ≤ t) : f.τ (f.r t) = t :=
  (f.stays.flows le_rfl ht).sliceTime_affine

theorem τ_zero : f.τ 0 = T := f.start ▸ f.τ_r le_rfl

theorem exists_gt_r (hu : u ∈ f.span) : ∃ t, T ≤ t ∧ u < f.r t :=
  ((eventually_ge_atTop _).and (f.tendsto.eventually (lt_mem_nhds hu.2))).exists

theorem τ_mem' (hu : u ∈ f.span) : T ≤ f.τ u ∧ f.r (f.τ u) = u := by
  obtain ⟨t, ht, htu⟩ := f.exists_gt_r hu
  obtain ⟨h, e⟩ := (f.stays.flows le_rfl ht).sliceTime_mem
    (Icc_subset_uIcc ⟨hu.1, htu.le⟩)
  rw [uIcc_of_le ht] at h
  exact ⟨h.1, e⟩

theorem τ_mem (hu : u ∈ f.span) : T ≤ f.τ u := (f.τ_mem' hu).1

theorem r_τ (hu : u ∈ f.span) : f.r (f.τ u) = u := (f.τ_mem' hu).2

theorem τ_mono : StrictMonoOn f.τ f.span := by
  intro u hu v hv huv
  by_contra! h
  have h' := f.mono.monotoneOn (f.τ_mem hv) (f.τ_mem hu) h
  rw [f.r_τ hu, f.r_τ hv] at h'
  exact huv.not_ge h'

theorem τ_late : Tendsto f.τ (𝓝[<] f.life) atTop := by
  refine tendsto_atTop.2 fun t => ?_
  let a := max T t
  have ha : T ≤ a := le_max_left ..
  filter_upwards [f.left, Ioo_mem_nhdsLT (f.lt ha)] with u hu hau
  have h := f.τ_mono (f.r_mem ha) hu hau.1
  rw [f.τ_r ha] at h
  exact (le_max_right ..).trans h.le

def x (u : ℝ) := event (f.τ u) (f.Z (f.τ u))
def vel (u : ℝ) := velocity s.G (mass m) (f.τ u) (f.Z (f.τ u))

theorem time (u : ℝ) : f.x u 0 = f.τ u := event_time ..

theorem good (hu : u ∈ f.span) : Ray.Good s.G (mass m) (f.τ u) (f.Z (f.τ u)) :=
  f.stays.sol.good _ (f.τ_mem hu)

theorem pos (hu : u ∈ f.span) : 0 < f.vel u 0 := (f.good hu).velocity_pos

theorem norm (hu : u ∈ f.span) : (s.G (f.x u)).bil (f.vel u) (f.vel u) = -m :=
  (f.good hu).bil_velocity

theorem temp (hu : u ∈ f.span) : TemporalAt 2 s.G (f.x u) := (f.good hu).metric

theorem momentum (hu : u ∈ f.span) :
    X.tail ((s.G (f.x u)).mv (f.vel u)) = (f.Z (f.τ u)).2 := by
  rw [x, vel, (f.good hu).mv_velocity]
  exact X.tail_cons ..

theorem state_eq (hu : u ∈ f.span) :
    state s.G (f.x u) (f.vel u) = f.Z (f.τ u) :=
  Prod.ext rfl (f.momentum hu)

theorem geodesic : Coord.Geodesic s.G f.x f.vel f.span := by
  apply Coord.geodesic_iff.mpr
  intro u hu
  obtain ⟨t, ht, hut⟩ := f.exists_gt_r hu
  have sub : Icc 0 (f.r t) ⊆ f.span := fun v h => ⟨h.1, h.2.trans_lt (f.lt ht)⟩
  have h : Coord.Geodesic s.G f.x f.vel (Icc 0 (f.r t)) := by
    have hg := (f.stays.flows le_rfl ht).geodesic
    dsimp only at hg
    refine (hg.mono Icc_subset_uIcc).congr (fun v hv => ?_) (fun v hv => ?_)
    · exact congrArg (event _) (f.stays.flow_eq le_rfl (f.τ_mem (sub hv)))
    · exact congrArg (velocity s.G (mass m) _) (f.stays.flow_eq le_rfl (f.τ_mem (sub hv)))
  refine ((Coord.geodesic_iff.mp h) _ ⟨hu.1, hut.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hut)]
  exact fun _ hv hvt => ⟨hv.1, hvt.le⟩

theorem future (hu : u ∈ f.span) : Future (s.G (f.x u)) dtCov (f.vel u) :=
  future_vel (f.temp hu).eventually_temporal.self_of_nhds f.stays.nonneg _

theorem nonzero (hu : u ∈ f.span) : f.vel u ≠ 0 := by
  intro he
  have hv := f.pos hu
  rw [he] at hv
  exact lt_irrefl _ hv

section Crushing

theorem symm (hu : u ∈ f.span) : (s.G (f.x u)).Symm :=
  (f.temp hu).metricAt.symm.self_of_nhds

theorem sub {a : ℝ} (ha : a ∈ f.span) : Ioo a f.life ⊆ f.span :=
  fun _ hv => ⟨ha.1.trans hv.1.le, hv.2⟩

variable {J K : ℝ → X 4} {a : ℝ} (ha : a ∈ f.span)
  (hj : Coord.Jacobi s.G f.x f.vel J K (Ioo a f.life))
  (ho : ∀ u ∈ Ioo a f.life, (s.G (f.x u)).bil (J u) (f.vel u) = 0)
include ha hj ho

private theorem orthogonal (hu : u ∈ Ioo a f.life) :
    (s.G (f.x u)).bil (f.vel u) (K u) = 0 := by
  obtain ⟨v, huv, hv⟩ := exists_between hu.2
  have hv' : v ∈ Ioo a f.life := ⟨hu.1.trans huv, hv⟩
  have h := (hj.pair_vel (f.geodesic.mono (f.sub ha))
    (fun _ hx => (f.temp (f.sub ha hx)).metricAt) ordConnected_Ioo hu hv').2
  rw [(f.symm (f.sub ha hv')).bil, (f.symm (f.sub ha hu)).bil _ (J u),
    ho _ hv', ho _ hu, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (sub_pos.mpr huv).ne'

private def displacement (J K : ℝ → X 4) (t : ℝ) : State :=
  variation s.G (f.x (f.r t)) (f.vel (f.r t)) (J (f.r t)) (K (f.r t))

private theorem varies : s.Variation m f.Z (f.displacement J K) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    ((eventually_ge_atTop T).and (f.tendsto_left.eventually (Ioo_mem_nhdsLT ha.2)))
  refine ⟨A, fun x y hx hy => ?_⟩
  obtain ⟨hx', hx''⟩ := hA x hx
  obtain ⟨hy', hy''⟩ := hA y hy
  have hsub := ordConnected_Ioo.uIcc_subset hx'' hy''
  have hs := hsub.trans (f.sub ha)
  have h := variation_flow (fun _ h => f.temp (hs h)) (f.geodesic.mono hs)
    (hj.mono hsub) (f.norm (f.r_mem hx')) (fun _ h => f.pos (hs h))
    (f.orthogonal ha hj ho hx'')
  dsimp only at h
  rw [f.time, f.time, f.state_eq (f.r_mem hx'), f.τ_r hx', f.τ_r hy'] at h
  exact h

end Crushing

private theorem recover (J K : ℝ → X 4) (hu : u ∈ f.span) :
    X.cons 0 (f.displacement J K (f.τ u)).1 =
      J u - (J u 0 / f.vel u 0) • f.vel u := by
  rw [displacement, f.r_τ hu]
  set j := J u - (J u 0 / f.vel u 0) • f.vel u
  have h : j 0 = 0 := by
    change J u 0 - _ / _ * _ = _
    rw [div_mul_cancel₀ _ (f.pos hu).ne', sub_self]
  rw [← h]
  exact X.cons_tail j

/-- This flight shadows the marked orbit, with some amplitude. -/
def Echo (f : Flight s m 0) : Prop := ∃ a, s.Emits m a f.Z

theorem Echo.crushed {f : Flight s m 0} (he : f.Echo) {d : ℕ}
    (hd : 2 ≤ d) (hd' : d ≤ 4) {a : ℝ} (ha : a ∈ f.span)
    {J K : Fin d → ℝ → X 4}
    (hj : ∀ i, Coord.Jacobi s.G f.x f.vel (J i) (K i) (Ioo a f.life))
    (ho : ∀ i, ∀ u ∈ Ioo a f.life, (s.G (f.x u)).bil (J i u) (f.vel u) = 0) :
    Tendsto (fun u => Mat.det fun i j => (s.G (f.x u)).bil (J i u) (J j u))
      (𝓝[<] f.life) (𝓝 0) := by
  obtain ⟨_, he⟩ := he
  refine ((f.ok.crush he hd hd' (fun i => f.varies ha (hj i) (ho i))).comp f.τ_late).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ha.2] with u hu
  apply congrArg Mat.det
  funext i j
  have h := f.sub ha hu
  exact rest_eq (f.symm h) (f.norm h) (f.momentum h) (f.recover _ _ h)
    (f.recover _ _ h) (ho i u hu) (ho j u hu)

theorem lower (f : Flight s 0 T) {b : ℝ} (hb : b < s.c)
    (hd : Decays b (fun t => freq (f.Z t))) :
    ∃ C > 0, ∀ᶠ t in atTop, C * w (2*s.c-b) t ≤ f.life - f.r t := by
  obtain ⟨C, hC, h⟩ := f.ok.pace_lower f.stays hd
  have ha : 0 < 2*s.c-b := by linarith only [f.ok.hc, hb]
  exact ⟨_, div_pos hC ha, lower_tail ha f.deriv_ev f.tendsto h⟩

namespace Echo

variable {f : Flight s m 0} (he : f.Echo)
include he

theorem upper :
    ∃ C > 0, ∀ᶠ u in 𝓝[<] f.life, f.life - u ≤ C * w (2*s.c-s.k) (f.τ u) := by
  obtain ⟨_, h⟩ := he
  obtain ⟨C, hC, hc⟩ := tail_decay f.ok.two_sub f.deriv_ev f.tendsto (f.ok.reading h).speed_decay
  refine ⟨_, hC, ?_⟩
  filter_upwards [f.left, f.τ_late.eventually hc] with u hu h
  rw [f.r_τ hu] at h
  exact (le_abs_self _).trans h

variable {K : ℝ → ℝ} (hK : ∀ u ∈ f.span, K u = kretsch s.G (f.x u))
include hK

omit he in
private theorem peak (p : ℝ → Prop) (h : ∃ᶠ t in atTop, p (kretsch s.G (event t (f.Z t)))) :
    ∃ᶠ u in 𝓝[<] f.life, p (K u) := by
  refine f.tendsto_left.frequently ((h.and_eventually (eventually_ge_atTop 0)).mono ?_)
  rintro t ⟨ht, ht'⟩
  rwa [hK _ (f.r_mem ht'), x, f.τ_r ht']

theorem high (C : ℝ) : ∃ᶠ u in 𝓝[<] f.life, C < K u := by
  obtain ⟨_, h⟩ := he
  exact peak hK (C < ·) ((f.ok.reading h).peaksHigh C)

theorem low (C : ℝ) : ∃ᶠ u in 𝓝[<] f.life, K u < C := by
  obtain ⟨_, h⟩ := he
  exact peak hK (· < C) ((f.ok.reading h).peaksLow C)

theorem fits : let R := s.pattern.record
    ∃ A > 0, ∃ B : ℝ, ∃ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    |ρ ^ R.ν * K (f.life - ρ) - A * R.F (Real.log ρ + B)| ≤ C * ρ ^ ε := by
  obtain ⟨_, h⟩ := he
  have hr : Tendsto (fun t => f.life - f.r t) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := f.life)).sub f.tendsto
  obtain ⟨A, hA, B, ε, hε, C, hc⟩ := (f.ok.reading h).estimate hr
    (f.deriv_ev.mono fun _ hd => hd.const_sub _)
    ((eventually_ge_atTop _).mono fun _ ht => sub_pos.mpr (f.lt ht))
  refine ⟨A, hA, B, ε, hε, C, ?_⟩
  have hu : Tendsto (fun ρ => f.life - ρ) (𝓝[>] (0 : ℝ)) (𝓝[<] f.life) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [show 𝓝 f.life = 𝓝 (f.life - 0) by rw [sub_zero]]
      exact tendsto_const_nhds.sub (tendsto_id'.mpr nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with _ h using sub_lt_self f.life (mem_Ioi.mp h)
  filter_upwards [hu.eventually f.left, hu.eventually (f.τ_late.eventually hc)] with ρ hρ h
  rw [f.r_τ hρ, sub_sub_cancel] at h
  rw [hK _ hρ]
  exact h

end Echo
end Flight

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tip
