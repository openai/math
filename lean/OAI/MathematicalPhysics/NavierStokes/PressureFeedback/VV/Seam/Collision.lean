module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Rotor
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Panel
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Slant
import OAI.Analysis.AsymptoticField.ChangeOfChart
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.VV.Seam

open Analysis.AsymptoticField Set Cadence BufferedCylinder LaunchDepth WindingPlacement LaunchLabels
open LaunchLabels.Address
open MovingDomain hiding disk
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

@[expose] public section

variable [k : Params] [Act]

/-- Pricing at depth d. `ledger` is the local arithmetic for most estimates. -/
structure Gear (r : Run) (H d : ℝ) : Prop where
  ledger : 1 < r.P ∧ 1 ≤ H ∧ r.P ^ 64 ≤ r.bill ∧ H * r.bill ≤ d
  long : d ≤ r.depth
  neck : Real.exp rNeck ≤ d
  low : Real.exp (k.B 400) ≤ H ∧ Real.exp (k.B 400) ≤ r.P
  high : r.bill ≤ Real.exp (k.B 799.2)

section schedule
variable [Day] [Hall] [Encore] [GridOK]

theorem order (r : Run) : r.start ≤ r.stop ∧ r.stop ≤ t2.m := by
  cases r with
  | first => exact ⟨GridOK.v.lt.le, le_rfl⟩
  | second => exact ⟨Nat.zero_le _, GridOK.v.lt.le⟩

variable [Separated k]

private theorem schedule : Gearing t2 R₂ :=
  gearing _ (le_trans (by tfast) GridOK.timed₂.mesh_min)
    (show 1 ≤ Real.exp rNeck by tfast)

omit [GridOK] [Separated k] in
private theorem bottom : R₂ t2.m = Real.exp rNeck := by
  change R₂ Act.loom.passes = _
  simp [R₂]

private theorem endpoint (r : Run) :
    r.maxRate * r.bill ≤ R₂ r.stop := by
  cases r with
  | first =>
    rw [show Run.first.stop = t2.m from rfl, bottom]
    tfast
  | second => exact le_trans (by tfast) GridOK.v.lo

variable {r : Run} {H : ℝ} {i : ℕ}

theorem gear (h : r.pays H) (hi : i ∈ r.gates) : Gear r H (R₂ i) where
  ledger := ⟨by cases r <;> tfast, le_trans (by tfast) h.1, by cases r <;> tfast,
    (mul_le_mul_of_nonneg_right h.2 (by cases r <;> tfast)).trans
      ((endpoint r).trans (schedule.anti hi.2))⟩
  long := schedule.anti hi.1
  neck := bottom ▸ schedule.anti (hi.2.trans (order r).2)
  low := ⟨h.1, by cases r <;> tfast⟩
  high := by cases r <;> tfast

theorem ratio (r : Run) (hi : i < t2.m) :
    R₂ (i + 1) ≤ R₂ i ∧ R₂ i ≤ R₂ (i + 1) * r.P := by
  refine ⟨schedule.anti (Nat.le_succ _), ?_⟩
  rw [schedule.step hi]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt GridOK.timed₂.mesh).trans
    (by cases r <;> tfast)) (zero_le_one.trans (schedule.one_le _))

end schedule

abbrev width (r : Run) (d : ℝ) := (r.P ^ 6 * d ^ 2)⁻¹

/-- Collar directions for error estimates at this seam. -/
abbrev probes (r : Run) (H d : ℝ) := window H⁻¹ (width r d)

namespace Gear

variable {r : Run} {H d : ℝ} (g : Gear r H d)
include g

lemma one : 1 ≤ r.P := g.ledger.1.le
lemma one_h : 1 ≤ H := g.ledger.2.1
lemma h_pos : 0 < H := zero_lt_one.trans_le g.one_h
lemma p_pos : 0 < r.P := zero_lt_one.trans_le g.one
lemma bill : r.P ^ 6 ≤ r.bill :=
  (pow_le_pow_right₀ g.one (by decide : 6 ≤ 64)).trans g.ledger.2.2.1
lemma b_pos : 0 < r.bill := (pow_pos g.p_pos _).trans_le g.bill
lemma positive : 0 < d := (Real.exp_pos _).trans_le g.neck
lemma width_pos : 0 < width r d :=
  inv_pos.mpr (mul_pos (pow_pos g.p_pos _) (pow_pos g.positive _))
lemma width_le : width r d ≤ H⁻¹ := by trop [g.ledger]

variable [Address] [Hall] [AddressOK]

lemma interp [Separated k] {v A B} {f : AsymptoticVector3 → AsymptoticVector2}
    (hv : v ≤ H⁻¹) (hf : RegularOn f disk)
    (rough : ∀ p ∈ disk, JetBound (window H⁻¹ v) f p B) (fine : ∀ p ∈ disk, ‖f p‖ ≤ A) :
    ∀ p ∈ disk, JetBound (window H⁻¹ v) f p A := by
  refine hf.interp AddressOK.region.isOpen .rfl (JetThick.step ?_) rough fine
  intro x hx y hy t ht
  apply AddressOK.margin hx
  rw [add_sub_cancel_left]
  refine um_smul_left ht.le (le_trans ?_
    ((inv_anti₀ (Real.exp_pos _) g.low.1).trans (by tfast)))
  rw [norm_asymptoticVector3]
  exact max_le hy.1 (hy.2.trans hv)

end Gear

lemma lift [Address] [Hall] [AddressOK] [Day] {r : Run} (H : ℝ) {d : ℝ}
    {T} (b : Bias (r.P ^ 6) d T) {p} (hp : p ∈ disk) :
    JetBound (probes r H d) (fun x => T (x 2)) p (r.P ^ 6 / Real.exp rNeck) :=
  (b.jets (AddressOK.axis hp)).comp_linear
    (ContinuousLinearMap.proj 2 : AsymptoticVector3 →L[𝓡] 𝓡) (fun _ hx => hx.2)

/-! The receipt for one seam crossing (or the final unshift).
We will compose these forwards while subtracting their biases backwards. -/

structure Crossing [Day] [Address] (r : Run) (H d : ℝ) (z : Rotor) : Prop where
  bias : Bias (r.P ^ 6) d z.bias
  place : Place disk z.send
  onto : BijOn z.send disk disk
  holds : EqOn z.send id (disk ∩ active)
  err {p} : p ∈ disk → JetBound (probes r H d) z.err p (r.P ^ 4 / d ^ 2)
  hop {p} : p ∈ disk → JetBound (probes r H d) z.hop p (r.P / d ^ 4)

end

/-!
## Gain

Off the receptive slices there is clearance from the active placements.
The projected velocity is harmonic there. Thus on a near-horizontal label
slice the ODE right-hand side varies less, by about an inverse depth.
-/

section

open Metric

lemma vacuum_lip [NearlyInternal.ColKernelTheory]
    {w : AsymptoticVector3 → AsymptoticVector3} (hw : Regular w) (hc : BoundedSupport w) {A}
    (hA : ∀ y, ‖w y‖ ≤ A)
    {x y : AsymptoticVector3} {r} (hy : ‖y - x‖ < r) (hz : EqOn w (fun _ => 0) (ball x r)) :
    ‖NearlyInternal.cLeray w y - NearlyInternal.cLeray w x‖ ≤ ‖y - x‖ * (A / r) := by
  have hr := (norm_nonneg _).trans_lt hy
  have rr := (NearlyInternal.cLeray_op.reg hw hc).mono (subset_univ (ball x r))
  refine rr.lip_of_cjet isOpen_ball ?_ hr (fun z hh => NearlyInternal.cjet_vacuum hr ?_ ?_ ?_
    (fun _ _ => NearlyInternal.cLeray_op.contraction hw hc hA _))
  · exact fun _ => seg_ball (by rwa [mem_ball, dist_eq_norm])
  · rwa [← IsUltrametricDist.ball_eq_of_mem hh]
  · exact fun _ _ => congrFun (NearlyInternal.cdiv_cLeray hw hc) _
  · rw [← IsUltrametricDist.ball_eq_of_mem hh, NearlyInternal.ccurl_cLeray hw hc]
    exact fun _ hu => (ccurl_congr (hz.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu))).trans
      (ccurl_const ..)

variable [k : Params] [Hall] [Act] [Address] [Separated k] [AddressOK]

namespace Gear

variable {r : Run} {H d : ℝ} (g : Gear r H d) {z : 𝓡} {p : AsymptoticVector3}
include g

/-- Segment to an axis point (even with slight vertical offset). -/
lemma radial (hp : p ∈ disk) (hz : ‖p 2 - z‖ ≤ r.P / d ^ 4)
    {s : 𝓡} (hs : s ∈ Icc (0 : 𝓡) 1) :
    mk3 0 z + s • (p - mk3 0 z) ∈ disk := by
  apply AddressOK.margin (AddressOK.radial hp s hs)
  rw [norm_asymptoticVector3, map_sub, map_add, map_smul, map_sub, hor_mk3, hor_mk3,
    sub_zero, zero_add, sub_self, norm_zero]
  refine max_le (Real.exp_pos _).le (le_trans ?_ (show r.P / d ^ 4 ≤ _ by
    trop [g.ledger, g.neck]))
  change ‖z + s * (p 2 - z) - p 2‖ ≤ _
  rw [add_sub_right_comm]
  exact um_add (um_symm hz) (um_mul_left (col_unit_le hs) hz)

/-- Motion along that segment for a field controlled in pure chart scales.
We gain: the segment is short even after stretching by `d / r.P`. -/
lemma motion {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : 𝓡 × AsymptoticVector3 → Y} {J} (op : IsOpen J) (rf : RegularOn f (J ×ˢ disk))
    {t} (ht : t ∈ J)
    {A} (jets : ∀ q ∈ disk, JetBound (widePanel d) f (t, q) A)
    (hp : p ∈ disk) (hz : ‖p 2 - z‖ ≤ r.P / d ^ 4) :
    ‖f (t, p) - f (t, mk3 0 z)‖ ≤ A / (d / r.P) := by
  let v : 𝓡 × AsymptoticVector3 := (0, p - mk3 0 z)
  let c := Geo.rod (d / r.P)
  have e : ‖c‖ = d / r.P := Geo.norm_rod (div_pos g.positive g.p_pos)
  have mem : c • v ∈ widePanel d := by
    have h : 1 ≤ r.P * spaceW := by trop [g.low.2]
    refine ⟨?_, ?_, ?_⟩
    · change ‖c * (0 : 𝓡)‖ ≤ _
      rw [mul_zero, norm_zero]; exact (Real.exp_pos _).le
    · change ‖hor (c • (p - mk3 0 z))‖ ≤ _
      rw [map_smul, map_sub, hor_mk3, sub_zero, norm_smul, e]
      trop [h, g.p_pos, g.positive, AddressOK.narrow hp]
    · change ‖c * (p 2 - z)‖ ≤ _
      rw [norm_mul, e]
      trop [h, g.ledger, hz]
  rw [show (t, p) = (t, mk3 0 z) + v by simp [v], ← e]
  have path (s : 𝓡) : (t, mk3 0 z) + s • v = (t, mk3 0 z + s • (p - mk3 0 z)) :=
    Prod.ext (by simp [v]) rfl
  refine rf.step (op.prod AddressOK.region.isOpen) (fun s hs => ?_) (fun s hs => ?_)
  · rw [path]; exact ⟨ht, g.radial hp hz hs⟩
  · rw [path]
    have hp' := g.radial hp hz hs
    exact ((jets _ hp').dirDerivWithin_of_smul_mem (Geo.rod_ne _) mem).norm

variable {S : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {J : Set 𝓡} {t : 𝓡}

/-- Jacobian inverse of pure placement. Use adjugate to price its variation
by positive derivatives of the placement. -/
lemma inverse_motion (op : IsOpen J) (rs : RegularOn (Function.uncurry S) (J ×ˢ disk))
    (ht : t ∈ J) (c : Clarity d S t)
    (hp : p ∈ disk) (hz : ‖p 2 - z‖ ≤ r.P / d ^ 4) (hz' : mk3 0 z ∈ disk) :
    ‖(jacobianWithin univ (S t) p)⁻¹‖ ≤ d * r.P ∧
    ‖(jacobianWithin univ (S t) p)⁻¹ - (jacobianWithin univ (S t) (mk3 0 z))⁻¹‖ ≤ r.P ^ 2 := by
  let A := fun x => Geo.scale d * (Geo.fb (Function.uncurry S) d x).adjugate
  have eq {x} (hx : x ∈ disk) : (jacobianWithin univ (S t) x)⁻¹ = A (t, x) := by
    rw [← Geo.scale_inv_bar d,
      inv_of_det_one ((Geo.det_bar _ _).trans (c.det hx))]
    rfl
  have reg : RegularOn A (J ×ˢ disk) :=
    (RegularOn.const _).matMul (Geo.reg_fb rs (op.prod AddressOK.region.isOpen) d).adjugate
  have jet : ∀ x ∈ disk, JetBound (widePanel d) A (t, x) (d * r.P) :=
    fun _ hx => (JetBound.const_of (Geo.norm_scale_le c.depth)).matMul
      ((c.bar hx).adjugate.mono (le_trans (by tfast) g.low.2))
  rw [eq hp, eq hz']
  exact ⟨(jet _ hp).norm, (g.motion op reg ht jet hp hz).trans (by trop [g.p_pos, g.positive])⟩

end Gear

/-- Right-hand side as a function of *current* label. -/
def rhs (S w : AsymptoticVector3 → AsymptoticVector3) (p : AsymptoticVector3) :=
  (jacobianWithin univ S p)⁻¹ *ᵥ NearlyInternal.cLeray w (S p)

namespace Gear

variable [NearlyInternal.ColKernelTheory]
variable {r : Run} {H d : ℝ} (g : Gear r H d) {z : 𝓡} {p : AsymptoticVector3}
include g

lemma rhs_motion {S : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {J t}
    (op : IsOpen J) (rs : RegularOn (Function.uncurry S) (J ×ˢ disk))
    (ht : t ∈ J) (c : Clarity d S t) {w}
    (rw : Regular w) (hw : BoundedSupport w) (bound : ∀ x, ‖w x‖ ≤ r.P / d ^ 2)
    (off : EqOn w (fun _ => (0 : AsymptoticVector3)) (ball (S t (mk3 0 z)) gapW))
    (hp : p ∈ disk) (hz : ‖p 2 - z‖ ≤ r.P / d ^ 4) (hz' : mk3 0 z ∈ disk) :
    ‖rhs (S t) w p - rhs (S t) w (mk3 0 z)‖ ≤ r.P ^ 4 / d ^ 2 := by
  obtain ⟨cost, change⟩ := g.inverse_motion op rs ht c hp hz hz'
  let p₀ := mk3 0 z
  have tiny : ‖S t p - S t p₀‖ ≤ 1 / (d / r.P) :=
    g.motion op rs ht (fun _ hx => c.jet hx) hp hz
  have step : gapW⁻¹ ≤ r.P := le_trans (by tfast) g.low.2
  unfold rhs
  refine um_via ((jacobianWithin univ (S t) p)⁻¹ *ᵥ NearlyInternal.cLeray w (S t p₀)) ?_ ?_
  · have fee0 : 0 ≤ r.P / d ^ 2 / gapW := div_nonneg
      (div_nonneg g.p_pos.le (sq_nonneg _)) (Real.exp_pos _).le
    have lip := vacuum_lip rw hw bound (tiny.trans_lt (by trop [step, g.ledger])) off
    rw [← Matrix.mulVec_sub]
    exact (norm_mulVec_le_of_le cost (lip.trans
      (mul_le_mul_of_nonneg_right tiny fee0))).trans (by trop [g.positive, g.p_pos, step])
  · rw [← Matrix.sub_mulVec]
    exact (norm_mulVec_le_of_le change (NearlyInternal.cLeray_op.contraction rw hw bound _)).trans
      (by trop [g.one, g.positive])

variable [Day] [Encore] [LaunchDepth.Cabinet] {B : Type} {i : ℕ} {Y : Pose B} {I J q inv w}

/-- At non-receptive slices we have clearance, so along the whole piece both
paths have derivative approximated by the axis RHS. Integrate their difference:
displacements match to better than their size. -/
lemma gain
    (tire : Tire r.P H I i Y q inv w) (sub : J ⊆ I) (hD : d ≤ R₂ i)
    (op : IsOpen J) {c}
    (pane : Pane (fun _ => d) J (S₂ i) c)
    {t : 𝓡} (path : uIcc (t2.start i) t ⊆ J) (short : ‖t - t2.start i‖ ≤ 1)
    (hz : mk3 0 z ∈ disk)
    (gap : ∀ s ∈ J, ∀ a ∈ disk ∩ active, gapW ≤ ‖S₂ i s (mk3 0 z) - S₂ i s a‖)
    {p'} (hp : p ∈ disk) (hp' : p' ∈ disk)
    (nz : ‖p 2 - z‖ ≤ r.P / d ^ 4) (nz' : ‖p' 2 - z‖ ≤ r.P / d ^ 4) :
    ‖(q (t, p) - p) - (q (t, p') - p')‖ ≤ r.P ^ 4 / d ^ 2 := by
  have reg := tire.q_reg.mono (prod_mono sub .rfl)
  have ni {x} (hx : x ∈ disk) :
      NearlyInternalOn (fun s => q (s, x)) (uIcc (t2.start i) t) :=
    reg.ni.comp (by fun_prop) (fun _ hs => ⟨path hs, hx⟩)
  have hd {x} (hx : x ∈ disk) {s} (hs : s ∈ J) :
      HasDerivAt (fun u => q (u, x)) (MovingDomain.dot q (s, x)) s :=
    (reg.regAt ((op.prod AddressOK.region.isOpen).mem_nhds (mk_mem_prod hs hx)))
      |>.hasDerivAt_dot
  rw [sub_sub_sub_comm]
  conv_lhs => arg 1; rhs; rw [← tire.launch hp, ← tire.launch hp']
  refine le_trans (((ni hp).sub (ni hp')).norm_sub_le'
    (f' := fun s => MovingDomain.dot q (s, p) - MovingDomain.dot q (s, p'))
    (fun s hs => ((hd hp (path hs)).sub (hd hp' (path hs))).hasDerivWithinAt) ?_)
    (mul_le_of_le_one_left (div_nonneg (pow_nonneg g.p_pos.le _) (sq_nonneg _)) short)
  intro s hs
  have hsJ := path hs
  replace hs := sub hsJ
  have cost (n : ℕ) : r.P / (R₂ i) ^ n ≤ r.P / d ^ n :=
    div_le_div_of_nonneg_left g.p_pos.le (pow_pos g.positive _)
      (pow_le_pow_left₀ g.positive.le hD _)
  have h {x} (hx : x ∈ disk) (nx : ‖x 2 - z‖ ≤ r.P / d ^ 4) :
      ‖MovingDomain.dot q (s, x) - rhs (S₂ i s) (freeze w s) (mk3 0 z)‖ ≤ r.P ^ 4 / d ^ 2 := by
    rw [tire.ode hs hx]
    refine g.rhs_motion op pane.reg hsJ (pane.at' hsJ) (tire.w_regular hs)
      ?_ (fun y => (tire.w_cost hs y).trans (cost _)) ?_ (tire.q_map hs hx)
      (um_trans (((tire.slides hs x hx).2.norm).trans (cost _)) nx) hz
    -- support: bounded, and clear of checkpoint ball
    · refine ⟨1, fun y high => ?_⟩
      by_contra a
      obtain ⟨b, hb, rfl⟩ := tire.support hs a
      exact high.not_ge ((pane.at' hsJ).size hb.1)
    · intro y hy
      by_contra a
      obtain ⟨b, hb, rfl⟩ := tire.support hs a
      rw [mem_ball', dist_eq_norm] at hy
      exact hy.not_ge (gap s hsJ b hb)
  exact um_trans' (h hp nz) (h hp' nz')

end Gear

/-! ## Data at meeting ends -/

/-- Slightly more vertical room than `probes`, for the slope in `peel_bias`. -/
abbrev broad (r : Run) (H d : ℝ) :=
  window H⁻¹ (r.P ^ 3 * d ^ 2)⁻¹

/-- Slide estimates as in Tire, at the common seam scales. -/
structure Glide (r : Run) (H d : ℝ) (q : AsymptoticVector3 → AsymptoticVector3) : Prop where
  horiz {p} : p ∈ disk →
    JetBound (broad r H d) (fun x => hor (q x - x)) p (r.P / d)
  vert {p} : p ∈ disk →
    JetBound (broad r H d) (fun x => q x 2 - x 2) p (r.P / d ^ 4)

variable [Day] [Encore] [LaunchDepth.Cabinet] {B : Type} {r : Run} {H : ℝ}

/-- Readout at a meeting gate in either of the meeting pieces. -/
structure Side (r : Run) (H : ℝ) (j : ℕ) (Y : Pose B)
    (q inv : AsymptoticVector3 → AsymptoticVector3) : Prop where
  place (β) : Place disk (freeze (Y β) (t2.gate j))
  onto : BijOn q disk disk
  onto' : BijOn inv disk disk
  inverse : InvOn inv q disk disk
  glide : Glide r H (R₂ j) q
  glide' : Glide r H (R₂ j) inv
  passive (β) {p} : p ∈ disk → p ∉ active → Y β (t2.gate j, p) = gate₂ j (q p)
  gain {z p p'} : mk3 0 z ∈ disk → ¬ Receptive j z → p ∈ disk → p' ∈ disk →
    ‖p 2 - z‖ ≤ r.P / (R₂ j) ^ 4 → ‖p' 2 - z‖ ≤ r.P / (R₂ j) ^ 4 →
    ‖(q p - p) - (q p' - p')‖ ≤ r.P ^ 4 / (R₂ j) ^ 2

omit [AddressOK] [Separated k] [Day] [Hall] [Encore] [LaunchDepth.Cabinet] in
lemma glide {d D} (g : Gear r H d) (ratio : d ≤ D ∧ D ≤ d * r.P)
    {q} (s : Slides D H r.P q) : Glide r H d q := by
  have sub := window_mono (le_refl H⁻¹)
    (show (r.P ^ 3 * d ^ 2)⁻¹ ≤ (r.P * D ^ 2)⁻¹ by trop [g.p_pos, g.positive, ratio])
  exact ⟨fun hp => ((s _ hp).1.mono_set sub).mono
    (div_le_div_of_nonneg_left g.p_pos.le g.positive ratio.1),
    fun hp => ((s _ hp).2.mono_set sub).mono
      (div_le_div_of_nonneg_left g.p_pos.le (pow_pos g.positive _)
        (pow_le_pow_left₀ g.positive.le ratio.1 _))⟩

variable [NearlyInternal.ColKernelTheory]
variable [GridOK] [Ready₂]

abbrev band (i j : ℕ) := thicken Cadence.collar (Icc (t2.start i) (t2.gate j))

lemma side {i j : ℕ} (ji : i ≤ j) (hj : j ≤ t2.m)
    {Y : Pose B} (rolls : ∃ I, band i j ⊆ I ∧ Rolls r.P H I i Y)
    (g : Gear r H (R₂ j))
    (ratio : R₂ j ≤ R₂ i ∧ R₂ i ≤ R₂ j * r.P)
    {c} (pane : Pane (fun _ => R₂ j) (band i j) (S₂ i) c)
    (gap : ∀ z, mk3 0 z ∈ disk → ¬ Receptive j z →
      ∀ s ∈ band i j, ∀ a ∈ disk ∩ active, gapW ≤ ‖S₂ i s (mk3 0 z) - S₂ i s a‖) :
    ∃ q inv, Side r H j Y q inv := by
  have hi := ji.trans hj
  have t := GridOK.timed₂
  have motion : t2.gate i ≤ t2.gate j ∧ ‖t2.gate j - t2.gate i‖ ≤ 1 := by
    rcases ji.eq_or_lt with rfl | h
    · simp
    · exact ⟨(t.laws.gate_lt h hj).le, (t.laws.norm_gate h hj).trans_le t.setup.norm_β⟩
  have path : uIcc (t2.start i) (t2.gate j) ⊆ band i j := by
    rw [uIcc_of_le ((t.laws.start_lt hi).le.trans motion.1)]
    exact subset_thicken (Real.exp_pos _)
  obtain ⟨I, sub, pl, q, inv, w, tire⟩ := rolls
  have ht := sub (path right_mem_uIcc)
  have a := tire.q_map ht
  have b := tire.inv_map ht
  have invs := tire.inverse ht
  exact ⟨freeze q (t2.gate j), freeze inv (t2.gate j), {
    place β := pl β ht
    onto := invs.bijOn a b
    onto' := invs.symm.bijOn b a
    inverse := invs
    glide := glide g ratio (tire.slides ht)
    glide' := glide g ratio (tire.inv_slides ht)
    passive β _ hp h := (tire.passive β ht hp h).trans
      (Ready₂.route.at_gate ji hj Cadence.collar_self (a hp))
    gain hz far := g.gain tire sub ratio.1 isOpen_thicken pane path
      (um_trans motion.2 ((t.laws.norm_start hi).trans_le t.setup.norm_β)) hz (gap _ hz far)
  }⟩

theorem sides [Readout₂] {Y : ℕ → Pose B} (d : Drive r H Y)
    {i : ℕ} (h : r.start ≤ i) (k : i < r.stop) :
    (∃ q inv, Side r H (i + 1) (Y i) q inv) ∧
    (∃ q inv, Side r H (i + 1) (Y (i + 1)) q inv) := by
  have h' := h.trans (Nat.le_succ i)
  have m := k.trans_le (order r).2
  have g : Gear r H (R₂ (i + 1)) := gear d.pays ⟨h', k⟩
  have close (z) : ‖mk3 0 z 2 - z‖ < ((R₂ (i + 1)) ^ 2)⁻¹ := by
    change ‖z - z‖ < _
    rw [sub_self, norm_zero]
    exact inv_pos.mpr (pow_pos g.positive _)
  refine ⟨side (Nat.le_succ _) m ⟨_, .rfl, d.pair h k⟩ g (ratio r m) (Ready₂.route.pairPane m)
    (fun z hz f s hs a ha => (Readout₂.clear m f hz (close z) ha).1 s hs),
    side le_rfl m ?_ g ⟨le_rfl, le_mul_of_one_le_right g.positive.le g.one⟩
      (Ready₂.route.shortPane m)
      (fun z hz f s hs a ha => (Readout₂.clear m f hz (close z) ha).2 s hs)⟩
  rcases (show i + 1 ≤ r.stop from k).eq_or_lt with e | l
  · refine ⟨_, .rfl, ?_⟩
    exact (congrArg (fun j => Rolls r.P H (band j j) j (Y j)) e).mpr d.short
  · refine ⟨_, thicken_mono le_rfl (Icc_subset_Icc_right ?_), d.pair h' l⟩
    exact (GridOK.timed₂.laws.gate_lt (Nat.lt_succ_self _) (l.trans_le (order r).2)).le

end

/-!
## Collision rotor

At a meeting gate, construct the label change from left piece to right.
Independent of which placements in the family we're considering.
At receptive slices the collision is trivial. On passive slices it has
an explicit formula in terms of the two label flows. Shear off its horizontal
drift on the axis; horizontal variation profits from Gain.
-/

variable [k : Params] [Address] {r : Run} {H d : ℝ}

namespace Glide
variable [Act] {q q' : AsymptoticVector3 → AsymptoticVector3}

lemma maps (h : Glide r H d q) (g : Gear r H d) {p} (hp : p ∈ disk) :
    PositiveOrderJetBound (broad r H d) q p (broad r H d) := by
  have x0 := (inv_pos.mpr g.h_pos).le
  have u0 := (inv_pos.mpr (mul_pos (pow_pos g.p_pos 3) (pow_pos g.positive 2))).le
  have hz : 0 ∈ broad r H d := window_zero x0 u0
  have i := PositiveOrderJetBound.refl p hz
  have j := ((h.horiz hp).mono (show _ ≤ H⁻¹ by trop [g.ledger])).map
  have m := split_map i j ((h.vert hp).mono (by trop [g.ledger])).map le_rfl
  exact m.congr (Filter.Eventually.of_forall (fun t => by
    change q t = t + mk3 (hor (q t - t)) ((q t - t) 2)
    rw [mk3_hor, add_sub_cancel]))

lemma comp (h' : Glide r H d q') (h : Glide r H d q)
    (g : Gear r H d) (m : MapsTo q disk disk) :
    Glide r H d (q' ∘ q) where
  horiz hp := by
    refine (((h'.horiz (m hp)).comp (h.maps g hp)).add_same (h.horiz hp)).congr
      (Filter.Eventually.of_forall (fun t => ?_))
    simp only [Function.comp_apply, ← map_add, sub_add_sub_cancel]
  vert hp := by
    refine (((h'.vert (m hp)).comp (h.maps g hp)).add_same (h.vert hp)).congr
      (Filter.Eventually.of_forall (fun t => ?_))
    simp only [Function.comp_apply, sub_add_sub_cancel]

end Glide

variable [Day] [Act]
variable [Hall] [Encore] [GridOK] [ArcOK]

lemma lane {p q : AsymptoticVector3} (h : ‖p 2 - q 2‖ < (Real.exp delta)⁻¹) :
    p ∈ active ↔ q ∈ active := by
  rw [← GridOK.norm_kappa] at h
  exact ArcOK.active_local_iff h

open Classical in
/-- Keep a relabeling only on passive lanes. -/
def muted (f : AsymptoticVector3 → AsymptoticVector3)
    (p : AsymptoticVector3) := if p ∈ active then p else f p

lemma Glide.mute {f} (h : Glide r H d f) (g : Gear r H d) :
    Glide r H d (muted f) := by
  have id_glide : Glide r H d id := by
    constructor
    · intro p _
      simp only [id_eq, sub_self, map_zero]
      exact .zero (div_nonneg g.p_pos.le g.positive.le)
    · intro p _
      simp only [id_eq, sub_self]
      exact .zero (div_nonneg g.p_pos.le (pow_nonneg g.positive.le _))
  have loc (p) : ∃ f', Glide r H d f' ∧ muted f =ᶠ[𝓝 p] f' := by
    have near : ∀ᶠ q in 𝓝 p, q ∈ active ↔ p ∈ active := by
      filter_upwards [Metric.ball_mem_nhds p (inv_pos.mpr (Real.exp_pos delta))] with q hq
      rw [Metric.mem_ball, dist_eq_norm] at hq
      exact lane ((norm_le_pi_norm (q - p) 2).trans_lt hq)
    by_cases hp : p ∈ active
    · exact ⟨_, id_glide, near.mono (fun _ e => ite_eq_left (e.mpr hp))⟩
    · exact ⟨_, h, near.mono (fun _ e => ite_eq_right (mt e.mp hp))⟩
  constructor <;> intro p hp <;> obtain ⟨f', h', e⟩ := loc p
  · refine (h'.horiz hp).congr ?_
    filter_upwards [e] with t a using by rw [a]
  · exact (h'.vert hp).congr (by filter_upwards [e] with t a using by rw [a])

lemma axis_lane (p : AsymptoticVector3) : mk3 0 (p 2) ∈ active ↔ p ∈ active :=
  lane (by
    change ‖p 2 - p 2‖ < _
    rw [sub_self, norm_zero]
    exact inv_pos.mpr (Real.exp_pos _))

variable [AddressOK]

/-- Take the on-axis horizontal drift as rotor bias. -/
def peel (q : AsymptoticVector3 → AsymptoticVector3) : Rotor :=
  ⟨fun z => hor (q (mk3 0 z) - mk3 0 z), q⟩

omit [Day] [Hall] [Encore] [Address] [GridOK] [ArcOK] [AddressOK] in
lemma width_narrow (g : Gear r H d) : width r d ≤ (r.P ^ 3 * d ^ 2)⁻¹ :=
  inv_anti₀ (mul_pos (pow_pos g.p_pos _) (pow_pos g.positive _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g.one (by decide)) (sq_nonneg _))

lemma Glide.peel_bias {q} (h : Glide r H d q)
    (g : Gear r H d)
    (pl : Place disk q)
    (hold : EqOn q id (disk ∩ active)) :
    Bias (r.P ^ 6) d (peel q).bias := by
  have w0 := inv_pos.mpr (mul_pos (pow_pos g.p_pos 3) (pow_pos g.positive 2))
  have jet {z} (hz : z ∈ Address.axial) :
      JetBound {v | ‖v‖ ≤ (r.P ^ 3 * d ^ 2)⁻¹} (peel q).bias z (r.P / d) := by
    let L := pair3.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝓡 AsymptoticVector2 𝓡)
    refine (h.horiz hz).comp_linear L fun v hv => show mk3 0 v ∈ _ from ⟨?_, hv⟩
    rw [hor_mk3, norm_zero]; exact (inv_pos.mpr g.h_pos).le
  constructor
  · exact ((pl.reg.sub .id).clm hor).comp (RegOn.mk3 (RegularOn.const 0) .id) (fun _ hz => hz)
  · intro p hp
    change hor (q (mk3 0 (p 2)) - _) = _
    rw [hold ⟨AddressOK.axis hp.1, (axis_lane p).mpr hp.2⟩, id_eq, sub_self, map_zero]
  · intro z hz
    exact ((jet hz).mono_set (fun _ hv => le_trans hv (width_narrow g))).mono
      (div_le_div₀ (pow_nonneg g.p_pos.le _) (le_self_pow₀ g.one (by decide))
        (Real.exp_pos _) g.neck)
  · intro z hz
    have a := ((jet hz).dirDerivWithin_of_ball_subset w0
      (fun _ hv => mem_closedBall_zero_iff.mp hv) 1).norm
    rw [norm_one] at a
    exact a.trans (by trop [g.one, g.positive])

variable [Separated k]

lemma Glide.crossing {q} (h : Glide r H d q)
    (g : Gear r H d)
    (pl : Place disk q)
    (surj : SurjOn q disk disk) (m : MapsTo q disk disk)
    (hold : EqOn q id (disk ∩ active))
    (gain : ∀ p ∈ disk,
      ‖(q p - p) - (q (mk3 0 (p 2)) - mk3 0 (p 2))‖ ≤ r.P ^ 4 / d ^ 2) :
    Crossing r H d (peel q) := by
  have b := h.peel_bias g pl hold
  have sub : probes r H d ⊆ broad r H d := window_mono le_rfl (width_narrow g)
  refine ⟨b, pl, ⟨m, pl.inj, surj⟩, hold, fun {p} hp => g.interp g.width_le ?_
    (fun _ hx => ((h.horiz hx).mono_set sub).sub (lift H b hx)) ?_ p hp,
    fun hp => (h.vert hp).mono_set sub⟩
  · exact ((pl.reg.sub .id).clm hor).sub
      (b.reg.comp (RegularOn.id.apply 2) (fun _ hx => AddressOK.axis hx))
  · intro p hp
    change ‖hor _ - hor _‖ ≤ _
    rw [← map_sub]
    exact (norm_hor_le _).trans (gain p hp)

variable [LaunchDepth.Cabinet]

/-- For each meeting build a collision rotor. Chain placements across
the meeting collar, using the new label on the right. -/
public theorem collision [NearlyInternal.ColKernelTheory] [Ready₂] [Readout₂]
    {B} [Nonempty B] {Y : ℕ → Pose B} (drive : Drive r H Y)
    {i : ℕ} (hi : r.start ≤ i) (hk : i < r.stop) :
    ∃ z, Crossing r H (R₂ (i + 1)) z ∧
      ∀ s ∈ gateOverlap i, ∀ β,
        EqOn (freeze (Y i β) s) (freeze (Y (i + 1) β) s ∘ z.send) disk := by
  let j := i + 1
  let d := R₂ j
  obtain ⟨⟨q, _, left⟩, q', inv', right⟩ := sides drive hi hk
  have agree := drive.matched hi hk
  have hj : j ≤ t2.m := hk.trans_le (order r).2
  have g : Gear r H d := gear drive.pays ⟨hi.trans (Nat.le_succ _), hk⟩
  -- Passive formula for collision. Using slides we can control this in jets;
  -- volume preservation isn't automatic here.
  let f := inv' ∘ q
  have onto : BijOn f disk disk := right.onto'.comp left.onto
  have glide : Glide r H d f := right.glide'.comp left.glide g left.onto.mapsTo
  have lanes {p} (hp : p ∈ disk) : f p ∈ active ↔ p ∈ active :=
    lane ((glide.vert hp).norm.trans_lt (by trop [g.neck, g.ledger, g.high]))
  let D := muted f
  have hold {p} (a : p ∈ active) : D p = p := ite_eq_left a
  have gap {p} (a : p ∉ active) : D p = f p := ite_eq_right a
  have m : MapsTo D disk disk := by
    intro p hp
    by_cases a : p ∈ active
    · rwa [hold a]
    · rw [gap a]; exact onto.mapsTo hp
  have eq {p} (hp : p ∈ disk) : q' (f p) = q p :=
    right.inverse.2 (left.onto.mapsTo hp)
  have meet (β) {p} (hp : p ∈ disk) :
      Y i β (t2.gate j, p) = Y j β (t2.gate j, D p) := by
    by_cases a : p ∈ active
    · rw [hold a]
      exact agree.room β hp (Readout₂.receptive hj a)
    · rw [gap a, left.passive β hp a, right.passive β (onto.mapsTo hp) (mt (lanes hp).mp a), eq hp]
  -- Using actual collision at gate (any parameter), write as
  -- right placement inverse after left placement, to get volume preservation.
  obtain ⟨β⟩ := (inferInstance : Nonempty B)
  refine ⟨peel D, (glide.mute g).crossing g ?_ ?_ m (fun _ hp => hold hp.2) ?_,
    fun s hs β _ hp => agree.collision β hp (m hp) (meet β hp) s hs⟩
  · have inv := (right.place β).inj.leftInvOn_invFunOn
    refine (((right.place β).inverse inv).comp (left.place β)
      (fun _ hp => ⟨_, m hp, (meet β hp).symm⟩)).congr ?_
    intro p hp
    exact (inv (m hp)).symm.trans (congrArg _ (meet β hp).symm)
  · rintro p hp
    by_cases a : p ∈ active
    · exact ⟨_, hp, hold a⟩
    · obtain ⟨x, hx, rfl⟩ := onto.surjOn hp
      exact ⟨_, hx, gap (mt (lanes hx).mpr a)⟩
  · intro p hp
    let x := mk3 0 (p 2)
    have hx : x ∈ disk := AddressOK.axis hp
    change ‖D p - p - (D x - x)‖ ≤ _
    -- Horizontal gain by either clearance or match.
    by_cases room : Receptive j (p 2)
    · have same {p} (hp : p ∈ disk) (recp : Receptive j (p 2)) : D p = p :=
        (right.place β).inj (m hp) hp ((meet β hp).symm.trans (agree.room β hp recp))
      rw [same hp room, same hx room, sub_self, sub_self, sub_self, norm_zero]
      exact div_nonneg (pow_nonneg g.p_pos.le _) (sq_nonneg _)
    · have a : p ∉ active := fun h => room (Readout₂.receptive hj h)
      have zero : ‖p 2 - p 2‖ ≤ r.P / d ^ 4 := by
        rw [sub_self, norm_zero]
        exact div_nonneg g.p_pos.le (pow_nonneg g.positive.le _)
      -- Compare p, x on left; compare images on right.
      have l := left.gain hx room hp hx zero zero
      have r := right.gain hx room (onto.mapsTo hp) (onto.mapsTo hx)
        (glide.vert hp).norm (glide.vert hx).norm
      rw [eq hp, eq hx] at r
      rw [gap a, gap (p := x) (mt (axis_lane p).mp a)]
      rw [sub_sub_sub_comm] at l r ⊢
      exact um_trans (um_symm r) l

end PressureFeedback.VV.Seam

end

end OAI.MathematicalPhysics.NavierStokes
