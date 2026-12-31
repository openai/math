module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.CoLocal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.BoxCoordinateEstimates
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.OpenImage
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Tropical.Matrix

/-!
# Single-step charts and vorticity: push to physical coordinates

* The frame gives a good chart (`Scene.chart_ok`). Adding the small
  displacement leaves pairwise distances from the imposed pose
  unchanged (on the ball of interest), crucial for plots.
* Global coarse rate for chart inversion.
* Vorticity pushforward, divergence by Piola, and near-internality.
* Covariance for conjugation by O2.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

/-! ## Preliminaries -/

variable [Scale]

namespace Step

abbrev Mat := Matrix (Fin 3) (Fin 3) 𝓡
/-- Isotropic **closed** sharp norm ball. For jet costs throughout Step
and Velocity. Don't confuse with the open anisotropic boxes of the geometry. -/
abbrev box {E : Type} [Norm E] (r : ℝ) : Set E := {v | ‖v‖ ≤ r}

omit [Scale] in
theorem box_mono {E : Type} [Norm E] {r s} (h : r ≤ s) : (box r : Set E) ⊆ box s :=
  fun _ hx => le_trans hx h

section

variable {x y : AsymptoticVector3} {r A : ℝ} {f : AsymptoticVector3 → AsymptoticVector3}

theorem jacobianWithin_plus (hf : Regular f) (x : AsymptoticVector3) :
    jacobianWithin univ (id + f) x = 1 + jacobianWithin univ f x := by
  rw [jacobianWithin_add differentiableAt_id hf.atPoint.diff, jacobianWithin_id]

theorem lip_ball (hf : Regular f)
    (h : ∀ z, ‖z‖ ≤ r → ‖jacobianWithin univ f z‖ ≤ A)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖f x - f y‖ ≤ A * ‖x - y‖ := by
  refine hf.step_to_univ fun _ ht => ?_
  rw [← jacobianWithin_mulVec]
  exact norm_mulVec_le_of_le (h _ (seg_box hy hx ht)) le_rfl

/-- Convert displacement jets to positive-order jet bounds on the chart. -/
theorem map_displacement (hr : 0 < r) (hj : JetBound (box r) (f - id) x A) :
    PositiveOrderJetBound (box r) f x (box (max A r)) := by
  rw [← sub_add_cancel f id]
  exact hj.map.add (.id_box _ hr.le) (fun _ ha _ hb =>
    um_add (le_trans ha (le_max_left ..)) (le_trans hb (le_max_right ..)))

end

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  {S : Set X} {f : X → AsymptoticVector3 → AsymptoticVector3} {r A : ℝ}

theorem ni_jac (hr : 0 < r)
    (hn : NearlyInternalOn (Function.uncurry f) (S ×ˢ univ))
    (hf : ∀ x ∈ S, Regular (f x))
    (hj : ∀ x ∈ S, ∀ y, PositiveOrderJetBound (box r) (f x) y (box A)) :
    NearlyInternalOn (fun p => jacobianWithin univ (f p.1) p.2) (S ×ˢ univ) :=
  NearlyInternalOn.of_entry fun i j => (hn.dirDerivWithin_of_map_ball hf hj hr
    (asymptoticUnitVec j)).apply i

theorem ni_jac_disp (hr : 0 < r)
    (hn : NearlyInternalOn (Function.uncurry f) (S ×ˢ univ))
    (hf : ∀ x ∈ S, Regular (f x))
    (hj : ∀ x ∈ S, ∀ v, JetBound (box r) (f x - id) v A) :
    NearlyInternalOn (fun p => jacobianWithin univ (f p.1) p.2) (S ×ˢ univ) :=
  ni_jac hr hn hf fun x hx v => map_displacement hr (hj x hx v)

end

theorem len_pos_at {x v : AsymptoticVector3} (hx : Spot x) (hv : ‖v‖ < 1) :
    ‖L (pos x v)‖ = ‖L x‖ ∧ shortLen (pos x v) = shortLen x ∧ longLen (pos x v) = longLen x := by
  have hy := hx.pos_mem_cell.mpr hv
  simp [shortLen, longLen, hx.norm_L_eq hy, hx.norm_K_eq hy]

namespace Rates

variable [Params] {r R : ℝ} {s : Shape}

theorem pos (h : Rates r R) : 0 < r := zero_lt_one.trans_le h.one_le

theorem wide (h : Rates r R) : r ≤ R := by trop [h.one_le, h.fromPose]

theorem base (h : Rates r R) : 1 ≤ R := h.one_le.trans h.wide

/-- Jets on frame scale give conormal estimates: this scale is not
  too small compared to either axis. -/
theorem via_clip [FarApart] (h : Rates r R) (hs : s.Good) {x} (hx : s.mark x)
    {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : AsymptoticVector3 → Y} (hr : Regular f) {A}
    (hj : ∀ y ∈ cell x, s.mark y → JetBound (box (s.clip y / R)) f y A) :
    s.Co x f A := by
  refine Shape.Co.of_jet hs hx hr fun v hv => ?_
  have hy := hs.full hx hv
  refine (hj _ ((hs.box hx).pos_mem_cell.mpr hv) hy).mono_set (box_mono ?_)
  unfold Shape.clip
  rw [← hs.reach hy, (len_pos_at (hs.box hx) hv).2.2]
  trop [(hs.box hx).long_le, h.base, h.frame]

end Rates
end Step

open Step

/-! ## Chart estimates -/

section

variable [Params] {r R : ℝ} {s : Shape}
  {p y : AsymptoticVector3 → AsymptoticVector3} {x z : AsymptoticVector3}

theorem Pose.jac_jet (hp : Pose r p) (hx : ‖x‖ ≤ 1) :
    JetBound (box r⁻¹) (jacobianWithin univ p) x r := by
  simpa using (hp.here x hx).cjac (inv_pos.mpr hp.pos) um_box_eq.ge

theorem Pose.jac_lip (hp : Pose r p) (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖jacobianWithin univ p x - jacobianWithin univ p z‖ ≤ r ^ 2 * ‖x - z‖ :=
  (((hp.reg.cjac uniqueDiffOn_univ).mono (subset_univ _)).lip_of_cjet (um_box_isOpen zero_lt_one)
    (fun _ ht => seg_box hz hx ht) (inv_pos.mpr hp.pos)
      (fun _ hw => (hp.jac_jet hw).to_closedBall)).trans
    (by trop [hp.pos])

namespace Shape.Tame

omit [Params]

variable {A : ℝ}

theorem cjet (h : s.Tame R A y) (hR : 1 ≤ R) (x : AsymptoticVector3) :
    JetBound (box (s.clip x / R)) y x A :=
  (PositiveOrderJetBound.of_jacobianWithin_ball h.reg.atPoint (h.jet x)
    (by trop [hR, (h.jet x).nonneg])).cjet (h.bound x)

theorem lip (h : s.Tame R A y) (x z : AsymptoticVector3) :
    ‖y x - y z‖ ≤ A * ‖x - z‖ :=
  lip_ball h.reg (fun w _ => (h.jet w).norm) (le_max_left ..) (le_max_right ..)

theorem plusReg (h : s.Tame R A y) : Regular (id + y) := RegularOn.id.add h.reg

theorem plusUnit (h : s.Tame R A y) (ha : A ≤ 1) :
    ‖x + y x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  constructor <;> intro hx <;> trop [ha, hx, h.bound x]

theorem plusJet (h : s.Tame R A y) (ha : A ≤ 1) (x : AsymptoticVector3) :
    JetBound (box (s.clip x / R)) (jacobianWithin univ (id + y)) x 1 := by
  rw [funext (jacobianWithin_plus h.reg)]
  exact ((JetBound.const 1).add (h.jet x)).mono (max_le norm_one.le ha)

theorem plusBij (h : s.Tame R A y) (ha : A < 1) : Function.Bijective (id + y) :=
  (um_perturb ha h.lip).2

end Shape.Tame

theorem Step.Rates.clip_ge [FarApart] (h : Rates r R) (hs : s.Good) (x : AsymptoticVector3) :
    de (-61) ≤ s.clip x / R := by
  unfold Shape.clip Shape.height
  trop [h.base, h.frame, hs.m_ge]

namespace Step.Scene

theorem reg (h : Scene s r R p y) : Regular (chart p y) :=
  h.pose.reg.after h.tame.plusReg

theorem jac (h : Scene s r R p y) (x : AsymptoticVector3) :
    jacobianWithin univ (chart p y) x =
      jacobianWithin univ p (x + y x) * jacobianWithin univ (id + y) x :=
  jacobianWithin_comp h.pose.reg.atPoint.diff h.tame.plusReg.atPoint.diff

theorem det (h : Scene s r R p y) (x : AsymptoticVector3) :
    (jacobianWithin univ (chart p y) x).det = (jacobianWithin univ (id + y) x).det := by
  rw [h.jac, Matrix.det_mul, h.pose.det, one_mul]

variable [FarApart]

theorem jac_err (h : Scene s r R p y) (hx : ‖x‖ ≤ 1) :
    ‖jacobianWithin univ (chart p y) x - jacobianWithin univ p x‖ ≤ de (-1.65) := by
  have hz : ‖x + y x‖ ≤ 1 := (h.tame.plusUnit (by trop [])).mpr hx
  rw [h.jac, jacobianWithin_plus h.tame.reg, mul_add, mul_one, add_sub_right_comm]
  have hl := h.pose.jac_lip hz hx
  rw [add_sub_cancel_left] at hl
  trop [hl, (h.pose.jac_jet hz).norm,
    norm_matMul_le (jacobianWithin univ p (x + y x)) (jacobianWithin univ y x),
    (h.tame.jet x).norm, h.tame.bound x, h.rates.pose]

theorem pair (h : Scene s r R p y) (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖chart p y x - chart p y z‖ = ‖p x - p z‖ := by
  have he : ‖(chart p y x - chart p y z) - (p x - p z)‖ ≤ de (-1.65) * ‖x - z‖ := by
    rw [sub_sub_sub_comm]
    refine lip_ball (f := chart p y - p) (h.reg.sub h.pose.reg) (fun v hv => ?_) hx hz
    rw [jacobianWithin_sub h.reg.atPoint.diff h.pose.reg.atPoint.diff]
    exact h.jac_err hv
  trop [he, h.pose.back hx hz, h.rates.pose, h.rates.pos]

theorem coarse (h : Scene s r R p y) (x : AsymptoticVector3) :
    JetBound (box (de (-100))) (chart p y - id) x (de 1) := by
  have hj := h.tame.plusJet (by trop []) x
  have hs : box (de (-100)) ⊆ (box (s.clip x / R) : Set AsymptoticVector3) :=
    box_mono (by trop [h.rates.clip_ge h.good x])
  have hm : PositiveOrderJetBound (box (de (-100))) (id + y) x (box (de (-1))) :=
    PositiveOrderJetBound.of_jacobianWithin_ball h.tame.plusReg.atPoint (hj.mono_set hs) (by trop [])
  refine ((((h.pose.coarse _).comp hm).add
    ((h.tame.cjet h.rates.base x).mono_set hs)).mono (by trop [])).congr ?_
  filter_upwards with z
  change p (z + y z) - z = p (z + y z) - (z + y z) + y z
  rw [sub_add_eq_add_sub, add_sub_add_right_eq_sub]

theorem chart_ok (h : Scene s r R p y) : Chart s r R (chart p y) := by
  have ha : de (-1.66) < 1 := by trop []
  have hb : Function.Bijective (chart p y) :=
    h.pose.bijective.comp (h.tame.plusBij ha)
  have hd (x : AsymptoticVector3) : 0 < (jacobianWithin univ (chart p y) x).det ∧
    ‖(jacobianWithin univ (chart p y) x).det‖ = 1 := by
    rw [h.det]
    have hnear : ‖jacobianWithin univ (id + y) x - 1‖ < 1 := by
      rw [jacobianWithin_plus h.tame.reg, add_sub_cancel_left]
      exact (h.tame.jet x).norm.trans_lt ha
    exact ⟨MatRules.det_pos hnear, um_eq_one (MatRules.det_near hnear)⟩
  refine ⟨h.reg, hb, fun x => (hd x).1, fun x => (hd x).2, h.coarse,
    fun _ => (h.pose.stays _).trans (h.tame.plusUnit ha.le),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [funext h.jac]
    have hj := h.tame.plusJet ha.le x
    have hm : PositiveOrderJetBound (box (s.clip x / R)) (id + y) x (box r⁻¹) :=
      PositiveOrderJetBound.of_jacobianWithin_ball h.tame.plusReg.atPoint hj
        (by trop [h.rates.wide, h.rates.pos])
    have hh : ‖(id + y : AsymptoticVector3 → AsymptoticVector3) x‖ ≤
      1 := (h.tame.plusUnit ha.le).mpr hx
    exact (((h.pose.jac_jet hh).comp hm).matMul hj).mono (mul_one r).le
  · intro x _
    rw [funext h.det]
    exact (h.tame.plusJet ha.le x).det.mono (by simp)
  · intro x z hx hz
    rw [h.pair hx hz]
    exact h.pose.lips hx hz
  · intro x z hx hz
    rw [h.pair hx hz]
    exact h.pose.back hx hz
  · intro x z hx hz
    rw [h.pair hx hz]
    exact h.pose.orbit hx hz

theorem plot {p y : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ z, ‖z‖ < 1 → Scene s r R (p z) (y z))
    (hp : PosePlot p) (hy : ∀ x, Disc (fun z => y z x)) :
    PosePlot (fun z => chart (p z) (y z)) := by
  have h₀ := h 0 (by simp)
  constructor
  · intro x hx
    have hu {v} (hv : v ∈ Metric.ball x r⁻¹) :=
      PrescribedStep.uball hx (inv_le_one_of_one_le₀ h₀.rates.one_le) hv
    refine disc_diag_of_rigOn (fun z hz => (h z hz).pose.rig hx)
      (fun v hv => hp.disc v (hu hv))
      (fun z hz v hv => ((h z hz).pose.stays v).mpr (hu hv))
      ((Disc.const x).add (hy x)) fun z hz => ?_
    rw [mem_ball_iff_norm, Pi.add_apply, id_eq, add_sub_cancel_left]
    trop [(h z hz).tame.bound x, h₀.rates.pos, h₀.rates.pose]
  · intro x y hx hy z hz
    rw [(h z hz).pair hx hy, h₀.pair hx hy]
    exact hp.pair _ _ hx hy _ hz

end Step.Scene

end

/-! ## Vorticity pushforward -/

namespace Step

/-- Space vorticity from the label state. -/
structure Push [Params] (Φ ω w : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular w
  pull : ∀ x, (jacobianWithin univ Φ x).adjugate *ᵥ w (Φ x) = ω x
  div : ∀ x, cdiv univ w x = 0
  outside : ∀ x, 1 < ‖x‖ → w x = 0
  coarse : ∀ x, JetBound {v | ‖v‖ ≤ de (-10000)} w x (de 10000)

end Step

section

variable [Params] {s : Shape} {r R : ℝ} {Φ ω : AsymptoticVector3 → AsymptoticVector3}

namespace Shape.Splits

theorem reg (h : s.Splits ω) : Regular ω := by
  obtain ⟨_, _, h₁, h₂, rfl⟩ := h
  exact h₁.reg.add h₂.reg

theorem supp (h : s.Splits ω) {x} (hx : ¬s.mark x) : ω x = 0 := by
  obtain ⟨_, _, h₁, h₂, rfl⟩ := h
  rw [Pi.add_apply, h₁.supp hx, h₂.supp hx, add_zero]

theorem div (h : s.Splits ω) (x : AsymptoticVector3) : cdiv univ ω x = 0 := by
  obtain ⟨w, v, h₁, h₂, rfl⟩ := h
  change cdiv univ (fun x => w x + v x) x = 0
  rw [h₁.reg.atPoint.cdiv_add h₂.reg.atPoint, h₁.div, h₂.div, add_zero]

variable [FarApart]

theorem co (h : s.Splits ω) {x} (hx : s.mark x) : s.Co x ω (‖L x‖ * pe 1) := by
  obtain ⟨_, _, h₁, h₂, rfl⟩ := h
  exact ((h₁.co hx).add (h₂.co hx)).mono (by trop [])

theorem jet (h : s.Splits ω) (hs : s.Good) (x : AsymptoticVector3) :
    JetBound (box (de (-200))) ω x (pe 1) :=
  Co.global_jet hs (fun _ => h.supp) (by trop [])
    (fun _ hx => (h.co hx).mono (by trop [(hs.box hx).horiz_le])) x

end Shape.Splits

namespace Step.Chart

theorem left (h : Chart s r R Φ) (x : AsymptoticVector3) :
    Function.invFun Φ (Φ x) = x :=
  Function.leftInverse_invFun h.bijective.1 _

theorem right (h : Chart s r R Φ) (x : AsymptoticVector3) :
    Φ (Function.invFun Φ x) = x :=
  Function.rightInverse_invFun h.bijective.2 _

theorem regInv (h : Chart s r R Φ) : Regular (Function.invFun Φ) := by
  refine (h.reg.leftInv .univ (fun x _ => bijective_fderiv_of_det (h.det_pos x).ne')
    (fun {_} _ => h.left _)).mono ?_
  rw [image_univ, h.bijective.2.range_eq]

theorem jac_inv_apply (h : Chart s r R Φ) (x : AsymptoticVector3) :
    jacobianWithin univ (Function.invFun Φ) (Φ x) = (jacobianWithin univ Φ x)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← jacobianWithin_comp h.regInv.atPoint.diff h.reg.atPoint.diff,
    show Function.invFun Φ ∘ Φ = id from funext h.left, jacobianWithin_id]

theorem isUnit (h : Chart s r R Φ) (x : AsymptoticVector3) :
    IsUnit (jacobianWithin univ Φ x).det :=
  isUnit_iff_ne_zero.mpr (h.det_pos x).ne'

variable [FarApart]

theorem jac_co (h : Chart s r R Φ) (hs : s.Good) (hr : Rates r R) {x} (hx : s.mark x) :
    s.Co x (jacobianWithin univ Φ) r :=
  hr.via_clip hs hx (h.reg.cjac uniqueDiffOn_univ) fun y _ hy => h.jet y (hs.norm_le hy)

theorem inv_map (h : Chart s r R Φ) (x : AsymptoticVector3) :
    PositiveOrderJetBound (box (de (-610))) (Function.invFun Φ) x (box (de (-400))) := by
  have hF : PositiveOrderJetBound (box (de (-100))) Φ (Function.invFun Φ x) (box (de 1)) :=
    (map_displacement (by trop []) (h.coarse _)).mono (box_mono (by trop []))
  have hc : PositiveOrderJetBound (box (de 1)) (Φ ∘ Function.invFun Φ) x (box (de 1)) := by
    rw [show Φ ∘ Function.invFun Φ = id from funext h.right]
    exact PositiveOrderJetBound.id_box x (by trop [])
  have hj := hF.cjac (by trop []) um_box_eq.ge
  have hd := norm_le_mul_norm_dirDerivWithin (h.det_pos _).ne'
    ((norm_inv_matrix_unit (h.det_unit _).ge
    hj.norm).trans (show _ ≤ de 202 from by trop []))
  have hi := PositiveOrderJetBound.of_comp_ball (e := de (-303)) h.regInv.atPoint
    hF hc hd (by trop []) (by trop []) (by trop []) (by trop []) (by trop [])
  exact (hi.mono (box_mono (by trop []))).mono_set (box_mono (by trop []))

theorem inv_coarseJac (h : Chart s r R Φ) (x : AsymptoticVector3) :
    JetBound (box (de (-610))) (jacobianWithin univ (Function.invFun Φ)) x (de 611) :=
  ((h.inv_map x).cjac (by trop []) um_box_eq.ge).mono (by trop [])

theorem vort_jet (h : Chart s r R Φ) (hs : s.Good)
    (hw : s.Splits ω) (x : AsymptoticVector3) :
    JetBound (box (de (-610))) (vorticity Φ ω) x (de 1223) :=
  ((h.inv_coarseJac x).adjugate.mulVec
    ((hw.jet hs _).comp ((h.inv_map x).mono (box_mono (by trop []))))).mono (by trop [])

theorem pushed (h : Chart s r R Φ) (hs : s.Good)
    (hw : s.Splits ω) : Push Φ ω (vorticity Φ ω) where
  reg := (h.regInv.cjac uniqueDiffOn_univ).adjugate.mulVec
    (hw.reg.after h.regInv)
  pull x := by
    rw [vorticity, h.jac_inv_apply, h.left, Matrix.mulVec_mulVec,
      ← Matrix.adjugate_mul_distrib, Matrix.nonsing_inv_mul _ (h.isUnit x),
      Matrix.adjugate_one, Matrix.one_mulVec]
  div x := by
    unfold vorticity
    rw [cdiv_pull h.regInv.atPoint hw.reg.atPoint, hw.div, mul_zero]
  outside x hx := by
    have hm : ¬s.mark (Function.invFun Φ x) := by
      intro hm
      apply not_le.mpr hx
      simpa only [h.right] using (h.unit _).mpr (hs.norm_le hm)
    rw [vorticity, hw.supp hm, Matrix.mulVec_zero]
  coarse x := ((h.vort_jet hs hw x).mono (by trop [])).mono_set (box_mono (by trop []))

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}

omit [FarApart] in
theorem invNI {Φ : X → AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ x ∈ S, ∃ s r R, Chart s r R (Φ x))
    (hΦ : NearlyInternalOn (Function.uncurry Φ) (S ×ˢ univ)) :
    NearlyInternalOn (fun p => Function.invFun (Φ p.1) p.2) (S ×ˢ univ) :=
  hΦ.invFun_bounded (A := de 1)
    (fun x hx => by obtain ⟨_, _, _, hc⟩ := h x hx; exact hc.bijective)
    (fun x hx y => by obtain ⟨_, _, _, hc⟩ := h x hx; exact (hc.coarse y).norm)

theorem vortNI {Φ ω : X → AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ x ∈ S, ∃ s r R, Chart s r R (Φ x))
    (hΦ : NearlyInternalOn (Function.uncurry Φ) (S ×ˢ univ))
    (hω : NearlyInternalOn (Function.uncurry ω) (S ×ˢ univ)) :
    NearlyInternalOn (fun p => vorticity (Φ p.1) (ω p.1) p.2) (S ×ˢ univ) := by
  have hi := invNI h hΦ
  refine (ni_jac (f := fun x => Function.invFun (Φ x)) (A := de (-400))
    (show 0 < de (-610) from Real.exp_pos _) hi ?_ ?_).adjugate.mulVec
    (hω.comp (NearlyInternalOn.id.fst.prod hi) (fun _ hp => ⟨hp.1, trivial⟩))
  · intro x hx
    obtain ⟨_, _, _, hc⟩ := h x hx
    exact hc.regInv
  · intro x hx
    obtain ⟨_, _, _, hc⟩ := h x hx
    exact hc.inv_map

end Step.Chart

end

/-! ## Symmetry -/

namespace Step

theorem conjugate_eq (g : O2) {p p' : AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ x, p' (g.act x) = g.act (p x)) :
    p' = conjugate g p := by
  funext x
  obtain ⟨y, rfl⟩ := g.surjective_act x
  rw [h, conjugate_act]

variable [Params] {s : Shape} {r R : ℝ} {Φ : AsymptoticVector3 → AsymptoticVector3}

theorem Chart.conj_vort (h : Chart s r R Φ) (ω : AsymptoticVector3 → AsymptoticVector3) (g : O2) :
    vorticity (conjugate g Φ) (g.sign • conjugate g ω) =
      g.sign • conjugate g (vorticity Φ ω) := by
  have e : Function.invFun (conjugate g Φ) = conjugate g (Function.invFun Φ) := by
    refine Function.invFun_eq_of_injective_of_rightInverse
      (g.injective_act.comp (h.bijective.1.comp g⁻¹.injective_act)) (fun x => ?_)
    simp [conjugate, h.right]
  funext x
  rw [vorticity, e, jacobianWithin_conjugate, O2.conjugate_adjugate]
  simp [conjugate, vorticity, Matrix.mulVec_smul, O2.conjugate_mulVec]

end Step

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
