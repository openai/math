module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.SingleStepChartsAndVorticity
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ShellVector
public import OAI.Analysis.AsymptoticField.Regular
public import OAI.Analysis.AsymptoticField.StandardScale.ArchBase
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Step

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise Topology FastCol

variable [Scale]

namespace VelocityAux

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}

/-! ## Cutoffs -/

section Frame

theorem frameCut_ni {r : X → 𝓡} {x : X → AsymptoticVector3}
    (hr : NearlyInternalOn r S) (hx : NearlyInternalOn x S) :
      NearlyInternalOn (fun t => frameCut (r t) (x t)) S := by
  unfold frameCut rCut
  fun_prop

theorem frameCut_regular (r) : Regular (frameCut r) := regular_rCut _ _

variable [Params] {s : Shape} {x : AsymptoticVector3}

theorem radius_norm (hs : s.Good) : ‖s.radius‖ ≤ 1 :=
  (Arch.norm_le hs.radius_arch).trans (norm_one.le)

theorem radius_cut (hs : s.Good) : ‖1 + (s.radius + 2)^2‖ ≤ 1 := by
  trop [radius_norm hs]

theorem frameCut_zero (hs : s.Good) (hx : 1 < ‖x‖) : frameCut s.radius x = 0 :=
  rCut_zero_norm (radius_cut hs) one_pos norm_one hx

theorem frameCut_one (hs : s.Good) (hx : s.mark x) {v : AsymptoticVector3} (hv : ‖v‖ < 1) :
    frameCut s.radius (x + v) = 1 := by
  have hxz : x 2 ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq.mpr (by
      simpa using (hs.guarded hx).le.trans (by norm_num [topZ] : topZ ≤ 1))
  have hl : L x ^ 2 ≤ (s.radius / 100) ^ 2 :=
    pow_le_pow_left₀ (L_nonneg x) (hs.radius_bound hx) _
  have hu : x ⬝ᵥ x + 1 ≤ (s.radius + 2) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]
    linarith only [L_sq x, hl, hxz, hs.radius_one, sq_nonneg s.radius]
  have hd : ‖(x + v) ⬝ᵥ (x + v) - x ⬝ᵥ x‖ < 1 := by
    rw [add_dotProduct, dotProduct_add, add_assoc, add_sub_cancel_left]
    have := hs.norm_le hx
    trop [this, hv, norm_dotProduct_le x v, norm_dotProduct_le v (x + v)]
  have he : (x + v) ⬝ᵥ (x + v) - x ⬝ᵥ x < 1 :=
    col_lt zero_le_one (hd.trans_eq norm_one.symm)
  apply rCut_one
  linarith only [he, hu]

theorem jet_frameCut (hs : s.Good) (x : AsymptoticVector3) :
    JetBound (box 1) (frameCut s.radius) x 1 :=
  cjet_rCut (radius_cut hs) one_pos norm_one x

theorem cut_pos (hs : s.Good) (x) : 0 < cut s x :=
  mul_pos (cpowN_pos _) (hs.gauge_pos x)

theorem cut_regular (hs : s.Good) : Regular (cut s) :=
  (RegularOn.const _).mul hs.regular_gauge

theorem norm_cut (hx : ‖x‖ ≤ 1) :
    ‖cut s x‖ = ‖farScale‖ * s.height x := by
  rw [cut, norm_mul, s.norm_gauge hx]

theorem jet_cut (hs : s.Good) (hx : ‖x‖ ≤ 1) :
    JetBound (box (s.height x)) (cut s) x ‖cut s x‖ := by
  rw [cut, norm_mul]
  exact (JetBound.const _).mul (hs.jet_gauge hx)

theorem cut_ni {s : X → Shape} {x : X → AsymptoticVector3}
    (hm : NearlyInternalOn (fun t => (s t).m) S) (hx : NearlyInternalOn x S) :
    NearlyInternalOn (fun t => cut (s t) (x t)) S :=
  (NearlyInternalOn.const _).mul (Shape.niOn_gauge hm hx)

end Frame

/-! ## Low-frequency kernel operation -/

structure Source (w : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular w
  outside : ∀ x, 1 < ‖x‖ → w x = 0

namespace Source

variable {w : AsymptoticVector3 → AsymptoticVector3}

theorem compact (hw : Source w) : BoundedSupport w := ⟨1, hw.outside⟩

theorem cBsLo_apply (hw : Source w) {h} (hh : 0 < h) (x i) :
    NearlyInternal.cBsLo h w x i =
      cds univ [asymptoticUnitVec (i + 1)] (NearlyInternal.cLo h (fun y => w y (i + 2))) x -
      cds univ [asymptoticUnitVec (i + 2)] (NearlyInternal.cLo h (fun y => w y (i + 1))) x :=
  NearlyInternal.Annular.cBsLo_apply hw.reg hw.compact hh x i

/-- Joint domain (cutoff, observation point). -/
abbrev dom : Set (𝓡 × AsymptoticVector3) := {z | 0 < z.1}

theorem open_dom : IsOpen dom :=
  isOpen_lt continuous_const continuous_fst

theorem joint_cLo (hw : Source w) (i) (vs) :
    RegularOn (fun z => cds univ vs (NearlyInternal.cLo z.1 (fun y => w y i)) z.2) dom :=
  NearlyInternal.regularOn_cds_cLo (StarLocal.of_isOpen open_dom) open_dom.uniqueDiffOn
    RegularOn.id.fst (fun _ h => h)
    ((hw.reg.apply i).after RegularOn.id.snd)
    ⟨1, fun _ _ y hy => congrFun (hw.outside y hy) _⟩ RegularOn.id.snd vs

theorem joint_cBsLo (hw : Source w) :
    RegularOn (fun z => NearlyInternal.cBsLo z.1 w z.2) dom :=
  RegularOn.pi fun i =>
    ((hw.joint_cLo _ _).sub (hw.joint_cLo _ _)).congr (fun z hz =>
      hw.cBsLo_apply hz z.2 i)

theorem ni_cBsLo {w : X → AsymptoticVector3 → AsymptoticVector3}
    {h : X → 𝓡} {x : X → AsymptoticVector3}
    (hw : ∀ z ∈ S, Source (w z))
    (nw : NearlyInternalOn (Function.uncurry w) (S ×ˢ univ))
    (hh : ∀ z ∈ S, 0 < h z) (nh : NearlyInternalOn h S) (nx : NearlyInternalOn x S) :
    NearlyInternalOn (fun z => NearlyInternal.cBsLo (h z) (w z) (x z)) S := by
  have aux (i) (vs) := NearlyInternal.niOn_cds_cLo nh hh (nw.apply i)
    (fun z hz => (hw z hz).reg.apply _)
    ⟨1, fun z hz y hy => congrFun ((hw z hz).outside y hy) _⟩ nx vs
  exact NearlyInternalOn.pi fun i =>
    ((aux _ _).sub (aux _ _)).congr (fun z hz =>
      (hw z hz).cBsLo_apply (hh z hz) (x z) i)

end Source

/-! ## Near-internality through families -/

section Families

/-- We use a space variable as the second parameter coordinate. -/
theorem ni_weaken {p : X → AsymptoticVector3 → AsymptoticVector3}
    (hp : NearlyInternalOn (Function.uncurry p) (S ×ˢ univ)) :
    NearlyInternalOn (Function.uncurry (fun q : X × AsymptoticVector3 => p q.1))
      ((S ×ˢ univ) ×ˢ univ) :=
  hp.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd) (fun _ h => ⟨h.1.1, h.2⟩)

theorem ni_at {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    {F : X × AsymptoticVector3 → Y} {x : X × AsymptoticVector3 → AsymptoticVector3}
      (hf : NearlyInternalOn F (S ×ˢ univ)) (hx : NearlyInternalOn x (S ×ˢ univ)) :
    NearlyInternalOn (fun q => F (q.1, x q)) (S ×ˢ univ) :=
  hf.comp (NearlyInternalOn.id.fst.prod hx) (fun _ h => ⟨h.1, trivial⟩)

variable [Params] [FarApart] {p : X → AsymptoticVector3 → AsymptoticVector3}
  {x : X × AsymptoticVector3 → AsymptoticVector3}

theorem pose_jac
    (hp : ∀ z ∈ S, ∃ r, Pose r (p z))
    (np : NearlyInternalOn (Function.uncurry p) (S ×ˢ univ))
    (hx : NearlyInternalOn x (S ×ˢ univ)) :
    NearlyInternalOn (fun q => jacobianWithin univ (p q.1) (x q)) (S ×ˢ univ) := by
  refine ni_at (ni_jac_disp (r := de (-1)) (A := de 1) (Real.exp_pos _) np ?_ ?_) hx
  · exact fun z hz => (hp z hz).choose_spec.reg
  · exact fun z hz => (hp z hz).choose_spec.coarse

theorem ni_field {r : X → 𝓡} {w : X → AsymptoticVector3 → AsymptoticVector3}
    {h : X × AsymptoticVector3 → 𝓡}
    (hp : ∀ z ∈ S, ∃ r, Pose r (p z))
    (hw : ∀ z ∈ S, Source (w z))
    (hh : ∀ q ∈ S ×ˢ univ, 0 < h q)
    (nr : NearlyInternalOn r S)
    (np : NearlyInternalOn (Function.uncurry p) (S ×ˢ univ))
    (nw : NearlyInternalOn (Function.uncurry w) (S ×ˢ univ))
    (nh : NearlyInternalOn h (S ×ˢ univ))
    (nx : NearlyInternalOn x (S ×ˢ univ)) :
    NearlyInternalOn (fun q => frameField (r q.1) (p q.1) (w q.1) (h q) (x q)) (S ×ˢ univ) := by
  have nq : NearlyInternalOn (fun q => p q.1 (x q)) (S ×ˢ univ) :=
    ni_at np nx
  have hc := Source.ni_cBsLo (fun q h => hw _ h.1) (ni_weaken nw) hh nh nq
  have hd (q) (hq : q ∈ S ×ˢ univ) :
      (jacobianWithin univ (p q.1) (x q)).det ≠ 0 := by
    obtain ⟨_, h⟩ := hp _ hq.1
    rw [h.det]
    exact one_ne_zero
  exact (frameCut_ni (nr.comp NearlyInternalOn.id.fst (fun _ h => h.1)) nx).smul
    (((pose_jac hp np nx).matInv hd).mulVec hc)

/-- Near-internality through families. We can combine the kernel and
chart lemmas for just this regularity class (not going through bounds
on higher derivatives jointly). Need coarse spatial regularity to
pass to inverses and Jacobians. -/
theorem velocity_ni [NearlyInternal.ColKernelTheory]
    {s : X → Shape} {y ω : X → AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ z ∈ S, ∃ r R, Scene (s z) r R (p z) (y z))
    (hw : ∀ z ∈ S, (s z).Splits (ω z))
    (hr : NearlyInternalOn (fun z => (s z).radius) S) (hm : NearlyInternalOn (fun z => (s z).m) S)
    (hp : NearlyInternalOn (Function.uncurry p) (S ×ˢ univ))
    (hy : NearlyInternalOn (Function.uncurry y) (S ×ˢ univ))
    (ho : NearlyInternalOn (Function.uncurry ω) (S ×ˢ univ)) :
    NearlyInternalOn (fun q => frameDot (s q.1) (p q.1) (y q.1) (ω q.1) q.2) (S ×ˢ univ) ∧
    NearlyInternalOn (fun q => U (s q.1) (p q.1) (y q.1) (ω q.1) q.2) (S ×ˢ univ) := by
  let Φ z := chart (p z) (y z)
  let w z := vorticity (Φ z) (ω z)
  have hc z (hz : z ∈ S) : ∃ s r R, Chart s r R (Φ z) := by
    obtain ⟨_, _, h⟩ := h z hz
    exact ⟨_, _, _, h.chart_ok⟩
  have hs z (hz : z ∈ S) : Source (w z) := by
    obtain ⟨_, _, h⟩ := h z hz
    have a := h.chart_ok.pushed h.good (hw z hz)
    exact ⟨a.reg, a.outside⟩
  have hpose z (hz : z ∈ S) : ∃ r, Pose r (p z) := by
    obtain ⟨_, _, h⟩ := h z hz
    exact ⟨_, h.pose⟩
  have hcut q (hq : q ∈ S ×ˢ univ) : 0 < cut (s q.1) q.2 := by
    obtain ⟨_, _, h⟩ := h _ hq.1
    exact cut_pos h.good _
  have nx := NearlyInternalOn.id.snd.add hy
  have nΦ : NearlyInternalOn (Function.uncurry Φ) (S ×ˢ univ) :=
    ni_at (F := Function.uncurry p) hp nx
  have nw : NearlyInternalOn (Function.uncurry w) (S ×ˢ univ) :=
    Chart.vortNI hc nΦ ho
  have nd := ni_field hpose hs hcut hr hp nw
    (cut_ni (hm.comp NearlyInternalOn.id.fst (fun _ h => h.1)) NearlyInternalOn.id.snd) nx
  have nb : NearlyInternalOn (fun q => NearlyInternal.cBs (w q.1) (Φ q.1 q.2)) (S ×ˢ univ) :=
    ni_at (NearlyInternal.niOn_cBs nw ⟨1, fun z hz x hx => (hs z hz).outside x hx⟩) nΦ
  have nJ : NearlyInternalOn (fun q => (jacobianWithin univ (Φ q.1) q.2)⁻¹) (S ×ˢ univ) := by
    refine (ni_jac_disp (r := de (-100)) (A := de 1) (Real.exp_pos _) nΦ ?_ ?_).matInv ?_
    · intro z hz; obtain ⟨_, _, _, ha⟩ := hc _ hz; exact ha.reg
    · intro z hz; obtain ⟨_, _, _, ha⟩ := hc _ hz; exact ha.coarse
    · intro q hq; obtain ⟨_, _, _, ha⟩ := hc _ hq.1; exact (ha.det_pos _).ne'
  exact ⟨nd, nJ.mulVec (nb.sub ((pose_jac hpose hp nx).mulVec nd))⟩

end Families

/-! ## Regularity -/

section Regular

variable [Params]
    {s : Shape} {r R : ℝ} {p y ω w : AsymptoticVector3 → AsymptoticVector3}

theorem regular_field (b : 𝓡) {h : AsymptoticVector3 → 𝓡} {x : AsymptoticVector3 → AsymptoticVector3}
    (hp : Pose r p) (hw : Source w) (hh : ∀ z, 0 < h z)
    (rh : Regular h) (rx : Regular x) :
    Regular (fun z => frameField b p w (h z) (x z)) := by
  have rJ := (hp.reg.cjac uniqueDiffOn_univ).matInv
    (fun z _ => (hp.det z).trans_ne one_ne_zero)
  have rb := hw.joint_cBsLo.comp (rh.prod (hp.reg.after rx))
    (fun z _ => hh z)
  exact ((frameCut_regular b).after rx).smul ((rJ.after rx).mulVec rb)

theorem regular_dot (h : Scene s r R p y) (hw : Source (vorticity (chart p y) ω)) :
    Regular (frameDot s p y ω) :=
  regular_field _ h.pose hw (cut_pos h.good) (cut_regular h.good) h.tame.plusReg

theorem regular_U [NearlyInternal.ColKernelTheory] (h : Scene s r R p y)
    (hc : Chart s r R (chart p y)) (hw : Source (vorticity (chart p y) ω)) :
    Regular (U s p y ω) :=
  ((hc.reg.cjac uniqueDiffOn_univ).matInv (fun z _ => (hc.det_pos z).ne')).mulVec
    (((NearlyInternal.cBs_op.reg hw.reg hw.compact).after hc.reg).sub
      (((h.pose.reg.cjac uniqueDiffOn_univ).after h.tame.plusReg).mulVec (regular_dot h hw)))

end Regular

/-! ## Some useful identities -/

section Formulas

variable [Params] {s : Shape} {r R : ℝ} {p y ω Φ w : AsymptoticVector3 → AsymptoticVector3}

/-- A push involves a determinant division. For tests, space change
of variables pays for it exactly. -/
theorem push_mul (h : Push Φ ω w) (x) :
    (jacobianWithin univ Φ x).det • w (Φ x) = jacobianWithin univ Φ x *ᵥ ω x := by
  rw [← h.pull, mulVec_adj]

theorem push_value (h : Push Φ ω w) (hc : Chart s r R Φ) (x) :
    w (Φ x) = (jacobianWithin univ Φ x).det⁻¹ • (jacobianWithin univ Φ x *ᵥ ω x) := by
  rw [← push_mul h, inv_smul_smul₀ (hc.det_pos x).ne']

theorem push_source (h : Push Φ ω w) : Source w :=
  ⟨h.reg, h.outside⟩

theorem U_formula (h : Scene s r R p y) (ω : AsymptoticVector3 → AsymptoticVector3) (x) :
    let Φ := chart p y
    let w := vorticity Φ ω
    U s p y ω x = (jacobianWithin univ Φ x)⁻¹ *ᵥ (NearlyInternal.cBs w (Φ x) -
      frameCut s.radius (x + y x) • NearlyInternal.cBsLo (cut s x) w (Φ x)) := by
  dsimp only [U, frameDot, frameField]
  rw [Matrix.mulVec_smul, mulVec_inv _ (by rw [h.pose.det]; exact isUnit_one)]
  rfl

end Formulas

/-! ## Plots

Analyticity of physical velocity on a fixed exterior set and in moving
coordinates inside, along plotted traversals: move the sources with the
chart. Analyticity of frame velocity everywhere in labels, using also
that it's cut off (the pose needn't vary analytically outside). We appeal
to kernel covariance calculus; note that although the chart needn't
vary analytically outside, its Jacobian **determinant** does, since
that's true for both pose and frame shift.

-/

variable [Params] {s : Shape} {r R : ℝ}

/-- Along a plotted family (unit disc), record in particular analytic control
of the chart determinant *everywhere*. -/
structure Family (s : Shape) (r R : ℝ)
    (Φ ω w : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  chart : ∀ z, ‖z‖ < 1 → Chart s r R (Φ z)
  push : ∀ z, ‖z‖ < 1 → Push (Φ z) (ω z) (w z)
  plot : PosePlot Φ
  dω : ∀ x, Disc (fun z => ω z x)
  det : ∀ x, Disc (fun z => (jacobianWithin univ (Φ z) x).det)

namespace Family
variable {Φ ω w : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (h : Family s r R Φ ω w)
include h

theorem active {y : AsymptoticVector3} {z} (hz : ‖z‖ < 1) (hne : w z (Φ z y) ≠ 0) : ‖y‖ ≤ 1 :=
  ((h.chart z hz).unit y).mp
    (le_of_not_gt fun hh => hne ((h.push z hz).outside _ hh))

theorem jac {x} (hx : ‖x‖ ≤ 1) :
    Disc (fun z => jacobianWithin univ (Φ z) x) := by
  refine Disc.cjac ?_ (fun z hz => (h.chart z hz).reg.atPoint)
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  apply h.plot.disc
  rw [← sub_add_cancel y x]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  trop [hx, hy]

theorem det_le (x) (z) (hz : ‖z‖ < 1) :
    ‖(jacobianWithin univ (Φ z) x).det‖ ≤ ‖(jacobianWithin univ (Φ 0) x).det‖ := by
  rw [(h.chart _ hz).det_unit, (h.chart 0 (by simp)).det_unit]

theorem inv {x} (hx : ‖x‖ ≤ 1) :
    Disc (fun z => (jacobianWithin univ (Φ z) x)⁻¹) :=
  (h.jac hx).matInv_of_norm_le (h.det_le x)

theorem kernel : NearlyInternal.KernelChart univ Φ w where
  change z hz :=
    ⟨OpenRep.univ, (h.chart z hz).reg, (h.chart z hz).bijective.1.injOn,
      fun x _ => (h.chart z hz).det_pos x |>.ne'⟩
  cover z hz := by
    obtain ⟨K, hK, hk⟩ := exists_kSet_superset (Metric.isBounded_closedBall
      (x := (0 : AsymptoticVector3)) (r := 1))
    refine ⟨_, hK, subset_univ _, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := (h.chart z hz).bijective.2 x
    exact ⟨y, hk (by simpa using h.active hz hx), rfl⟩
  reg z hz := (h.push z hz).reg
  pull y _ := by
    by_cases hy : ‖y‖ ≤ 1
    · exact (((h.det y).inv_of_norm_le (h.det_le y)).smul
        ((h.jac hy).mulVec (h.dω y))).congr fun z hz =>
          (push_value (h.push z hz) (h.chart z hz) y).symm
    · exact (Disc.const 0).congr fun z hz =>
        (not_ne_iff.mp fun hne => hy (h.active hz hne)).symm
  det y _ := (h.det y).congr fun z hz => (abs_of_pos ((h.chart z hz).det_pos y)).symm

theorem interior {x} (hx : ‖x‖ ≤ 1) :
    NearlyInternal.KernelPair univ Φ w (fun z => Φ z x) := by
  rintro y _ ⟨z, hz, hy⟩
  have hy := h.active hz hy
  exact ⟨(h.plot.disc x hx).sub (h.plot.disc y hy),
    fun z hz => (h.plot.pair x y hx hy z hz).le⟩

theorem exterior {x : AsymptoticVector3} (hx : 1 < ‖x‖) :
    NearlyInternal.KernelPair univ Φ w (fun _ => x) := by
  rintro y _ ⟨z, hz, hy⟩
  have hy := h.active hz hy
  refine ⟨(Disc.const _).sub (h.plot.disc y hy), fun z hz => ?_⟩
  have he (z) (hz : ‖z‖ < 1) := ((h.chart z hz).unit y).mpr hy
  have ht := IsUltrametricDist.norm_add_le_max (x - Φ 0 y) (Φ 0 y)
  rw [sub_add_cancel] at ht
  trop [ht, hx, he z hz, he 0 (by simp)]

end Family

theorem velocityPlot [FarApart] [NearlyInternal.ColKernelTheory]
    {p y ω : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ z, ‖z‖ < 1 → Scene s r R (p z) (y z))
    (hw : ∀ z, ‖z‖ < 1 → s.Splits (ω z))
    (hp : PosePlot p)
    (hy : ∀ x, Disc (fun z => y z x))
    (ho : ∀ x, Disc (fun z => ω z x)) :
    VelocityPlot s p y ω := by
  let Φ z := chart (p z) (y z)
  let F z := id + y z
  let w z := vorticity (Φ z) (ω z)
  have hs := (h 0 (by simp)).good
  have dF (x) : Disc (fun z => F z x) := (Disc.const _).add (hy x)
  have dj (x) : Disc (fun z => jacobianWithin univ (F z) x) :=
    Disc.cjac (Eventually.of_forall dF)
      (fun z hz => (h z hz).tame.plusReg.atPoint)
  have c z hz := (h z hz).chart_ok
  have H : Family s r R Φ ω w :=
    ⟨c, fun z hz => (c z hz).pushed hs (hw z hz),
     Scene.plot h hp hy, ho, fun x => (dj x).det.congr (fun z hz => ((h z hz).det x).symm)⟩
  have hu x z hz : ‖F z x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := (h z hz).tame.plusUnit (by trop)
  -- Imposed Jacobian in the frame velocity formula: factor it to see
  -- analyticity. Not trying to compose with a plotted spatial argument
  -- without checking derivatives.
  have dp x (hx : ‖x‖ ≤ 1) :
      Disc (fun z => (jacobianWithin univ (p z) (F z x))⁻¹) := by
    refine ((dj x).matMul (H.inv hx)).congr fun z hz => ?_
    symm
    apply Matrix.inv_eq_right_inv
    dsimp only [F, Pi.add_apply, id_eq]
    rw [← Matrix.mul_assoc, ← (h z hz).jac]
    exact Matrix.mul_nonsing_inv _ (Ne.isUnit ((c z hz).det_pos x).ne')
  have df x (hx : ‖x‖ ≤ 1) :
      Disc (fun z => frameCut s.radius (F z x)) := by
    have hb := (hu x 0 (by simp)).mpr hx
    refine (dF x).compose_cjet one_pos (fun z hz => ?_)
      ((frameCut_regular _).mono (subset_univ _)) (fun v _ => jet_frameCut hs v)
    trop [hb, (hu x z hz).mpr hx]
  have lo x (hx : ‖x‖ ≤ 1) :
      Disc (fun z => NearlyInternal.cBsLo (cut s x) (w z) (Φ z x)) :=
    H.kernel.disc_cBsLo (H.interior hx) (Disc.const _) (fun _ _ => cut_pos hs x)
      (fun _ _ => le_rfl) []
  refine ⟨fun x hx => H.kernel.disc_cBs (H.exterior hx) [], ?_, ?_⟩
  · intro x
    by_cases hx : ‖x‖ ≤ 1
    · exact (df x hx).smul ((dp x hx).mulVec (lo x hx))
    refine (Disc.const 0).congr fun z hz => ?_
    have hhz : 1 < ‖x + y z x‖ := lt_of_not_ge fun hh => hx ((hu x z hz).mp hh)
    rw [frameDot, frameField, frameCut_zero hs hhz, zero_smul]
  · intro x hx
    have db : Disc (fun z => NearlyInternal.cBs (w z) (Φ z x)) := H.kernel.disc_cBs (H.interior hx) []
    exact ((H.inv hx).mulVec (db.sub ((df x hx).smul (lo x hx)))).congr
      (fun z hz => (U_formula (h z hz) (ω z) x).symm)

/-! ## Orthogonal symmetry -/

section Symmetry

variable (g : O2)

omit [Params]

theorem chart_conjugate (p y : AsymptoticVector3 → AsymptoticVector3) :
    chart (conjugate g p) (conjugate g y) = conjugate g (chart p y) :=
  conjugate_eq g (fun x => by
    change conjugate g p (g.act x + conjugate g y _) = _
    rw [conjugate_act, ← map_add, conjugate_act]
    rfl)

theorem frameCut_act (r) (x) :
    frameCut r (g.act x) = frameCut r x := by simp [frameCut, rCut]

-- Vorticity transforms with an extra sign; the curl compensates it.
theorem signed_source {w : AsymptoticVector3 → AsymptoticVector3} (hw : Source w) :
    Source (g.sign • conjugate g w) :=
  ⟨(RegularOn.const _).smul ((hw.reg.after (RegularOn.id.clm g⁻¹.act)).clm g.act), fun x hx => by
    simp [conjugate, hw.outside _ (by simpa using hx : 1 < ‖g⁻¹.act x‖)]⟩

theorem cBs_signed [NearlyInternal.ColKernelTheory]
    {w : AsymptoticVector3 → AsymptoticVector3} (hw : Source w) (x) :
    NearlyInternal.cBs (g.sign • conjugate g w) (g.act x) = g.act (NearlyInternal.cBs w x) := by
  have hg := signed_source g hw
  simpa [O2.mulVec_mat, O2.det_mat] using NearlyInternal.cBs_rigid g.transpose_mat_mul 0 g.sign
    hw.reg hw.compact hg.reg hg.compact
    (fun x => by simp [O2.mulVec_mat, conjugate_act]) x

theorem cBsLo_signed {w : AsymptoticVector3 → AsymptoticVector3}
    (hw : Source w) {h} (hh : 0 < h) (x) :
    NearlyInternal.cBsLo h (g.sign • conjugate g w)
      (g.act x) = g.act (NearlyInternal.cBsLo h w x) := by
  have hg := signed_source g hw
  simpa [O2.mulVec_mat, O2.det_mat] using NearlyInternal.cBsLo_rigid g.transpose_mat_mul 0 g.sign hh
    hw.reg hw.compact hg.reg hg.compact
    (fun x => by simp [O2.mulVec_mat, conjugate_act]) x

theorem field_signed {p w : AsymptoticVector3 → AsymptoticVector3} (hw : Source w)
    {h} (hh : 0 < h) (r x) :
    frameField r (conjugate g p) (g.sign • conjugate g w) h (g.act x) =
      g.act (frameField r p w h x) := by
  rw [frameField, conjugate_act, cBsLo_signed g hw hh, frameCut_act,
    jacobianWithin_conjugate, O2.inv_act_cancel, O2.conjugate_inv, O2.conjugate_mulVec,
    frameField, map_smul]

end Symmetry

theorem cut_act (g : O2) (s : Shape) (x) :
    cut s (g.act x) = cut s x := rfl

theorem velocity_symm [NearlyInternal.ColKernelTheory] [FarApart]
    {p y ω} (h : Scene s r R p y) (hw : s.Splits ω) (g : O2) :
    frameDot s (conjugate g p) (conjugate g y) (g.sign • conjugate g ω)
      = conjugate g (frameDot s p y ω) ∧
    U s (conjugate g p) (conjugate g y) (g.sign • conjugate g ω)
      = conjugate g (U s p y ω) := by
  have hc := h.chart_ok
  have he := hc.conj_vort ω g
  have hw := push_source (hc.pushed h.good hw)
  have edot (x) :
      frameDot s (conjugate g p) (conjugate g y) (g.sign • conjugate g ω) (g.act x)
        = g.act (frameDot s p y ω x) := by
    rw [frameDot, chart_conjugate, he, cut_act, conjugate_act,
      ← map_add, field_signed g hw (cut_pos h.good x)]
    rfl
  refine ⟨conjugate_eq g edot, conjugate_eq g fun x => ?_⟩
  rw [U, chart_conjugate, he, conjugate_act, conjugate_act, ← map_add, edot,
    jacobianWithin_conjugate, jacobianWithin_conjugate, O2.inv_act_cancel, O2.inv_act_cancel,
    O2.conjugate_mulVec, cBs_signed g hw, ← map_sub, O2.conjugate_inv, O2.conjugate_mulVec]
  rfl

end VelocityAux

export VelocityAux (velocity_ni velocityPlot velocity_symm)

end HarmonicTransfer.Tip.Step

end

end OAI.MathematicalPhysics.NavierStokes
