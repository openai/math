module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.TipLink
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Pulse
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Film
import OAI.Analysis.AsymptoticField.ConormalBounds.Flow
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Pull
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.CastleProof
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.CoLocal
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Data.Disks
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.Tame
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Ball


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.BufferedCylinder
open Analysis.AsymptoticField Asymptotic.Wind Tip Filter Set
open scoped FastCol Topology

section
variable [Scale]

/-! ## Taking conormal bounds along an integral curve -/

section

variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
  {P : Set (AsymptoticVector3 → AsymptoticVector3)} {f : AsymptoticVector3 → Y}
    {A : ℝ} {v : AsymptoticVector3 → AsymptoticVector3}

theorem span_along {p : 𝓡 → AsymptoticVector3} {t} (span : CoSpan P (p t) P v)
    (path : ∀ᶠ u in 𝓝 t, HasRegularDerivAlongAt u 1 p (v (p u)))
    (h : CoAt P f (p t) A) :
    JetBound {z | ‖z‖ ≤ 1} (fun z => f (p z)) t A := by
  apply CoAt.cjet
  have v_f : CoAt {v} f (p t) A := h.carried (by simpa)
  refine v_f.comp ⟨path.self_of_nhds.1, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have m : v ∘ p ∈ (fun g => g ∘ p) '' {v} := mem_image_of_mem _ rfl
  refine (CoSpan.smul (coAt_const (show ‖a‖ ≤ 1 from ha)) (.of_mem m)).congr ?_
  filter_upwards [path] with u d
  change fderiv 𝓡 p u a = a • v (p u)
  rw [← d.eqn, dirDerivWithin_univ, ← map_smul, smul_eq_mul, mul_one]

end

variable [Params]

/-- Geometry and radius booked for the tilt. -/
structure Terminal where
  s : Shape
  ell : 𝓡 → 𝓡
  b : AsymptoticVector3 → AsymptoticVector2
  cut : AsymptoticVector3 → 𝓡
  R : ℝ
  good : s.Good
  width : Width ell
  nozzle : Nozzle s ell
  buffer : Buffered s ell b cut
  big : 1 ≤ R
  radius : s.radius ≤ fixed R

namespace Terminal

variable (h : Terminal) {x y : AsymptoticVector3}

def field (x : AsymptoticVector3) :=
  boost⁻¹ • mk3 (h.b x) 1

def path (t : 𝓡) (x : AsymptoticVector3) := coFlow h.field t x

def bend (t : 𝓡) (x : AsymptoticVector3) := hor (h.path t x - x)

def drift (t : 𝓡) (x : AsymptoticVector3) := h.cut x • h.bend t x

variable {z z' t : 𝓡}

theorem thick (z) : 0 < ‖h.ell z‖ := norm_pos_iff.mpr (h.width.pos z).ne'

theorem small (z) : ‖h.ell z‖ ≤ 1 := by
  simpa using norm_mono (h.width.pos z).le (h.width.le_one z)

theorem stable (hz : ‖z' - z‖ < 1) : ‖h.ell z'‖ = ‖h.ell z‖ :=
  residual_stable (fun _ _ _ _ => trivial) h.width.reg
    (fun u _ => h.width.jet u) trivial hz

theorem cut_le (x) : ‖h.cut x‖ ≤ 1 := (h.buffer.jet_cut x).norm

theorem cut_lip (x y) : ‖h.cut y - h.cut x‖ ≤ ‖y - x‖ * (1 / ‖h.ell (x 2)‖) := by
  rcases lt_or_ge ‖y - x‖ 1 with hx | hx
  · refine (h.buffer.regular_cut.mono (subset_univ (Metric.ball x 1))).lip_of_cjet
      Metric.isOpen_ball (fun _ ht => mem_ball_iff_norm.mpr (residual_segment hx ht))
      (h.thick _) (fun z hz => (h.buffer.jet_cut z).mono_set ?_)
    have e : ‖h.ell (z 2)‖ = ‖h.ell (x 2)‖ :=
      h.stable ((norm_le_pi_norm (z - x) 2).trans_lt (mem_ball_iff_norm.mp hz))
    intro v hv
    rw [mem_closedBall_zero_iff, norm_asymptoticVector3] at hv
    exact ⟨e.symm ▸ (max_le_iff.mp hv).1, (max_le_iff.mp hv).2.trans (h.small _)⟩
  · trop [hx, h.thick (x 2), h.small (x 2), h.cut_le x, h.cut_le y]

theorem field_regular : Regular h.field :=
  (RegularOn.const _).smul (RegOn.mk3 h.buffer.reg (.const _))

theorem field_equiv (g : O2) (x) : h.field (g.act x) = g.act (h.field x) := by
  simp [field, h.buffer.equiv, g.act_mk3]

variable [FarApart]

theorem chart : CoChart {h.field} univ 1 where
  pos := one_pos
  thick _ _ := subset_univ _
  reg := by rintro _ rfl; exact h.field_regular
  norm := by
    rintro _ rfl x _
    rw [field, norm_smul, norm_mk3]
    trop [h.buffer.le x, h.small (x 2)]
  diff := by
    rintro _ rfl x _
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    have d : HasRegularDerivAlongAt x w h.field _ :=
      (CDAt.mk3 ((h.buffer.reg.regAt Filter.univ_mem).cdat w) (.const 1)).const_smul _
    rw [← dirDerivWithin_univ, d.eqn, norm_smul, norm_mk3]
    trop [h.buffer.diff x w]

/-! ## Tangential velocities -/

/-- Box-coordinate velocity. -/
def vel (x v : AsymptoticVector3) := Sinv x (h.field (pos x v))

theorem tangent_span (on : h.cut x ≠ 0) {v} (hv : v ∈ Tip.small) :
    CoSpan (h.s.fields x) v (h.s.fields x) (h.vel x) := by
  have tilt := h.buffer.tilt on
  have co i : CoAt (h.s.fields x) (fun w => mk3 (h.b (pos x w)) 1 i) v ‖len x i‖ := by
    have a := tilt.co.jets (mem_small.mp hv)
    fin_cases i
    · exact a.apply 0
    · exact a.apply 1
    · exact coAt_const (by change ‖(1 : 𝓡)‖ ≤ _; simp [(h.buffer.box on).2.2])
  let d := ts (-1)
  have dn : d ≠ 0 := norm_pos_iff.mp (by unfold d; trop [])
  let tg i u := d • (h.s.patch x).tg i u
  have mem i : tg i ∈ h.s.fields x := Mask.tg tilt.safe i
  have coeff i : CoAt (h.s.fields x) (fun u => d⁻¹ * h.vel x u i) v 1 := by
    simp only [vel, Sinv_apply, field, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine ((coAt_const le_rfl).mul (co i)).mono ?_
    unfold d
    trop []
  refine (CoSpan.sum (s := Finset.univ)
    (fun i _ => CoSpan.smul (coeff i) (.of_mem (mem i)))).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hv] with u hu
  have tangent : (h.s.patch x).n u ⬝ᵥ h.vel x u = 0 := by
    rw [vel, field, map_smul, dotProduct_smul, tilt.tangent (mem_small.mp hu), smul_zero]
  refine ((h.s.patch x).sum_tg (h.vel x u) tangent).symm.trans ?_
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold tg
  rw [mul_comm d⁻¹, mul_smul, inv_smul_smul₀ dn]

/-! ## Slope trajectories -/

abbrev U := {t : 𝓡 | ‖t‖ < 1}

theorem path_joint : RegularOn (Function.uncurry h.path) (U ×ˢ univ) :=
  h.chart.regularOn_joint_global rfl h.field_regular

theorem path_reg (x) : RegularOn (h.path · x) U :=
  h.path_joint.comp (RegularOn.id.prod (.const x)) (fun _ ht => ⟨ht, trivial⟩)

omit [FarApart] in
@[simp] theorem path_zero (x) : h.path 0 x = x :=
  coFlow_zero _ _

omit [Params] [FarApart] in
theorem openU : IsOpen U := isOpen_lt continuous_norm continuous_const

theorem path_deriv (x) (ht : ‖t‖ < 1) :
    HasRegularDerivAlongAt t 1 (h.path · x) (h.field (h.path t x)) :=
  .of_hasDerivAt ((h.path_reg x).regAt (openU.mem_nhds ht)) (h.chart.deriv rfl trivial ht)

theorem bend_reg (x) : RegularOn (h.bend · x) U :=
  ((h.path_reg x).sub (.const x)).clm hor

theorem bend_deriv (x) (ht : ‖t‖ < 1) :
    HasRegularDerivAlongAt t 1 (h.bend · x) (boost⁻¹ • h.b (h.path t x)) := by
  simpa [field, bend] using! ((h.path_deriv x ht).sub (.const x)).clm hor

omit [Params] [FarApart] in
theorem start (ht : ‖t‖ < 1) : uIcc 0 t ⊆ U :=
  fun _ hz => (dc_norm_step hz).trans_lt ht

theorem axial (x) (ht : ‖t‖ < 1) :
    h.path t x 2 = x 2 + boost⁻¹ * t := by
  have d := (((h.path_reg x).apply 2).sub ((RegularOn.const boost⁻¹).mul .id)).ni
  have e := (d.mono (start ht)).eq_of_deriv_zero (fun z hz =>
    (((h.path_deriv x (start ht hz)).apply 2).sub (HasRegularDerivAlongAt.id.const_mul _)).of_eq
      (by simp [field]) |>.hasDerivAt.hasDerivWithinAt)
  simpa [sub_eq_iff_eq_add] using e

theorem vertical (x) (ht : ‖t‖ < 1) : ‖h.path t x 2 - x 2‖ < 1 := by
  rw [h.axial x ht, add_sub_cancel_left]
  trop [ht]

theorem bend_le (x) (ht : ‖t‖ < 1) : ‖h.bend t x‖ ≤ ‖t‖ * ‖h.ell (x 2)‖ := by
  suffices ‖h.bend t x - h.bend 0 x‖ ≤ ‖t - 0‖ * ‖h.ell (x 2)‖ by simpa [bend]
  refine ((h.bend_reg x).ni.mono (start ht)).norm_sub_le'
    (fun _ hz => (h.bend_deriv x (start ht hz)).hasDerivAt.hasDerivWithinAt) (fun z hz => ?_)
  trop [h.buffer.le (h.path z x), h.stable (h.vertical x (start ht hz))]

theorem drift_le (x) (ht : ‖t‖ < 1) : ‖h.drift t x‖ ≤ ‖t‖ * ‖h.ell (x 2)‖ := by
  unfold drift
  trop [h.cut_le x, h.bend_le x ht]

theorem drift_lip (x y) (ht : ‖t‖ < 1) :
    ‖h.drift t x - h.drift t y‖ ≤ ‖t‖ * ‖x - y‖ := by
  have d : ‖h.bend t x - h.bend t y‖ ≤ ‖t‖ * ‖x - y‖ := by
    rw [bend, bend, ← map_sub]
    exact (norm_hor_le _).trans (h.chart.lip_move rfl trivial trivial ht)
  unfold drift
  rw [← sub_add_sub_cancel _ (h.cut x • h.bend t y), ← smul_sub, ← sub_smul]
  trop [d, h.cut_le x, h.cut_lip y x, h.bend_le y ht]

/-- Data on the bulk trajectories: ordinary trajectory jets. -/
theorem along {Y : Type} {Y₀ : ℕ → Type}
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : AsymptoticVector3 → Y} {A : ℝ} (co : h.s.Co x f A) (on : h.cut x ≠ 0) :
    RegularOn (fun t => f (h.path t x)) U ∧ ∀ t, ‖t‖ < 1 →
      JetBound {z | ‖z‖ ≤ 1} (fun t => f (h.path t x)) t A := by
  obtain ⟨spot, L, K⟩ := h.buffer.box on
  have stays t (ht : ‖t‖ < 1) : ‖coord x (h.path t x)‖ < 1 := by
    rw [spot.coord_lt, ← map_sub, L, K]
    exact ⟨(h.bend_le x ht).trans_lt (by trop [ht, h.thick (x 2)]), h.vertical x ht⟩
  obtain e : (fun t => f (h.path t x)) =
      (fun w => f (pos x w)) ∘ (fun t => coord x (h.path t x)) := by
    simp [Function.comp_def, spot.pos_coord]
  rw [e]
  constructor
  · exact co.reg.comp ((regular_coord x).after (h.path_reg x))
      (fun _ ht => mem_small.mpr (stays _ ht))
  · intro t ht
    refine span_along (f := fun w => f (pos x w))
       (h.tangent_span on (mem_small.mpr (stays t ht))) ?_ (co.jets (stays t ht))
    filter_upwards [openU.mem_nhds ht] with u hu
    simpa [vel, spot.pos_coord] using
      (h.path_deriv x hu).after _ ((regular_coord x).regAt univ_mem)

theorem bend_jet (on : h.cut x ≠ 0) (ht : ‖t‖ < 1) :
    JetBound {z | ‖z‖ ≤ 1} (h.bend · x) t 1 := by
  refine JetBound.of_dirDerivWithin ((h.bend_reg x).regAt (openU.mem_nhds ht)) ?_ ?_
  · trop [h.bend_le x ht, h.small (x 2), ht]
  intro v hv
  change ‖v‖ ≤ 1 at hv
  have j := (h.along (h.buffer.tilt on).co on).2 _ ht
  refine (((JetBound.const v).smul ((JetBound.const boost⁻¹).smul j)).mono
    (by trop [hv, (h.buffer.box on).1.horiz_le])).congr ?_
  filter_upwards [openU.mem_nhds ht] with u hu
  rw [← (h.bend_deriv x hu).eqn, ← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]

theorem drift_jet (x) (ht : ‖t‖ < 1) :
    JetBound {z | ‖z‖ ≤ 1} (h.drift · x) t 1 := by
  by_cases on : h.cut x = 0
  · simp only [drift, on, zero_smul]
    exact (JetBound.const 0).mono (by simp)
  exact ((JetBound.const (h.cut x)).smul (h.bend_jet on ht)).mono (by trop [h.cut_le x])

theorem drift_sym (g : O2) (x) (ht : ‖t‖ < 1) :
    h.drift t (g.act x) = g.act2 (h.drift t x) := by
  have path : h.path t (g.act x) = g.act (h.path t x) := by
    simpa using! h.chart.affine rfl g.act 0 1 (by simp [h.field_equiv]) x ht (by simpa)
  simp [drift, h.buffer.equiv_cut, bend, path]

/-! ## The pilot -/

def pilot : Leaf where
  disp t x := mk3 (h.drift t x) t
  axial _ _ _ := mk3_two ..
  small t ht x := by
    rw [norm_mk3]
    trop [h.drift_le x ht, h.small (x 2)]
  lip t ht x y := by
    rw [← mk3_sub, norm_mk3, sub_self]
    trop [h.drift_lip x y ht]
  jet t ht x :=
    (CJet.mk3 (h.drift_jet x ht) (.id ht.le (fun _ hv => hv))).mono (by simp)
  reg := by
    have j := (h.buffer.regular_cut.after RegularOn.id.snd).smul
      ((h.path_joint.sub RegularOn.id.snd).clm hor)
    exact (RegOn.mk3 j RegularOn.id.fst).mono (fun _ ht => ⟨ht, trivial⟩)

def base : Base where
  R := h.R
  ell z := ‖h.ell z‖
  pilot := h.pilot

theorem nice : h.base.Nice where
  R_ge := h.big
  ell_lb {z} _ := (show dn (-200) ≤ de (-60) by trop []).trans (h.width.lower z)
  ell_le _ := h.small _
  ell_eq _ := h.stable
  end_small _ hz :=
    (h.width.tiny ((by norm_num : (0.8 : 𝓡) ≤ 0.83).trans hz)).trans_le (by trop [])
  symm ht g x := by simp [base, pilot, Leaf.fly, h.drift_sym g x ht, g.act_mk3]

theorem marked (hx : h.s.mark x) (F) : x ∈ (h.base.tube F).marked := by
  have a : x ∈ (h.base.tube F).support := by
    refine ⟨(h.good.guarded hx).le.trans (by norm_num [topZ]), ?_⟩
    rw [radSq, ← L_sq_dot]
    exact pow_le_pow_left₀ (L_nonneg x)
      ((h.good.radius_bound hx).trans (le_trans (by linarith only [h.good.radius_one]) h.radius)) _
  exact ⟨a, Tube.support_subset _ a, (norm_L x).symm.trans (h.nozzle.size hx)⟩

/-! ## Tameness

Gentle displacements: if a probe visits a mark the starting point
is marked as well. At the fine displacement scale the conormal
bounds guarantee ordinary jets on the relevant box.
-/

def Gentle (x y : AsymptoticVector3) (r : ℝ) : Prop :=
  ‖y 2 - x 2‖ < r ∧
    ‖hor y - hor x‖ < r * max ‖h.ell (x 2)‖ ‖hor x‖

omit [FarApart] in
theorem mark_back {r} (hr : r ≤ 1) (g : h.Gentle x y r) (hy : h.s.mark y) : h.s.mark x := by
  obtain ⟨v, u⟩ := g
  have hz := v.trans_le hr
  refine h.good.mark_cell hy ((h.good.box hy).coord_lt.mpr ?_)
  rw [norm_sub_rev, norm_sub_rev (x 2), h.nozzle.gap hy]
  refine ⟨?_, hz⟩
  trop [u, hr, h.stable hz, h.nozzle.size hy, norm_L y]

abbrev fine := ‖fineAxis‖

theorem tiny {v : AsymptoticVector3} (hv : ‖v‖ ≤ dn (-300)) (hz : ‖z‖ < 1) (x : AsymptoticVector3) :
    h.Gentle x (x + z • v) fine := by
  rw [Gentle, Pi.add_apply, map_add, add_sub_cancel_left, add_sub_cancel_left]
  constructor
  · trop [norm_le_pi_norm (z • v) 2, hz, hv]
  · trop [norm_hor_le (z • v), hz, hv, h.width.lower (x 2)]

theorem dilate (hz : ‖z‖ < 1) (x) :
    h.Gentle x (x + (z * dscale (-1.001)) • inj2 (hor x)) fine := by
  simp [Gentle]
  constructor <;> trop [hz, h.thick (x 2)]

variable {F : Fold}
local notation "T" => h.base.tube F

theorem twist (hf : FinalFold F) (hs : x 2 ∈ BufferedCylinder.axial) {r : ℝ} (hz : ‖z‖ < 1)
    (hr : ‖boost * F.delta (x 2) z‖ < r) : h.Gentle x ((T).around z x) r := by
  simp only [Gentle, h.base.around, map_add, Pi.add_apply, mk3_two, hor_mk3, add_sub_cancel_left]
  constructor
  · trop [hr]
  · trop [hr, h.thick (x 2), h.nice.side_le (hf.zoom_lt hs hz) x]

theorem bulk_path (hf : FinalFold F) (hs : x 2 ∈ BufferedCylinder.axial)
    (on : h.cut x = 1) (hz : ‖z‖ < 1) :
    (T).around z x = h.path (boost * F.delta (x 2) z) x := by
  have ht := hf.zoom_lt hs hz
  rw [h.base.around]
  apply ext_hor
  · simp [Base.side, base, pilot, drift, bend, on]
  · rw [h.axial x ht, ← mul_assoc,
      inv_mul_cancel₀ (norm_pos_iff.mp (by trop []))]
    simp

variable {f : AsymptoticVector3 → 𝓡}
variable (supp : ∀ x, f x ≠ 0 → h.s.mark x)
variable (co : ∀ x, h.s.mark x → ∃ A, h.s.Co x f A)
variable {p : 𝓡 → AsymptoticVector3}

omit [FarApart] in
include supp in
theorem disc_off {r : ℝ} (hr : r ≤ 1) (hx : ¬h.s.mark x)
    (hp : ∀ z, ‖z‖ < 1 → h.Gentle x (p z) r) : Disc (fun z => f (p z)) :=
  (Disc.const 0).congr fun z hz => Eq.symm (not_ne_iff.mp fun ne =>
    hx (h.mark_back hr (hp z hz) (supp _ ne)))

include supp co

theorem disc_gentle (d : Disc p) (hp : ∀ z, ‖z‖ < 1 → h.Gentle x (p z) fine) :
    Disc (fun z => f (p z)) := by
  have r : fine ≤ 1 := by trop []
  by_cases hx : h.s.mark x
  swap; · exact h.disc_off supp r hx hp
  obtain ⟨A, c⟩ := co x hx
  have box := h.good.box hx
  let B := Metric.ball (0 : AsymptoticVector3) fine
  have sub : B ⊆ Tip.small := Metric.ball_subset_ball r
  have rig := rigOn_ball_of_cjet (by trop []) (c.reg.mono sub)
    (fun _ hv => c.cjet_box (mem_small.mp (sub hv)))
  have dc : Disc (fun z => coord x (p z)) :=
    (Disc.const (Sinv x)).clm_apply (d.sub (.const x))
  refine (rig dc ?_).congr (fun z _ => congrArg f (box.pos_coord (p z)))
  intro z hz
  rw [mem_ball_zero_iff, norm_coord]
  obtain ⟨v, u⟩ := hp z hz
  trop [v, u, h.nozzle.size hx, h.nozzle.gap hx, norm_L x]

theorem disc_twist (hf : FinalFold F) (hx : x ∈ (T).space) :
    Disc (fun z => f ((T).around z x)) := by
  rcases le_total 0.896 |x 2| with hot | bulk
  · refine h.disc_gentle supp co (x := x) ((hf.ready h.nice).around_disc hx) fun z hz =>
      h.twist hf hx.1 hz ?_
    rw [norm_mul, hf.good.norm_delta (axial_box hx.1) hz]
    trop [hf.hot hx.1 hot, hz]
  · by_cases hm : h.s.mark x
    swap
    · exact h.disc_off supp le_rfl hm (fun _ hz => h.twist hf hx.1 hz (hf.zoom_lt hx.1 hz))
    have on := h.buffer.covers hm (bulk.trans (by norm_num))
    obtain ⟨_, j⟩ := co x hm
    obtain ⟨reg, jet⟩ := h.along j (by rw [on]; exact one_ne_zero)
    have sub : Metric.ball (0 : 𝓡) 1 ⊆ U := fun _ hu => mem_ball_zero_iff.mp hu
    have rig := rigOn_ball_of_cjet one_pos (reg.mono sub) (fun t ht => jet t (sub ht))
    have d := (Disc.const boost).mul (hf.good.disc_delta (axial_box hx.1))
    exact (rig d (fun _ hz => mem_ball_zero_iff.mpr (hf.zoom_lt hx.1 hz))).congr
      (fun _ hz => congrArg f (h.bulk_path hf hx.1 on hz).symm)

/-- The straight data inherit tameness across the change of probes. -/
theorem tame (hf : FinalFold F) (sy : ∀ (g : O2) x, f (g.act x) = f x) :
    (T).Tame (fun p => f p.2) := by
  rintro P ⟨_, x⟩ hx
  have d := Dynamics.move_disc (hf.ready h.nice) P hx.2
  cases P with
  | twist => exact h.disc_twist supp co hf hx.2
  | tiny v hv =>
    rw [Prod.norm_def, max_le_iff] at hv
    exact h.disc_gentle supp co d (fun _ hz => h.tiny hv.2 hz x)
  | dilate => exact h.disc_gentle supp co d (fun _ hz => h.dilate hz x)
  | rotate => exact (Disc.const (f x)).congr fun z _ => (sy (.proper z) x).symm
  | phase => exact Disc.const (f x)

omit supp co

theorem straight (fold : FinalFold F) {d} (ready : Data.Ready h.s d) :
    (readStraight d).Good (T) := by
  have t := ready.splits.total
  have nice (L : Payload →L[𝓡] 𝓡) (le : ∀ u, ‖L u‖ ≤ ‖u‖)
      (inv : ∀ g u, L (Payload.act g u) = L u) :
      Nice (T) (fun x => L (d x)) := by
    have supp x (hx : L (d x) ≠ 0) := t.support x (fun h => hx (by rw [h, map_zero]))
    have sym (g : O2) x : L (d (g.act x)) = L (d x) := by rw [t.equiv, inv]
    exact {
      reg := t.reg.clm L
      support := fun _ hx => h.marked (supp _ hx) F
      bound := fun x => (le _).trans ((t.le x).trans (by trop []))
      sym := sym
      tame := h.tame supp (fun x hx => ⟨_, (t.co x hx).clm L⟩) fold sym }
  have tag i : Nice (T) (fun x => (d.tag x).1 i) :=
    nice ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ..).comp
      (ContinuousLinearMap.snd ..)))
      (fun u => (norm_le_pi_norm u.2.1 i).trans
        ((show ‖u.2.1‖ ≤ ‖u.2‖ from le_max_left ..).trans (le_max_right ..)))
      (fun _ _ => rfl)
  exact {
    b := nice (.fst ..) (fun _ => le_max_left ..) (fun _ _ => rfl)
    a := tag 0
    g := tag 1
    guard := ready.guard
    one := fun x => (ready.marker x).force
    weak := tipWeakToRT h.good t (fun x hx _ => (norm_L x).trans (h.marked hx F).2.2) }

end Terminal
end

/-! ## Two stages of choice -/

public class HallCapacity [Scale] [Hall] [Layout] : Prop where
  radius : Layout.geo.v.radius ≤ fixed Hall.R

public theorem chooseHall [Play.API] :
    WStep (FarApart LayoutOK TheaterBudget) (Hall HallOK : HallCapacity) := by
  filter_upwards
  intros
  obtain ⟨k, hk⟩ := LayoutOK.good.vertical.radius_arch
  have lo : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨w, law⟩ := buildRoot (3 * 2 ^ k) (dn 2e-20) (dn 1.02)
    (one_le_mul_of_one_le_of_one_le (by norm_num) lo) (by trop []) (by trop [])
  have hw : Castle w (2 ^ k) := ⟨lo, law⟩
  obtain ⟨_, family, pulse⟩ := Play.exists_family (m := w.step) TheaterBudget.budget
    law.r_ge law.norm_r.le (Hyper.kSet_Iio w.n) (fun _ hi => law.step hi) law.ni_step
  obtain ⟨u, hu⟩ := hw.make_hop family pulse
  let hall : Hall := ⟨2 ^ k, w, u⟩
  refine ⟨hall, ⟨hw, hu⟩, ⟨(le_abs_self _).trans ?_⟩⟩
  change _ ≤ fixedHom (2 ^ k : ℝ)
  rw [map_pow, map_ofNat]
  simpa using hk

public theorem chooseFlight :
    WStep (FarApart LayoutOK PatternOK HallOK HallCapacity) (Flight : FlightOK) := by
  filter_upwards
  intros
  obtain ⟨_, _, buffer⟩ := PatternOK.carries.exit.slope
  let h := Terminal.mk _ _ _ _ _ (PatternOK.carries.vertical.good le_rfl)
    LayoutOK.good.width PatternOK.carries.exit buffer HallOK.castle.large
    ((PatternOK.carries.vertical.radius le_rfl).trans_le HallCapacity.radius)
  let flight : Flight := ⟨h.base⟩
  exact ⟨flight, ⟨rfl, h.nice, h.straight HallOK.castle.finalFold⟩⟩

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
