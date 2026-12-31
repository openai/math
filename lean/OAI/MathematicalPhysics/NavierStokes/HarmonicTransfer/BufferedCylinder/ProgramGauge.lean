module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Reel
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Pull
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
import OAI.Analysis.AsymptoticField.Stress.Drift
import OAI.Analysis.AsymptoticField.Flow.Chart

/-!
# The program gauge in root unwinding

Use the ambient pullback bounds of Arena. Curvature control in
the gauge naturally wants the "hybrid" quantity: derivative, in
reference coordinates, of the inverse Jacobian.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Seam

open Analysis.AsymptoticField Asymptotic.Wind Set Metric Function Filter
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]

namespace Take

variable (p : Take)

abbrev Q := p.play.b
abbrev H := p.play.prog
variable {t : 𝓡} {x y : AsymptoticVector3}

theorem Q_S (t) (x) : p.Q t ((p.f t).S x) = (p.f t).shiftX x :=
  (p.play_good.atAll t).left _

variable [PhysicalAPI]

theorem inside (ht : t ∈ dates) :
    p.Q t y ∈ p.T.space ↔ y ∈ (p.f t).S '' p.T.space := by
  constructor
  · intro h
    obtain ⟨x, hx, e⟩ := (p.estimates ht).bij_shiftX.surjOn h
    refine ⟨x, hx, (p.play_good.atAll t).right.injective ?_⟩
    exact (p.Q_S t x).trans e
  · rintro ⟨x, hx, rfl⟩
    rw [p.Q_S]
    exact (p.estimates ht).bij_shiftX.mapsTo hx

theorem work (ht : t ∈ dates) (hy : p.Q t y ∈ p.T.space) : ‖y‖ ≤ aperture :=
  let ⟨_, hx, e⟩ := (p.inside ht).mp hy
  e ▸ ((p.estimates ht).norm_S hx).trans p.play_good.workspace

variable [FarApart]

/-- In the bulk (larger radii), a much cheaper pullback, needed
since the velocity perturbation is larger. -/
private theorem bulk (ht : t ∈ dates) (hx : x ∈ p.T.space)
    (hl : dn (-30) < p.T.radius x) :
    PullBound (p.play.f t) (p.Q t ((p.f t).S x)) ((dn 0.1) ^ 2) ((dn 0.1) ^ 3) := by
  rw [p.Q_S]
  let z := (p.f t).shiftX x
  have hz : z ∈ p.T.space := (p.estimates ht).bij_shiftX.mapsTo hx
  have d : p.T.depth z ≤ dn 1e-9 :=
    p.good.ready.charge_small hz.1 (by simpa [z, Frame.shiftX, Tube.radius] using hl)
  have j : JetBound (Stage.dirs p.T z) (p.play.f t) z 1 :=
    (p.frame ht).stage.jet (x := (p.δ, z)) ⟨p.phase, hz⟩
  apply PullBound.coarse j.reg _ (by tfast)
  · have dp : 0 < p.T.depth z := zero_lt_one.trans_le (p.good.ready.charge_lb hz.1)
    have sub : {v | ‖v‖ ≤ (dn 0.1)⁻¹} ⊆ Stage.dirs p.T z := by
      intro v hv
      change ‖v‖ ≤ _ at hv
      refine ⟨(norm_hor_le v).trans (hv.trans (by tfast)),
        (norm_le_pi_norm v _).trans (hv.trans (inv_anti₀ (pow_pos dp _) ?_))⟩
      exact (pow_le_pow_left₀ dp.le d _).trans (by tfast)
    have jac := j.cjac (r := (dn 0.1)⁻¹) (by tfast)
      (fun _ hv => sub (mem_closedBall_zero_iff.mp hv))
    rw [div_inv_eq_mul, one_mul] at jac
    exact jac.mono_set sub
  · exact eventually_of_mem (p.T.isOpen_space.mem_nhds hz) fun _ hv =>
      (p.frame ht).stage.det p.phase hv

variable [HarmCol] [NearlyInternal.ColKernelTheory]

omit [FarApart] in
theorem div (ht : t ∈ dates) (y) : cdiv univ (p.vel t) y = 0 :=
  have w := (p.estimates ht).window
  (Raw.velocity_div w.reg w.support ((p.play.prog_regular t).regAt univ_mem) _).trans
    (p.play.prog_cdiv t y)

/-- Small costs for both variations in the exterior.
Inside, this is asserted only for the program variation. -/
private theorem cheap (ht : t ∈ dates) {K}
    (hk : K = p.H t ∨ (K = p.vel t ∧ p.Q t y ∉ p.T.space)) :
    ‖jacobianWithin univ (p.Q t) y *ᵥ (p.vel t y - p.H t y)‖ ≤ dn (-0.1) ∧
      Lyap.Cheap (p.Q t) (p.H t) (p.vel t) K y (dn (-0.1)) := by
  by_cases tiny : max ‖(p.f t).raw.b y‖ ‖jacobianWithin univ (p.f t).raw.b y‖ ≤ dn (-1.73)
  · have ti : p.play.Tiny p.vel t y (dn 0.001 * dn (-1.73)) :=
      Play.Tiny.of_vel rfl (p.estimates ht).window
        (mul_le_mul p.ok.clock (le_of_max_le_left tiny) (norm_nonneg _) (by tfast))
        (mul_le_mul p.ok.clock (le_of_max_le_right tiny) (norm_nonneg _) (by tfast))
    exact p.play_good.cheap (p.geometry _ _) ti
      (hk.symm.imp_left And.left) (by tfast)
  · have hin : p.Q t y ∈ p.T.space := by
      rw [p.inside ht]
      by_contra n
      exact tiny ((p.estimates ht).exterior n)
    obtain rfl := hk.resolve_right (fun h => h.2 hin)
    obtain ⟨x, hx, rfl⟩ := (p.inside ht).mp hin
    have hl := lt_of_not_ge (fun h => tiny ((p.estimates ht).tiny hx h))
    refine p.play_good.cheap_pull (p.bulk ht hx hl) ?_ ?_
    · unfold vel Raw.vel
      rw [add_sub_cancel_left, norm_smul]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul p.ok.clock ((p.estimates ht).norm_b _) (norm_nonneg _) (by tfast))
        (by tfast)).trans (by tfast)
    · rw [sub_self, norm_zero, mul_zero]; tfast

variable {a b : 𝓡} {Y : 𝓡 → AsymptoticVector3}

omit [PhysicalAPI] [HarmCol] [NearlyInternal.ColKernelTheory] in
private theorem gap (i : uIcc a b ⊆ dates) : dn (-0.1) * ‖b - a‖ < 1 :=
  (mul_le_of_le_one_right (by tfast) (short_dates.small
    (i right_mem_uIcc) (i left_mem_uIcc))).trans_lt (by tfast)

theorem confine (i : uIcc a b ⊆ dates)
    (hy : CTraj p.vel Y (uIcc a b)) (ha : ‖Y a‖ ≤ aperture) :
    ‖p.Q b (Y b) - p.Q a (Y a)‖ < 1 ∧ max 1 ‖Y b‖ = max 1 ‖Y a‖ :=
  p.play_good.confine hy (fun t ht _ => (p.cheap (i ht) (.inl rfl)).1)
    (by tfast) (gap i) ha

theorem stays (i : uIcc a b ⊆ dates)
    (hy : CTraj p.vel Y (uIcc a b)) (ha : ‖Y a‖ ≤ aperture)
    (t) (ht : t ∈ uIcc a b) :
    ‖Y t‖ ≤ aperture ∧
      (p.Q t (Y t) ∈ p.T.space ↔ p.Q a (Y a) ∈ p.T.space) :=
  have sub := uIcc_subset_uIcc_left ht
  let ⟨d, e⟩ := p.confine (sub.trans i) (hy.mono sub) ha
  ⟨Play.shell_le e p.play_good.workspace ha,
    fun h => Tube.space_near h (by rwa [norm_sub_rev]), fun h => Tube.space_near h d⟩

variable [DriveAPI]

theorem exists_traj (i : uIcc a b ⊆ dates) (hy : ‖y‖ ≤ aperture) :
    ∃ Y, CTraj p.vel Y (uIcc a b) ∧ Y a = y := by
  refine NearlyInternalOn.exists_traj_of_bound
    (p.reg_vel.ni.mono (prod_mono i (Subset.refl _))) (B := aperture) ?_
  rintro t ht Y h rfl
  exact (p.stays ((uIcc_subset_uIcc_left ht).trans i) h hy t right_mem_uIcc).1

omit [DriveAPI] in
private theorem cost (i : uIcc a b ⊆ dates)
    (hy : CTraj p.vel Y (uIcc a b)) (ha : ‖Y a‖ ≤ aperture) {K d}
    (hk : K = p.H ∨ (K = p.vel ∧ p.Q a (Y a) ∉ p.T.space))
    (hd : CTraj (clin K Y) d (uIcc a b)) :
    ‖d b‖ ≤ dn 2000 * ‖d a‖ := by
  have s := p.stays i hy ha
  have jac : ‖jacobianWithin univ (p.play.b a) (Y a)‖ ≤ dn 1.1 := by
    rw [p.play_good.back_jac]
    exact (p.geometry _ _).inv
  refine (Lyap.cost_bound (p.play_good.gauge.variation hy (fun t ht =>
    ⟨trivial, mem_closedBall_zero_iff.mpr (s t ht).1⟩) hd ?_
      (by tfast) (gap i)).1 jac (by tfast) (p.play_good.b_lower (p.geometry _ _).jac)).trans
        (mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _))
  intro t ht
  refine (p.cheap (i ht) ?_).2
  rcases hk with rfl | ⟨rfl, h⟩
  · exact .inl rfl
  · exact .inr ⟨rfl, (s t ht).2.not.mpr h⟩

/-- To finish stability it suffices to control actual variations
in the interior. -/
theorem close
    (variation : ∀ ⦃a b Y d⦄, uIcc a b ⊆ dates → CTraj p.vel Y (uIcc a b) →
      (∀ t ∈ uIcc a b, p.Q t (Y t) ∈ p.T.space) →
      CTraj (clin p.vel Y) d (uIcc a b) →
      ‖d b‖ ≤ dn 2000 * ‖d a‖) :
    Room p.vel p.H dates aperture 1 (dn 2000) := by
  refine Room.of_bound p.play_good.workspace (by tfast)
    (RegOn.toNIDiff p.reg_vel isOpen_univ)
    (RegOn.toNIDiff (p.play_good.regular_prog.mono (subset_univ _)) isOpen_univ)
    (fun _ _ _ i hy ha => (p.confine i hy ha).2) ?_
  rintro a b Y i hy ha K d (rfl | rfl) hd
  · by_cases h : p.Q a (Y a) ∈ p.T.space
    · exact variation i hy (fun t ht => (p.stays i hy ha t ht).2.mpr h) hd
    · exact p.cost i hy ha (.inr ⟨rfl, h⟩) hd
  · exact p.cost i hy ha (.inl rfl) hd

end Take

/-!
## Stability and tangent normalization via passive labels

In the interior we get a second gauge, which rides with the actual
velocity, by inverting S then reading labels. This completes
the stability proof and also yields tangent normalization.
-/

namespace Take

variable (p : Take) {t : 𝓡} {x y : AsymptoticVector3}

/-- Spacetime cylinder. -/
def domain : Set (𝓡 × AsymptoticVector3) :=
  {w | w.1 ∈ dates ∧ p.Q w.1 w.2 ∈ p.T.space}

/-- Explicit inverse to S. -/
def z (t : 𝓡) (y : AsymptoticVector3) : AsymptoticVector3 :=
  let x := p.Q t y
  x - inj2 ((p.f t).C x)

/-- Passive-label gauge. -/
def L (t : 𝓡) (y : AsymptoticVector3) : AsymptoticVector3 := (p.f t).label (p.z t y)

theorem open_domain : IsOpen p.domain :=
  (dates_open.preimage continuous_fst).inter
    (p.T.isOpen_space.preimage (continuousOn_univ.mp p.play_good.regular_b.ni.continuousOn))

/-- Straight endpoint condition. -/
def StraightEnd := EqOn (p.f tEnd).state p.s.initial p.T.dom

variable (fin : p.StraightEnd)

section
include fin

theorem end_rule (hx : x ∈ p.T.space) :
    (p.f tEnd).label x = x ∧
    (p.f tEnd).m x = p.s.g x • O2.spin x ∧
    (p.f tEnd).a x = p.s.a x := by
  rw [Frame.label, Frame.m, Frame.a, fin ⟨p.phase, hx⟩]
  exact ⟨add_zero _, rfl, rfl⟩

theorem end_jac (hx : x ∈ p.T.space) :
    jacobianWithin univ (p.f tEnd).label x = 1 :=
  (jacobianWithin_congr (g := id) (eventually_of_mem (p.T.isOpen_space.mem_nhds hx)
    fun _ h => (p.end_rule fin h).1)).trans (jacobianWithin_id ..)

end

section
variable [PhysicalAPI]

theorem mem (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    (t, (p.f t).S x) ∈ p.domain :=
  ⟨ht, (p.inside ht).mpr ⟨x, hx, rfl⟩⟩

theorem onto (h : (t, y) ∈ p.domain) : y ∈ (p.f t).S '' p.T.space :=
  (p.inside h.1).mp h.2

end

variable [FarApart]

theorem z_S (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    p.z t ((p.f t).S x) = x := by
  rw [z, p.Q_S]
  exact Dynamics.FG.unshift (p.frame ht) hx

theorem L_S (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    p.L t ((p.f t).S x) = (p.f t).label x := by rw [L, p.z_S ht hx]

variable [PhysicalAPI] [DriveAPI] [HarmCol]

theorem reg_L : RegularOn (uncurry p.L) p.domain := by
  have q : RegularOn (uncurry p.Q) p.domain :=
    p.play_good.regular_b.mono (subset_univ _)
  have rz : RegularOn (uncurry p.z) p.domain :=
    q.sub ((p.reg_C.comp (RegularOn.id.fst.prod q) (fun _ h => ⟨h.1, h.2⟩)).clm inj2)
  refine p.reg_label.comp (RegularOn.id.fst.prod rz) ?_
  rintro ⟨t, y⟩ h
  obtain ⟨x, hx, rfl⟩ := p.onto h
  refine ⟨h.1, show p.z t _ ∈ _ from ?_⟩
  rwa [p.z_S (show t ∈ dates from h.1) hx]

theorem regAt (h : (t, y) ∈ p.domain) : RegularAt (uncurry p.L) (t, y) :=
  p.reg_L.regAt (p.open_domain.mem_nhds h)

theorem gauge [NearlyInternal.ColKernelTheory] : Lyap p.L p.vel p.domain where
  isOpen := p.open_domain
  reg := p.reg_L
  space h := (p.reg_vel.holdLeft h.1).regAt univ_mem
  rate {t y} h := by
    obtain ⟨x, hx, rfl⟩ := p.onto h
    have mem := p.region h.1 hx
    have regS : RegularAt (uncurry fun s => (p.f s).S) (t, x) := p.reg_S.regAt mem
    rw [← Material.rate_change regS (p.rate_S h.1 hx) (p.regAt h)]
    refine (Material.rate_congr ?_).trans (p.rate_label h.1 hx)
    exact eventually_of_mem mem fun _ hp => p.L_S hp.1 hp.2

theorem jac (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    jacobianWithin univ (p.L t) ((p.f t).S x) * (p.f t).J x =
      jacobianWithin univ (p.f t).label x := by
  have n := p.T.isOpen_space.mem_nhds hx
  rw [Frame.J, ← jacobianWithin_comp (Material.slice (p.regAt (p.mem ht hx))).diff
    ((p.estimates ht).reg_S.regAt n).diff]
  exact jacobianWithin_congr (eventually_of_mem n fun _ h => p.L_S ht h)

theorem det_jac (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    (jacobianWithin univ (p.L t) ((p.f t).S x)).det = (jacobianWithin univ (p.f t).label x).det := by
  rw [← p.jac ht hx, Matrix.det_mul, (p.estimates ht).det hx, mul_one]

theorem jac_bound (h : (t, y) ∈ p.domain) :
    ‖jacobianWithin univ (p.L t) y‖ ≤ dn 310 := by
  have ht : t ∈ dates := h.1
  obtain ⟨x, hx, rfl⟩ := p.onto h
  have w : 0 < dn (-300) := Real.exp_pos _
  have j : JetBound (closedBall 0 (dn (-300))) (p.f t).label x (dn 1) := by
    have st := Dynamics.SG.jet (p.frame ht).state (p := (p.δ, x)) ⟨p.phase, hx⟩
    refine ((JetBound.id (Tube.norm_le_one hx)
      (fun _ h => (mem_closedBall_zero_iff.mp h).trans (by tfast))).add
        (st.right ?_).fst.snd).mono (max_le (by tfast) (by tfast))
    intro v hv
    simpa [mem_closedBall_zero_iff, Prod.norm_def] using hv
  have b := p.estimates ht
  have bound := (norm_matMul_le ..).trans (mul_le_mul (j.cjac w (Subset.refl _)).norm
    (b.norm_inv hx) (norm_nonneg _) (by tfast))
  rw [← p.jac ht hx, mul_assoc, Matrix.mul_nonsing_inv _ (by rw [b.det hx]; exact isUnit_one),
    mul_one] at bound
  exact bound.trans (by tfast)

theorem identify (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    jacobianWithin univ (p.L t) ((p.f t).S x) *ᵥ (p.f t).raw.W ((p.f t).S x) =
      jacobianWithin univ (p.f t).label x *ᵥ (p.f t).m x ∧
    (p.f t).raw.a ((p.f t).S x) = (p.f t).a x := by
  rw [Raw.W, Raw.a, (p.estimates ht).raw_S hx, ← p.jac ht hx, ← Matrix.mulVec_mulVec]
  exact ⟨rfl, rfl⟩

variable [NearlyInternal.ColKernelTheory]

theorem to_end (h : (t, y) ∈ p.domain) :
    ∃ Y, CTraj p.vel Y (uIcc t tEnd) ∧ Y t = y ∧
      ∀ a ∈ uIcc t tEnd, (a, Y a) ∈ p.domain := by
  have i := short_dates.conn.uIcc_subset (show t ∈ dates from h.1) straight_date
  have w : ‖y‖ ≤ aperture := p.work h.1 h.2
  obtain ⟨Y, hy, rfl⟩ := p.exists_traj i w
  exact ⟨Y, hy, rfl, fun a ha => ⟨i ha, (p.stays i hy w a ha).2.mpr h.2⟩⟩

include fin

theorem det (h : (t, y) ∈ p.domain) :
    (jacobianWithin univ (p.L t) y).det = 1 := by
  obtain ⟨Y, hy, rfl, s⟩ := p.to_end h
  obtain ⟨x, hx, e⟩ := p.onto (s _ right_mem_uIcc)
  rw [← Lyap.determinant p.gauge hy s (fun a ha => p.div (s a ha).1 _),
    ← e, p.det_jac straight_date hx, p.end_jac fin hx, Matrix.det_one]

theorem room : Room p.vel p.H dates aperture 1 (dn 2000) := by
  apply p.close
  intro a b Y d i hy mem hd
  have s (t) (ht : t ∈ uIcc a b) : (t, Y t) ∈ p.domain := ⟨i ht, mem t ht⟩
  have e := congrArg norm (p.gauge.invariant hy s hd)
  exact (Lyap.cost_via_det e.le (p.jac_bound (s a left_mem_uIcc))
    (p.jac_bound (s b right_mem_uIcc)) (p.det fin (s b right_mem_uIcc))).trans
    (mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _))

/-! ## Tangent transport -/

/-- Derivative of frame label in the material tangent direction. -/
theorem carries (ht : t ∈ dates) (hx : x ∈ p.T.space)
    (ha : (p.f t).a x ≠ 0) :
    jacobianWithin univ (p.f t).label x *ᵥ (p.f t).m x = O2.spin ((p.f t).label x) := by
  obtain ⟨Y, hy, e, s⟩ := p.to_end (p.mem ht hx)
  obtain ⟨z, hz, f⟩ := p.onto (s _ right_mem_uIcc)
  have rides := Raw.Rides.shader dates_open p.picture.reg p.picture.eqn
  have sub : uIcc t tEnd ⊆ dates := fun _ h => (s _ h).1
  have hd := rides.tangent_traj sub hy
  have wt := rides.weight_traj sub hy
  have inv := p.gauge.invariant hy s hd
  rw [e, ← f] at inv wt
  unfold r at wt inv
  rw [(p.identify ht hx).2, (p.identify straight_date hz).2, (p.end_rule fin hz).2.2] at wt
  rw [(p.identify ht hx).1, (p.identify straight_date hz).1, p.end_jac fin hz, Matrix.one_mulVec,
    (p.end_rule fin hz).2.1, (p.tracks.state straight_date).straight.one z (wt.symm ▸ ha),
    one_smul] at inv
  have drift := Lyap.drift p.gauge hy s (R := 0) (by simp)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, e, ← f, p.L_S ht hx, p.L_S straight_date hz,
    (p.end_rule fin hz).1] at drift
  rw [← inv, drift]

/-- At snapshot with axisymmetric state, m is exactly angular on charge. -/
theorem spin (ht : t ∈ dates)
    (sym : ∀ g : O2, EqOn ((p.f t).state.orient g) (p.f t).state p.T.dom)
    (hx : x ∈ p.T.space) (ha : (p.f t).a x ≠ 0) :
    (p.f t).m x = O2.spin x := by
  have equiv (g : O2) : (p.f t).label (g.act x) = g.act ((p.f t).label x) := by
    have hx' : ((p.f t).phase, g.act x) ∈ p.T.dom := ⟨p.phase, (space_act g).mpr hx⟩
    rw [Frame.label, Frame.label, ← sym g hx', State.orient, g.inv_act_cancel, map_add]
    rfl
  have reg : RegularAt (uncurry fun t => (p.f t).label) (t, x) :=
    p.reg_label.regAt (p.region ht hx)
  have unit : IsUnit (jacobianWithin univ (p.f t).label x).det := by
    rw [← p.det_jac ht hx, p.det fin (p.mem ht hx)]
    exact isUnit_one
  refine Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr unit) ?_
  rw [p.carries fin ht hx ha]
  rw [jacobianWithin_mulVec]
  exact (O2.dirDerivWithin_spin_eq (Material.slice reg) (fun _ => equiv _)).symm

end Take

end HarmonicTransfer.BufferedCylinder.Seam

namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol

variable [Scale] [Params] [FarApart] [PhysicalAPI] [DriveAPI] [DynamicAPI]
  [HarmCol] [NearlyInternal.ColKernelTheory]

public theorem Motif.Good.room {T w} {M : Motif} (h : M.Good T w)
    {d : Dial} (hd : d.OK) {s : Straight} (hs : s.Good T) :
    Room (fun t => (M.raw d T s t).vel ((M.play 0).prog t) d.clock) (M.play 0).prog dates
      aperture 1 (dn 2000) :=
  (h.output hd hs).room (h.straight hd hs)

public theorem Booking.Good.spin {T} {B : Booking} {K} (h : B.Good K T)
    {d : Dial} (hd : d.OK) {s : Straight} (hs : s.Good T) :
    let f := B.M.frame d T s K.start
    ∀ x ∈ T.space, f.a x ≠ 0 → f.m x = O2.spin x := by
  intro f x hx ha
  have ht : K.start ∈ dates := by rw [← h.start]; exact h.span B.A.start_mem
  exact (h.good.output hd hs).spin (h.good.straight hd hs) ht (h.symm hd hs) hx ha

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
