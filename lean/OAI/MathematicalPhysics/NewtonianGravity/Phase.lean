module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus.Blowup
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Using the phase of the focus

At the contact station, write the first momentum of the link back to this station.
After subtracting the stable branch, and dividing by ρ^n, one gets a
leading term that depends on n via the phase. (We use phase φ = **negative** of accumulated
rotation.) Here are the formula, the smooth convergence statement, and
the two uses of phase control for this expression:

* detune the rotation parameter, to allow tuning the mixed derivative;
* at fixed parameters (irrational base angle), many choices of length,
  for creating crossings with desired geometry.

Key nondegeneracy in both cases: an isomorphism applied to a
nonzero constant vector rotating through φ.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus

open Filter Set Fold Transmit
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-- Input data for the final focus rescaling. -/
structure Sheet extends Slide where
  good : toSlide.Good
  tr : TransmissionAt S

def Sheet.build {D : Slide} (h : D.Good) (ht : Transmission) : Sheet where
  toSlide := D
  good := h
  tr := ht.forSaddle h.valid

/-! ## Rotation arithmetic -/

private theorem rot_eq {a b : ℝ} (h : (a : Real.Angle) = b) :
    rot a = rot b := by
  simp only [rot, ← Real.Angle.cos_coe, ← Real.Angle.sin_coe, h]

/-- Choose many lengths realizing any limiting phase. -/
theorem dense_phase {θ : ℝ} (h : Irrational (θ / Real.pi)) (φ : ℝ) :
    ∃ (n : ℕ → ℕ) (a : ℕ → ℝ), Tendsto n atTop atTop ∧ Tendsto a atTop (𝓝 φ) ∧
      ∀ i, rot (-(n i * θ)) = rot (a i) := by
  let co : ℝ → AddCircle (2 * Real.pi) := fun x => x
  have hi : Irrational (-θ / (2 * Real.pi)) := by
    rw [neg_div, mul_comm, ← div_div]
    simpa using (h.div_natCast (m := 2) (by decide)).neg
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hc : MapClusterPt (co φ) atTop (fun n : ℕ => n • co (-θ)) :=
    mapClusterPt_atTop_nsmul_iff_mem_topologicalClosure_zmultiples.mpr
      (AddCircle.denseRange_zsmul_coe_iff.mpr hi _)
  have hco : IsOpenMap co := QuotientAddGroup.isOpenMap_coe
  have step (i : ℕ) :
      ∃ n ≥ i, ∃ a, dist a φ < 1 / (i + 1) ∧ co a = n • co (-θ) :=
    frequently_atTop.mp (hc.frequently (eventually_mem_set.mpr
      (hco.image_mem_nhds (Metric.ball_mem_nhds φ (show (0 : ℝ) < 1 / (i + 1) by positivity))))) i
  choose n hn a ha he using step
  refine ⟨n, a, tendsto_atTop_mono hn tendsto_id, ?_, fun i => rot_eq ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (ha i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  · rw [← mul_neg, ← nsmul_eq_mul, Real.Angle.coe_nsmul]
    exact (he i).symm

/-- Small detuning to zero phase. -/
def detuneBase (θ : ℝ) (n : ℕ) :=
  θ - (n : ℝ)⁻¹ * ((n * θ : ℝ) : Real.Angle).toReal

/-- Rotate to a desired phase by a small detuning. -/
def detune (θ : ℝ) (n : ℕ) (φ : ℝ) := detuneBase θ n - (n : ℝ)⁻¹ * φ

theorem detune_eq (θ : ℝ) {n : ℕ} (hn : 0 < n) (φ : ℝ) :
    rot (-(n * detune θ n φ)) = rot φ := by
  refine rot_eq ?_
  have h : (n : ℝ) ≠ 0 := by positivity
  rw [detune, detuneBase, mul_sub, mul_sub, mul_inv_cancel_left₀ h,
    mul_inv_cancel_left₀ h, Real.Angle.coe_neg, Real.Angle.coe_sub, Real.Angle.coe_sub,
    Real.Angle.coe_toReal, sub_self, zero_sub, neg_neg]

theorem base_lim (θ : ℝ) : Tendsto (detuneBase θ) atTop (𝓝 θ) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.pi) atTop (𝓝 0) :=
    zero_mul Real.pi ▸ tendsto_natCast_atTop_atTop.inv_tendsto_atTop.mul_const _
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => ?_) h)
  simp only [Real.dist_eq, detuneBase, sub_right_comm θ, sub_self, zero_sub, abs_neg, abs_mul]
  rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Real.Angle.abs_toReal_le_pi _) (by positivity)

/-! ## The ellipse -/

lemma e₀_ne : e₀ ≠ 0 :=
  fun h => one_ne_zero (congrArg (fun x : Q => x 0) h : (1 : ℝ) = 0)

lemma e₁_ne : e₁ ≠ 0 :=
  fun h => one_ne_zero (congrArg (fun x : Q => x 1) h : (1 : ℝ) = 0)

section

variable {A : Op Q} {x y : Q}

theorem ellipse (hA : Function.Surjective A) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ (φ c : ℝ), 0 < c ∧ A (rot φ x) = c • y := by
  obtain ⟨z, hz⟩ := hA y
  have hne : z ≠ 0 := fun h => hy (by rw [← hz, h, map_zero])
  have hp : 0 < ‖x‖ / ‖z‖ := by positivity
  have h : ‖x‖ = ‖(‖x‖ / ‖z‖) • z‖ := by
    rw [norm_smul_of_nonneg hp.le, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
  obtain ⟨φ, hφ⟩ := rot_span h
  exact ⟨φ, _, hp, by rw [hφ, map_smul, hz]⟩

theorem ellipse_tangent (hA : Function.Surjective A) (hx : x ≠ 0)
    {φ : ℝ} (h : A (rot φ x) 0 = 0) :
    A (J (rot φ x)) 0 ≠ 0 := by
  intro h'
  obtain ⟨ψ, c, hc, hψ⟩ := ellipse hA hx e₀_ne
  have : A (rot ψ x) 0 = 0 := by
    rw [← sub_add_cancel ψ φ, rot_add_apply, rot_apply, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, h, h', mul_zero, add_zero]
  rw [hψ, smul_apply, e₀, pair₀, mul_one] at this
  exact hc.ne' this

end

/-! ## The base link -/

namespace Sheet
variable (D : Sheet)

/-- Link momentum as a function of endpoint positions. -/
def momentum (n : ℕ) (p : Plane) (z : P4) :=
  (link D.S D.A D.B n p z).1

/-- Map in original station coordinates. -/
def back (n : ℕ) (p : Plane) :=
  passage D.S D.A D.B n p

private theorem mirrors_AB : Mirrors D.S D.mirror false true D.A 0 D.B where
  src := D.good.stable
  tgt := D.good.unstable
  station := D.good.rev_station
  center := rfl

private theorem mirrors_BA : Mirrors D.S D.mirror true false D.B 0 D.A where
  src := D.good.unstable
  tgt := D.good.stable
  station := D.good.rev_station
  center := neg_neg _

theorem info : LinkInfo D.S D.A 0 D.B 0 :=
  D.tr.single D.good.stable D.good.unstable

theorem cv_momentum : CConv ω atTop (D.S.p0, 0)
    (fun n z => D.momentum n z.1 z.2) (fun z => D.A.v z.1 z.2.1) :=
  D.info.conv.fst

theorem spans :
    ∀ᶠ z : ℕ × Plane × P4 in atTop ×ˢ 𝓝 (D.S.p0, 0),
      D.back z.1 z.2.1 (z.2.2.1, D.momentum z.1 z.2.1 z.2.2) =
        (z.2.2.2, -D.momentum z.1 z.2.1 (z.2.2.2, z.2.2.1)) := by
  refine (D.info.gen.and (D.tr.link_rev D.good.acts D.mirrors_AB D.mirrors_BA)).mono ?_
  rintro ⟨n, p, x, y⟩ ⟨hg, hr⟩
  have h : D.momentum n p (y, x) = -(link D.S D.A D.B n p (x, y)).2 :=
    congrArg Prod.fst hr
  dsimp only
  rw [h, neg_neg]
  exact hg.spans

def recv (p : Plane) (x : Q) := adj (ampD D.S false D.A p x)
def send (p : Plane) := amp D.S true D.B p

/-- Leading interaction from a phase: adjoint of derivative of the stable amplitude,
rotation, unstable amplitude. -/
def echo (p : Plane) (φ : ℝ) (z : P4) :=
  D.recv p z.1 (rot φ (D.send p z.2))

private theorem send_info : BranchInfo D.S true D.B 0 :=
  D.tr.branch D.good.unstable

theorem send_smooth : ContDiffAt ℝ ω (Function.uncurry D.send) (D.S.p0, 0) :=
  D.send_info.amp_smooth

theorem send_inv : (fderiv ℝ (D.send D.S.p0) 0).IsInvertible :=
  D.send_info.amp_invertible

theorem send_ne : D.send D.S.p0 0 ≠ 0 := by
  intro h
  have i : D.A.point D.S.p0 0 = D.B.point D.S.p0 0 := by
    unfold Slide.B Station.point
    dsimp only
    rw [D.good.through, neg_zero]
  exact D.good.hom_nonzero (i.trans
    ((D.send_info.amp_eq_zero.mp h).trans (D.good.origin _)))

theorem recv_smooth : ContDiffAt ℝ ω (Function.uncurry D.recv) (D.S.p0, 0) :=
  have h : ContDiffAt ℝ ω (Function.uncurry (fun z : Plane × Q => amp D.S false D.A z.1))
      ((D.S.p0, 0), 0) :=
    ccomp (f := fun z : (Plane × Q) × Q => (z.1.1, z.2)) (D.tr.branch D.good.stable).amp_smooth
      (contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd)
  contDiff_adj.contDiffAt.comp _ (h.fderiv (g := Prod.snd) contDiffAt_id.snd le_top)

private theorem onto_adj {A : Op Q} (h : A.IsInvertible) :
    Function.Surjective (adj A) :=
  have i : adj A * adj A.inverse = 1 :=
    (adj_mul ..).symm.trans ((congrArg adj h.inverse_comp_self).trans adj_one)
  fun x => ⟨adj A.inverse x, DFunLike.congr_fun i x⟩

theorem recv_onto : Function.Surjective (D.recv D.S.p0 0) :=
  onto_adj (D.tr.branch D.good.stable).amp_invertible

theorem echo_smooth (φ : ℝ) :
    ContDiffAt ℝ ω (fun z : Plane × ℝ × P4 => D.echo z.1 z.2.1 z.2.2) (D.S.p0, φ, 0) :=
  have h : ContDiffAt ℝ ω (fun z : Plane × ℝ × P4 => z) (D.S.p0, φ, 0) := contDiffAt_id
  (ccomp D.recv_smooth (h.fst.prodMk h.snd.snd.fst)).clm_apply
    ((contDiff_rot.contDiffAt.comp _ h.snd.fst).clm_apply
      (ccomp D.send_smooth (h.fst.prodMk h.snd.snd.snd)))

/-! ## Asymptotics of interaction -/

/-- Radius function made everywhere positive by a fallback away from p₀. -/
def base (p : Plane) : ℝ :=
  if 0 < D.rho p then D.rho p else 1

theorem base_pos (p : Plane) : 0 < D.base p := by
  unfold base
  split
  · assumption
  · exact one_pos

private theorem base_eq : D.base =ᶠ[𝓝 D.S.p0] D.rho :=
  (D.good.rho_smooth.continuousAt.eventually_const_lt
    (D.good.rho_base.symm ▸ D.good.valid.pos : 0 < D.rho D.S.p0)).mono fun _ h => ite_eq_left h

theorem base₀ : D.base D.S.p0 = D.S.r :=
  D.base_eq.eq_of_nhds.trans D.good.rho_base

theorem base_smooth : ContDiffAt ℝ ω D.base D.S.p0 :=
  D.good.rho_smooth.congr_of_eventuallyEq D.base_eq

def power (n : ℕ) (p : Plane) := D.base p ^ n

theorem power_pos (n : ℕ) (p : Plane) : 0 < D.power n p :=
  pow_pos (D.base_pos _) _

theorem cv_power : CConv ω atTop D.S.p0 D.power (fun _ => 0) :=
  have h : ‖D.base D.S.p0‖ < 1 := by
    rw [Real.norm_of_nonneg (D.base_pos _).le, D.base₀]
    exact D.good.valid.lt
  (cConv_fixed (D.base_smooth.eventually (by simp))).post (cconv_pow_zero _ h)

/-- Difference of link momentum from stable branch, normalized. -/
def normalized (n : ℕ) (p : Plane) (z : P4) :=
  (D.power n p)⁻¹ • (D.momentum n p z - D.A.v p z.1)

private theorem leading {n : ℕ} {p : Plane} {φ : ℝ}
    (hp : D.base p = D.rho p) (h : rot (-(n * p.2)) = rot φ) (z : P4) :
    (interaction D.S D.A D.B n p z).1 = D.power n p • D.echo p φ z := by
  simp only [interaction, D.good.rotation, ← hp, smul_pow, rot_pow, adj_smul, adj_rot, h]
  exact map_smul (D.recv p z.1) _ _

private def error (n : ℕ) (p : Plane) (z : P4) :=
  (D.power n p)⁻¹ • (D.momentum n p z - D.A.v p z.1 - (interaction D.S D.A D.B n p z).1)

private theorem normalized_eq {n : ℕ} {p : Plane} {φ : ℝ}
    (hp : D.base p = D.rho p) (h : rot (-(n * p.2)) = rot φ) (z : P4) :
    D.normalized n p z = D.echo p φ z + D.error n p z := by
  rw [error, D.leading hp h, smul_sub, inv_smul_smul₀ (D.power_pos _ _).ne', add_sub_cancel]
  rfl

private theorem cv_error : CConv ω atTop (D.S.p0, 0)
    (fun n z => D.error n z.1 z.2) (fun _ => 0) := by
  have hr := D.good.valid.pos
  have hr1 := D.good.valid.lt
  have hr2 : D.S.r ^ 2 < D.S.r := by
    rw [sq]
    exact mul_lt_of_lt_one_right hr hr1
  obtain ⟨c, hc, hc'⟩ := exists_between ((Real.lt_sqrt hr.le).mpr hr2)
  have hc0 := hr.trans hc
  have hc1 : c < 1 := hc'.trans (by simpa using Real.sqrt_lt_sqrt hr.le hr1)
  let d := fun z : Plane × P4 => c ^ 2 / D.base z.1
  have hd : ‖d (D.S.p0, 0)‖ < 1 := by
    dsimp only [d]
    rw [D.base₀, Real.norm_of_nonneg (by positivity), div_lt_one hr]
    exact (Real.lt_sqrt hc0.le).mp hc'
  have hds : ContDiffAt ℝ ω d (D.S.p0, 0) :=
    contDiffAt_const.div (ccomp D.base_smooth contDiffAt_id.fst) (D.base_pos _).ne'
  have hi := (cConv_fixed (hds.eventually (by simp))).post (cconv_pow_zero _ hd)
  refine (hi.smul (D.info.expansion hc hc1).fst).congr
    (.of_forall fun ⟨n, p, z⟩ => ?_) (.of_forall fun _ => (zero_smul ..).symm)
  dsimp only [error, d, Prod.smul_fst]
  rw [smul_smul, div_pow, pow_right_comm, div_mul_eq_mul_div,
    mul_inv_cancel₀ (by positivity), one_div]
  rfl

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {l : Filter ι}

/-- Interaction asymptotics, with general controlled phase. Both detuning and the
fixed-parameter crossings will use this. -/
theorem cv_normalized {x : E} {n : ι → ℕ}
    {p : ι → E → Plane} {φ : ι → E → ℝ} {z : ι → E → P4}
    {P : E → Plane} {Φ : E → ℝ} {Z : E → P4}
    (hn : Tendsto n l atTop)
    (hp : CConv ω l x p P) (hφ : CConv ω l x φ Φ) (hz : CConv ω l x z Z)
    (hp₀ : P x = D.S.p0) (hz₀ : Z x = 0)
    (hr : ∀ᶠ i in l, ∀ y, rot (-(n i * (p i y).2)) = rot (φ i y)) :
    CConv ω l x (fun i y => D.normalized (n i) (p i y) (z i y))
      (fun y => D.echo (P y) (Φ y) (Z y)) := by
  have hs := D.echo_smooth (Φ x)
  have he := D.cv_error.reindex hn
  rw [← hp₀, ← hz₀] at hs he
  have h := (hp.prodMk (hφ.prodMk hz)).post (cConv_fixed (hs.eventually (by simp)))
  refine (h.add ((hp.prodMk hz).post he)).congr ?_ (.of_forall fun _ => (add_zero _).symm)
  have hb := D.base_eq
  rw [← hp₀] at hb
  filter_upwards [hp.tendsto.eventually hb, tendsto_fst.eventually hr]
    with u ha hu using D.normalized_eq ha (hu _) _

/-! ## Choosing a phase to tune about -/

def column (φ : ℝ) :=
  D.recv D.S.p0 0 (rot φ (fderiv ℝ (D.send D.S.p0) 0 e₀))

private theorem input_ne : fderiv ℝ (D.send D.S.p0) 0 e₀ ≠ 0 :=
  fun h => e₀_ne (D.send_inv.injective (h.trans (map_zero _).symm))

/-- Base phase where the soft-soft coefficient vanishes, and normalization by the
positive off-diagonal coefficient. -/
structure Resonance where
  φ : ℝ
  c : ℝ
  pos : 0 < c
  eqn : D.column φ = c • e₁

theorem resonance : Nonempty D.Resonance :=
  have ⟨φ, c, h, h'⟩ := ellipse D.recv_onto D.input_ne e₁_ne
  ⟨⟨φ, c, h, h'⟩⟩

variable {D}

theorem Resonance.soft (r : D.Resonance) : D.column r.φ 0 = 0 := by
  rw [r.eqn, smul_apply, e₁, pair₀, mul_zero]

theorem Resonance.tangent (r : D.Resonance) :
    D.recv D.S.p0 0 (J (rot r.φ (fderiv ℝ (D.send D.S.p0) 0 e₀))) 0 ≠ 0 :=
  ellipse_tangent D.recv_onto D.input_ne r.soft

end Sheet

/-! ## Coordinates for the tuning -/

open Symp
open scoped RealInnerProductSpace

/-- Tuning variables (q, (split, angle), φ). Station positions are centered at q
and axes rotated through angle; split and φ control the two parameters of the fold. -/
abbrev Vars := Q × Q × ℝ

namespace Vars
variable (w : Vars)

def split := w.2.1 0
def angle := w.2.1 1

def pos (x : Q) := rot w.angle x + w.1
def mom (y : Q) := rot (-w.angle) y

@[simp] theorem pos_zero : w.pos 0 = w.1 := by rw [pos, map_zero, zero_add]

def turn : Q ≃ Q where
  toFun := rot w.angle
  invFun := rot (-w.angle)
  left_inv x := by rw [← rot_add_apply, neg_add_cancel, rot_zero]; rfl
  right_inv x := by rw [← rot_add_apply, add_neg_cancel, rot_zero]; rfl

private theorem dot (x y : Q) : ⟪w.turn x, w.turn y⟫ = ⟪x, y⟫ := by
  change ⟪rot w.angle x, w.turn y⟫ = _
  rw [← adj_inner_right, adj_rot]
  exact congrArg _ (w.turn.left_inv y)

/-- Coordinate change from the raw frame to the original station. -/
def frame : M Q :=
  (w.turn.prodCongr w.turn).trans (Equiv.addRight (w.1, 0))

theorem frame_apply (z : P4) : w.frame z = (w.pos z.1, rot w.angle z.2) :=
  Prod.ext rfl (add_zero _)

theorem frame_point (x y : Q) : w.frame (x, w.mom y) = (w.pos x, y) := by
  rw [frame_apply]
  exact Prod.ext rfl (w.turn.right_inv y)

theorem frame_chart : IsChart (canon Q) (canon Q) w.frame 1 := by
  refine IsChart.trans_one
    (Stage.isChart_of_pairs (isSymp_canon _) one_ne_zero ?_)
    (IsChart.addRight _ _)
  intro x y
  rw [canon_apply, one_mul, canon_apply]
  exact congrArg₂ _ (w.dot ..) (w.dot ..)

end Vars

section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {l : Filter ι} {x : E} {a : ι → E → ℝ} {b : E → ℝ} {w : ι → E → Vars}
  {u : E → Vars} {q : ι → E → Q} {p : E → Q}

theorem cv_rot (h : CConv ω l x a b) :
    CConv ω l x (fun i y => rot (a i y)) (fun y => rot (b y)) :=
  h.comp_left (.of_forall fun _ => contDiff_rot.contDiffAt)

theorem cv_pos (h : CConv ω l x w u) (hq : CConv ω l x q p) :
    CConv ω l x (fun i y => (w i y).pos (q i y)) (fun y => (u y).pos (p y)) :=
  ((cv_rot (cv_proj h.snd.fst 1)).clm_apply hq).add h.fst

theorem cv_mom (h : CConv ω l x w u) (hq : CConv ω l x q p) :
    CConv ω l x (fun i y => (w i y).mom (q i y)) (fun y => (u y).mom (p y)) :=
  (cv_rot (cv_proj h.snd.fst 1).neg).clm_apply hq

end

namespace Sheet
variable (D : Sheet)

/-- Tunable parameters and limiting parameters. -/
def param (n : ℕ) (w : Vars) : Plane :=
  (w.split + D.S.p0.1, detune D.S.p0.2 n w.2.2)

def limit (w : Vars) : Plane :=
  (w.split + D.S.p0.1, D.S.p0.2)

theorem cv_param (w : Vars) : CConv ω atTop w D.param D.limit := by
  have hi : CConv ω (atTop (α := ℕ)) w (fun _ y => y) (fun y => y) := cConv_id
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have ha := (cv_proj hi.snd.fst 0).add (cConv_const (tendsto_const_nhds (x := D.S.p0.1)))
  have hb := (cConv_const (base_lim D.S.p0.2)).sub ((cConv_const hn).mul hi.snd.snd)
  simp only [zero_mul, sub_zero] at hb
  exact ha.prodMk hb

def mid (φ : ℝ) : Vars := (0, 0, φ)

@[simp] theorem angle_mid (φ : ℝ) : (mid φ).angle = 0 := rfl

@[simp] theorem pos_mid (φ : ℝ) (x : Q) : (mid φ).pos x = x := by
  rw [Vars.pos, angle_mid, rot_zero]
  exact add_zero x

@[simp] theorem mom_mid (φ : ℝ) (x : Q) : (mid φ).mom x = x := by
  rw [Vars.mom, angle_mid, neg_zero, rot_zero]
  rfl

@[simp] theorem limit_mid (φ : ℝ) : D.limit (mid φ) = D.S.p0 :=
  Prod.ext (zero_add _) rfl

/-- Raw coordinates to the saddle's phase space. -/
def toSaddle (p : Plane) (w : Vars) :=
  w.frame.trans (D.A.g p)

def toSoft (p : Plane) (w : Vars) :=
  (D.toSaddle p w).trans (pcIso 2).toEquiv.symm

def raw (n : ℕ) (p : Plane) (w : Vars) :=
  ((D.toSaddle p w).trans (iter (D.S.f p) n)).trans (D.toSaddle p w).symm

theorem raw_frame (n : ℕ) (p : Plane) (w : Vars) (z : P4) :
    w.frame (D.raw n p w z) = D.back n p (w.frame z) :=
  w.frame.apply_symm_apply _

private theorem toSaddle_chart : ∀ᶠ p in 𝓝 D.S.p0, ∀ w,
    IsChart (canon Q) (canon Q) (D.toSaddle p w) 1 :=
  D.good.stable.family.chart.mono fun _ h w => w.frame_chart.trans_one h

theorem soft_chart : ∀ᶠ p in 𝓝 D.S.p0, ∀ w,
    IsChart (canon Q) (std 2) (D.toSoft p w) 1 :=
  D.toSaddle_chart.mono fun _ h w =>
    (h w).trans_one ((isChart_pcIso _).symm_one (isSymp_std _))

theorem raw_chart : ∀ᶠ p in 𝓝 D.S.p0, ∀ n w,
    IsChart (canon Q) (canon Q) (D.raw n p w) 1 :=
  (D.toSaddle_chart.and D.good.valid.family.chart).mono fun _ h n w =>
    ((h.1 w).trans_one (isChart_iter h.2 n)).trans_one
      ((h.1 w).symm_one (isSymp_canon _))

theorem pc_semiconj (p : Plane) :
    Function.Semiconj (pcIso 2) (Soft.T (D.m p) (D.b p)) (D.S.f p) :=
  fun z => (D.good.soft p z).symm

theorem pc_toSoft (p : Plane) (w : Vars) (z : P4) :
    pcIso 2 (D.toSoft p w z) = D.A.g p (w.frame z) :=
  (pcIso 2).apply_symm_apply _

theorem raw_soft (n : ℕ) (p : Plane) (w : Vars) :
    Function.Semiconj (D.toSoft p w) (D.raw n p w)
      ((Soft.T (D.m p) (D.b p))^[n]) := fun z => by
  apply (pcIso 2).injective
  rw [(D.pc_semiconj p).iterate_right n, pc_toSoft, pc_toSoft, raw_frame]
  exact (D.A.g p).apply_symm_apply _

theorem rev_soft : ∀ᶠ p in 𝓝 D.S.p0, ∀ w z,
    Soft.rev (D.m p) (D.toSoft p w z) = D.toSoft p w (z.1, -z.2) := by
  filter_upwards [D.good.rev_station] with p h w z
  apply (pcIso 2).injective
  rw [← D.good.rev, pc_toSoft, pc_toSoft, h, w.frame_apply, w.frame_apply, map_neg]

end Sheet

/-! ## The symmetric coefficients of a reversible link -/

namespace Zoom

/-- Symmetries forced at the center by the canonical and reversal properties. -/
def Symmetric (Z : Zoom) : Prop :=
  fderiv ℝ Z.G 0 e₀ 1 = fderiv ℝ Z.G 0 e₁ 0 ∧
  fderiv ℝ Z.I 0 (0, e₀) 1 = fderiv ℝ Z.I 0 (0, e₁) 0

variable {Z : Zoom}

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x u : E} {f : E → F} {v : F} {g : F → G} {w : G}

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.Dx.nextMap (hf : Dx x u f v) (hg :
    Dx (f x) v g w) :
    Dx x u (fun y => g (f y)) w := hg.comp hf

end

private theorem tangent (ht : Differentiable ℝ Z.T)
    (hl : DifferentiableAt ℝ Z.L 0) (hs : ∀ᶠ z : P4 in 𝓝 0, Z.Link z.1 z.2)
    (x y : Q) :
    fderiv ℝ Z.T (0, Z.L 0) (x, fderiv ℝ Z.L 0 (x, y)) =
      (y, -fderiv ℝ Z.L 0 (y, x)) := by
  have hi := Dx.id 0 (x, y)
  have ha := hi.fst.prodMk (Dx.fderiv hl _)
  have hb := hi.snd.prodMk
    ((hi.snd.prodMk hi.fst).nextMap (Dx.fderiv hl _)).neg
  exact (ha.nextMap (Dx.fderiv (ht _) _)).eq.symm.trans
    (hb.congr_of_eventuallyEq hs).eq

private theorem dG (hl : DifferentiableAt ℝ Z.L 0) (x : Q) :
    fderiv ℝ Z.G 0 x = (2 : ℝ) • fderiv ℝ Z.L 0 (x, 0) :=
  ((((Dx.id 0 x).prodMk (Dx.const _ _ (0 : Q))).nextMap (Dx.fderiv hl _)).const_smul (2 : ℝ)).eq

private theorem dI (hl : DifferentiableAt ℝ Z.L 0) (x : Q) :
    fderiv ℝ Z.I 0 (0, x) = Z.r⁻¹ • fderiv ℝ Z.L 0 (0, x) := by
  have hi := (Dx.id 0 ((0 : Q), x)).fst.prodMk (Dx.const _ _ (0 : Q))
  have h : Dx 0 (0, x) (fun y : P4 => Z.L (y.1, 0)) 0 :=
    (hi.nextMap (Dx.fderiv hl _)).congr (map_zero (fderiv ℝ Z.L 0))
  have h' := (Dx.fderiv hl _).sub h
  exact ((h'.congr (sub_zero _)).const_smul _).eq

theorem symmetric (ht : Differentiable ℝ Z.T)
    (hp : ∀ z, Preserves (canon Q) (canon Q) (fderiv ℝ Z.T z))
    (hl : DifferentiableAt ℝ Z.L 0) (hs : ∀ᶠ z : P4 in 𝓝 0, Z.Link z.1 z.2) :
    Z.Symmetric := by
  have h (x y u v : Q) := hp (0, Z.L 0) (x, fderiv ℝ Z.L 0 (x, y)) (u, fderiv ℝ Z.L 0 (u, v))
  simp only [tangent ht hl hs, canon_apply, inner_neg_right] at h
  have h₁ := h e₁ 0 e₀ 0
  have h₂ := h e₁ 0 0 e₀
  have i₀ (x : Q) : ⟪e₀, x⟫ = x 0 := by
    rw [dot_two, e₀, pair₀, pair₁, one_mul, zero_mul, add_zero]
  have i₁ (x : Q) : ⟪e₁, x⟫ = x 1 := by
    rw [dot_two, e₁, pair₀, pair₁, one_mul, zero_mul, zero_add]
  simp only [inner_zero_left, neg_zero, zero_sub, neg_neg, i₀, i₁, sub_zero] at h₁ h₂
  constructor
  · rw [dG hl, dG hl, smul_apply, smul_apply, sub_eq_zero.mp h₁.symm]
  · rw [dI hl, dI hl, smul_apply, smul_apply, h₂]

end Zoom
end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus
