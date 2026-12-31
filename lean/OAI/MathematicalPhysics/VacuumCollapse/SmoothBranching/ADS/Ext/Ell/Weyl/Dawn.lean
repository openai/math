module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Noon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylFar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# From unnormalized data to the AF end

Here we verify the hypotheses used in the real Weyl normalization. We
start with the Kerr reference meridian; establish circularity and extract
the meridian triple; verify uniform estimates; and combine the results.

Compare ADS ttorus §2 (end normalization).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Topology
open scoped FastInstances.Normed

open Orbit Drum Egg Weyl.Frame Ultra.Frame Loom
open Ax
open EE.Spot Cal
open scoped Matrix
open Matrix (vecMulVec)

/-! ### Kerr meridian -/

namespace Yolk

open Post

def knot (h : ℝ) (n : P) := dt - h • az (wire n)
def jog (h : ℝ) (n : P) :=
  1 - (h / sig h n) • vecMulVec (az (wire n)) (knot h n)

/-- BL on the meridian in scale-free form. -/
def full (u h : ℝ) (n : P) :=
  (sig h n / delta u (h^2)) • sqr (ray (wire n)) -
    (delta u (h^2) / sig h n) • sqr (knot h n) +
    sig h n • SmoothBranching.pull (Frame.angular (wire n)) (jog h n)

lemma jog_pull (h n) :
    SmoothBranching.pull (Frame.angular (wire n)) (jog h n) =
      ((h / sig h n)^2 * (n 0)^2) • sqr (knot h n) -
      (h / sig h n) • cross (knot h n) (az (wire n)) + Frame.angular (wire n) := by
  have b : bil (Frame.angular (wire n)) (az (wire n)) (az (wire n)) = (n 0)^2 := by
    rw [bil, Noon.angular_az, az_wire]
    simp [dotProduct, Fin.sum_univ_four, pow_two]
  have e := Zenith.rank (symm_angular (wire n)) 1 (az (wire n)) (knot h n)
    (-(h / sig h n)) 1
  rw [one_smul, neg_sq, b, mul_one, Matrix.transpose_one, Matrix.one_mulVec,
    Noon.angular_az, one_pow, one_smul, SmoothBranching.pull_one, neg_smul, add_comm _ 1,
    neg_smul] at e
  exact e

variable {n : P}

lemma leg_sq (hn : rad n = 1) (h) :
    sig h n + h^2 * (n 0)^2 = 1+h^2 := by
  have d := Mer.rad_sq' n
  rw [hn] at d
  unfold sig
  linear_combination -(h^2)*d

lemma full_eq (hn : rad n = 1) (u h) :
    full u h n =
      (sig h n / delta u (h^2)) • sqr (ray (wire n)) +
      (2*u / sig h n) • sqr (knot h n) +
      sig h n • Frame.angular (wire n) - sqr dt + h^2 • sqr (az (wire n)) := by
  have e : sig h n * ((h / sig h n)^2 * (n 0)^2) =
      delta u (h^2) / sig h n + (2*u / sig h n - 1) := by
    have := sig_pos h n
    field_simp
    unfold delta
    linear_combination leg_sq hn h
  rw [full, jog_pull, smul_add, smul_sub, smul_smul, e, smul_smul,
    mul_div_cancel₀ _ (sig_pos h n).ne']
  ext
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, sqr, cross,
    Matrix.vecMulVec_apply, knot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma double_entries (a b : Block) :
    double a b =
      rows4 (vec4 (a 0 0) (a 0 1) 0 0) (vec4 (a 1 0) (a 1 1) 0 0)
        (vec4 0 0 (b 0 0) (b 0 1)) (vec4 0 0 (b 1 0) (b 1 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma full_swap (hn : rad n = 1) (u h) :
    EE.pull swap (full u h n) = seed u h n := by
  rw [full_eq hn, Frame.angular, ray_wire, knot, az_wire, seed, double_entries, shell]
  rw [← leg_sq hn h]
  ext i j
  rw [pull_swap]
  simp only [floor, dt, panel, sqr, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [switch] <;> ring

lemma edge_dir (x : P) : dir (sp (edge x)) = wire (dir x) := by
  rw [dir, ← srad, rad_edge]
  exact vecExt3 rfl (mul_zero _) rfl

lemma edge_axis (x : P) : axis (edge x) = rad x • az (wire (dir x)) := by
  rw [Zenith.axis_scale, Noon.R_look, rad_edge, Noon.look, edge_dir]

variable {x : P} (hx : 0 < rad x) (a : ℝ)
include hx

lemma edge_sigma :
    Kerr.sigma a (edge x) = rad x ^ 2 * sig (a*(rad x)⁻¹) (dir x) := by
  rw [Kerr.sigma, rad_edge, sig, dir, Pi.smul_apply, smul_eq_mul,
    show edge x 3 = x 1 from rfl]
  field_simp

lemma edge_delta :
    Kerr.delta a (rad x) = rad x^2 * delta (1*(rad x)⁻¹) ((a*(rad x)⁻¹)^2) := by
  rw [Kerr.delta, delta]
  field_simp

lemma edge_gamma : Kerr.gamma a (edge x) = knot (a*(rad x)⁻¹) (dir x) := by
  rw [Kerr.gamma, Kerr.axialForm, rad_edge, edge_axis, smul_smul, smul_smul, knot]
  congr 2
  field_simp

lemma edge_adjust : Kerr.adjust a (edge x) = jog (a*(rad x)⁻¹) (dir x) := by
  rw [Kerr.adjust, edge_sigma hx, edge_gamma hx, edge_axis, Matrix.smul_vecMulVec,
    smul_smul, jog]
  congr 2
  field_simp

lemma edge_bl :
    Kerr.bl a (edge x) = full (1*(rad x)⁻¹) (a*(rad x)⁻¹) (dir x) := by
  have h : rad x ^ 2 ≠ 0 := pow_ne_zero _ hx.ne'
  have d : dr (edge x) = ray (wire (dir x)) := congrArg ray (edge_dir x)
  dsimp only [Kerr.bl]
  rw [edge_adjust hx, edge_sigma hx, edge_gamma hx, Kerr.unitAngular, rad_edge,
    edge_delta hx, d, SmoothBranching.smul_pull, smul_smul,
    mul_div_mul_left _ _ h, mul_div_mul_left _ _ h, mul_comm (rad x ^ 2),
    mul_assoc, mul_inv_cancel₀ h, mul_one]
  rfl

lemma slice_bl : slice (Kerr.bl a) x = raw 1 a x := by
  rw [slice, edge_bl hx, full_swap (rad_dir (rad_pos_iff.mp hx))]; rfl

end Yolk

/-! ### Circularity on the far region -/

structure Uncut (g : FieldM) : Prop where
  quiet {x} : 3.8 < srad x → Quiet g x
  toric {x} : 3.8 < srad x → ToricAt g x
  rev {x} : 3.8 < srad x → ReversibleAt g x

def splitSlice (g : FieldM) : Mantle := splitForm ∘ slice g

namespace Uncut

private lemma turn_zero (x) : ∃ t, Mer.turn t x 0 = 0 := by
  have f : Continuous (fun t => Mer.turn t x 0) :=
    (continuous_apply _).comp (continuous_iff_continuousAt.mpr
      (fun t => (Mer.turn_has x t).continuousAt))
  rcases le_total (x 0) 0 with h | h
  · exact intermediate_value_univ 0 Real.pi f (by simp [h])
  · exact intermediate_value_univ Real.pi 0 f (by simp [h])

private def walk (y : Z) (t : ℝ) :=
  let x := Mer.turn t (project y)
  vec4 (y 0) (y 1) (x 0) (x 1)

private lemma walk_diff (y t) : DifferentiableAt ℝ (walk y) t := by
  have d := differentiableAt_pi.mp (Mer.turn_has (project y) t).differentiableAt
  apply differentiableAt_pi.mpr
  intro i; fin_cases i
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact d 0
  · exact d 1

private lemma walk_rad (y t) : srad (cyl (walk y t)) = srad (cyl y) := by
  have e : project (walk y t) = Mer.turn t (project y) := by
    ext i; fin_cases i <;> rfl
  rw [rad_cyl, rad_cyl, e, Mer.rad_turn]

variable {g : FieldM} (h : Uncut g) {z : Z} {x : P}
include h

lemma torus (hz : 3.8 < srad z) : Torus g z :=
  (torus_real ..).mpr (h.toric hz)

lemma charge_diff [EE.Theory] (hz : 3.8 < srad z) :
    HasFDerivAt (charged g) (0 : Z →L[ℝ] P) z := by
  have m := (h.quiet hz).toIsMetricAt
  have n := nice_charged m
  have j : Jac (charged g) z = 0 :=
    conserved (Λ := 0) m
      ((continuous_srad.continuousAt.eventually (lt_mem_nhds hz)).mono fun _ hy =>
        ⟨h.torus hy, (h.quiet hy).vac.trans (zero_smul ..).symm⟩)
  have d : fderiv ℝ (charged g) z = 0 := ContinuousLinearMap.ext fun w => by
    rw [← jacmat_mulVec, ← Jac_real n, j, Matrix.zero_mulVec]
    rfl
  exact d ▸ (niceV_real.mp n).differentiableAt.hasFDerivAt

lemma charge_zero [EE.Theory] (hz : 3.8 < srad z) : charged g z = 0 := by
  obtain ⟨y, rfl⟩ := cyl_surj z
  let W := cyl ∘ walk y
  have f (t) : HasFDerivAt (charged g ∘ W) (0 : ℝ →L[ℝ] P) t := by
    have d : DifferentiableAt ℝ W t :=
      ((niceV_real.mp (nice_cyl _)).differentiableAt.comp t (walk_diff y t))
    have ht : 3.8 < srad (W t) := hz.trans_eq (walk_rad y t).symm
    exact (h.charge_diff ht).comp _ d.hasFDerivAt
  obtain ⟨t, ht⟩ := turn_zero (project y)
  have hp : walk y t 2 = 0 := ht
  have e := is_const_of_fderiv_eq_zero (fun t => (f t).differentiableAt)
    (fun t => (f t).fderiv) 0 t
  have b : walk y 0 = y := by
    dsimp only [walk]
    rw [Mer.turn_zero]
    exact ext4 rfl rfl rfl rfl
  rw [← b]
  exact e.trans (axis_charged g (by simp [W, cyl, hp]) (by simp [W, cyl, hp]))

lemma symm (hx : 3.8 < rad x) : (slice g x).IsSymm :=
  pull_symm _ (h.quiet (hx.trans_eq (rad_edge x).symm)).isSymm

lemma parity (f : Flip ℝ) (hx : 3.8 < rad x) :
    splitSlice g (f.run x) = EE.pull f.robe (splitSlice g x) := by
  have e := f.slice_run (south_real (h.rev (hx.trans_eq (rad_edge x).symm)))
    (h.torus (by rwa [rad_edge, Flip.rad_run]))
  change splitForm (slice g (f.run x)) = _
  rw [e]
  exact double_split _ _ _ (by rw [Flip.hat_det]; exact f.p_ne)

omit h in
private lemma region (hz : 3.8 < srad (cyl z)) :
    ∀ᶠ y in 𝓝 z, 3.8 < srad (cyl y) :=
  (niceV_real.mp (nice_cyl z)).differentiableAt.continuousAt.eventually
    (continuous_srad.continuousAt.eventually (lt_mem_nhds hz))

lemma cyl_match (hz : 3.8 < srad (cyl z)) :
    EE.Spot.pull cyl g =ᶠ[𝓝 z] body g :=
  (region hz).mono fun y hy =>
    cyl_body (h.torus hy) (h.torus (by rwa [rad_edge, ← rad_cyl]))

variable [EE.Theory]

lemma circular (hz : 3.8 < srad (cyl z)) (hp : z 2 ≠ 0)
    (hf : Firm (slice g (project z))) :
    Circular (body g) z :=
  body_circular hp (h.quiet hz).toIsMetricAt hf (h.cyl_match hz) (h.charge_zero hz)

lemma air (hx : 3.8 < rad x) (hf : ∀ᶠ y in 𝓝 x, Firm (slice g y)) :
    Air (splitSlice g) x := by
  intro hp z e
  subst x
  change z 2 ≠ 0 at hp
  rw [← rad_cyl] at hx
  have q := ((h.quiet hx).pull (cyl_chart hp)).congr (h.cyl_match hx)
  have p : Placed (body g) z :=
    column_placed hp hf.self_of_nhds q.toIsMetricAt
  have off := (continuous_apply _).continuousAt.eventually_ne hp
  have c : ∀ᶠ y in 𝓝 z, Circular (body g) y := by
    filter_upwards [region hx, off,
      (niceV_real.mp (nice_project z)).differentiableAt.continuousAt.eventually hf]
      with y a b d using h.circular a b d
  have s : Quiet (splitForm ∘ body g) z :=
    ⟨p.split_metric, by rw [p.split_ricci c, q.vac, EE.pull, mul_zero, zero_mul]⟩
  exact s.congr (off.mono fun y hy => double_split _ _ _ (by rwa [angular_det]))

end Uncut

lemma Drum.Firm.split {m : Quad} (h : Firm m) : Firm (splitForm m) := by
  change Firm (double _ _)
  exact ⟨double_symm (h.symm.submatrix _) h.base_symm, h.tt,
    by rw [gram_double]; exact h.gram_neg, by rw [base_double]; exact h.base_pos,
    by rw [base_double]; exact h.ss⟩

lemma Uncut.tint [EE.Theory] {g x} (h : Uncut g) (hx : 3.8 < rad x)
    (hf : ∀ᶠ y in 𝓝 x, Firm (slice g y)) : Tint (splitSlice g) x where
  firm := hf.self_of_nhds.split
  split := split_double ..
  parity f := h.parity f hx
  air := h.air hx hf

lemma uncut_bl [Kerr.BLTheory] {a} (ha : |a| < 1) : Uncut (Kerr.bl a) where
  quiet {z} hz := by
    have hp : Kerr.rplus a < srad z :=
      (Kerr.rplus_le a).trans_lt (lt_trans (by norm_num) hz)
    have m : IsMetricAt (Kerr.bl a) z :=
      isMetricAt_real.mpr (((Kerr.metric_bl ha hp).eventually (by decide)).mono
        fun _ h => h.of_le le_top)
    exact ⟨m, (ricci_real m.nice m.det_ne).trans (Kerr.ricci_bl ha hp)⟩
  toric _ := Kerr.toric_bl ..
  rev _ := Kerr.rev_bl ..

/-! ### Scaled estimates -/

lemma Warp.small (c : Warp) (i) : Ev (|c.ε i| < 1) :=
  (blur_zero.mpr (c.tiny i)).ev
    (continuous_abs.continuousAt.eventually (gt_mem_nhds (by simp)))

lemma Scope.s_fee (S : Scope) : S.s ≲ S.fee := by
  refine (S.fee_ratio.bound.mul (Bound.refl (x := S.fee))).congr ?_ (.of_forall (one_mul _))
  filter_upwards [S.fee_ne] with _ h
  rw [mul_right_comm, inv_mul_cancel₀ h, one_mul]

/-- A triple with last member g taken as the input perturbation. -/
def samples (a : ℝ) (g : FieldM) : Run → FieldM :=
  ![Kerr.bl 0, Kerr.bl a, g]

def errors (a : ℝ) (g : FieldM) : Run → FieldM :=
  ![0, 0, g - Kerr.bl a]

def knobs (a : ℝ) : Run → ℝ := ![0, a, a]

lemma samples_eq (a g i) : samples a g i = Kerr.bl (knobs a i) + errors a g i := by
  fin_cases i <;> simp [samples, knobs, errors]

def Input (c : Warp) (g : Hy FieldM) := FarData (c.ε 0) (c.ε 1) g

namespace Input
open SmoothBranching.Extensions

private lemma iter_scale {f : FieldM} {x : Z} (t : ℝ) (ht : 0 < t) (k : ℕ)
    (hf : ContDiffAt ℝ ∞ f (t • x)) :
    ‖iteratedFDeriv ℝ k (fun z => f (t • z)) x‖ =
      ‖iteratedFDeriv ℝ k f (t • x)‖ * t^k := by
  let L := t • ContinuousLinearMap.id ℝ Z
  have e : iteratedFDeriv ℝ k (fun z => f (L z)) x =
      t^k • iteratedFDeriv ℝ k f (L x) := by
    refine (iteratedFDeriv_comp_clm L (hf.of_le (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)))).trans ?_
    apply ContinuousMultilinearMap.ext; intro v
    change iteratedFDeriv ℝ k f (L x) (fun i => t • v i) = t^k • _
    simpa using (iteratedFDeriv ℝ k f (L x)).map_smul_univ (fun _ => t) v
  refine (congrArg norm e).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht k), mul_comm]; rfl

private lemma nat_small {j : Hy ℕ} {k : ℕ} (h : Ev (j ≤ k)) : ∃ i, Ev (j = i) :=
  (Blur.compact (Set.finite_Iic k).isCompact h).imp fun i p =>
    p.2.ev (p := (· = i)) (by simp [nhds_discrete])

variable {c : Warp} {g : Hy FieldM} {S : Scope}

lemma uncut (h : Input c g) : Ev (Uncut g) :=
  h.metric.mono fun m => {
    quiet hz :=
      have k := m _ hz.le
      ⟨k.1, k.2.1⟩
    toric hz := (m _ hz.le).2.2.1
    rev hz := (m _ hz.le).2.2.2
  }

section Scale

variable {z : Z} (hz : 3.8*S.σ < srad z)
include hz

private lemma pos : 0 < srad z :=
  lt_of_le_of_lt (mul_nonneg (by norm_num) S.nonneg) hz

omit hz in
private lemma rescale (s : ℝ) (x : Z) (hs : 0 < s) :
    srad (s⁻¹ • x) = s⁻¹ * srad x := by
  rw [srad, sp_smul, rad_smul, abs_of_pos (inv_pos.mpr hs)]

private lemma far {x : Hy Z} (hx : x ≈ₛ z) : Ev (3.8 < srad (S.s⁻¹ • x)) := by
  rw [mul_comm] at hz
  filter_upwards [(S.focus.mul .self).lt (hx.map continuous_srad.continuousAt) hz, S.pos]
    with _ h hs
  rwa [rescale _ _ hs, lt_inv_mul_iff₀ hs]

private lemma weight {x : Hy Z} (hx : x ≈ₛ z) (k : ℕ) :
    srad (S.s⁻¹ • x) ^ (-0.8 - k : ℝ) * S.s⁻¹ ^ k ≲ S.fee := by
  have p := (hx.map continuous_srad.continuousAt).map
    (continuousAt_id.rpow_const (p := (-0.8 - k : ℝ)) (.inl (pos hz).ne'))
  refine ((Bound.refl (x := S.fee)).mul p.bound).congr ?_ (.of_forall (mul_one _))
  filter_upwards [S.pos] with _ hs
  rw [rescale _ _ hs, Real.mul_rpow (inv_nonneg.mpr hs.le) (srad_nonneg _),
    mul_right_comm _ _ (_ ^ k), ← Real.rpow_natCast, ← Real.rpow_add (inv_pos.mpr hs),
    sub_add_cancel, Real.rpow_neg (inv_nonneg.mpr hs.le), Real.inv_rpow hs.le, inv_inv]
  rfl

variable [Kerr.BLTheory] (h : Input c g)
include h

private lemma reg {x : Hy Z} (hx : x ≈ₛ z) :
    Ev (ContDiffAt ℝ ∞ (g - Kerr.bl (c.ε 0)) (S.s⁻¹ • x)) := by
  filter_upwards [h.uncut, far hz hx, c.small 0] with _ a hx ha
  exact (a.quiet hx).toIsMetricAt.real.contDiffAt.sub
    ((uncut_bl ha).quiet hx).toIsMetricAt.real.contDiffAt

private lemma zoom_cd {x : Hy Z} (hx : x ≈ₛ z) :
    Ev (ContDiffAt ℝ ∞ (fun y => (g - Kerr.bl (c.ε 0)) (S.s⁻¹ • y)) x) :=
  (reg hz h hx).mono fun d =>
    d.comp _ ((contDiffAt_const (c := S.s⁻¹)).smul contDiffAt_id)

private lemma zoom_jet {x : Hy Z} (hx : x ≈ₛ z) :
    AllJetAt .base ((S.warp c).ε 1)
      (fun y => (g - Kerr.bl (c.ε 0)) (S.s⁻¹ • y)) x := by
  intro k
  refine JetAt.of_iter ((h.zoom_cd hz hx).mono fun d =>
    d.of_le (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top))) ?_
  intro j hj
  obtain ⟨i, hi⟩ := nat_small hj
  have d := h.decay _ ((far hz hx).mono fun h => h.le) i
  refine Budget.bound_base.mpr (Bound.trans
    ((d.mul (Bound.refl (x := S.s⁻¹ ^ i))).congr ?_ (.of_forall (mul_assoc ..)))
    (((Bound.refl (x := c.ε 1)).mul (weight hz hx i)).congr (.of_forall rfl)
      (.of_forall (mul_comm ..))))
  filter_upwards [hi, S.pos, h.reg hz hx] with _ e hs hc
  rw [e, iter_scale _ (inv_pos.mpr hs) i hc]

lemma errors_weave :
    Weave False (S.warp c) (fun i y => errors (c.ε 0) g i (S.s⁻¹ • y)) z := by
  refine .of_gap (.analytic contDiffAt_const) ?_ ?_
  · intro i x hx
    simp only [sheen, ite_false]
    fin_cases i
    · exact .of_forall contDiffAt_const
    · exact .of_forall contDiffAt_const
    · exact h.zoom_cd hz hx
  · intro i x hx
    fin_cases i
    · change AllJetAt _ _ (fun _ => (0 : Quad)-0) _
      simp only [sub_zero]
      exact .zero
    · change AllJetAt _ _ (fun y => _ - (0 : Quad)) _
      simp only [sub_zero]
      exact h.zoom_jet hz hx

end Scale

section Meridian

variable {x : P} (hx : S.zone 3.8 x)

/-- Perturbation of the meridian, with scale chosen anywhere
in the unbounded end. -/
lemma errors_slice [Kerr.BLTheory] (hx : S.zone 3.8 x) (h : Input c g) :
    Weave False (S.warp c)
      (fun i y => slice (errors (c.ε 0) g i) (S.s⁻¹ • y)) x := by
  have e : Weave False (S.warp c) (fun _ => edge) x := by
    apply Weave.standard
    simp only [sheen, ite_false]
    exact niceV_real.mp (nice_edge x)
  refine (.pull (.analytic contDiffAt_const)
    (((h.errors_weave (hx.trans_eq (rad_edge x).symm)).comp e .self).congr ?_))
  intro _ y _
  refine .of_forall (congrArg _ ?_)
  exact ext4 (mul_zero _) rfl (mul_zero _) rfl

private lemma knobs_blur (c : Warp) (i) : knobs (c.ε 0) i ≈ₛ 0 := by
  fin_cases i
  · exact .self
  · exact blur_zero.mpr (c.tiny 0)
  · exact blur_zero.mpr (c.tiny 0)

private lemma knobs_weave (c : Warp) (S : Scope) :
    Weave False (S.warp c) (fun i _ => knobs (c.ε 0) i * S.s) x := by
  refine .consts (fun i => ((knobs_blur c i).mul S.focus).bounded) ?_
  intro i
  simp only [Real.norm_eq_abs]
  apply Bound.abs
  fin_cases i
  · change c.ε 0 * S.s - 0 * S.s ≲ S.fee * c.ε 0
    refine (S.s_fee.mul (Bound.refl _)).congr (.of_forall ?_) (.of_forall rfl)
    intro; rw [zero_mul, sub_zero, mul_comm]
  · simp [knobs]; exact .zero

include hx

lemma reference (c : Warp) :
    Weave False (S.warp c)
      (fun i y => slice (Kerr.bl (knobs (c.ε 0) i)) (S.s⁻¹ • y)) x := by
  refine (((Weave.const S.focus.bounded).pair
    ((knobs_weave c S).pair Weave.id)).mapAt
      (g := fun p : ℝ × ℝ × P => Yolk.raw p.1 p.2.1 p.2.2)
      (S.focus.pair (((knobs_blur c 0).mul S.focus).pair .self))
      (Yolk.cd_raw contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd
        (Egg.zone_safe hx).1 hx.egg)).congr ?_
  intro i y hy
  filter_upwards [S.pos, (hx.unscale hy).lt] with _ hs h
  rw [Yolk.slice_bl (lt_trans (by norm_num) h), Yolk.raw_scale _ _ _ hs, one_mul]

lemma anchor (c : Warp) (g : Hy FieldM) :
    slice (samples (c.ε 0) g 0) (S.s⁻¹ • x) ≈ₛ Yolk.raw S.σ 0 x := by
  have d : ContDiffAt ℝ ω (fun t => Yolk.raw t 0 x) S.σ :=
    Yolk.cd_raw contDiffAt_id contDiffAt_const contDiffAt_const
      (Egg.zone_safe hx).1 hx.egg
  refine (S.focus.map d.continuousAt).congr ?_
  filter_upwards [S.pos, (hx.unscale .self).lt] with _ hs h
  change _ = slice (Kerr.bl 0) _
  rw [Yolk.slice_bl (lt_trans (by norm_num) h), Yolk.raw_scale _ _ _ hs, one_mul, zero_mul]

end Meridian

lemma firm_near {m : Quad} (h : Firm m) :
    ∀ᶠ g in 𝓝 m, g.IsSymm → Firm g := by
  have t : ContDiffAt ℝ ω id m := contDiffAt_id
  have b := cd_base t h.gram_neg.ne
  filter_upwards [
    (t.matrix_elem 0 0).continuousAt.eventually (gt_mem_nhds h.tt),
    (cd_gram t).matrix_det.continuousAt.eventually (gt_mem_nhds h.gram_neg),
    b.matrix_det.continuousAt.eventually (lt_mem_nhds h.base_pos),
    (b.matrix_elem 1 1).continuousAt.eventually (lt_mem_nhds h.ss)]
    with _ a b c d e using ⟨e, a, b, c, d⟩

variable [Kerr.BLTheory] (h : Input c g)
include h

lemma uncut_samples (i) : Ev (Uncut (samples (c.ε 0) g i)) := by
  fin_cases i
  · exact .of_forall (uncut_bl (a := 0) (by simp))
  · exact (c.small 0).mono fun ha => uncut_bl ha
  · exact h.uncut

lemma static : Static 3.8 c (fun i => slice (samples (c.ε 0) g i)) := by
  intro S x hx
  refine ((reference hx c).add (h.errors_slice hx)).congr fun i y _ =>
    .of_forall ?_
  intro
  dsimp only
  rw [samples_eq]
  exact (SmoothBranching.add_pull ..).symm

lemma firm (i) {x : Hy P} (hx : Far 3.8 x) :
    Ev (Firm (slice (samples (c.ε 0) g i) x)) := by
  obtain ⟨S, y, hy, b⟩ := hx.scope (by norm_num)
  have e : slice (samples (c.ε 0) g i) x ≈ₛ Yolk.raw S.σ 0 y :=
    ((h.static _ _ hy).blur (anchor hy c g) i b).congr
      (S.ne.mono fun n => congrArg _ (inv_smul_smul₀ n _))
  filter_upwards [h.uncut_samples i, hx.lt, e.ev (firm_near hy.yolk)] with _ u l k
  exact k (u.symm l)

omit h [Kerr.BLTheory] in
lemma split_bl (a) {x} (hx : 0 < rad x) :
    splitSlice (Kerr.bl a) x = Yolk.raw 1 a x := by
  rw [splitSlice, Function.comp_apply, Yolk.slice_bl hx]
  exact split_double ..

variable [EE.Theory]

lemma season : Season c (fun i => splitSlice (samples (c.ε 0) g i)) where
  static _ _ hx :=
    (h.static _ _ hx).mapAt (anchor hx c g) (cd_split contDiffAt_id hx.yolk.gram_neg.ne)
  zero hx := hx.lt.mono fun d => split_bl _ (lt_trans (by norm_num) d)
  one hx := hx.lt.mono fun d => split_bl _ (lt_trans (by norm_num) d)
  tint i _ hx := by
    filter_upwards [h.uncut_samples i, hx.lt,
      hx.germ (fun y => Firm (slice (samples (c.ε 0) g i) y)) (fun _ => h.firm i)] with _ u l k using u.tint l k

end Input

/-! ### The real AF result -/

namespace Drum

variable {F : Type} [Field F] [Trig F] {g : MetricField F}

omit [Trig F] in
lemma unslice (g : MetricField F) (x) :
    g (edge x) = EE.pull swap (slice g x) := by
  rw [slice, ← Drum.pull_mul, swap_sq, Drum.pull_one]

lemma reconstruct {y} (h : Torus g (cyl y)) (h' : Torus g (edge (project y))) :
    g (cyl y) = rot (y 1) * EE.pull swap (slice g (project y)) * (rot (y 1))ᵀ := by
  rw [← h.time 0, ← unslice, ← h'.axial]
  congr 1
  rw [R, edge]
  simp only [vec4_0, vec4_1, vec4_2, vec4_3, mul_zero, sub_zero, add_zero]
  rfl

end Drum

lemma Folio.Frontispiece.reference [Kerr.BLTheory] {f : Folio 3} {a}
    (h : f.Frontispiece (splitSlice (Kerr.bl a))) (hm : f.mass = 1) :
    Lantern.Reference a f.lantern where
  mass := hm
  near p hp := by
    obtain ⟨y, rfl⟩ := cyl_surj p
    have b : Band (rad (project y)) := by rwa [← rad_cyl]
    have t {z} (hz : Band (srad z)) : Torus f.native z :=
      (torus_real ..).mpr (h.toric (.of_here hz.1))
    have k z : Torus (Kerr.bl a) z :=
      (torus_real ..).mpr (Kerr.toric_bl ..)
    have d : 0 < rad (project y) := lt_of_lt_of_le (by norm_num) b.1
    change f.native _ = _
    rw [reconstruct (t hp) (t (by rwa [rad_edge])), reconstruct (k (cyl y)) (k _),
      h.agrees b, Input.split_bl _ d, Yolk.slice_bl d]

/-- Real-scale pair output. The reference Lantern is used for past and
future chamber comparisons. The changed Folio is its own lantern, with
an AF expansion; on the intermediate belt it is the circularization
of the given metric (specified via `splitSlice`). -/
structure Afternoon (a C : Hy ℝ) (g : Hy FieldM)
    (f : Hy (Folio 3)) (j : Hy Lantern) : Prop where
  lights : Ev (f.lantern.Good ∧ j.Good ∧ Lantern.Reference a j)
  near {b : Budget} {A : Hy ℝ} : C ≲[b] A → Lantern.Near b A f.lantern j
  model (b : Budget) : Lantern.NearModel b a j
  page : Ev (f.Frontispiece (splitSlice g))
  mass : f.mass - 1 ≲ C
  spin : f.spin - a ≲ C
  ink {p : Hy Face} {q} : Hoop q → p ≈ₛ q → AllJetAt .base 1 f.error p
  native {x : Hy Z} : Ev (Shelf x) → AllJetAt .base 1 f.native x
  det {x : Hy Z} : Ev (Shelf x) → (f.native x).det ≐ 1
  sharp {x : Hy Z} : Ev (Shelf x) → ‖(dial x).1 • f.error (dial x)‖ ≲ a^2 + C

namespace Binding

variable {c : Warp} {f : Hy (Run → Folio 3)} (h : Binding c f) {x : Hy Z}
include h

lemma native (i) (hx : Ev (Shelf x)) : AllJetAt .base 1 (f i).native x := by
  obtain ⟨p, hp, hb⟩ := Blur.compact compact_hoop (hx.mono fun h => h.hoop)
  change Hoop p at hp
  exact (jet_dial hx).comp_left (((h.face hp.span hp.ne).leg i).jet hb)

lemma det (i) (hx : Ev (Shelf x)) : ((f i).native x).det ≐ 1 := by
  obtain ⟨p, hp, hb⟩ := Blur.compact compact_hoop (hx.mono fun h => h.hoop)
  change Hoop p at hp
  exact ((h.blur_face hp i hb).map continuous_id.matrix_det.continuousAt).same.mpr
    (det_base hp.span hp.2).ne

lemma sharp_last (hx : Ev (Shelf x)) :
    ‖(dial x).1 • (f 2).error (dial x)‖ ≲ c.ε 0 ^ 2 + c.ε 1 := by
  obtain ⟨p, hp, hb⟩ := Blur.compact compact_hoop (hx.mono fun h => h.hoop)
  change Hoop p at hp
  let d : Hy (Run → Quad) := fun i => (dial x).1 • (f i).error (dial x)
  have a : ‖d 2 - d 1‖ ≲ c.ε 1 :=
    (Weave.id.fst.smul (h.error hp.span hp.ne)).delta 1 hb
  have b : ‖d 1‖ ≲ c.ε 0 ^ 2 :=
    h.sharp (hx.mono fun h => ⟨⟨h.range.inv, h.hoop.span.2⟩, h.hoop.2⟩)
  have w : ‖d 2‖ ≲ ‖d 2 - d 1‖ + ‖d 1‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_norm_sub_add ..))
  exact w.trans ((a.trans (.of_le ((c.pos 1).mono fun h => h.le)
    (.of_forall (le_add_of_nonneg_left (sq_nonneg _))))).add (b.trans
      (.of_le (.of_forall (sq_nonneg _)) ((c.pos 1).mono fun h => le_add_of_nonneg_right h.le))))

end Binding

variable [Kerr.BLTheory] [EE.Theory] [RegTheory]
variable [Align.EndAPI] [CurvatureAPI] [ConformalAPI]

omit [EE.Theory] [RegTheory] in
lemma Year.afternoon {c : Warp} {g : Hy FieldM} {f : Hy (Run → Folio 3)}
    (h : Year c (fun i => splitSlice (samples (c.ε 0) g i)) f) :
    Afternoon (c.ε 0) (c.ε 1) g (f 2) (f 1).lantern where
  lights := (h.good 2).and ((h.good 1).and
    (((h.page 1).and h.one).mono fun s => Folio.Frontispiece.reference s.1 s.2.1))
  near := h.near 1
  model _ := h.near_model (.refl _)
  page := h.page 2
  mass := by
    have d : ‖(f 2).mass - (f 1).mass‖ ≲ c.ε 1 := h.params.fst.delta 1 .self
    refine Bound.trans (.of_abs_le (h.one.mono fun a => ?_)) d
    rw [a.1, Real.norm_eq_abs, abs_abs]
  spin := by
    have d : ‖(f 2).spin - (f 1).spin‖ ≲ c.ε 1 := h.params.snd.delta 1 .self
    refine Bound.trans (.of_abs_le (h.one.mono fun a => ?_)) d
    rw [a.2, Real.norm_eq_abs, abs_abs]
  ink hp hb := ((h.error hp.span hp.ne).leg 2).jet hb
  native := h.native 2
  det := h.det 2
  sharp := h.sharp_last

/-- Asymptotic normalization, in the form used for the perturbed chamber. -/
lemma normalize {a C : Hy ℝ} {g : Hy FieldM} (ha : Ev (0 < a))
    (h : FarData a C g) : ∃ f j, Afternoon a C g f j :=
  let c : Warp := {
    ε := ![a, C]
    pos i := by fin_cases i; exact ha; exact h.pos
    tiny i := by fin_cases i; exact h.spin; exact h.small
  }
  have i : Input c g := h
  ⟨_, _, i.season.year.afternoon⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl
