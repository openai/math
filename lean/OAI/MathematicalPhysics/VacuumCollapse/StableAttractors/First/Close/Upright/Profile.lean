module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Kick
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Prescription
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root

/-!
# Frequency-normalized profiles for the symbol comparison

We calculate at dimensionless frequency `k = ξ / br ξ`. On the upper frequency
set the pole identities, and variations of them, thus have subpower coefficients.
Here we assemble the slow normalized data from the principal, prescription and
energy symbols. The profile includes coefficients `W` for a transport equation
solved in Primitive. For the correction we must keep `W` slowly symbol-bounded;
near the characteristic set it involves division by the transverse factor of
the principal prescription symbol, i.e., by the normalized `b`, but **not**
by the coordinate x₀.

Picture: normalized vertical frequency serves as input to the
principal symbol `lamp` in `Plane` (setup in `Kick`). Though frequency
may be arbitrarily large, `Plane` data are in a safe set (`Spot.safe`).
All the corresponding geometric calculations thus have costs
like those on a compact subset (up to subpower). Likewise
symbol estimates: `Calm` means standard order zero at a point;
we're still talking about slow data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

attribute [local instance] Run.curr

open scoped Dominance

open Solve
open Set Filter
open Torus (br)
open scoped Matrix.Norms.Elementwise Topology

/-! ## Geometry at normalized frequency -/

abbrev quad := Function.uncurry Root.q
abbrev grad := fderiv ℝ quad

abbrev reflPole := Function.uncurry pole
abbrev wash := fderiv ℝ reflPole

/-- Transport direction: vertical gradient of the null quadratic (at normalized frequency). -/
@[expose] def dir (z : Plane) := (2:ℝ) • z.1.inv.mv z.2

@[expose] def flip (z : Plane) := (z.1, -z.2)

section
variable {z : Plane}

theorem quad_smooth (hz : Temporal z.1) : CAt ⊤ quad z :=
  Root.q_c contDiffAt_fst contDiffAt_snd hz.lorentz.det

theorem dir_smooth (hz : Temporal z.1) : CAt ⊤ dir z :=
  (contDiffAt_const (c := (2:ℝ))).smul
    (CAt.mv (CAt.matInv contDiffAt_fst hz.lorentz.det) contDiffAt_snd)

theorem grad_smooth (hz : Temporal z.1) : CAt ⊤ grad z :=
  (quad_smooth hz).fderiv_right (by simp)

theorem dir_ne (hz : z ∈ zone) : dir z ≠ 0 := by
  intro h
  have he : z.1.inv.mv z.2 = 0 :=
    (smul_eq_zero.mp h).resolve_left (by norm_num)
  exact hz.2 (by rw [← Mat.mv_inv_mv hz.1.lorentz.det z.2, he, Mat.mv_zero])

theorem vert (hz : Temporal z.1) (v : X 4) : grad z (0, v) = dir z ⬝ᵥ v := by
  rw [dotProduct_comm, dir, dotProduct_smul, ← Mat.bil_eq_dot]
  exact Root.dqk hz.lorentz.isMetric v

theorem grad_flip (hz : Temporal z.1) (v : Mat 4) :
    grad (flip z) (v, 0) = grad z (v, 0) := by
  change Root.dq z.1 (-z.2) (v, 0) = Root.dq z.1 z.2 (v, 0)
  simp [Root.dq_eq hz.lorentz.isMetric, Mat.mv_neg, Mat.bil_neg_left, Mat.bil_neg_right]

theorem dir_flip (z : Plane) : dir (flip z) = -dir z := by
  simp [dir, flip, Mat.mv_neg]

end

@[expose] def dualRay (z : Plane) : X 4 :=
  (dir z ⬝ᵥ dir z)⁻¹ • dir z

theorem vert_unit {z} (hz : z ∈ zone) : grad z (0, dualRay z) = 1 := by
  rw [vert hz.1, dualRay, dotProduct_smul]
  exact inv_mul_cancel₀ (mt dotProduct_self_eq_zero.mp (dir_ne hz))

section
variable [Run]

abbrev Safe (z : ℋ Plane) := N.g.Safe zone z

namespace Safe
variable {z : ℋ Plane}

theorem cost {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Plane → Y} (h : Safe z) (hf : COn ⊤ f zone) : N.g.Dom (f z) 1 :=
  h.dom_of_continuousOn fun _ hz => (hf _ hz).continuousAt.continuousWithinAt

theorem push {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Plane → Y} (h : Safe z) (hf : COn ⊤ f zone)
    {v : ℋ Plane} {r : ℋ ℝ} (hv : N.g.Dom v r) :
    N.g.Dom (fderiv ℝ f z v) r := by
  have hd : N.g.Dom (fderiv ℝ f z) 1 :=
    h.cost fun z hz => (hf z hz).fderiv_right (by simp)
  exact (hd.eval hv).trans (by dominance only)

theorem pole_cost (h : Safe z) : N.g.Dom (reflPole z) 1 :=
  h.cost fun _ hz => pole_smooth _ hz.1 hz.2

variable {v : ℋ Plane} {r : ℋ ℝ}

theorem lamp_der (h : Safe z) (hv : N.g.Dom v r) : N.g.Dom (rise z v) r :=
  h.push (f := lamp) (fun _ hz => principal_smooth _ hz.1) hv

theorem pole_der (h : Safe z) (hv : N.g.Dom v r) : N.g.Dom (wash z v) r :=
  h.push (fun _ hz => pole_smooth _ hz.1 hz.2) hv

theorem quad_der (h : Safe z) (hv : N.g.Dom v r) : N.g.Dom (grad z v) r :=
  h.push (fun _ hz => quad_smooth hz.1) hv

theorem dir_cost (h : Safe z) : N.g.Dom (dir z) 1 :=
  h.cost fun _ hz => dir_smooth hz.1

omit [Run] in
private theorem dir_cont : ContinuousOn dir zone :=
  fun _ hz => (dir_smooth hz.1).continuousAt.continuousWithinAt

theorem dir_lower (h : Safe z) : N.g.Dom (fun [Cur] => (1 : ℝ)) ‖dir z‖ :=
  (h.map dir_cont.norm (fun _ hz => mem_Ioi.mpr (norm_pos_iff.mpr (dir_ne hz)))).dom_one_left

theorem dual_cost (h : Safe z) : N.g.Dom (dualRay z) 1 := by
  apply h.dom_of_continuousOn
  have h : ContinuousOn (fun z => dir z ⬝ᵥ dir z) zone := by
    have hc := dir_cont
    unfold dotProduct
    fun_prop
  exact (h.inv₀ (fun z hz =>
      mt dotProduct_self_eq_zero.mp (dir_ne hz))).smul dir_cont

end Safe

end

/-! ## Profile -/

/-- Slow data at a point: metric-frequency plane, multiplier data `a`
and energy weight `S`, high cutoff `χ`, normalized vertical derivatives, and `W`.
All normalized to have subpower bounds. -/
structure Pad where
  z : Plane
  a : ℝ
  aK : Fin 4 → ℝ
  S : ℝ
  SK : Fin 4 → ℝ
  χ : ℝ
  χK : Fin 4 → ℝ
  W : Fin 4 → ℝ

/-- Combination occurring in the form difference. -/
@[expose] def Pad.key (p : Pad) (i : Fin 4) :=
  p.χ * (p.a * p.SK i - p.S * p.aK i) - p.S * p.a * p.χK i

/-- Properties at high frequency. The coefficient for transport is
essentially `key/a`, although we cannot divide by `a`. -/
structure Tuned [Run] (p : ℋ Pad) : Prop where
  safe : Safe p.z
  a : N.g.Dom p.a 1
  aK (i : Fin 4) : N.g.Dom (p.aK i) 1
  W (i : Fin 4) : N.g.Dom (p.W i) 1
  pos : Ev (bank⁻¹ ≤ p.S)
  resonate : Ev (|quad p.z| ≤ bank⁻¹ → ∀ i, p.key i = p.a * p.W i)

/-- Normalize a symbol of order s. -/
@[expose] def N0 {E : Type} [SMul ℝ E] (s : ℝ) (f : Loc → E) (w : Loc) :=
  mass w ^ (-s) • f w

/-- Normalize physical frequency derivatives. -/
@[expose] def NK {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) (f : Loc → E) (i : Fin 4) (w : Loc) :=
  (mass w * mass w ^ (-s)) • nk i f w

@[expose] def rad (w : Loc) := w.1 0 / len w.1

/-- A smooth odd extension of the reciprocal on |r|≥1. -/
def recip (r : ℝ) := Real.smoothTransition (2*r^2 - 1) / r

theorem recip_neg (r) : recip (-r) = -recip r := by simp [recip, div_neg]

theorem recip_smooth : COn ⊤ recip univ := by
  intro r _
  by_cases h : r = 0
  · subst r
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have c : ContinuousAt (fun r : ℝ => 2*r^2 - 1) 0 := by fun_prop
    filter_upwards [c.eventually (gt_mem_nhds (by norm_num : 2*(0:ℝ)^2 - 1 < 0))] with r hr
    rw [recip, Real.smoothTransition.zero_of_nonpos hr.le, zero_div]
  · apply ContDiffAt.div _ contDiffAt_id h
    exact Real.smoothTransition.contDiff.contDiffAt.comp r (by fun_prop)

theorem recip_eq (r) (hr : 1 ≤ |r|) : recip r = r⁻¹ := by
  have h : 1 ≤ 2*r^2 - 1 := by nlinarith [sq_abs r]
  rw [recip, Real.smoothTransition.one_of_one_le h, one_div]

section
variable [Cut] [Trial]

abbrev S0 (t : ℝ) (u : X 4) := (music u).S t
abbrev b0 (u : X 4) := (music u).b
abbrev chi (w : Loc) := ultra U w.2

/-- Regularized reciprocal of the normalized b-factor. -/
@[expose] def RB (u : X 4) (w : Loc) :=
  bank * recip (bank * N0 (-1) (b0 u) w)

@[expose] def pad (t : ℝ) (u : X 4) (w : Loc) : Pad where
  z := (bg u w.1, unitK w)
  a := rad w * N0 (-1) (b0 u) w
  aK i := rad w * NK (-1) (b0 u) i w
  S := N0 (2*t) (S0 t u) w
  SK i := NK (2*t) (S0 t u) i w
  χ := chi w
  χK i := NK 0 chi i w
  W i :=
    chi w * (NK (2*t) (S0 t u) i w -
      N0 (2*t) (S0 t u) w * RB u w * NK (-1) (b0 u) i w) -
      N0 (2*t) (S0 t u) w * NK 0 chi i w

end

theorem chiK [Cut] [Trial] (t u w i) :
    (pad t u w).χK i = mass w * nk i chi w := by simp [pad, NK]

/-! ## Standard bounds on normalized symbols -/

section
variable [Run]

abbrev slow := DSS.standard N.g

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Loc → E)} {w : ℋ Loc} {s : ℝ}

abbrev Calm (w : ℋ Loc) (f : ℋ (Loc → E)) :=
  N.g.Sym ⊤ f w (slow.cap w) 1

theorem Calm.mul {f g : ℋ (Loc → ℝ)} (hf : Calm w f) (hg : Calm w g) :
    Calm w (fun y => f y * g y) :=
  (Gauge.Sym.mul hf hg).mono (by dominance only)

theorem Calm.recip {f : ℋ (Loc → ℝ)} (hf : Calm w f) :
    Calm w (fun y => recip (f y)) := by
  by_cases hx : Ev (|f w| ≤ 1)
  · exact hf.smooth recip_smooth ((Gauge.Safe.const (mem_univ (1:ℝ))).of_norm_le hx)
  · have hx : Ev (1 < |f w|) := (Ev.not_iff.mpr hx).mono not_le.mp
    have hi := hf.inv (by dominance only [hx]) (by dominance only [hx])
    refine (hi.mono (by dominance only)).congr ?_
    evt [hx, hf.uc 1 le_top] with hx hc
    exact (hc.continuousAt.abs.eventually (lt_mem_nhds hx)).mono fun x hx => recip_eq _ hx.le

theorem calm_N0 (hf : slow.S s 1 f) (hw : Ev (w.1 ≠ 0)) : Calm w (N0 s f) :=
  ((slow.br_rpow (-s) w hw).smul (hf w hw)).mono
    (by dominance only [DSS.Regime.br_facts w])

theorem calm_NK (hf : slow.S s 1 f) (hw : Ev (w.1 ≠ 0)) (i : Fin 4) :
    Calm w (NK s f i) := by
  apply (((slow.sym_br w).mul (slow.br_rpow (-s) w hw)).smul (hf.nk i w hw)).mono
  dsimp [slow, DSS.standard]
  dominance only [DSS.Regime.br_facts w]

end

variable [Cut]

theorem slow_chi : slow.S 0 1 chi := by
  simpa only [neg_zero, Real.rpow_zero] using
    ultra_symbol slow (p := U) (.all (DSS.level_one _)) (le_refl (0:ℝ))

/-- Data for a high-frequency comparison. -/
structure Spot (t : ℝ) (u : ℋ (X 4)) (w : ℋ Loc) : Prop extends Hot w where
  here : Here u
  level : t ∈ levels

namespace Spot

variable {t : ℝ} {u : ℋ (X 4)} {w : ℋ Loc} (h : Spot t u w)
include h

theorem safe : Safe (pad t u w).z :=
  (h.here.sound_bg h.x).safe.prod (unitK_safe h.toHot)

private theorem calm_g : Calm w (fun y => bg u y.1) :=
  slow.lift_x_slow (by
    simpa only [one_div] using! h.here.background.jet _ h.x)

theorem calm_z : Calm w (fun y => (pad t u y).z) :=
  h.calm_g.prodMk (unitK_sym slow)

theorem calm_dir : Calm w (fun y => dir (pad t u y).z) :=
  h.calm_z.smooth (fun _ hz => dir_smooth hz.1) h.safe

theorem calm_grad : Calm w (fun y => grad (pad t u y).z) :=
  h.calm_z.smooth (fun _ hz => grad_smooth hz.1) h.safe

private theorem b : Calm w (N0 (-1) (b0 u)) := calm_N0 h.here.b_standard h.x

private theorem bK (i) : Calm w (NK (-1) (b0 u) i) := calm_NK h.here.b_standard h.x i

private theorem theta : Calm w rad :=
  (slow.radial 0 w h.x).mono (by dominance only [DSS.Regime.br_facts w])

private theorem sp : Calm w (N0 (2*t) (S0 t u)) :=
  calm_N0 (h.here.S_standard h.level) h.x

private theorem spK (i) : Calm w (NK (2*t) (S0 t u) i) :=
  calm_NK (h.here.S_standard h.level) h.x i

private theorem χ : Calm w chi :=
  (slow_chi w h.x).mono (by dominance only [DSS.Regime.br_facts w])

private theorem χK (i) : Calm w (NK 0 chi i) := calm_NK slow_chi h.x i

private theorem rb : Calm w (RB u) := by
  have hk : Calm w (fun _ => bank) := .const bank_cost
  exact hk.mul (hk.mul h.b).recip

theorem calm_W (i) : Calm w (fun y => (pad t u y).W i) :=
  (h.χ.mul ((h.spK i).sub ((h.sp.mul h.rb).mul (h.bK i)))).sub (h.sp.mul (h.χK i))

private theorem res : Ev (|quad (pad t u w).z| ≤ bank⁻¹ →
    ∀ i, (pad t u w).key i = (pad t u w).a * (pad t u w).W i) := by
  have hm : Ev (bank ≤ mass w) :=
    show Ev (bank ≤ br w.2) by
      dominance only [h.toHot.freq_le, bank_cost, N_facts, DSS.Regime.br_facts w]
  evt [hm, h.here.plays, h.x] with hm hp hx
  intro hq i
  let z := (pad t u w).z
  have hh : |Root.q z.1 (mass w • unitK w)| ≤ mass w ^ 2 / bank := by
    rw [Root.q_smul, abs_mul, abs_of_pos (pow_pos (mass_pos _) _), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hq (sq_nonneg _)
  rw [restore_k] at hh
  have nb := hp.b_ne w.1 w.2 hx hm hh
  have hnb : 1 ≤ |bank * N0 (-1) (b0 u) w| := by
    rw [N0, neg_neg, Real.rpow_one, smul_eq_mul, ← mul_assoc, abs_mul]
    have pos := mul_pos bank_pos (mass_pos w)
    rwa [abs_of_pos pos, ← inv_mul_le_iff₀ pos, mul_one]
  have hr : N0 (-1) (b0 u) w * RB u w = 1 := by
    rw [RB, ← mul_assoc, mul_comm _ bank]
    rw [recip_eq _ hnb, mul_inv_cancel₀ (abs_pos.mp (zero_lt_one.trans_le hnb))]
  dsimp only [Pad.key, pad]
  linear_combination chi w * N0 (2*t) (S0 t u) w * rad w * NK (-1) (b0 u) i w * hr

end Spot

theorem pad_pos {t : ℝ} {u : ℋ (X 4)} {w : ℋ Loc}
    (hu : Here u) (ht : t ∈ levels) (hx : Ev (w.1 ≠ 0)) :
    Ev (bank⁻¹ ≤ (pad t u w).S) := by
  evt [hu.plays, hx] with hp hx
  rw [pad]
  dsimp only [N0, smul_eq_mul]
  rw [Real.rpow_neg (mass_pos _).le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos (mass_pos w) _),
    ← div_eq_mul_inv]
  exact hp.S_pos t ht w.1 w.2 hx

theorem Spot.tuned {t : ℝ} {u : ℋ (X 4)} {w : ℋ Loc} (h : Spot t u w) :
    Tuned (pad t u w) where
  safe := h.safe
  a := (h.theta.mul h.b).val
  aK i := (h.theta.mul (h.bK i)).val
  W i := (h.calm_W i).val
  pos := pad_pos h.here h.level h.x
  resonate := h.res

end

/-! ## Symmetries and vertical derivatives -/

theorem nk_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Loc → E} {w : Loc} (hf : DifferentiableAt ℝ f w) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => f (w.1, w.2+t • axis (X 4) i)) (nk i f w) 0 := by
  rcases w with ⟨_, _⟩
  simpa using! Tay.der_line hf (0, axis (X 4) i)

private theorem nk_flip {f : Loc → ℝ} {x : X 4} (hf : ∀ k, DifferentiableAt ℝ f (x, k))
    {s : ℝ} (h : ∀ k, f (x, -k) = s * f (x, k))
    (k : X 4) (i : Fin 4) : nk i f (x, -k) = -(s * nk i f (x, k)) := by
  apply (nk_deriv (hf _) i).unique
  have p := (nk_deriv (hf k) i).const_mul s
  conv at p => arg 3; rw [← neg_zero]
  have d := p.comp (h := fun x => -x) 0 (hasDerivAt_id' (0:ℝ)).neg
  simpa only [Function.comp_def, neg_smul, ← h, neg_add, neg_neg, mul_neg, mul_one] using d

private theorem nk_even {f : Loc → ℝ} {x : X 4} (hf : ∀ k, DifferentiableAt ℝ f (x, k))
    (h : ∀ k, f (x, -k) = f (x, k)) (k : X 4) (i : Fin 4) :
    nk i f (x, -k) = -nk i f (x, k) := by
  simpa using nk_flip hf (s := 1) (by simpa) k i

private theorem nk_eq_of {f : Loc → ℝ} {x y k : X 4}
    (hx : DifferentiableAt ℝ f (x, k)) (hy : DifferentiableAt ℝ f (y, k))
    (h : ∀ k, f (x, k) = f (y, k)) (i : Fin 4) :
    nk i f (x, k) = nk i f (y, k) := by
  apply (nk_deriv hx i).unique
  dsimp only
  simp_rw [h]
  exact nk_deriv hy i

theorem slow_diff [Run] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℝ} {f : ℋ (Loc → E)} (hf : slow.S m 1 f) :
    Ev (∀ x : X 4, x ≠ 0 → ∀ k, DifferentiableAt ℝ f (x, k)) := by
  refine Ev.forall_imp.mpr fun x hx => Ev.forall_iff.mpr fun k => ?_
  exact ((hf (x, k) hx).uc 1 le_top).mono CAt.diff1

theorem pad_z_flip [Cut] [Trial] (t u x k) :
    (pad t u (x, -k)).z = flip (pad t u (x, k)).z := by
  simp [pad, unitK, mass, flip, Torus.br_neg]

section
variable [Cut] [Run] {t : ℝ} {u : ℋ (X 4)}

theorem W_flip (hu : Here u) (ht : t ∈ levels) :
    Ev (∀ x : X 4, x ≠ 0 → ∀ k i, (pad t u (x, -k)).W i = -(pad t u (x, k)).W i) := by
  evt [hu.plays, slow_diff hu.b_standard, slow_diff (hu.S_standard ht),
    slow_diff slow_chi] with hp hb hs hc
  intro x hx k i
  have b (k) : b0 u (x, -k) = -b0 u (x, k) := hp.b_odd x k hx
  have s (k) : S0 t u (x, -k) = S0 t u (x, k) := hp.S_even t ht x k hx
  have c (k) : chi (x, -k) = chi (x, k) := by simp [chi, ultra, len_neg]
  have eb := nk_flip (f := b0 u) (hb x hx) (s := -1) (by simpa) k i
  have es := nk_even (f := S0 t u) (hs x hx) s k i
  have ec := nk_even (hc x hx) c k i
  simp only [pad, RB, NK, N0, mass, Torus.br_neg, b, s, c, eb, es, ec,
    smul_neg, mul_neg, recip_neg]
  ring

theorem W_echo (hu : Here u) (ht : t ∈ levels) :
    Ev (∀ x : X 4, x ≠ 0 → ∀ k, let y := (2:ℝ)^per • x
      (pad t u (y, k)).z = (pad t u (x, k)).z ∧
      (pad t u (y, k)).W = (pad t u (x, k)).W) := by
  evt [hu.plays, slow_diff hu.b_standard, slow_diff (hu.S_standard ht),
    slow_diff slow_chi, hu.background.echo] with hp hb hs hc he
  intro x hx k y
  constructor
  · change (bg u y, _) = _
    rw [show bg u y = bg u x from he.2 x]
    rfl
  · have hy : y ≠ 0 := smul_ne_zero (by positivity) hx
    have b (k) : b0 u (y, k) = b0 u (x, k) := hp.b_slow.per k x
    have s (k) : S0 t u (y, k) = S0 t u (x, k) := (hp.S_slow t ht).per k x
    funext i
    have eb := nk_eq_of (f := b0 u) (hb _ hy k) (hb _ hx k) b i
    have es := nk_eq_of (f := S0 t u) (hs _ hy k) (hs _ hx k) s i
    have ec := nk_eq_of (hc _ hy k) (hc _ hx k) (fun _ => rfl) i
    simp only [pad, RB, NK, N0, b, s, eb, es, ec]

end

section
variable {w : Loc}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Loc → E}

theorem nk_vanish (hf : f =ᶠ[𝓝 w] 0) (i) : nk i f w = 0 := by
  rw [nk, pd_congr _ hf]
  simp [pd]

theorem nx_vanish (hf : f =ᶠ[𝓝 w] 0) (i) : nx i f =ᶠ[𝓝 w] 0 := by
  filter_upwards [hf.eventuallyEq_nhds] with z hz
  simp only [nx, pd_congr _ hz]
  simp [pd]

variable [Cut] [Trial]

theorem off_nhds (hw : len w.2 < U) : ∀ᶠ y : Loc in 𝓝 w, len y.2 < U :=
  (continuous_len.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hw)

theorem chi_off (hw : len w.2 < U) : chi =ᶠ[𝓝 w] 0 := by
  filter_upwards [off_nhds hw] with y hy
  have hU : 0 < U := zero_lt_one.trans_le (DSS.level_one _)
  have hv := (div_le_one hU).mpr hy.le
  unfold chi ultra DSS.bump
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  rfl

theorem W_off (t u) (hw : len w.2 < U) (i) : (pad t u w).W i = 0 := by
  simp [pad, (chi_off hw).self_of_nhds, NK, nk_vanish (chi_off hw)]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Upright
