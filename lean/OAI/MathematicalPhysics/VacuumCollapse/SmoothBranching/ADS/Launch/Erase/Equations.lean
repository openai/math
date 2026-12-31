module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceLambda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Equations for erasing the launch pulse

We will choose a compact metric to effect the erasure, but do this by
working with the corresponding **physical** metric.

Starting with a physical metric `B`, use gauge covector of `G` relative to
`B`, i.e., impose the gauge of `B`. Use the wave reduction.
`reduced B G` is the reduced wave residual; we solve for it to equal some
stress term. `stress B` is `B`'s own residual, i.e., -2 times the vacuum
residual. We transition between `stress B` and zero, using a dust to
transport the defect from gauge propagation (equivalently from the
Bianchi law).

Here we give the formulas that will be needed for the evolution system,
its estimates and the recovery of vacuum from the reduced problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

sb_fix_matrix

open SmoothBranching.Extensions

open _root_.Filter
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

-- Avoid costly delta during instance unification

attribute [local irreducible] Matrix.det

section
open PDE.Ein

abbrev I := Fin 4
abbrev X := V 4
abbrev M4 := Mat 4 4
abbrev DM := I → M4
abbrev DDM := I → DM

section
variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

def lin (f : A → B) (h : ∀ x (t : ℝ) y, f (x + t • y) = f x + t • f y) : A →L[ℝ] B :=
  LinearMap.toContinuousLinearMap {
    toFun := f
    map_add' x y := by simpa only [one_smul] using h x 1 y
    map_smul' t x := by
      have ha := h 0 1 (t • x)
      simp only [one_smul] at ha
      exact add_left_cancel (ha.symm.trans (h 0 t x))
  }

def lin₂ [FiniteDimensional ℝ B] (f : A → B → C)
    (h : ∀ x (t : ℝ) y z, f (x + t • y) z = f x z + t • f y z)
    (k : ∀ x y (t : ℝ) z, f x (y + t • z) = f x y + t • f x z) : A →L[ℝ] B →L[ℝ] C :=
  lin (fun x => lin (f x) (k x)) fun x t y => ContinuousLinearMap.ext (h x t y)

end

/-! ## Principal and lower order terms -/

def gau : M4 →L[ℝ] DM →L[ℝ] X :=
  lin₂ (fun g z i => ∑ a, ∑ b, g a b * (z a b i - z i a b / 2))
    (by
      intro g t g' z
      ext i
      simp [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum])
    (by
      intro g z t z'
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
        Matrix.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring)

theorem gau_inv (G : M4) (z : DM) : gau G⁻¹ z = gaugePrincipal G z := rfl

def trace₂ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    M4 →L[ℝ] (I → I → F) →L[ℝ] F :=
  lin₂ (fun g d => ∑ i, ∑ j, g i j • d i j)
    (by
      intro g t g' d
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, Finset.smul_sum])
    (by
      intro g d t d'
      simp only [Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
        Finset.smul_sum, smul_comm _ t])

def gaugeTerm : M4 →L[ℝ] DDM →L[ℝ] M4 :=
  lin₂ (fun g d => symGrad fun i => gau g (d i))
    (by
      intro g t g' d
      rw [← symGrad_linear.map_smul, ← symGrad_linear.map_add, map_add, map_smul]
      rfl)
    (by
      intro g d t d'
      rw [← symGrad_linear.map_smul, ← symGrad_linear.map_add]
      exact congrArg symGrad (funext fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]))

def lead : M4 →L[ℝ] DDM →L[ℝ] M4 :=
  trace₂ - (2 : ℝ) • gaugeTerm

/-- Harmonic lower order term on the RHS. `r` for scaling. -/
def drive (r : ℝ) (G : M4) (z : DM) : M4 :=
  PΛ (-3 * r ^ 2) 0 0 G z

def Hlow (G : M4) (z : DM) : I → X :=
  dGaugeLow 0 0 G z

/-- Lower order term, including the correction for gauge. -/
def low (r : ℝ) (G : M4) (z : DM) : M4 :=
  drive r G z + (2 : ℝ) • symGrad (Hlow G z)

/-- Algebraic -2 (Ric + 3G). -/
def stressForm (G : M4) (z : DM) (d : DDM) : M4 :=
  lead G⁻¹ d - low 1 G z

private lemma Hlow_eq (G : M4) (h : G.det ≠ 0) (z : DM) (i : I) :
    Hlow G z i = fderiv ℝ (fun x => gaugePrincipal x z) G (z i) := by
  let f (y : Settings × M4) := gauge y.1 y.2 z
  have hc : ContDiffAt ℝ 1 f (0, G) :=
    gauge_cd contDiffAt_fst contDiffAt_snd contDiffAt_const h
  have e : (fun x => gaugePrincipal x z) = f ∘ (fun x => (0, x)) := by
    funext x
    change _ = gauge (target 0) x z
    rw [gauge_target, add_zero]
  rw [e, ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp G
    ((hasFDerivAt_const 0 G).prodMk (hasFDerivAt_id G))).fderiv]
  rfl

private lemma response_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M4 → DM → F) (h : ∀ G, IsLinearMap ℝ (f G)) (r : ℝ) (G : M4) (z : DM) (i : I) :
    fderiv ℝ (fun x => f x (r • z)) G ((r • z) i) =
      r ^ 2 • fderiv ℝ (fun x => f x z) G (z i) := by
  have e : (fun x => f x (r • z)) = r • (fun x => f x z) :=
    funext fun x => (h x).map_smul _ _
  rw [e, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    Pi.smul_apply, map_smul, smul_smul, sq]

private lemma Hlow_smul (G : M4) (h : G.det ≠ 0) (r : ℝ) (z : DM) :
    Hlow G (r • z) = r ^ 2 • Hlow G z := by
  funext i
  rw [Pi.smul_apply, Hlow_eq G h, Hlow_eq G h]
  exact response_smul gaugePrincipal gaugePrincipal_linear ..

private lemma connectionRic_smul (γ : DM) (dγ : DDM) (r : ℝ) :
    connectionRic (r • γ) (r ^ 2 • dγ) = r ^ 2 • connectionRic γ dγ := by
  ext i j
  simp only [connectionRic, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_add (r ^ 2), mul_sub (r ^ 2), Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma ricLow_smul (G : M4) (r : ℝ) (z : DM) :
    ricLow G (r • z) = r ^ 2 • ricLow G z := by
  rw [ricLow, ricLow, ← connectionRic_smul, (gamma_linear G).map_smul]
  exact congrArg (connectionRic _) (funext (response_smul gamma gamma_linear r G z))

private lemma P_zero_formula (G : M4) (z : DM) :
    P 0 0 G z = (2 : ℝ) • symmMat (ricLow G z - symGrad (Hlow G z)) := by
  rw [P, ← target_zero, feed_target, add_zero]
  rfl

lemma drive_smul (G : M4) (h : G.det ≠ 0) (r : ℝ) (z : DM) :
    drive r G (r • z) = r ^ 2 • drive 1 G z := by
  unfold drive PΛ
  rw [P_zero_formula, P_zero_formula, ricLow_smul, Hlow_smul G h,
    symGrad_linear.map_smul, ← smul_sub, map_smul]
  module

lemma low_smul (G : M4) (h : G.det ≠ 0) (r : ℝ) (z : DM) :
    low r G (r • z) = r ^ 2 • low 1 G z := by
  rw [low, low, drive_smul G h, Hlow_smul G h, symGrad_linear.map_smul,
    smul_comm (2 : ℝ), ← smul_add]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {G : E → M4} {r : E → ℝ} {z : E → DM} {n : ℕ∞ω}

lemma cd_drive (hr : ContDiffAt ℝ n r x) (hG : ContDiffAt ℝ n G x)
    (hz : ContDiffAt ℝ n z x) (hd : (G x).det ≠ 0) :
    ContDiffAt ℝ n (fun y => drive (r y) (G y) (z y)) x :=
  PΛ_cd_var (contDiffAt_const.mul (hr.pow _)) contDiffAt_const contDiffAt_const hG hz hd

lemma cd_low (hr : ContDiffAt ℝ n r x) (hG : ContDiffAt ℝ n G x)
    (hz : ContDiffAt ℝ n z x) (hd : (G x).det ≠ 0) :
    ContDiffAt ℝ n (fun y => low (r y) (G y) (z y)) x := by
  have hc : ContDiffAt ℝ n (fun y => Hlow (G y) (z y)) x :=
    contDiffAt_pi.mpr fun i =>
      cd_dir₂ (fun v (s : Settings × M4) => gauge s.1 s.2 v) hz
        (contDiffAt_const.prodMk hG) (contDiffAt_const.prodMk (contDiffAt_pi.mp hz i))
        (gauge_cd contDiffAt_snd.fst contDiffAt_snd.snd contDiffAt_fst hd)
  exact (cd_drive hr hG hz hd).add ((contDiffAt_const (c := (2 : ℝ))).smul (symGrad_cd hc))

end

/-! ## Residuals -/

abbrev Regular (G : X → M4) (p : X) := Coord.IsMetricAt ∞ G p

def stress (G : X → M4) (p : X) : M4 :=
  stressForm (G p) (grad G p) (grad (grad G) p)

def H (G : X → M4) : X → X :=
  C (fun _ => 0) G

def settings (B : X → M4) (x : X) : Settings :=
  target (-H B x)

def constraint (B G : X → M4) : X → X :=
  C (settings B) G

def reduced (B G : X → M4) : X → M4 :=
  FΛ (-3) (settings B) G

variable {B G : X → M4} {p : X}

lemma H_smooth (h : Regular G p) : ContDiffAt ℝ ∞ (H G) p :=
  C_regular contDiffAt_const h.contDiffAt h.det_ne

lemma settings_smooth (h : Regular B p) : ContDiffAt ℝ ∞ (settings B) p :=
  (H_smooth h).neg.prodMk contDiffAt_const

lemma constraint_add (B G : X → M4) (p : X) : constraint B G p + H B p = H G p := by
  rw [constraint, C, settings, gauge_target, add_assoc, neg_add_cancel]
  unfold H C
  rw [← target_zero, gauge_target]

lemma constraint_self (B : X → M4) : constraint B B = fun _ => 0 :=
  funext fun p => add_right_cancel ((constraint_add B B p).trans (zero_add _).symm)

lemma constraint_smooth (h : Regular B p) (hg : Regular G p) :
    ContDiffAt ℝ ∞ (constraint B G) p :=
  C_regular (settings_smooth h) hg.contDiffAt hg.det_ne

lemma reduced_symm (hg : Regular G p) : (reduced B G p).IsSymm :=
  FΛ_symm _ _ hg.eventually_isSymm

lemma reduced_smooth (h : Regular B p) (hg : Regular G p) :
    ContDiffAt ℝ ∞ (reduced B G) p :=
  FΛ_regular _ (settings_smooth h) hg.contDiffAt hg.det_ne

section
variable [Reduction]

lemma vac_iff (h : Regular B p) (hg : Regular G p)
    (hc : constraint B G =ᶠ[𝓝 p] 0) :
    Coord.ricci G p = (-3 : ℝ) • G p ↔ reduced B G p = 0 :=
  ricci_iff _ ((settings_smooth h).of_le (by decide)) (hg.of_le (by decide)) hc

/-- Shift from harmonic gauge. -/
private lemma reduced_shift (h : Regular B p) (hg : Regular G p) :
    reduced B G p =
      FΛ (-3) (fun _ => 0) G p - (2 : ℝ) • symGrad (grad (H B) p) := by
  have e := (ricci_sub_eq (-3) ((settings_smooth h).of_le (by decide))
    (hg.of_le (by decide))).symm.trans
    (ricci_sub_eq (-3) (contDiffAt_const (c := (0 : Settings))) (hg.of_le (by decide)))
  simp only [ricExpr] at e
  have hs : feed (settings B p) (G p) (constraint B G p) = 0 := feed_target ..
  have h0 : feed 0 (G p) (H G p) = 0 := feed_target 0 _ _
  have eg : grad (constraint B G) p + grad (H B) p = grad (H G) p := by
    rw [← grad_add ((constraint_smooth h hg).differentiableAt (by simp))
          ((H_smooth h).differentiableAt (by simp)),
        funext (constraint_add B G)]
  rw [← constraint, ← H, hs, h0, ← eg, symGrad_linear.map_add] at e
  unfold reduced
  linear_combination (norm := module) (-2 : ℝ) • e

lemma reduced_wave (h : Regular B p) (hg : Regular G p) :
    reduced B G p =
      wavePrincipal (G p)⁻¹ G p - drive 1 (G p) (grad G p) -
        (2 : ℝ) • symGrad (grad (H B) p) := by
  rw [reduced_shift h hg, FΛ_wave, grad_const, drive, one_pow, mul_one]

lemma reduced_self (h : Regular B p) :
    reduced B B p = stress B p := by
  rw [reduced_wave h h, wave_eq (h.contDiffAt.of_le (by decide)), H,
      grad_C contDiffAt_const (h.contDiffAt.of_le (by decide)) h.det_ne,
      grad_const, symGrad_linear.map_add, smul_add]
  change trace₂ (F := M4) (B p)⁻¹ (grad (grad B) p) - _ -
    ((2 : ℝ) • symGrad (Hlow (B p) (grad B p)) +
     (2 : ℝ) • gaugeTerm (B p)⁻¹ (grad (grad B) p)) =
    (trace₂ (F := M4) (B p)⁻¹ (grad (grad B) p) - (2 : ℝ) • gaugeTerm (B p)⁻¹ (grad (grad B) p)) -
    (drive 1 (B p) (grad B p) + (2 : ℝ) • symGrad (Hlow (B p) (grad B p)))
  abel

lemma stress_symm (h : Regular B p) : (stress B p).IsSymm := by
  rw [← reduced_self h]
  exact reduced_symm h

lemma stress_zero (h : Regular B p) :
    stress B p = 0 ↔ Coord.ricci B p = (-3 : ℝ) • B p := by
  rw [← reduced_self h, vac_iff h h (by rw [constraint_self]; exact .rfl)]

/-- For a target stress F, the RHS of the wave equation for the metric change. -/
def force (B G : M4) (dB dG : DM) (ddB : DDM) (S F : M4) : M4 :=
  trace₂ (F := M4) (B⁻¹ - G⁻¹) ddB + (drive 1 G dG - drive 1 B dB) + (F - S)

lemma reduced_move (h : Regular B p) (hg : Regular G p)
    {P : X → M4} (hp : ContDiffAt ℝ 2 P p) {a : ℝ}
    (he : G = (fun y => B y + a • P y)) (F : M4) :
    reduced B G p - F = a • wavePrincipal (G p)⁻¹ P p -
      force (B p) (G p) (grad B p) (grad G p) (grad (grad B) p) (stress B p) F := by
  have hb := h.contDiffAt.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
  have tr (g : M4) : wavePrincipal g B p = trace₂ (F := M4) g (grad (grad B) p) :=
    wave_eq hb g
  have step (g : M4) :
      wavePrincipal g G p = wavePrincipal g B p + a • wavePrincipal g P p := by
    have ha : ContDiffAt ℝ 2 (fun y => a • P y) p :=
      (contDiffAt_const (c := a)).smul hp
    rw [he, wavePrincipal_add g hb ha, wavePrincipal_const_smul]
  rw [← reduced_self h, reduced_wave h h, reduced_wave h hg, step, tr, tr, force,
    map_sub, sub_apply]
  abel

end

lemma force_zero (B : M4) (dB : DM) (ddB : DDM) (S : M4) :
    force B B dB dB ddB S S = 0 := by simp [force]

/-! ## Constraint and defect -/

/-- Contracted connection, at regular metrics. -/
def contracted (G : M4) (z : DM) : X :=
  G⁻¹ *ᵥ gau G⁻¹ z

/-- Source in constraint equation due to stress (zero for propagation). -/
def defect (G : M4) (z : DM) (F : M4) (dF : DM) : X :=
  gau G⁻¹ dF - F *ᵥ contracted G z

lemma defect_zero (G : M4) (z : DM) : defect G z 0 0 = 0 := by
  simp [defect]

/-- Stress defect relative to G. -/
def defectOf (G F : X → M4) (p : X) : X :=
  defect (G p) (grad G p) (F p) (grad F p)

private lemma Q_stress (s : Settings) (ds : I → Settings)
    {g : M4} (hs : g.IsSymm) (hd : g.det ≠ 0) (z : DM) (F : M4) (dF : DM) :
    Q s ds g z ((0, 0), (F, dF)) = defect g z F dF := by
  have hz : dFeed s ds g z 0 0 = 0 := by
    funext i
    simp [dFeed, feed_zero]
  have hc : contracted g z = contractGamma g (gamma g z) := by
    rw [contracted, gau_inv, gaugePrincipal_mulVec hs hd, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  simp only [Q_apply, Qfun, hz, zero_add, ricExpr, symGrad_linear.map_zero, feed_zero,
    sub_zero, zero_sub, Matrix.neg_mulVec, Matrix.smul_mulVec,
    (gaugePrincipal_linear g).map_smul, defect, gau_inv, hc]
  module

section
variable [Reduction]

lemma constraint_box (h : Regular B p) (hg : Regular G p)
    {F : X → M4} (he : reduced B G =ᶠ[𝓝 p] F) :
    wavePrincipal (G p)⁻¹ (constraint B G) p =
      Q (settings B p) (grad (settings B) p) (G p) (grad G p)
        ((constraint B G p, grad (constraint B G) p), (0, 0)) + defectOf G F p := by
  rw [constraint, box_CΛ (-3) ((settings_smooth h).of_le (by decide)) (hg.of_le (by decide)),
      ← reduced, grad_congr he, he.self_of_nhds,
      defectOf, ← Q_stress (settings B p) (grad (settings B) p) hg.isSymm hg.det_ne, ← map_add]
  simp

lemma defect_stress (h : ∀ᶠ x in 𝓝 p, Regular B x) :
    defectOf B (stress B) p = 0 := by
  have hb := h.self_of_nhds
  have e := constraint_box hb hb (h.mono fun _ h => reduced_self h)
  rw [constraint_self, grad_const] at e
  rw [wavePrincipal_const, show (((0 : X), 0), (0, 0)) = (0 : SourceVars) from rfl,
    map_zero, zero_add] at e
  exact e.symm

end

/-! ## Transported stress -/

open Matrix

def dyad : X →L[ℝ] M4 →L[ℝ] DM :=
  lin₂ (fun v F i => v i • F)
    (by
      intro v t w F
      funext i
      rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, add_smul,
          mul_smul])
    (by
      intro v F t G
      funext i
      rw [smul_add, Pi.add_apply, smul_comm (v i) t, Pi.smul_apply])

private lemma gau_dyad (g : M4) (v : X) {F : M4} (h : F.IsSymm) :
    gau g (dyad v F) = v ᵥ* (g * F) - ((g * F).trace / 2) • v := by
  funext i
  change ∑ a, ∑ b, g a b * (v a * F b i - v i * F a b / 2) = _
  simp only [Pi.sub_apply, vecMul, dotProduct, mul_apply, Pi.smul_apply, smul_eq_mul, trace,
    diag_apply, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h.apply a b]
  ring

def grain (G : M4) (e : X) : M4 :=
  vecMulVec (G *ᵥ e) (G *ᵥ e) - ((e ⬝ᵥ G *ᵥ e) / 2) • G

lemma grain_symm {G : M4} (hs : G.IsSymm) (e : X) : (grain G e).IsSymm :=
  IsSymm.sub (by rw [Matrix.IsSymm, transpose_vecMulVec]) (hs.smul _)

lemma gau_grain {G : M4} (hs : G.IsSymm) (hd : G.det ≠ 0) (e v : X) :
    gau G⁻¹ (dyad v (grain G e)) = (e ⬝ᵥ v) • (G *ᵥ e) := by
  have hi := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  have ht : trace (1 : M4) = 4 := by simp [trace_one]
  rw [gau_dyad _ _ (grain_symm hs e), grain, mul_sub, mul_vecMulVec, mulVec_mulVec,
    mul_smul_comm, hi, one_mulVec, vecMul_sub, vecMul_vecMulVec, vecMul_smul, vecMul_one,
    trace_sub, trace_vecMulVec, trace_smul, ht, smul_eq_mul, dotProduct_comm v]
  module

lemma smooth_grain : ContDiff ℝ ∞ (fun q : M4 × X => grain q.1 q.2) := by
  have hv : ContDiff ℝ ∞ (fun q : M4 × X => q.1 *ᵥ q.2) :=
    contDiff_fst.matrix_mulVec contDiff_snd
  apply ContDiff.sub _ (((contDiff_snd.dotProduct hv).div_const _).smul contDiff_fst)
  exact contDiff_matrix.mpr fun i j => (contDiff_pi.mp hv i).mul (contDiff_pi.mp hv j)

private lemma defectOf_add (G : X → M4) {F F' : X → M4}
    (hf : DifferentiableAt ℝ F p) (hf' : DifferentiableAt ℝ F' p) :
    defectOf G (fun y => F y + F' y) p = defectOf G F p + defectOf G F' p := by
  simp only [defectOf, defect, grad_add hf hf', map_add, add_mulVec]
  abel

private lemma defectOf_sum (G : X → M4) {F : I → X → M4}
    (hf : ∀ i, DifferentiableAt ℝ (F i) p) (s : Finset I) :
    defectOf G (fun y => ∑ i ∈ s, F i y) p = ∑ i ∈ s, defectOf G (F i) p := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, defectOf, grad_const, defect_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, defectOf_add G (hf i)
      (DifferentiableAt.fun_sum (fun j _ => hf j)), ih]

private lemma defectOf_smul (G : X → M4) {F : X → M4} {m : X → ℝ}
    (hf : DifferentiableAt ℝ F p) (hm : DifferentiableAt ℝ m p) :
    defectOf G (fun y => m y • F y) p =
      m p • defectOf G F p + gau (G p)⁻¹ (dyad (grad m p) (F p)) := by
  simp only [defectOf, defect, grad_smul hm hf, map_add, map_smul, smul_mulVec, smul_sub]
  rw [add_sub_right_comm]
  rfl

private lemma defectOf_const_smul (G F : X → M4) (c : ℝ) :
    defectOf G (fun y => c • F y) p = c • defectOf G F p := by
  simp only [defectOf, defect, grad_const_smul, map_smul, smul_mulVec, smul_sub]

def dGrain (G : M4) (dG : DM) (e : X) (de : I → X) : DM :=
  fun i => fderiv ℝ (fun y : M4 × X => grain y.1 y.2) (G, e) (dG i, de i)

def grainCost (G : M4) (dG : DM) (e : X) (de : I → X) : X :=
  defect G dG (grain G e) (dGrain G dG e de)

private lemma defectOf_grain (hg : Regular G p) {e : X → X}
    (he : DifferentiableAt ℝ e p) {l : X → ℝ} (hl : DifferentiableAt ℝ l p) :
    defectOf G (fun y => l y • grain (G y) (e y)) p =
      l p • grainCost (G p) (grad G p) (e p) (grad e p) +
      (e p ⬝ᵥ grad l p) • ((G p) *ᵥ e p) := by
  have h := hg.contDiffAt.differentiableAt (by simp)
  have hf := (smooth_grain.differentiable (by simp)) (G p, e p)
  have hc : grad (fun y => grain (G y) (e y)) p = dGrain (G p) (grad G p) (e p) (grad e p) := by
    funext i
    refine (pd_comp (f := fun y => (G y, e y)) hf (h.prodMk he)).trans ?_
    rw [pd_prodMk h he]
    rfl
  have hd : DifferentiableAt ℝ (fun y => grain (G y) (e y)) p :=
    DifferentiableAt.comp (f := fun y => (G y, e y)) p hf (h.prodMk he)
  rw [defectOf_smul G hd hl, defectOf, hc, grainCost,
    gau_grain hg.isSymm hg.det_ne]

/-- Defect from a change of metric. -/
def drift (B G : M4) (dB dG : DM) (S : M4) (dS : DM) : X :=
  gau (G⁻¹ - B⁻¹) dS - S *ᵥ (contracted G dG - contracted B dB)

def coreNet (B G : M4) (dB dG : DM) (S : M4) (dS : DM) (κ : ℝ) (dκ : X) : X :=
  κ • drift B G dB dG S dS + gau G⁻¹ (dyad dκ S)

private lemma drift_eq {S : X → M4} (h : defectOf B S p = 0) :
    defectOf G S p =
      drift (B p) (G p) (grad B p) (grad G p) (S p) (grad S p) := by
  rw [defectOf, defect, sub_eq_zero] at h
  rw [defectOf, defect, drift, map_sub, _root_.sub_apply, mulVec_sub, h]
  abel

/-- Target stress with a transported part. -/
def withDust (b : ℝ) (G S : M4) (κ : ℝ) (e : I → X) (l : X) : M4 :=
  κ • S + b • ∑ i, l i • grain G (e i)

/-- Debt for the transport typical equation. Together with transport
terms, exactly gives the defect for `withDust`. -/
def net (b : ℝ) (B G : M4) (dB dG : DM) (S : M4) (dS : DM) (κ : ℝ) (dκ : X)
    (e : I → X) (de : I → I → X) (l : X) : X :=
  coreNet B G dB dG S dS κ dκ + b • ∑ i, l i • grainCost G dG (e i) (de i)

lemma withDust_symm {G S : M4} (hg : G.IsSymm) (hs : S.IsSymm)
    (b κ : ℝ) (e : I → X) (l : X) :
    (withDust b G S κ e l).IsSymm := by
  refine (hs.smul _).add (IsSymm.smul ?_ _)
  rw [Matrix.IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun i _ => (grain_symm hg (e i)).smul _

lemma withDust_zero (b : ℝ) (G S : M4) (κ : ℝ) (e : I → X) :
    withDust b G S κ e 0 = κ • S := by
  simp [withDust]

lemma net_dry (b : ℝ) (B G : M4) (dB dG : DM) (S : M4) (dS : DM) (κ : ℝ) (dκ : X)
    (e : I → X) (de : I → I → X) :
    net b B G dB dG S dS κ dκ e de 0 = coreNet B G dB dG S dS κ dκ := by
  simp [net]

lemma coreNet_zero (B G : M4) (dB dG : DM) (S : M4) (dS : DM)
    (κ : ℝ) (dκ : X)
    (hz : (S = 0 ∧ dS = 0) ∨ (κ = 0 ∧ dκ = 0) ∨ (dκ = 0 ∧ B = G ∧ dB = dG)) :
    coreNet B G dB dG S dS κ dκ = 0 := by
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [coreNet, drift]

lemma defect_dust (b : ℝ) (hg : Regular G p) {S : X → M4} {κ : X → ℝ}
    {e : I → X → X} {l : I → X → ℝ}
    (h : defectOf B S p = 0)
    (hS : DifferentiableAt ℝ S p) (hk : DifferentiableAt ℝ κ p)
    (he : ∀ i, DifferentiableAt ℝ (e i) p) (hl : ∀ i, DifferentiableAt ℝ (l i) p) :
    defectOf G (fun y => withDust b (G y) (S y) (κ y) (fun i => e i y) (fun i => l i y)) p =
      net b (B p) (G p) (grad B p) (grad G p) (S p) (grad S p) (κ p) (grad κ p)
        (fun i => e i p) (fun i => grad (e i) p) (fun i => l i p) +
      b • ((G p) *ᵥ ∑ i, (e i p ⬝ᵥ grad (l i) p) • e i p) := by
  have hi (i) : DifferentiableAt ℝ (fun y => l i y • grain (G y) (e i y)) p :=
    (hl i).smul (DifferentiableAt.comp (f := fun y => (G y, e i y)) p
      (smooth_grain.differentiable (by simp) _)
      ((hg.contDiffAt.differentiableAt (by simp)).prodMk (he i)))
  simp only [withDust]
  rw [defectOf_add, defectOf_smul G hS hk, drift_eq h,
      defectOf_const_smul, defectOf_sum G hi]
  · have eq (i) := defectOf_grain hg (he i) (hl i)
    simp only [eq, Finset.sum_add_distrib, smul_add, mulVec_sum, mulVec_smul, net, coreNet]
    abel
  · exact hk.smul hS
  · exact (DifferentiableAt.fun_sum fun i _ => hi i).const_smul b

end

/-!
## First-order form of the wave equation, with a coframe

The wave block per component. This is a symmetric system arising
from energy with multiplier `Y`. It evolves four components
representing a one-form, intended to become the differential
(up to a constant). We allow an arbitrary coframe for representing
that one-form, and arbitrary coordinates for posing the system.
-/
namespace Energy

open Matrix

/-- The pointwise operator for the wave block.
`g` is an inverse metric. Insert a test covector `v`, then
an array of derivatives (`d`, derivative slot first).
`s` is a scalar normalization. -/
def op (s : ℝ) (g : M4) (Y : X) : X →L[ℝ] M4 →L[ℝ] ℝ :=
  lin₂ (fun v d => s *
    (Y ⬝ᵥ ((d - dᵀ) *ᵥ (g *ᵥ v)) - (Y ⬝ᵥ v) * trace₂ (F := ℝ) g d))
    (by
      intro v t w d
      simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring)
    (by
      intro v d t d'
      have h : trace₂ (F := ℝ) g (d + t • d') =
          trace₂ (F := ℝ) g d + t • trace₂ (F := ℝ) g d' := by
        erw [← map_smul, ← map_add]; rfl
      rw [transpose_add, transpose_smul, add_sub_add_comm, ← smul_sub, add_mulVec,
          smul_mulVec, dotProduct_add, dotProduct_smul, h]
      simp only [smul_eq_mul]
      ring)

lemma op_apply (s : ℝ) (g : M4) (Y v : X) (d : M4) :
    op s g Y v d = s * (Y ⬝ᵥ ((d - dᵀ) *ᵥ (g *ᵥ v)) - (Y ⬝ᵥ v) * trace₂ (F := ℝ) g d) := rfl

def symbol (s : ℝ) (g : M4) (Y ξ : X) : X →L[ℝ] X →L[ℝ] ℝ :=
  lin₂ (fun v w => op s g Y v (vecMulVec ξ w))
    (by
      intro v t v' w
      rw [map_add, map_smul]; rfl)
    (by
      intro v w t w'
      rw [vecMulVec_add, vecMulVec_smul, map_add, map_smul])

lemma op_tensor (s : ℝ) (g : M4) (Y v ξ w : X) :
    op s g Y v (vecMulVec ξ w) = symbol s g Y ξ v w := rfl

lemma symbol_apply (s : ℝ) (g : M4) (Y ξ v w : X) :
    symbol s g Y ξ v w = s *
      ((Y ⬝ᵥ ξ) * (w ⬝ᵥ g *ᵥ v) -
        (Y ⬝ᵥ w) * (ξ ⬝ᵥ g *ᵥ v) - (Y ⬝ᵥ v) * (ξ ⬝ᵥ g *ᵥ w)) := by
  have e : trace₂ (F := ℝ) g (vecMulVec ξ w) = ξ ⬝ᵥ g *ᵥ w := by
    change ∑ i, ∑ j, g i j * (ξ i * w j) = _
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← op_tensor, op_apply, transpose_vecMulVec, sub_mulVec, dotProduct_sub,
    dotProduct_mulVec Y, vecMul_vecMulVec, dotProduct_mulVec Y, vecMul_vecMulVec,
    smul_dotProduct, smul_dotProduct, e]
  rfl

variable {s : ℝ} {g : M4} {Y : X}

lemma swap (hg : g.IsSymm) (v w : X) :
    w ⬝ᵥ g *ᵥ v = v ⬝ᵥ g *ᵥ w := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hg.eq]

lemma symbol_swap (hg : g.IsSymm) (ξ v w : X) :
    symbol s g Y ξ v w = symbol s g Y ξ w v := by
  rw [symbol_apply, symbol_apply, swap hg v w]
  ring

lemma symbol_add (s : ℝ) (g : M4) (Y ξ κ v w : X) :
    symbol s g Y (ξ + κ) v w = symbol s g Y ξ v w + symbol s g Y κ v w := by
  simp only [← op_tensor, add_vecMulVec, map_add]

lemma symbol_smul (s : ℝ) (g : M4) (Y : X) (a : ℝ) (ξ v w : X) :
    symbol s g Y (a • ξ) v w = a * symbol s g Y ξ v w := by
  rw [← op_tensor, smul_vecMulVec, map_smul]
  rfl

/-- Read off wave and curl identities from a first-order system with
positive time symbol. In particular the multiplier cannot be null. -/
lemma decode {ξ : X} {D : X →L[ℝ] X} {T : M4} {J : ℝ} (hs : s ≠ 0)
    (hpos : ∀ z : X, z ≠ 0 → 0 < symbol s g Y ξ (D z) (D z))
    (h : ∀ z : X, op s g Y (D z) T = -s * (Y ⬝ᵥ D z) * J) :
    trace₂ (F := ℝ) g T = J ∧ (∀ v : X, Y ⬝ᵥ ((T - Tᵀ) *ᵥ v) = 0) := by
  have hr : Function.Surjective (fun z => g *ᵥ D z) := by
    apply LinearMap.surjective_of_injective (f := g.mulVecLin.comp D.toLinearMap)
    refine (injective_iff_map_eq_zero _).mpr fun z (hz : g *ᵥ D z = 0) => ?_
    by_contra hn
    simpa [symbol_apply, hz] using hpos z hn
  have eq (z : X) :
      Y ⬝ᵥ ((T - Tᵀ) *ᵥ (g *ᵥ D z)) = (Y ⬝ᵥ D z) * (trace₂ (F := ℝ) g T - J) := by
    apply mul_left_cancel₀ hs
    have hz := h z
    rw [op_apply] at hz
    linear_combination hz
  obtain ⟨z, hz⟩ := hr Y
  change g *ᵥ D z = Y at hz
  have hn : z ≠ 0 := by
    rintro rfl
    have hY : Y = 0 := hz.symm.trans (by simp)
    obtain ⟨w, hw⟩ := exists_ne (0 : X)
    simpa [symbol_apply, hY] using hpos w hw
  have hne : Y ⬝ᵥ D z ≠ 0 := by
    intro he
    have hp := hpos z hn
    rw [symbol_apply, hz, dotProduct_comm (D z) Y, he] at hp
    simp at hp
  have e : trace₂ (F := ℝ) g T = J := by
    rw [← sub_eq_zero]
    apply mul_left_cancel₀ hne
    rw [← eq z, hz, sub_mulVec, dotProduct_sub, mulVec_transpose,
      dotProduct_mulVec, dotProduct_comm, sub_self, mul_zero]
  refine ⟨e, fun v => ?_⟩
  obtain ⟨w, rfl⟩ := hr v
  rw [eq, e, sub_self, mul_zero]

def unit (i : I) : X := Pi.single i 1

lemma expand (v : X) : ∑ i, v i • unit i = v := by
  ext j
  simp [unit, Pi.single_apply]

/-- Principal matrix for wave block. -/
def block (s : ℝ) (g : M4) (Y : X) (D : X →L[ℝ] X) (ξ : X) : M4 :=
  .of fun i j => symbol s g Y ξ (D (unit i)) (D (unit j))

/-- Source for wave block. `T` is from differentiating the coframe,
`J` the RHS in the second-order equation (normalized). -/
def source (s : ℝ) (g : M4) (Y : X) (D : X →L[ℝ] X) (T : M4) (J : ℝ) : X :=
  fun i => -s * (Y ⬝ᵥ D (unit i)) * J - op s g Y (D (unit i)) T

lemma block_symm (hg : g.IsSymm) (D : X →L[ℝ] X) (ξ : X) : (block s g Y D ξ).IsSymm := by
  ext
  exact symbol_swap hg ..

/-- Linear functionals in coordinates. -/
lemma unit_dot (L : X →L[ℝ] ℝ) (v : X) :
    v ⬝ᵥ (fun i => L (unit i)) = L v := by
  conv_rhs => rw [← expand v]
  rw [map_sum]
  simp only [map_smul]
  rfl

lemma block_dot (s : ℝ) (g : M4) (Y : X) (D : X →L[ℝ] X) (ξ v w : X) :
    v ⬝ᵥ block s g Y D ξ *ᵥ w = symbol s g Y ξ (D v) (D w) := by
  have he : block s g Y D ξ *ᵥ w = (fun i => symbol s g Y ξ (D (unit i)) (D w)) := by
    funext i
    rw [mulVec, dotProduct_comm]
    exact unit_dot ((symbol s g Y ξ (D (unit i))).comp D) w
  rw [he]
  exact unit_dot (((symbol s g Y ξ).flip (D w)).comp D) v

lemma source_dot (s : ℝ) (g : M4) (Y : X) (D : X →L[ℝ] X) (T : M4) (J : ℝ) (v : X) :
    v ⬝ᵥ source s g Y D T J = -s * (Y ⬝ᵥ D v) * J - op s g Y (D v) T := by
  refine unit_dot (lin (fun v => -s * (Y ⬝ᵥ D v) * J - op s g Y (D v) T) ?_) v
  intro x t y
  simp only [map_add, map_smul, dotProduct_add, dotProduct_smul, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

lemma source_zero (s : ℝ) (g : M4) (Y : X) (D : X →L[ℝ] X) :
    source s g Y D 0 0 = 0 := by
  funext i; simp [source]

def jac (f : X → X) (x : X) : M4 := .of (grad f x)

/-- Coefficient covector for derivative in the i-th coordinate,
pulled back by `ψ`. -/
def row (ψ : X → X) (x : X) (i : I) : X :=
  grad (fun y => ψ y i) x

/-- Derivative from the coframe only. -/
def connection (D : X → X →L[ℝ] X) (x z : X) : M4 :=
  jac (fun y => D y z) x

lemma connection_zero (D : X → X →L[ℝ] X) (x : X) :
    connection D x 0 = 0 := by
  rw [connection, jac]
  simp only [map_zero, grad_const]
  rfl

variable {D : X → X →L[ℝ] X} {ψ : X → X} {x : X}

lemma pd_change {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} (hf : DifferentiableAt ℝ f (ψ x)) (hc : DifferentiableAt ℝ ψ x) (a : I) :
    pd a (f ∘ ψ) x = ∑ i, row ψ x i a • pd i f (ψ x) := by
  rw [pd_comp hf hc, ← expand (pd a ψ x), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, row, grad, pd_apply hc]
  rfl

lemma grad_change_dot {f : X → ℝ} (hf : DifferentiableAt ℝ f (ψ x))
    (hc : DifferentiableAt ℝ ψ x) (v : X) :
    v ⬝ᵥ grad (f ∘ ψ) x = ∑ i, (v ⬝ᵥ row ψ x i) * pd i f (ψ x) := by
  simp only [dotProduct, grad, pd_change hf hc, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

def represented (D : X → X →L[ℝ] X) (ψ z : X → X) : X → X :=
  fun x => D x (z (ψ x))

variable {z : X → X}

lemma jac_change (hc : DifferentiableAt ℝ ψ x)
    (hD : DifferentiableAt ℝ D x) (hz : DifferentiableAt ℝ z (ψ x)) :
    jac (represented D ψ z) x = connection D x (z (ψ x)) +
      ∑ i, vecMulVec (row ψ x i) (D x (pd i z (ψ x))) := by
  ext a b
  rw [Matrix.add_apply, Matrix.sum_apply]
  change pd a (fun y => D y ((z ∘ ψ) y)) x b = pd a (fun y => D y (z (ψ x))) x b + _
  rw [pd_clm_apply hD (hz.comp x hc),
      pd_clm_apply hD (differentiableAt_const (z (ψ x)))]
  simp only [pd_const, Pi.zero_apply, map_zero, add_zero, pd_change hz hc, map_sum, map_smul,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  rfl

def CurlAlong (Y : X) (θ : X → X) (x : X) : Prop :=
  ∀ v : X, Y ⬝ᵥ ((jac θ x - (jac θ x)ᵀ) *ᵥ v) = 0

lemma recover {J : ℝ} (hc : DifferentiableAt ℝ ψ x)
    (hD : DifferentiableAt ℝ D x) (hz : DifferentiableAt ℝ z (ψ x)) (hs : s ≠ 0)
    (hpos : ∀ v : X, v ≠ 0 → 0 < v ⬝ᵥ block s g Y (D x) (row ψ x 0) *ᵥ v)
    (h : ∑ i, block s g Y (D x) (row ψ x i) *ᵥ pd i z (ψ x) =
      source s g Y (D x) (connection D x (z (ψ x))) J) :
    trace₂ (F := ℝ) g (grad (represented D ψ z) x) = J ∧
      CurlAlong Y (represented D ψ z) x := by
  simp only [block_dot] at hpos
  refine decode (T := jac (represented D ψ z) x) hs hpos (fun v => ?_)
  have hv := congrArg (v ⬝ᵥ ·) h
  simp only [dotProduct_sum, block_dot, source_dot] at hv
  rw [jac_change hc hD hz, map_add, map_sum]
  simp only [op_tensor]
  rw [hv, add_sub_cancel]

/-! ## The remaining constraint is transported -/

variable {θ : X → X} {δ : ℝ} {P : X → ℝ}

lemma CurlAlong.component (h : CurlAlong Y θ x) (i : I) :
    Y ⬝ᵥ (fun j => pd j θ x i) = Y ⬝ᵥ pd i θ x := by
  have e := h (Pi.single i 1)
  rw [sub_mulVec, dotProduct_sub, sub_eq_zero, mulVec_single_one, mulVec_single_one] at e
  exact e

lemma CurlAlong.error_component (h : CurlAlong Y θ x) (hθ : DifferentiableAt ℝ θ x)
    (hp : ContDiffAt ℝ 2 P x) (i : I) :
    let f := δ • θ - grad P
    Y ⬝ᵥ (fun j => pd j f x i) = Y ⬝ᵥ pd i f x := by
  intro f
  have hc := (hp.grad (k := 1) le_rfl).differentiableAt one_ne_zero
  have d (j) : pd j f x = δ • pd j θ x - pd j (grad P) x := by
    dsimp only [f]
    rw [pd_sub, pd_const_smul]
    · exact hθ.const_smul δ
    · exact hc
  have e : (fun j => pd j f x i) = δ • (fun j => pd j θ x i) - pd i (grad P) x := by
    funext j
    have he := PDE.Ein.grad2_swap hp j i
    rw [d j]
    simp only [Pi.sub_apply, Pi.smul_apply]
    exact congrArg (_ - ·) he
  rw [e, d i, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, h.component]

/-- Transport of the error one-form. -/
lemma error_transport {t : X → X} (h : CurlAlong (t x) θ x)
    (hθ : DifferentiableAt ℝ θ x) (hp : ContDiffAt ℝ 2 P x) (ht : DifferentiableAt ℝ t x)
    (he : ∀ᶠ y in 𝓝 x, t y ⬝ᵥ grad P y = δ * (t y ⬝ᵥ θ y)) (i : I) :
    let f := δ • θ - grad P
    t x ⬝ᵥ grad (fun y => f y i) x = -(pd i t x ⬝ᵥ f x) := by
  intro f
  have hc : DifferentiableAt ℝ f x :=
    (hθ.const_smul δ).sub ((hp.grad (k := 1) le_rfl).differentiableAt one_ne_zero)
  have hz : (fun y => t y ⬝ᵥ f y) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [he] with y hy
    change t y ⬝ᵥ (δ • θ y - grad P y) = 0
    rw [dotProduct_sub, dotProduct_smul, hy, smul_eq_mul, sub_self]
  have e : grad (fun y => f y i) x = (fun j => pd j f x i) := funext fun _ => pd_apply hc i
  rw [e]
  refine (h.error_component hθ hp i).trans ?_
  rw [eq_neg_iff_add_eq_zero, add_comm, ← pd_dotProduct ht hc]
  rw [← grad, grad_congr hz, grad_const]
  rfl

lemma wave_of_constraint (hp : ContDiffAt ℝ 2 P x) (he : grad P =ᶠ[𝓝 x] δ • θ)
    {J : ℝ} (h : trace₂ (F := ℝ) g (grad θ x) = J) :
    wavePrincipal g P x = δ * J := by
  have hw : wavePrincipal g P x = trace₂ (F := ℝ) g (grad (grad P) x) :=
    PDE.Ein.wave_eq hp g
  have hc : grad (grad P) x = δ • grad θ x :=
    (grad_congr he).trans (grad_const_smul ..)
  rw [hw, hc, map_smul, h, smul_eq_mul]

end Energy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase
