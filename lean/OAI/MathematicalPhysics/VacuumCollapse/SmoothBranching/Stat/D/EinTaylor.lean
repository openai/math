module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Quad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Einstein remainder on jets

Smooth quotients of Einstein remainder by the fourth or second power
of an auxiliary scale, for V.D10.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.EinTaylor

set_option autoImplicit false

public section
noncomputable section

open MeasureTheory Filter Set EAlg
open scoped Topology ContDiff FastInstances FastInstances.Normed

local notation "G" => Ten ℝ
local notation "J" => Jets ℝ

@[expose] def rem₂ (g h : J) : G :=
  einMap (g + h) - einMap g - fderiv ℝ einMap g h

@[expose] def rem₄ (g h : J) : G :=
  rem₂ g h - act₂ (quad g) h h - act₃ (cubic g) h h h

local notation "X" => (J × J × ℝ)

private def line (x : X) (s : ℝ) : J := x.1 + s • x.2.2 • x.2.1

private def L (x : X) (s : ℝ) : G :=
  contract (einLin (line x s)) x.2.1

private def Q (x : X) (s : ℝ) : G :=
  contract (contract (quad (line x s)) x.2.1) x.2.1

private def C (x : X) (s : ℝ) : G :=
  contract (contract (contract (cubic (line x s)) x.2.1) x.2.1) x.2.1

private def D (x : X) (s : ℝ) : G :=
  contract (contract (contract (fderiv ℝ cubic (line x s) x.2.1) x.2.1) x.2.1) x.2.1

private def e₂ (x : X) (s : ℝ) : G := ((1 - s) * 2) • Q x s
private def e₄ (x : X) (s : ℝ) : G := (1 - s) ^ 3 • D x s

def tail₂ (x : X) : G := ∫ s in Icc 0 1, e₂ x s

def tail₄ (x : X) : G := ∫ s in Icc 0 1, e₄ x s

variable {x : X} {s : ℝ} {g : J}

private theorem cd_line : ContDiff ℝ ∞ (fun p : X × ℝ => line p.1 p.2) :=
  contDiff_fst.fst.add (contDiff_snd.smul (contDiff_fst.snd.snd.smul contDiff_fst.snd.fst))

private theorem cd_e₂ (h : (line x s).Regular) :
    ContDiffAt ℝ ∞ (fun p : X × ℝ => e₂ p.1 p.2) (x, s) :=
  ((contDiffAt_const.sub contDiffAt_snd).mul contDiffAt_const).smul
    (contDiffAt_contract (contDiffAt_contract
      (((quad_cd h).of_le le_top).comp (x, s) cd_line.contDiffAt)
      contDiffAt_fst.snd.fst) contDiffAt_fst.snd.fst)

private theorem cd_e₄ (h : (line x s).Regular) :
    ContDiffAt ℝ ∞ (fun p : X × ℝ => e₄ p.1 p.2) (x, s) :=
  ((contDiffAt_const.sub contDiffAt_snd).pow _).smul
    (contDiffAt_contract (contDiffAt_contract (contDiffAt_contract
      ((((cubic_cd h).fderiv_right le_top).comp (x, s) cd_line.contDiffAt).clm_apply
        contDiffAt_fst.snd.fst)
      contDiffAt_fst.snd.fst) contDiffAt_fst.snd.fst) contDiffAt_fst.snd.fst)

private def Ok (x : X) : Prop := ∀ s ∈ Icc (0 : ℝ) 1, (line x s).Regular

private theorem ok (h : g.Regular) : Ok (g, 0, 0) :=
  fun _ _ => by simpa only [line, smul_zero, add_zero] using h

private theorem Ok.eventually (h : Ok x) : ∀ᶠ y in 𝓝 x, Ok y :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun _ hs =>
    cd_line.continuous.continuousAt.eventually (h _ hs).eventually

theorem cd_tail₂ (h : g.Regular) : ContDiffAt ℝ ∞ tail₂ (g, 0, 0) :=
  contDiffAt_setIntegral_compact isCompact_Icc (fun _ hs => cd_e₂ (ok h _ hs)) (by decide)

theorem cd_tail₄ (h : g.Regular) : ContDiffAt ℝ ∞ tail₄ (g, 0, 0) :=
  contDiffAt_setIntegral_compact isCompact_Icc (fun _ hs => cd_e₄ (ok h _ hs)) (by decide)

theorem tail₂_zero (g : J) (t : ℝ) : tail₂ (g, 0, t) = 0 := by
  simp only [tail₂, e₂, Q, contract_zero, smul_zero, integral_zero]

private theorem hd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : J → F} (hf : ContDiffAt ℝ ω f (line x s)) :
    HasDerivAt (fun t => f (line x t))
      (x.2.2 • fderiv ℝ f (line x s) x.2.1) s := by
  have hl : HasDerivAt (line x) (x.2.2 • x.2.1) s := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' s).smul_const (x.2.2 • x.2.1)).const_add x.1
  rw [← map_smul]
  exact (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s hl

private theorem dContract {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (u : J)
    {f : ℝ → JetIx → F} {f' : JetIx → F}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t => contract (f t) u) (contract f' u) s :=
  (contractL (E := F) u).hasFDerivAt.comp_hasDerivAt s hf

private def p₂ (x : X) (s : ℝ) : G :=
  einMap (line x s) + ((1 - s) * x.2.2) • L x s

private theorem d₂ (h : (line x s).Regular) :
    HasDerivAt (p₂ x) (x.2.2 ^ 2 • e₂ x s) s := by
  have hl := dContract x.2.1 (hd (einLin_cd h))
  have d := (hd (einMap_cd h)).add ((((hasDerivAt_id' s).const_sub 1).mul_const x.2.2).smul hl)
  rw [fderiv_einMap h, fderiv_einLin h, smul_contract, smul_contract] at d
  apply d.congr_deriv
  unfold e₂ Q
  module

private def p₄ (x : X) (s : ℝ) : G :=
  p₂ x s + ((1 - s) * x.2.2) ^ 2 • Q x s + ((1 - s) * x.2.2) ^ 3 • C x s

private theorem d₄ (h : (line x s).Regular) :
    HasDerivAt (p₄ x) (x.2.2 ^ 4 • e₄ x s) s := by
  have hq := dContract x.2.1 (dContract x.2.1 (hd (quad_cd h)))
  rw [fderiv_quad h] at hq
  have hc := dContract x.2.1 (dContract x.2.1 (dContract x.2.1 (hd (cubic_cd h))))
  simp only [smul_contract] at hq hc
  change HasDerivAt (Q x) (x.2.2 • (3 : ℝ) • C x s) s at hq
  change HasDerivAt (C x) (x.2.2 • D x s) s at hc
  have hw := ((hasDerivAt_id' s).const_sub 1).mul_const x.2.2
  have d := ((d₂ h).add ((hw.fun_pow 2).smul hq)).add ((hw.fun_pow 3).smul hc)
  apply d.congr_deriv
  unfold e₂ e₄
  module

private theorem integrate {p : ℝ → G} {t : ℝ} {e : X → ℝ → G}
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun z : X × ℝ => e z.1 z.2) (x, s))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt p (t • e x s) s) :
    t • ∫ s in Icc (0 : ℝ) 1, e x s = p 1 - p 0 := by
  rw [← integral_smul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rwa [uIcc_of_le zero_le_one]
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro s hs
    exact ((continuousAt_const (y := t)).smul ((hc s hs).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt

private theorem diff₂ (h : Ok x) :
    p₂ x 1 - p₂ x 0 = rem₂ x.1 (x.2.2 • x.2.1) := by
  have hr := h 0 (left_mem_Icc.mpr zero_le_one)
  simp only [line, zero_smul, add_zero] at hr
  simp only [p₂, line, L, sub_self, sub_zero, zero_mul, one_mul, one_smul, zero_smul, add_zero,
    rem₂, contract_smul, fderiv_einMap hr, sub_add_eq_sub_sub]

theorem eventually_tail₂ (h : g.Regular) :
    ∀ᶠ y in 𝓝 ((g, 0, 0) : X), rem₂ y.1 (y.2.2 • y.2.1) = y.2.2 ^ 2 • tail₂ y :=
  (ok h).eventually.mono fun _ hy =>
    ((integrate (fun _ hs => cd_e₂ (hy _ hs)) (fun _ hs => d₂ (hy _ hs))).trans (diff₂ hy)).symm

private theorem diff₄ (h : Ok x) :
    p₄ x 1 - p₄ x 0 = rem₄ x.1 (x.2.2 • x.2.1) := by
  rw [rem₄, ←diff₂ h, act₂_smul_left, act₂_smul_right, act₃_smul_left,
    act₃_smul_mid, act₃_smul_right]
  simp only [p₄, sub_self, sub_zero, zero_mul, one_mul, pow_succ, pow_zero, mul_zero,
    zero_smul, add_zero, mul_smul, act₃_contract, act₂_contract, act₁_real, Q, C, line, zero_smul,
    sub_add_eq_sub_sub]

theorem eventually_tail₄ (h : g.Regular) :
    ∀ᶠ y in 𝓝 ((g, 0, 0) : X), rem₄ y.1 (y.2.2 • y.2.1) = y.2.2 ^ 4 • tail₄ y :=
  (ok h).eventually.mono fun _ hy =>
    ((integrate (fun _ hs => cd_e₄ (hy _ hs)) (fun _ hs => d₄ (hy _ hs))).trans (diff₄ hy)).symm

/-! ## Removing the rough Hessian and fixing the linearized rough gradient -/

open Render Render.Gravity Matrix

/--
Residual after the cubic moderate term, the Hessian with fully corrected coefficient,
and the rough wave-gradient with coefficient frozen on the zeroth trial.
`g` background; `a` zeroth trial; `h` main wave + moderate low;
`u` leak jet plus value part of rough high; `v` gradient part of rough high.
All jets at comparison frequency.
-/
@[expose] def residual (g a h u v : J) : G :=
  rem₄ g h + rem₂ (g + h) (u + v) +
    (fderiv ℝ einMap (g + h) - fderiv ℝ einMap g) u +
    (fderiv ℝ einMap (g + h) - fderiv ℝ einMap (g + a)) v

private theorem residual_eq (g a h u v : J) :
    residual g a h u v =
      rem₂ g (h + (u + v)) - act₂ (quad g) h h - act₃ (cubic g) h h h -
        (fderiv ℝ einMap (g + a) v - fderiv ℝ einMap g v) := by
  simp only [residual, rem₄, rem₂, map_add, _root_.sub_apply, add_assoc]
  abel

private theorem der_scale (hg : g.Regular) (u : J) (r : ℝ) :
    fderiv ℝ einMap (g.scale r) (u.scale r) = r ^ 2 • fderiv ℝ einMap g u := by
  rw [fderiv_einMap (hg.scale _), fderiv_einMap hg, ← weight_einLin, ← act₁_real,
    act₁_weight, act₁_real]

variable {a : J}

theorem residual_scale (hg : g.Regular) (ha : (g + a).Regular) (h u v : J) (r : ℝ) :
    residual (g.scale r) (a.scale r) (h.scale r) (u.scale r) (v.scale r) =
      r ^ 2 • residual g a h u v := by
  simp only [residual_eq, rem₂, ← Jets.scale_add, einMap_scale, der_scale hg,
    der_scale ha, ← weight_quad, ← weight_cubic, (quad_graded _).act_weight,
    (cubic_graded _).act_weight, ← smul_sub]

@[expose] def val (w : J) : J := Jets.const (w.part .val)
@[expose] def grad (w : J) : J :=
  Jets.of fun
  | .grad i => w.part (.grad i)
  | _ => 0

theorem val_scale (w : J) (r : ℝ) : val (w.scale r) = (val w).scale r := by
  apply Jets.ext
  intro d
  rw [Jets.part_scale]
  cases d
  · rfl
  · exact (smul_zero _).symm
  · exact (smul_zero _).symm

theorem grad_scale (w : J) (r : ℝ) : grad (w.scale r) = (grad w).scale r := by
  apply Jets.ext
  intro d
  rw [Jets.part_scale]
  cases d
  · exact (smul_zero _).symm
  · rfl
  · exact (smul_zero _).symm

private theorem der_grad [API] (hg : g.Regular) (w : J) :
    fderiv ℝ einMap g (grad w) =
      -(∑ i, einB g.toWJ.1 i *ᵥ w.toWJ.1.2 i) := by
  rw [fderiv_einMap_ein hg, API.ein_expand (g := g.toWJ) hg]
  change prin _ 0 - _ - _ *ᵥ 0 = _
  rw [(prin_linear _).map_zero, mulVec_zero, sub_zero, zero_sub]
  rfl

private theorem remove (hg : g.Regular) (x y w : J)
    (h : x.toWJ.1 = y.toWJ.1) (k : x.toWJ.2 = y.toWJ.2 + w.toWJ.2) :
    rem₂ g x = rem₂ g y +
      (prin (g.toWJ.1.1 + x.toWJ.1.1) w.toWJ.2 - prin g.toWJ.1.1 w.toWJ.2) := by
  simp only [rem₂, fderiv_einMap_ein hg]
  rw [einMap, Jets.toWJ_add, ein_split (g := g.toWJ) hg x.toWJ,
    einMap, einMap, Jets.toWJ_add, ein_split (g := g.toWJ) hg y.toWJ]
  rw [h, k, (prin_linear _).map_add, (prin_linear _).map_add]
  abel

theorem rem₂_split [API] (hg : g.Regular) (ha : (g + a).Regular)
    (h z w : J) :
    rem₂ g (h + (z + w)) =
      act₂ (quad g) h h + act₃ (cubic g) h h h +
      (prin (g.toWJ.1.1 + (h + (z + w)).toWJ.1.1) w.toWJ.2 -
        prin g.toWJ.1.1 w.toWJ.2 +
        ∑ i, (einB g.toWJ.1 i - einB (g + a).toWJ.1 i) *ᵥ w.toWJ.1.2 i) +
      residual g a h (z + val w) (grad w) := by
  have e : (val w + grad w).toWJ = (w.toWJ.1, 0) := by
    change ((w.toWJ.1.1 + 0, 0 + w.toWJ.1.2), 0 + 0) = (w.toWJ.1, (0 : WJ.Hess G))
    rw [add_zero, zero_add, zero_add]
  rw [residual_eq, der_grad hg, der_grad ha,
    remove hg (h + (z + w)) (h + ((z + val w) + grad w)) w]
  · simp only [sub_mulVec, Finset.sum_sub_distrib]
    abel
  · rw [add_assoc z, Jets.toWJ_add, Jets.toWJ_add, Jets.toWJ_add, Jets.toWJ_add, e]
    rfl
  · rw [add_assoc z, Jets.toWJ_add, Jets.toWJ_add, Jets.toWJ_add, Jets.toWJ_add, e]
    simp only [Prod.snd_add, add_zero, add_assoc]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.EinTaylor
