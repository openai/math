module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.EinTaylor

/-!
# Algebra of the vacuum iteration

The exact defect splits into

* a polynomial piece (`bulk`): this includes the entire cap-equation component,
  because divergence has been lowered;
* a rough Einstein remainder (`tail`): the Hessian and the borderline gradient
  contribution of `w` have cancelled.

We use linear extensions in the definition of the polynomial piece so the
line-polynomial property on raw inputs is automatic. Thus also the polynomial
piece secant bounds will be automatic by interpolation. No regularity
assumptions will be needed *outside* the iteration budget.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Cyl Render Render.Gravity WJ Matrix
open scoped Matrix.Norms.Elementwise Render.ModuleShortcut
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

namespace Defect

open EinTaylor

/-- Extended bilinear lowered divergence. -/
def dust (h s : Tensor) : VField :=
  puncture fun z => dLower (dir z) (jPhys h z).toWJ.1 (jPhys s z).toWJ.1

def lift (g : Tensor) (v : VField) : VField :=
  fun z => (EAlg.mat (g z))⁻¹ *ᵥ v z

def bulk (d : Core) (P : Seed →ₗ[ℝ] Tensor) (y : Y) (x l v : Tensor) : Force :=
  let h := l + x
  (Gas.stressSeed d.1 + P (y.u + v, y.H) + lhs d x + quadOp d h h + cubicOp d h h h -
    lhs d v - impost d v,
   lift d.g (dust d.g (impost d x) + dust x d.stress +
     dust (pert x y) (y.c + impost d x) - dust v d.stress))

def scan (N : ℝ) (f : Tensor) (z : SmoothBranching.V 4) : Jets ℝ := (jPhys f z).scale N⁻¹

def tail (N : ℝ) (g x l : Tensor) (y : Y) : Tensor :=
  N ^ 2 • puncture fun z => EinTaylor.residual
    (scan N g z) (scan N x z) (scan N (l + x) z)
    (scan N (y.v - l) z + val (scan N y.w z)) (EinTaylor.grad (scan N y.w z))

attribute [irreducible] bulk dust tail

private lemma linear {F G : Type} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (f : V 4 → F → G) (hf : ∀ z, IsLinearMap ℝ (f z)) :
    IsLinearMap ℝ (fun x => puncture fun z => f z x) where
  map_add x y := by
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [Pi.add_apply, puncture_at_zero, add_zero]
    simp only [Pi.add_apply, puncture_eq _ hz, (hf z).map_add]
  map_smul x y := by
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [Pi.smul_apply, puncture_at_zero, smul_zero]
    simp only [Pi.smul_apply, puncture_eq _ hz, (hf z).map_smul]

private lemma compose {F G H : Type}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]
    {g : F → G} {f : G → H} (hf : IsLinearMap ℝ f) (hg : IsLinearMap ℝ g) :
    IsLinearMap ℝ (fun x => f (g x)) :=
  ((hf.mk' f).comp (hg.mk' g)).isLinear

private theorem jet_linear (z) :
    IsLinearMap ℝ (fun h : Tensor => (jPhys h z).toWJ.1) where
  map_add _ _ := by rw [jPhys_add, Jets.toWJ_add]; rfl
  map_smul _ _ := by rw [jPhys_smul, Jets.toWJ_smul]; rfl

theorem impost_linear (d : Core) : IsLinearMap ℝ (impost d) :=
  linear _ fun _ => ⟨fun _ _ => by rw [Pi.add_apply, mulVec_add], fun _ _ => by rw [Pi.smul_apply, mulVec_smul]⟩

theorem lift_linear (g : Tensor) : IsLinearMap ℝ (lift g) :=
  ⟨fun _ _ => funext fun _ => by simp only [lift, Pi.add_apply, mulVec_add],
   fun _ _ => funext fun _ => by simp only [lift, Pi.smul_apply, mulVec_smul]⟩

section
variable [StressAPI]

theorem dust_left (s : Tensor) : IsLinearMap ℝ (fun h => dust h s) := by
  unfold dust
  exact linear _ fun z => compose (StressAPI.dLower_left ..) (jet_linear z)

theorem dust_right (h : Tensor) : IsLinearMap ℝ (dust h) := by
  unfold dust
  exact linear _ fun z => compose (StressAPI.dLower_right ..) (jet_linear z)

private theorem poly_dust {m n : ℕ} {f g : Y → Tensor}
    (hf : LinePoly m f) (hg : LinePoly n g) :
    LinePoly (m + n) (fun y => dust (f y) (g y)) :=
  hf.map₂ hg (LinearMap.mk₂ ℝ dust (fun _ _ _ => (dust_left _).map_add ..)
    (fun _ _ _ => (dust_left _).map_smul ..)
    (fun _ => (dust_right _).map_add) (fun _ _ _ => (dust_right _).map_smul ..))

theorem poly_bulk (d : Core) (P : Seed →ₗ[ℝ] Tensor)
    {n : ℕ} {X V : Y → Tensor} (hX : LinePoly n X) (hV : LinePoly n V) (L : Y →ₗ[ℝ] Tensor) :
    LinePoly (3 * (n + 1)) (fun y => bulk d P y (X y) (L y) (V y)) := by
  unfold bulk
  have hX := hX.mono (Nat.le_succ _)
  have hV := hV.mono (Nat.le_succ _)
  have h : 1 ≤ n + 1 := Nat.succ_pos _
  have hu := (LinePoly.linear Y.u).mono h
  have hl := ((LinePoly.linear L).mono h).add hX
  let J := (impost_linear d).mk' _
  have h3 : n + 1 + (n + 1) + (n + 1) ≤ 3 * (n + 1) := by omega
  have h2 : (n + 1) + (n + 1) ≤ 3 * (n + 1) := by omega
  have h1 : (n + 1) ≤ 3 * (n + 1) := by omega
  apply LinePoly.prodMk
  · have ha := (((hu.add hV).prodMk ((LinePoly.linear Y.H).mono h)).map P)
    have hb := ((LinePoly.const (Gas.stressSeed d.1)).add ha).add (poly_lhs d hX)
    have hc := ((hb.mono h1).add ((poly_quadOp d hl hl).mono h2)).add
      ((poly_cubicOp d hl hl hl).mono h3)
    exact (hc.sub ((poly_lhs d hV).mono h1)).sub ((hV.map J).mono h1)
  · have hi := hX.map J
    have hs : LinePoly (n + 1) (fun _ : Y => d.stress) := .const _
    have ha := (poly_dust (.const (n := n + 1) d.g) hi).add (poly_dust hX hs)
    have hb := ha.add (poly_dust (hu.add hX) (((LinePoly.linear Y.c).mono h).add hi))
    exact ((hb.sub (poly_dust hV hs)).mono h2).map ((lift_linear _).mk' _)
end

end Defect

variable {x : V 4} {u : Tensor} {d : Core}

theorem jPhys_ofWJ (hx : x ≠ 0) (hu : ContDiffAt ℝ 2 u x) :
    jPhys u x = Jets.ofWJ (rj2 u x) := by
  rw [← jPhys_toWJ hx hu, Jets.ofWJ_toWJ]

/-- Row operator versus geometric operator. -/
theorem lhs_geo [Gravity.API] (hg : Good d.g)
    (hb : IsCd 2 d.block) (hu : IsCd 2 u) :
    lhs d u = gravLin d.g u + gaugeZ d.block (gaugeC d.block u) - impost d u := by
  funext x
  rw [Pi.sub_apply, Pi.add_apply, impost]
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [lhs_origin, gravLin_at_zero, gaugeZ_at_zero, puncture_at_zero,
      add_zero, sub_zero]
  rw [lhs_apply, act_lin, puncture_eq _ hx,
    API.lin_expand hx (det_ne_of_good hg hx) (hb.contDiffAt hx) (hu.contDiffAt hx),
    jPhys_ofWJ hx (hu.contDiffAt hx), RowArg.C, add_mulVec]
  conv_lhs => rw [neg_add, neg_add, neg_add]
  rw [show ∀ a b c e : EAlg.Ten ℝ, -a + -b + -c + -e = -e - c - a - b from by intros; abel]
  unfold RowArg.A RowArg.B Core.row
  rfl

namespace Defect

open EAlg Filter

theorem dust_pos (hx : x ≠ 0) {s : Tensor} (hu : ContDiffAt ℝ 2 u x) (hs : ContDiffAt ℝ 2 s x) :
    dust u s x = dLower (dir x) (rj1 u x) (rj1 s x) := by
  rw [dust, puncture_eq _ hx, jPhys_toWJ hx hu, jPhys_toWJ hx hs]
  rfl

theorem dust_zero (u s : Tensor) : dust u s 0 = 0 := by
  rw [dust, puncture_at_zero]

section
variable [StressAPI]

private lemma dLower_lin {η} {g s : Jet1 (Ten ℝ)} (hd : (mat g.1).det ≠ 0)
    (hz : dJet η g s = 0) (h) :
    dLower η h s = mat g.1 *ᵥ (fderiv ℝ chr g h *ᵥ s.1) := by
  let a (t : ℝ) := g + t • h
  have e : a 0 = g := by unfold a; rw [zero_smul, add_zero]
  have ha : HasDerivAt a h 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add g
  have b := mat.hasFDerivAt.comp_hasDerivAt 0 ha.fst
  have dv := dJet_deriv η ha (hasDerivAt_const 0 s) (by rwa [e])
  rw [e, (dJet_linear _ _).map_zero, zero_add] at dv
  let mv : Mat 4 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap).toLinearMap.comp (mulVecBilin ℝ ℝ))
  have cm := (mv.hasFDerivAt.comp_hasDerivAt 0 b).clm_apply dv
  simp only [Function.comp_apply, e, hz, map_zero, zero_add] at cm
  let L := ((StressAPI.dLower_left η s).mk' _).toContinuousLinearMap
  have ev : ∀ᶠ t in nhds 0, (mat (a t).1).det ≠ 0 :=
    ((mat.continuous.matrix_det).continuousAt.comp ha.continuousAt.fst).eventually_ne
      (by simpa only [Function.comp_apply, e] using hd)
  exact (L.hasFDerivAt.comp_hasDerivAt 0 ha).unique
    (cm.congr_of_eventuallyEq (ev.mono fun _ he => (StressAPI.lower_dJet _ he s).symm))

private theorem dust_lin (hg : Good d.g) (hs : IsCd 2 d.stress)
    (hz : divert d.g d.stress = 0) (hu : IsCd 2 u) :
    lift d.g (dust u d.stress) = divertLin d.g u d.stress := by
  funext z
  rw [lift]
  rcases eq_or_ne z 0 with rfl | h
  · rw [dust_zero, mulVec_zero, divertLin_at_zero]
  have e := congrFun hz z
  rw [divert, puncture_eq _ h, Pi.zero_apply] at e
  have hn := det_ne_of_good hg h
  rw [dust_pos h (hu.contDiffAt h) (hs.contDiffAt h), dLower_lin (by exact hn) e,
    rj1_fst, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
    one_mulVec, divertLin, puncture_eq _ h]
  rw [rj1_fst]

private theorem dust_shift {g s : Tensor} (hg : IsCd 2 g)
    (hd : Good g) (hs : IsCd 2 s) :
    lift d.g (dust g s) = shiftDiv d g s := by
  funext z
  rw [lift, shiftDiv]
  rcases eq_or_ne z 0 with rfl | h
  · rw [dust_zero, divert_at_zero, mulVec_zero, mulVec_zero, mulVec_zero]
  rw [dust_pos h (hg.contDiffAt h) (hs.contDiffAt h), ← StressAPI.lower_dJet _ (by
      rw [rj1_fst]
      exact det_ne_of_good hd h), rj1_fst, divert, puncture_eq _ h]

private theorem dust_old {s : Tensor} (hg : IsCd 2 d.g)
    (hd : Good d.g) (hs : IsCd 2 s) :
    lift d.g (dust d.g s) = divert d.g s := by
  rw [dust_shift hg hd hs]
  funext z
  rw [shiftDiv]
  rcases eq_or_ne z 0 with rfl | h
  · rw [divert_at_zero, mulVec_zero, mulVec_zero]
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne_of_good hd h)), one_mulVec]

end

/-! ## The Hessian cancellation -/

structure Inputs (d : Core) (y : Y) (x v : Tensor) : Prop where
  exactData : ExactData d
  div : divert d.g d.stress = 0
  good : Good d.g
  wave : Good (d.g + x)
  metric : Good (d.g + pert x y)
  g : IsCd 2 d.g
  stress : IsCd 2 d.stress
  block : IsCd 2 d.block
  u : IsCd 2 y.u
  w : IsCd 2 y.w
  cdX : IsCd 2 x
  cap : IsCd 2 (newCap d x y)
  c : IsCd 2 y.c
  cdV : IsCd 2 v
  a : IsCd 1 y.a

variable {x v : Tensor} {N : ℝ} {y : Y}

private theorem jreg (hg : Good u) (hc : IsCd 2 u) {z} (hz : z ≠ 0) :
    (jPhys u z).Regular := by
  rw [jPhys_ofWJ hz (hc.contDiffAt hz)]
  exact det_ne_of_good hg hz

private theorem remainder_phys (hg : Good d.g) (hc : IsCd 2 d.g)
    (hu : IsCd 2 u) {z} (hz : z ≠ 0) :
    grav (d.g + u) z =
      grav d.g z + gravLin d.g u z + EinTaylor.rem₂ (jPhys d.g z) (jPhys u z) := by
  rw [EinTaylor.rem₂, fderiv_einMap_ein (jreg hg hc hz)]
  unfold grav gravLin einMap
  rw [puncture_eq _ hz, puncture_eq _ hz, puncture_eq _ hz, ← jPhys_add,
    jPhys_toWJ hz ((hc.add hu).contDiffAt hz), jPhys_toWJ hz (hc.contDiffAt hz),
    jPhys_toWJ hz (hu.contDiffAt hz)]
  abel

theorem grav_eq [Gravity.API] (h : Inputs d y x v) (l : Tensor) (hN : N ≠ 0) :
    grav (d.g + pert x y) =
      grav d.g + gravLin d.g (pert x y) +
        (quadOp d (l + x) (l + x) + cubicOp d (l + x) (l + x) (l + x) +
         deltaOp d (pert x y) x y.w + tail N d.g x l y) := by
  have ht : IsCd 2 (pert x y) := h.u.add h.cdX
  funext z
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, deltaOp, tail,
    Pi.sub_apply, Pi.sub_apply, Pi.smul_apply]
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [grav_at_zero, gravLin_at_zero, quadOp_origin, cubicOp_origin, gravPrin_at_zero,
      puncture_at_zero, smul_zero, add_zero, sub_zero]
  have e : jPhys (pert x y) z =
      jPhys (l + x) z + (jPhys (y.v - l) z + jPhys y.w z) := by
    rw [← jPhys_add, ← jPhys_add,
      show l + x + (y.v - l + y.w) = pert x y by unfold pert; rw [Y.u_apply]; abel]
  have hd := jreg h.good h.g hz
  have ha := jreg h.wave (h.g.add h.cdX) hz
  rw [jPhys_add] at ha
  rw [puncture_eq _ hz, puncture_eq _ hz]
  unfold scan
  rw [EinTaylor.val_scale, EinTaylor.grad_scale, ← Jets.scale_add, EinTaylor.residual_scale hd ha,
    inv_pow, smul_inv_smul₀ (pow_ne_zero _ hN), remainder_phys h.good h.g ht hz,
    e, EinTaylor.rem₂_split hd ha, ← e, quadOp_apply, cubicOp_apply, d.row_g_phys hz (h.g.contDiffAt hz)]
  rw [add_right_inj, add_left_inj, add_right_inj]
  rw [← jPhys_add, jPhys_toWJ hz ((h.g.add h.cdX).contDiffAt hz),
    jPhys_toWJ hz (h.g.contDiffAt hz), jPhys_toWJ hz (ht.contDiffAt hz),
    jPhys_toWJ hz (h.w.contDiffAt hz)]
  unfold gravPrin
  rw [puncture_eq _ hz, puncture_eq _ hz]
  simp only [rj2_fst, rj1_fst, Pi.add_apply, sub_mulVec, Finset.sum_sub_distrib, sub_sub_eq_add_sub]
  abel

private theorem stress_split [StressAPI] (h : Inputs d y x v) :
    shiftDiv d (d.g + pert x y) (newCap d x y) -
      (divert d.g y.c + divertLin d.g (y.u + v) d.stress) =
      lift d.g (dust d.g (impost d x) + dust x d.stress +
        dust (pert x y) (y.c + impost d x) - dust v d.stress) := by
  have hp : IsCd 2 (pert x y) := h.u.add h.cdX
  rw [← dust_shift (h.g.add hp) h.metric h.cap, ← dust_old h.g h.good h.c,
     ← dust_lin h.good h.stress h.div (h.u.add h.cdV)]
  have e : lift d.g (dust d.g d.stress) = 0 := (dust_old h.g h.good h.stress).trans h.div
  simp only [newCap, pert, (dust_left _).map_add, (dust_right _).map_add,
    (lift_linear _).map_add, (lift_linear _).map_sub, e]
  abel

theorem split [API] [StressAPI] (h : Inputs d y x v) {P : Seed →ₗ[ℝ] Tensor}
    (hP : Gas.dStressSeed d.1 (y.u + v, y.H) = P (y.u + v, y.H)) (hN : N ≠ 0) (l : Tensor) :
    vacuum d x y - model d x y.u (y + Y.low v) =
      bulk d P y x l v + (tail N d.g x l y, 0) := by
  have hu : (y + Y.low v).u = y.u + v := by
    rw [map_add, Y.u_apply (y:=Y.low v), add_right_inj]
    exact add_zero v
  have hw : (y + Y.low v).w = y.w := add_zero _
  have e : (y + Y.low v).ctrl = ((y.u + v, y.H), y.c, y.a) := by
    rw [Y.ctrl_apply, hu]
    exact Prod.ext (Prod.ext rfl (add_zero _)) (Prod.ext (add_zero _) (add_zero _))
  rw [model, modelWith, e, hw, linOp, vacuum, bulk]
  apply Prod.ext
  · simp only [Prod.fst_sub, Prod.fst_add, stressLin, driver, hP]
    rw [grav_eq h l hN]
    have k {u} (hu : IsCd 2 u) :
        gravLin d.g u = lhs d u + impost d u - gaugeZ d.block (gaugeC d.block u) := by
      rw [lhs_geo h.good h.block hu, sub_add_cancel, add_sub_cancel_right]
    have ht : IsCd 2 (pert x y) := h.u.add h.cdX
    have hj := h.u.add h.cdV
    have ge : grav d.g = d.stress + Gas.stressSeed d.1 :=
      sub_eq_iff_eq_add.mp (by have a := h.exactData; rw [ExactData, stressOp] at a; exact a)
    rw [show d.1.1 = d.g from rfl, show d.2.2 = d.block from rfl,
        ge, k ht, k hj,
        (gaugeZ_linear _).sub (gaugeC_isCd (k:=1) h.block ht) h.a,
        (gaugeZ_linear _).sub (gaugeC_isCd (k:=1) h.block hj) h.a]
    simp only [newCap, pert, lhs_add, (impost_linear _).map_add]
    abel
  · simp only [Prod.snd_sub, Prod.snd_add, add_zero]
    exact stress_split h

/-! ## Two divergence-form formulas

`dust` can always be put in divergence form modulo terms
with derivatives only on the right. When the right operand is an
algebraic stress correction of the left we can avoid derivatives
on either side. -/

def continuousB (L : Ten ℝ →ₗ[ℝ] Ten ℝ →ₗ[ℝ] V 4) :
    Ten ℝ →L[ℝ] Ten ℝ →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap).toLinearMap.comp L)

def drag (i : Ix) : Ten ℝ →L[ℝ] Ten ℝ →L[ℝ] V 4 :=
  continuousB (LinearMap.mk₂ ℝ (fun h s => mat h *ᵥ q i *ᵥ s)
    (fun _ _ _ => by rw [map_add, add_mulVec]) (fun _ _ _ => by rw [map_smul, smul_mulVec])
    (fun _ _ _ => by rw [mulVec_add, mulVec_add]) (fun _ _ _ => by rw [mulVec_smul, mulVec_smul]))

def pair (i : Ix) : Ten ℝ →L[ℝ] Ten ℝ →L[ℝ] V 4 :=
  continuousB (LinearMap.mk₂ ℝ (fun h s => Pi.single i ((s ⬝ᵥ h) / 2))
    (fun _ _ _ => by rw [dotProduct_add, add_div, Pi.single_add])
    (fun _ _ _ => by rw [dotProduct_smul, smul_eq_mul, mul_div_assoc, ← smul_eq_mul, Pi.single_smul])
    (fun _ _ _ => by rw [add_dotProduct, add_div, Pi.single_add])
    (fun _ _ _ => by rw [smul_dotProduct, smul_eq_mul, mul_div_assoc, ← smul_eq_mul, Pi.single_smul]))

private lemma pair_eq (i) (h s) : pair i h s = Pi.single i ((s ⬝ᵥ h) / 2) := rfl

private lemma drag_eq (i) (h s) : drag i h s = mat h *ᵥ q i *ᵥ s := rfl

variable {z : V 4} {h s : Tensor}

theorem dust_div (hz : z ≠ 0) (hh : ContDiffAt ℝ 2 h z) (hs : ContDiffAt ℝ 2 s z) :
    dust h s z =
      ∑ i, (rpd i (fun x => (drag i - pair i) (h x) (s x)) z +
        pair i (h z) (rpd i s z) - (2 * dir z i) • drag i (h z) (s z)) := by
  have hd := hh.differentiableAt (by decide)
  have sd := hs.differentiableAt (by decide)
  rw [dust_pos hz hh hs, dLower, rj1_eq, rj1_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e (B : Ten ℝ →L[ℝ] Ten ℝ →L[ℝ] V 4) :
      rpd i (fun x => B (h x) (s x)) z =
        B (rpd i h z) (s z) + B (h z) (rpd i s z) := by
    rw [rpd, pd_bilinear _ hd sd, smul_add, rpd, rpd, map_smul, map_smul]; rfl
  rw [e]
  simp only [_root_.sub_apply, pair_eq, drag_eq, mulVec_sub, mulVec_smul]
  abel

theorem impost_eq (d : Core) (hh : IsCd 2 h) :
    impost d h = fun z => stressJ (d.g z) (d.stress z) *ᵥ h z := by
  funext z
  unfold impost
  rcases eq_or_ne z 0 with rfl | hz
  · rw [puncture_at_zero, hh.at_zero, mulVec_zero]
  rw [puncture_eq _ hz]

private theorem pair_half (i) (h s) :
    (2 : ℝ)⁻¹ • pair i h s = Pi.single i ((s ⬝ᵥ h) / 4) := by
  rw [pair_eq, ← Pi.single_smul, smul_eq_mul, ← div_eq_inv_mul, div_div]
  norm_num

variable (hz : z ≠ 0) (hd : Good d.g) (hg : IsCd 2 d.g) (hs : IsCd 2 d.stress)
    (hh : IsCd 2 h) (hk : IsCd 2 (impost d h))
include hz hd hg hs hh hk

theorem dust_pure [StressAPI] :
    dust h (impost d h) z =
      (∑ i, rpd i (fun x => (drag i - (2 : ℝ)⁻¹ • pair i) (h x) (impost d h x)) z) +
      ∑ i, ((2 : ℝ)⁻¹ • pair i (h z) (stressDJ (rj1 d.g z) (rj1 d.stress z) i *ᵥ h z)
              - (2 * dir z i) • drag i (h z) (impost d h z)) := by
  rw [dust_pos hz (hh.contDiffAt hz) (hk.contDiffAt hz), impost_eq _ hh,
    StressAPI.stressFlux_exact _ (det_ne_of_good hd hz)
      (hg.differentiableAt hz (by decide)) (hs.differentiableAt hz (by decide))
      (hh.differentiableAt hz (by decide))]
  simp only [stressFlux, stressLower, rj1_fst, _root_.sub_apply, _root_.smul_apply, drag_eq, pair_half]

theorem dust_cross [StressAPI] :
    dust d.g (impost d h) z + dust h d.stress z =
      stressLinear (dir z) (rj1 d.g z) (rj1 d.stress z) *ᵥ h z -
      mat (d.g z) *ᵥ dualMat (d.stress z) *ᵥ harmonic d h z := by
  rw [dust_pos hz (hg.contDiffAt hz) (hk.contDiffAt hz),
    dust_pos hz (hh.contDiffAt hz) (hs.contDiffAt hz), impost_eq _ hh,
    StressAPI.stressLinear_exact _ (det_ne_of_good hd hz)
      (hg.differentiableAt hz (by decide)) (hs.differentiableAt hz (by decide))
      (hh.differentiableAt hz (by decide)), harmonic, puncture_eq _ hz]

end Defect

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
