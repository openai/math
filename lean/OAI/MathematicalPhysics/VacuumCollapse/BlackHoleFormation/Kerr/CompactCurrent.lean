module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactBel
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C.CompactGeoBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Slow
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.LinearCombination
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.TubeDivOps

/-!
# Compact superenergy currents and exterior balances
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter

open SmoothBranching

/-! ## Derivatives of the frame and density -/

namespace C.FrameFields.Valid
open SmoothBranching.Extensions

variable {z : Zone} {c : FrameFields z} (h : c.Valid) [UIdx]
include h

lemma det_ne (x : z.Loc) : (c.θ x).det ≠ 0 :=
  left_ne_zero_of_mul (show (c.θ x).det * (c.e x).det ≠ 0 by
    rw [← Matrix.det_mul, h.inv, Matrix.det_one]; exact one_ne_zero)

lemma θ_inv (x : z.Loc) : (c.θ x)⁻¹ = c.e x :=
  Matrix.inv_eq_right_inv (h.inv x)

private lemma det_rep (x : z.Loc) : (c.θ.rep x.val).det ≠ 0 := by
  rw [Jet.rep_val]
  exact h.det_ne x

lemma P_e (x : z.Loc) (i : Fin 4) :
    Jet.P i c.e x = -(c.e x * Jet.P i c.θ x * c.e x) := by
  have r : Zone.Represents c.e.run (fun y => (c.θ.rep y)⁻¹) :=
    ⟨fun y => (c.θ.cd y).matrix_inv (h.det_rep y), fun y => by rw [Jet.rep_val, h.θ_inv]⟩
  rw [← (r.P i).eq, pd_matrix_inv ((c.θ.cd x).differentiableAt (by simp)) (h.det_rep x),
    Jet.rep_val, h.θ_inv]
  rfl

omit h [UIdx] in
private lemma vol_pd {f : V 4 → Mat 4 4} {x : V 4} (i : Fin 4)
    (hf : ContDiffAt ℝ ∞ f x) (h0 : (f x).det ≠ 0) :
    ContDiffAt ℝ ∞ (vol ∘ f) x ∧
    pd i (vol ∘ f) x = vol (f x) * ((f x)⁻¹ * pd i f x).trace := by
  have g := hf.matrix_det
  have e := pd_det (d := i) (hf.differentiableAt (by simp)) h0
  rcases lt_or_gt_of_ne h0 with neg|pos
  · have h : vol ∘ f =ᶠ[𝓝 x] -(fun y => (f y).det) :=
      (g.continuousAt.eventually (gt_mem_nhds neg)).mono fun _ hy => abs_of_neg hy
    refine ⟨g.neg.congr_of_eventuallyEq h, ?_⟩
    rw [h.pd_eq, pd_neg, e, vol, abs_of_neg neg, neg_mul]
  · have h : vol ∘ f =ᶠ[𝓝 x] (fun y => (f y).det) :=
      (g.continuousAt.eventually (lt_mem_nhds pos)).mono fun _ hy => abs_of_pos hy
    refine ⟨g.congr_of_eventuallyEq h, ?_⟩
    rw [h.pd_eq, e, vol, abs_of_pos pos]

lemma P_dens (x : z.Loc) (i : Fin 4) :
    Jet.P i c.dens x = c.dens x * (c.e x * Jet.P i c.θ x).trace := by
  have j (y) := vol_pd i (c.θ.cd y) (h.det_rep y)
  have r : Zone.Represents c.dens.run (vol ∘ c.θ.rep) :=
    ⟨fun y => (j y).1, fun y => by rw [Function.comp_apply, Jet.rep_val, h.dens]⟩
  rw [← (r.P i).eq, (j x).2, Jet.rep_val, h.θ_inv, h.dens]
  rfl

end C.FrameFields.Valid

/-!
## Superenergy currents

`source` pairs an inhomogeneity with a field. `strain` tests against
an endomorphism (deformation of a multiplier).
-/

namespace C
section

def source (n : ℕ) (t : V 4) : Tensor (n+1) →L[ℝ] Tensor n →L[ℝ] ℝ :=
  ∑ a, esgn a • (bel n t (e4 a) t).comp (row a)

def strain (n : ℕ) (t : V 4) : Frm (V 4) →L[ℝ] Tensor n →L[ℝ] Tensor n →L[ℝ] ℝ :=
  ∑ a, esgn a • (bel n t (e4 a)).comp (ContinuousLinearMap.proj a)

variable {n : ℕ}

lemma source_apply (t) (u : Tensor (n+1)) (v) :
    source n t u v = ∑ a, esgn a * bel n t (e4 a) t (row a u) v := by
  rw [source, sum_apply, sum_apply]
  rfl

lemma strain_apply (t D) (u v : Tensor n) :
    strain n t D u v = ∑ a, esgn a * bel n t (e4 a) (D a) u v := by
  rw [strain, sum_apply, sum_apply, sum_apply]
  rfl

lemma source_smooth (n) : ContDiff ℝ ∞ (source n) := by
  rw [contDiff_clm_apply_iff]
  intro u
  rw [contDiff_clm_apply_iff]
  intro v
  simp_rw [source_apply]
  exact ContDiff.sum fun _ _ => contDiff_const.mul <|
    ((((bel_smooth n).clm_apply contDiff_const).clm_apply contDiff_id).clm_apply
      contDiff_const).clm_apply contDiff_const

lemma strain_smooth (n) : ContDiff ℝ ∞ (strain n) := by
  rw [contDiff_clm_apply_iff]
  intro D
  rw [contDiff_clm_apply_iff]
  intro u
  rw [contDiff_clm_apply_iff]
  intro v
  simp_rw [strain_apply]
  exact ContDiff.sum fun _ _ => contDiff_const.mul <|
    ((((bel_smooth n).clm_apply contDiff_const).clm_apply contDiff_const).clm_apply
      contDiff_const).clm_apply contDiff_const

lemma source_good (t) {u : Tensor (n+1)} (h : u ∈ good n) (v) :
    source n t u v = 0 := by
  rw [source_apply]
  exact bel_good _ h _

lemma rankOne_esgn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (x : V 4) (u : E) (a) : rankOne x u a = (esgn a * x a) • u := by
  rw [rankOne_apply, mdot_flip, mdot_e4]

lemma bel_e4 (t x y) (u v : Tensor n) :
    (∑ a, x a * bel n t (e4 a) y u v) = bel n t x y u v := by
  conv_rhs => rw [← sum_e4 x, map_sum, sum_apply, sum_apply, sum_apply]
  simp_rw [map_smul]
  rfl

lemma source_rankOne (t x) (u v : Tensor n) :
    source n t (pack (rankOne x u)) v = bel n t x t u v := by
  rw [source_apply, ← bel_e4]
  simp only [row_pack, rankOne_esgn, map_smul, smul_apply, smul_eq_mul,
    ← mul_assoc, esgn_mul_self, one_mul]

lemma strain_rankOne (t x y) (u v : Tensor n) :
    strain n t (rankOne x y) u v = bel n t x y u v := by
  rw [strain_apply, ← bel_e4]
  simp only [rankOne_esgn, map_smul, smul_apply, smul_eq_mul,
    ← mul_assoc, esgn_mul_self, one_mul]

lemma strain_actBasis (n) (t A) : strain n t (actBasis A) = 0 := by
  have key (x y : V 4) : strain n t (actBasis (skew x y)) = 0 := by
    rw [← rankOne_switch, map_sub, sub_eq_zero]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rw [strain_rankOne, strain_rankOne, bel_swap]
  have e : A = (1/2 : ℝ) • ∑ a, esgn a • skew (A.act (e4 a)) (e4 a) :=
    (skewPart_actBasis A).symm
  rw [e]
  simp only [map_smul, map_sum, key, smul_zero, Finset.sum_const_zero]

lemma strain_symPart (n) (t D) :
    strain n t (symPart D) = strain n t D := by
  rw [symPart_eq, map_sub, strain_actBasis, sub_zero]

variable {z : Zone}

/-- Frame covector components of the tested current. -/
def currentCov (T : Jet z (V 4)) (u v : Jet z (Tensor n)) : Jet z (V 4) :=
  let B := T.post (bel n) fun _ => (bel_smooth n).contDiffAt
  Jet.pi fun a => (((B.ap (Jet.const z (e4 a))).ap T).ap u).ap v

namespace FrameFields

/-- Flux of an internal covector (coordinate vector density). -/
def raiseCurrent (c : FrameFields z) (β : Jet z (V 4)) : Jet z (V 4) :=
  c.dens • c.lower ((Jet.const z flatL).ap β)

/-- Superenergy current multiplied by spacetime density. -/
def current (c : FrameFields z) (T : Jet z (V 4)) (u v : Jet z (Tensor n)) : Jet z (V 4) :=
  c.raiseCurrent (currentCov T u v)

variable (c : FrameFields z) (T : Jet z (V 4)) (u v : Jet z (Tensor n)) [UIdx] (x : z.Loc)

lemma run_current :
    c.current T u v x = c.dens x • (c.e x *ᵥ
      flat (fun a => bel n (T x) (e4 a) (T x) (u x) (v x))) := rfl

lemma run_current_dot (p) :
    c.current T u v x ⬝ᵥ p = c.dens x *
      bel n (T x) (C.grad (c.e x) p) (T x) (u x) (v x) := by
  rw [run_current, smul_dotProduct, smul_eq_mul, dotProduct_comm, ← mdot_grad,
    mdot_flip, mdot_flat, flat_flat, dotProduct_comm, dotProduct, bel_e4]

end FrameFields
end

/-! ## Covariant divergence of superenergy: algebraic part -/

section

variable {n : ℕ}

lemma current_lor (A : LorAlg) (t dt : V 4) (u v du dv : Tensor n) (a : Fin 4) :
    (bel n t (e4 a) t du v + bel n t (e4 a) t u dv +
      (2 * (n : ℝ) + 3) * bel n t (e4 a) dt u v) -
    ((lorMat A)ᵀ *ᵥ fun b => bel n t (e4 b) t u v) a =
    bel n t (e4 a) t (du + action n A u) v +
    bel n t (e4 a) t (dv + action n A v) u +
    (2 * (n : ℝ) + 3) * bel n t (e4 a) (dt + lor A t) u v := by
  have h :
      ((lorMat A)ᵀ *ᵥ fun b => bel n t (e4 b) t u v) a =
        bel n t (lor A (e4 a)) t u v :=
    bel_e4 t (lor A (e4 a)) t u v
  rw [h, bel_symm _ _ _ (dv + _)]
  simp only [map_add, add_apply]
  linear_combination - bel_lor A t u v (e4 a)

lemma current_trace (e : Mat 4 4) (t : V 4) (u v : Tensor n)
    (dt : Frm (V 4)) (du dv : Frm (Tensor n)) (B : Frm (V 4))
    (h : ∀ i a, B i a =
      bel n t (e4 a) t (du i) v +
      bel n t (e4 a) t (dv i) u +
      (2 * (n : ℝ) + 3) * bel n t (e4 a) (dt i) u v) :
    (∑ i, (e *ᵥ flat (B i)) i) =
      source n t (pack (changeFrm e du)) v +
      source n t (pack (changeFrm e dv)) u +
      (2 * (n : ℝ) + 3) * strain n t (changeFrm e dt) u v := by
  rw [source_apply, source_apply, strain_apply]
  simp only [Matrix.mulVec, dotProduct, flat, h, row_pack, changeFrm_apply,
    map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end

/-!
## Divergence identity for the superenergy current

The covariant derivative enters through a source contraction.
Only symmetric deformations of the test vector enter.
-/

section

variable {z : Zone}

lemma P_currentCov {n : ℕ} (T : Jet z (V 4)) (u v : Jet z (Tensor n))
    [UIdx] (x : z.Loc) (i a : Fin 4) :
    Jet.P i (currentCov T u v) x a =
      bel n (T x) (e4 a) (T x) (Jet.P i u x) (v x) +
      bel n (T x) (e4 a) (T x) (u x) (Jet.P i v x) +
      (2 * (n : ℝ) + 3) * bel n (T x) (e4 a) (Jet.P i T x) (u x) (v x) := by
  unfold currentCov
  simp only [Jet.P, Jet.D_pi, Jet.run_pi, Jet.D_ap, Jet.D_post, Jet.D_const,
    Jet.run_add, Jet.run_ap, Jet.run_post, Jet.run_const, Jet.run_zero, map_zero,
    add_zero, add_apply, bel_fderiv]
  ring

namespace FrameFields.Valid

variable {c : FrameFields z} (h : c.Valid)
include h

lemma div_raiseCurrent (β : Jet z (V 4)) [UIdx] (x : z.Loc) :
    (c.raiseCurrent β).div x = c.dens x *
      ∑ i, (c.e x *ᵥ flat (β.parts x i - (lorMat (c.Γ x i))ᵀ *ᵥ β x)) i := by
  rw [← divergence_piola (c.θ x) _ _ (c.θ.parts x) (c.e.parts x)
    (h.torsion x) (h.inv x) (h.P_e x) (β x) (β.parts x), Jet.run_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have p : Jet.P i (c.raiseCurrent β) x =
      Jet.P i c.dens x • (c.e x *ᵥ flat (β x)) +
      c.dens x • (c.e.parts x i *ᵥ flat (β x) + c.e x *ᵥ flat (β.parts x i)) := by
    change Jet.P i (c.dens • Jet.bilin mvL c.e (Jet.map flatL β)) x = _
    rw [Jet.P, Jet.D_smul, Jet.D_bilin, Jet.D_map]
    rfl
  rw [p, h.P_dens, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.smul_apply,
    smul_eq_mul, mul_assoc, ← mul_add]
  rfl

lemma div_current {n : ℕ} (T : Jet z (V 4)) (u v : Jet z (Tensor n))
    [UIdx] (x : z.Loc) :
    (c.current T u v).div x = c.dens x * (
      source n (T x) (pack (c.cov (action n) u x)) (v x) +
      source n (T x) (pack (c.cov (action n) v x)) (u x) +
      (2 * (n : ℝ) + 3) * strain n (T x) (symPart (c.cov lor T x)) (u x) (v x)) := by
  let β := currentCov T u v
  let B (i : Fin 4) := β.parts x i - (lorMat (c.Γ x i))ᵀ *ᵥ β x
  rw [current, h.div_raiseCurrent, strain_symPart]
  refine congrArg (c.dens x * ·) (current_trace (c.e x) (T x) (u x) (v x)
    (fun i => Jet.P i T x + lor (c.Γ x i) (T x))
    (fun i => Jet.P i u x + action n (c.Γ x i) (u x))
    (fun i => Jet.P i v x + action n (c.Γ x i) (v x)) B ?_)
  intro i a
  dsimp only [B, β]
  rw [Pi.sub_apply, Jet.run_parts, P_currentCov]
  exact current_lor _ _ _ _ _ _ _ _

end FrameFields.Valid
end

/-!
## Exterior balances

We say J has bulk term G if the localized integral identity
from div J = G holds modulo infinitesimals. In our applications
we show it by modifying J by a current negligible pointwise on the
exterior, to actually differentiate the result to G modulo pointwise
negligible terms.
-/

/-- Limit current tested by an internal vector. -/
def term {m : ℕ} (z v : V 4) (u w : Tensor m) : ℝ :=
  vol (Geo.θ 0 z) * bel m (Geo.Li 0 z) v (Geo.Li 0 z) u w

namespace FrameFields

variable {z : Zone} {n : ℕ}

/-- Bulk term with an extra vector-field multiplier. -/
def heat (c : FrameFields z) (T A : Jet z (V 4)) (u : Jet z (Tensor n)) :
    Jet z ℝ :=
  let B := T.post (bel n) fun _ => (bel_smooth n).contDiffAt
  c.dens * ((((B.ap A).ap T).ap u).ap u)

end FrameFields

namespace Scene
section

variable (s : Scene)

structure Cut (w : Jet s.d.zone ℝ) : Prop where
  cap (p : Probe s.d.zone) : Jet.PCap p.x 1 false w 1
  support (p : Probe s.d.zone) :
    p.rad ∉ Set.Ioo 0 (1/2) → Ev (w p.x = 0 ∧ w.jac p.x = 0)

def VL : Jet s.d.zone (Tensor s.m) := s.vField s.cL

/-- Mixed current. -/
def Jxy : Jet s.d.zone (V 4) := s.fr.current s.L (s.slot s.X) (s.slot s.Y)

/-- Time current. -/
def Jtime : Jet s.d.zone (V 4) := s.fr.current s.L s.VL s.VL

/-- The two heat terms, named after the field being squared. -/
def heatX (s : Scene) : Jet s.d.zone ℝ := s.fr.heat s.L s.B (s.slot s.X)
def heatY (s : Scene) : Jet s.d.zone ℝ := s.fr.heat s.L s.A (s.slot s.Y)

/-- Bulk gain paired to the mixed current. -/
def gain : Jet s.d.zone ℝ := s.heatY + s.heatX

/-- Nonconcentration statement. -/
def NoAtom (t : s.d.Time) : Prop :=
  ∀ᶠ (δ : Hy ℝ) in Slow, ∀ᶠ p in t.bulk.compact,
    p.rad < 1/2 → s.f p.x ≲ δ → s.Mixed p true

end

open Jet

/-! ### Localized divergence integrals -/

section

variable {z : Zone}

/-- Bulk term after localization. -/
def body (w : Jet z ℝ) (J : Jet z (V 4)) (G : Jet z ℝ) : Jet z ℝ :=
  w.jac.ap J + w * G

/-- Time slice term after localization. -/
def face (w : Jet z ℝ) (J : Jet z (V 4)) : Jet z ℝ :=
  (w • J).get 0

lemma run_body (w : Jet z ℝ) (J : Jet z (V 4)) (G : Jet z ℝ) [UIdx] (x : z.Loc) :
    body w J G x = w.jac x (J x) + w x * G x := rfl

lemma run_face (w : Jet z ℝ) (J : Jet z (V 4)) [UIdx] (x : z.Loc) :
    face w J x = w x * J x 0 := rfl

lemma body_div (w : Jet z ℝ) (J : Jet z (V 4)) :
    body w J J.div = (w • J).div := by
  rw [div_smul]; rfl

lemma body_sub (w : Jet z ℝ) (J K : Jet z (V 4)) (G H : Jet z ℝ) :
    body w (J - K) (G - H) = body w J G - body w K H := by
  refine Jet.ext fun x => ?_
  simp only [run_body, run_sub, map_sub, mul_sub]
  abel

lemma face_sub (w : Jet z ℝ) (J K : Jet z (V 4)) :
    face w (J - K) = face w J - face w K := by
  refine Jet.ext fun x => ?_
  simp only [run_face, run_sub, Pi.sub_apply, mul_sub]

end

section

variable {d : Drum} (t : d.Time) (w : Jet d.zone ℝ)

/-- The integral to be shown negligible. -/
def residual (J : Jet d.zone (V 4)) (G : Jet d.zone ℝ) : Hy ℝ :=
  t.bulk.total (body w J G) - t.slice.total (face w J) +
  (0 : d.Time).slice.total (face w J)

lemma residual_sub (J K : Jet d.zone (V 4)) (G H : Jet d.zone ℝ) [UIdx] :
    residual t w (J - K) (G - H) = residual t w J G - residual t w K H := by
  simp only [residual, body_sub, face_sub, Test.total_sub]
  abel

end

variable {s : Scene} {t : s.d.Time} {p : Probe s.d.zone}
  {w : Jet s.d.zone ℝ}

private lemma tiny_zero {u v : Hy ℝ} (h : Ev (u = 0)) : u ≺₀ v := by
  intro c hc
  filter_upwards [h] with _ hx
  rw [hx, abs_zero]
  exact mul_nonneg hc.le (abs_nonneg _)

namespace Cut

variable (hw : s.Cut w)
include hw

lemma body_zero (J G) (he : p.rad ∉ Set.Ioo 0 (1/2)) :
    body w J G p.x ≺₀ p.A ^ 2 := by
  apply tiny_zero
  filter_upwards [hw.support p he] with _ h
  rw [run_body, h.1, h.2, zero_apply, zero_mul, add_zero]

lemma face_zero (J) (he : p.rad ∉ Set.Ioo 0 (1/2)) :
    face w J p.x ≺₀ p.A ^ 2 := by
  apply tiny_zero
  filter_upwards [hw.support p he] with _ h
  rw [run_face, h.1, zero_mul]

variable {J : Jet s.d.zone (V 4)} {G : Jet s.d.zone ℝ}

lemma body_tiny (hJ : ‖J p.x‖ ≺₀ p.A ^ 2) (hG : G p.x ≺₀ p.A ^ 2) :
    body w J G p.x ≺₀ p.A ^ 2 := by
  simp only [run_body]
  have h := hw.cap p
  exact Little.add
    ((abs_same _).2.trans_little (Rel.norm_eval (b := true) (Rel.mul_unit h.jac.val hJ)))
    (Rel.mul_unit (b := true) ((abs_same _).2.trans h.val) hG)

lemma face_tiny (hJ : ‖J p.x‖ ≺₀ p.A ^ 2) : face w J p.x ≺₀ p.A ^ 2 := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  simp only [run_face]
  exact Rel.mul_unit (b := true) ((abs_same _).2.trans (hw.cap p).val)
    ((abs_same _).2.trans_little (Rel.norm_map (b := true) L hJ))

lemma total_body (μ : Test s.d.zone)
    (h : ∀ᶠ p in μ.compact, p.rad < 1/2 →
      ‖J p.x‖ ≺₀ p.A ^ 2 ∧ G p.x ≺₀ p.A ^ 2) :
    μ.total (body w J G) ≺₀ 1 := by
  apply μ.total_real_one
  filter_upwards [Test.compact_iff.mp h] with p hp
  by_cases he : p.rad ∈ Set.Ioo 0 (1/2)
  · exact hw.body_tiny (hp he.1 he.2).1 (hp he.1 he.2).2
  · exact hw.body_zero J G he

lemma total_face (μ : Test s.d.zone)
    (h : ∀ᶠ p in μ.compact, p.rad < 1/2 → ‖J p.x‖ ≺₀ p.A ^ 2) :
    μ.total (face w J) ≺₀ 1 := by
  apply μ.total_real_one
  filter_upwards [Test.compact_iff.mp h] with p hp
  by_cases he : p.rad ∈ Set.Ioo 0 (1/2)
  · exact hw.face_tiny (hp he.1 he.2)
  · exact hw.face_zero J he

lemma stokes (t : s.d.Time) (J : Jet s.d.zone (V 4)) :
    residual t w J J.div ≺₀ 1 := by
  have he := t.stokes_local (w • J) (s.wall fun p hp =>
    (hw.support p hp).mono fun h => by simp [h.1])
  apply tiny_zero (he.mono ?_)
  intro i h
  rw [residual, body_div, h, face]
  abel

end Cut

/-- Integrated balance: weak div J = G on exterior. -/
def Law (s : Scene) (t : s.d.Time)
    (J : Jet s.d.zone (V 4)) (G : Jet s.d.zone ℝ) : Prop :=
  ∀ w, s.Cut w → residual t w J G ≺₀ 1

lemma Ready.law (r : s.Ready t) {J : Jet s.d.zone (V 4)} {G : Jet s.d.zone ℝ}
    (K : Jet s.d.zone (V 4))
    (j : ∀ {p}, s.Start p → p.rad < 1/2 → ‖(K - J) p.x‖ ≺₀ p.A ^ 2)
    (g : ∀ᶠ p in t.bulk.compact, p.rad < 1/2 → (K.div - G) p.x ≺₀ p.A ^ 2) :
    s.Law t J G := by
  intro w hw
  suffices hr : residual t w (K - J) (K.div - G) ≺₀ 1 by
    simpa only [residual_sub, sub_sub_cancel] using (hw.stokes t K).sub hr
  unfold residual
  refine Little.add (Little.sub (hw.total_body _ ?_) (hw.total_face _ ?_)) (hw.total_face _ ?_)
  · exact (r.bulk.and g).mono fun _ h he => ⟨j h.1.toStart he, h.2 he⟩
  · exact r.last.mono fun _ h => j h.toStart
  · exact r.init.mono fun _ h => j h.1.toStart

/-! ### Limiting currents -/

/-- Probe on a compact exterior annulus, packaging the hypotheses
needed to read the leading parts of our currents. -/
structure Site (s : Scene) (p : Probe s.d.zone) : Prop
    extends s.Start p where
  ext : p.rad < 1/2

namespace Site

variable (h : s.Site p)
include h

lemma term_lead {u w : Hy (Tensor s.m)} {U W : Tensor s.m}
    (hu : Lead u p.A U) (hw : Lead w p.A W) {v : Hy (V 4)} {V : V 4}
    (hv : Near (𝓝 V) v) :
    Lead (s.fr.dens p.x * bel s.m (s.L p.x) v (s.L p.x) u w)
      (p.A^2) (term p.pole V U W) := by
  have l := lead_one.mpr (h.L_lim h.ext)
  have b := ((l.map (bel_smooth s.m).continuous.continuousAt).clm_apply
    (lead_one.mpr hv)).clm_apply l
  simpa only [term, one_mul, sq] using
    (lead_one.mpr h.dens_lim).mul ((b.clm_apply hu).clm_apply hw)

lemma term_strict {v : V 4} (hv : Timelike v) (w : Tensor s.m) :
    0 ≤ term p.pole v w w ∧ (term p.pole v w w = 0 → w = 0) := by
  by_cases hw : w = 0
  · simp [hw, term]
  · have t := (h.outside h.ext).timelike_L
    have a := mul_pos h.here.vol_pos (bel_pos t hv t hw)
    exact ⟨a.le, fun e => (a.ne' e).elim⟩

end Site
end Scene
end C

/-! ## Quadratic coercivity on hypervectors -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A family of bilinear forms with positive definite limit is coercive. -/
lemma Lead.coercive {q : Hy (E →L[ℝ] E →L[ℝ] ℝ)} {q' : E →L[ℝ] E →L[ℝ] ℝ}
    (h : Lead q 1 q') (hq : ∀ v : E, v ≠ 0 → 0 < q' v v) (u : Hy E) :
    Ev (0 ≤ q u u) ∧ ‖u‖ ^ 2 ≲ q u u := by
  rcases ev_or.mp (show Ev (u = 0 ∨ u ≠ 0) from .of_forall (em _)) with hu | hu
  · constructor
    · exact hu.mono fun e => by simp [e]
    · exact .of_at 1 (hu.mono fun e => by simp [e])
  have hp : Ev (0 < ‖u‖) := hu.mono fun ne => norm_pos_iff.mpr ne
  obtain ⟨v, hv⟩ := Lead.exists (x := u) hp .rfl
  have v1 := hv.norm.unique (Lead.refl hp)
  have pos := hq v (by contrapose! v1; simp [v1])
  have lead : Lead (q u u) (‖u‖ ^ 2) (q' v v) := by
    simpa only [one_mul, sq] using (h.clm_apply hv).clm_apply hv
  refine ⟨(lead.ev_pos pos).mono fun p => p.le, ?_⟩
  exact (lead.same_order pos.ne').2.trans (.of_at 1 (.of_forall (by simp)))

lemma little_of_sq_little {u v : Hy ℝ} (h : u ^ 2 ≺₀ v ^ 2) : u ≺₀ v := by
  intro C hC
  exact (h (sq_pos_of_pos hC)).mono fun e => by
    apply le_of_sq_le_sq _ (mul_nonneg hC.le (abs_nonneg _))
    simpa only [mul_pow, abs_pow] using e

lemma Lead.coercive_little {q : Hy (E →L[ℝ] E →L[ℝ] ℝ)} {q' : E →L[ℝ] E →L[ℝ] ℝ}
    (h : Lead q 1 q') (hq : ∀ v : E, v ≠ 0 → 0 < q' v v)
    {u : Hy E} {s : Hy ℝ} (hu : q u u ≺₀ s ^ 2) : ‖u‖ ≺₀ s :=
  little_of_sq_little ((h.coercive hq u).2.trans_little hu)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
