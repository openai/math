module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.EntropyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinRotDefs
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinForm
import Mathlib.Tactic.DeriveFintype
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
-- Make complex arithmetic reducible for `vring`.
import all Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Calculus.VectorField
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The conormal frame

A frame (letters) commuting with all principal differentiations of the
PDE except ∂x. The letter in the depth direction represents x∂x.
The angular frame is a left/right-action construction on nonzero quaternions:
right multiplication gives the two horizontal directions, left multiplication
gives the fields used in the estimate.

We give also smooth formulas for passing back from the frame derivatives.

This file includes notation and helpers for the estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy

set_option autoImplicit false

@[expose] public section
noncomputable section

open AP (Q qsq)
open SmoothBranching.Ultra
open Set Filter Topology
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Affine vector fields -/

section
open scoped SmoothBranching.VRing

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {f : Pt → E} {p : Pt}

/-- An affine vector field. -/
structure Dir where
  val : Pt → Pt
  lin : Pt →L[ℝ] Pt
  law (p : Pt) : val p = val 0 + lin p

namespace Dir

def const (b : Pt) : Dir :=
  ⟨fun _ => b, 0, fun _ => (add_zero b).symm⟩

def ofLinear (L : Pt →L[ℝ] Pt) : Dir :=
  ⟨L, L, by simp⟩

def X := const ((0, 1), 0)
def T := const ((1, 0), 0)
def N := ofLinear (.prod (.prod 0 ((.snd ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] ℝ).comp (.fst ℝ _ _))) 0)

def ang (L : Q →L[ℝ] Q) := ofLinear (.prod 0 (L.comp (.snd ℝ _ _)))

def D (a : Dir) (f : Pt → E) (p : Pt) := fderiv ℝ f p (a.val p)

variable (a : Dir)

theorem contDiff {k : ℕ∞ω} : ContDiff ℝ k a.val := by
  rw [funext a.law]
  exact contDiff_const.add a.lin.contDiff

theorem hasFDerivAt (p : Pt) : HasFDerivAt a.val a.lin p := by
  rw [funext a.law]
  exact a.lin.hasFDerivAt.const_add _

theorem cd_D {k : ℕ∞ω} (h : ContDiffAt ℝ (k + 1) f p) :
    ContDiffAt ℝ k (a.D f) p :=
  (h.fderiv_right le_rfl).clm_apply a.contDiff.contDiffAt

theorem smooth_D (h : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (a.D f) p :=
  a.cd_D (h.of_le (by simp))

theorem D_comp {g : E → F} (hg : DifferentiableAt ℝ g (f p))
    (hf : DifferentiableAt ℝ f p) :
    a.D (fun p => g (f p)) p = fderiv ℝ g (f p) (a.D f p) := by
  rw [D, fderiv_fun_comp p hg hf]
  rfl

theorem D_map (L : E →L[ℝ] F) (hf : DifferentiableAt ℝ f p) :
    a.D (fun p => L (f p)) p = L (a.D f p) := by
  rw [a.D_comp L.differentiableAt hf, L.hasFDerivAt.fderiv]

theorem D_apply {g : Pt → E →L[ℝ] F} (hg : DifferentiableAt ℝ g p)
    (hf : DifferentiableAt ℝ f p) :
    a.D (fun p => g p (f p)) p = g p (a.D f p) + (a.D g p) (f p) := by
  rw [D, fderiv_clm_apply hg hf]
  rfl

theorem D_comm (b : Dir) (hab : b.lin (a.val p) = a.lin (b.val p))
    (h : ContDiffAt ℝ 2 f p) :
    a.D (b.D f) p = b.D (a.D f) p := by
  have e := VectorField.fderiv_apply_lieBracket h (by simp)
    (a.hasFDerivAt p).differentiableAt (b.hasFDerivAt p).differentiableAt
  rw [VectorField.lieBracket, (a.hasFDerivAt p).fderiv, (b.hasFDerivAt p).fderiv,
    hab, sub_self, map_zero] at e
  exact (sub_eq_zero.mp e.symm).symm

end Dir

/-! ## Frame and dual forms -/

/-- Lifted rotations, plus dilation. -/
@[no_expose] def axis : Fin 4 → Q →L[ℝ] Q :=
  Fin.cons (.id ℝ _) (fun i => AP.spinCross (Pi.single i 2))

/-- Dual covectors: ξ ↦ ⟨axis i q, ξ⟩ / |q|², using skew symmetry on
the rotation axes. -/
@[no_expose] def θ (i : Fin 4) (q : Q) : Q →L[ℝ] ℝ :=
  Complex.reCLM.comp ((AP.vertForm q).comp (if i = 0 then axis i else -axis i))

theorem θ_cd (i : Fin 4) {n : ℕ∞ω} {q : Q} (hq : q ≠ 0) :
    ContDiffAt ℝ n (θ i) q := by
  unfold θ
  exact contDiffAt_const.clm_comp ((AP.contDiffAt_vertForm hq).clm_comp contDiffAt_const)

private theorem dual {q : Q} (hq : q ≠ 0) (ξ : Q) :
    ∑ i, θ i q ξ • axis i q = ξ := by
  rw [Fin.sum_univ_four]
  apply AP.spin_qext
  vring_mod [AP.qsq_inv_mul hq]

/-- Letters for the conormal frame. -/
inductive Letter where
  | n
  | t
  | ang (i : Fin 4)
  deriving DecidableEq, Fintype

def Letter.dir : Letter → Dir
  | .n => .N
  | .t => .T
  | .ang i => .ang (axis i)

private theorem angular_span {p : Pt} (hq : p.q ≠ 0) (ξ : Q) :
    ∑ i, θ i p.q ξ • (Letter.ang i).dir.val p = (0, ξ) := by
  let L : Q →L[ℝ] Pt := .prod 0 (.id ℝ _)
  have h := congrArg L (dual hq ξ)
  simp only [map_sum, map_smul] at h
  exact h

theorem angular_deriv {p : Pt} (hq : p.q ≠ 0) (f : Pt → E) (ξ : Q) :
    fderiv ℝ f p (0, ξ) = ∑ i, θ i p.q ξ • (Letter.ang i).dir.D f p := by
  rw [← angular_span hq ξ, map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul ..

def tform : Pt →L[ℝ] ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ _ _))

def xform : Pt →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst ℝ _ _))

def qproj : Pt →L[ℝ] Q := .snd ℝ _ _

theorem dirN (p : Pt) : Dir.N.val p = p.x • Dir.X.val p := by
  change ((0, p.x), 0) = p.x • (((0, 1), 0) : Pt)
  exact Prod.ext (Prod.ext (smul_zero _).symm (mul_one _).symm) (smul_zero _).symm

theorem D_N (f : Pt → E) (p : Pt) : Dir.N.D f p = p.x • dx f p := by
  rw [Dir.D, dirN, map_smul]
  rfl

theorem frame_deriv {p : Pt} (hx : p.x ≠ 0) (hq : p.q ≠ 0) (f : Pt → E) :
    fderiv ℝ f p =
      tform.smulRight (Dir.T.D f p) +
      xform.smulRight (p.x⁻¹ • Dir.N.D f p) +
      ∑ i, ((θ i p.q).comp qproj).smulRight ((Letter.ang i).dir.D f p) := by
  rw [D_N, inv_smul_smul₀ hx]
  refine ContinuousLinearMap.ext fun (ξ : Pt) => ?_
  have eq : ξ.t • Dir.T.val p + ξ.x • Dir.X.val p + (0, ξ.q) = ξ := by
    apply Prod.ext
    · apply Prod.ext <;> simp [Dir.T, Dir.X, Dir.const]
    · simp [Dir.T, Dir.X, Dir.const, Pt.q]
  rw [add_apply, add_apply, sum_apply]
  have e := congrArg (fderiv ℝ f p) eq
  rw [map_add, map_add, map_smul, map_smul, angular_deriv hq] at e
  exact e.symm

/-! ## Commutation with horizontal and principal derivatives -/

namespace Dir

def horizontal (second : Bool) : Q →L[ℝ] Q :=
  let L : Q →L[ℝ] Q :=
    { toFun := AP.horiz
      map_add' := AP.horiz_add
      map_smul' := AP.horiz_real_smul
      cont := AP.contDiff_horiz (m := 0) |>.continuous }
  cond second (Complex.I • L) L

theorem horiz_qsq (b : Bool) (q : Q) (c s : ℝ) :
    qsq (c • q + (2*s) • horizontal b q) = (s^2+c^2) * qsq q := by
  cases b <;> vring

private theorem spin_horizontal (a) (b : Bool) (q : Q) :
    AP.spinCross a (horizontal b q) = horizontal b (AP.spinCross a q) := by
  cases b <;> apply AP.spin_qext <;> vring

private theorem axis_horizontal (i : Fin 4) (b : Bool) (q : Q) :
    axis i (horizontal b q) = horizontal b (axis i q) := by
  cases i using Fin.cases
  · rfl
  · exact spin_horizontal _ b q

def H (b : Bool) := ang (horizontal b)

def H₁ := H false
def H₂ := H true

theorem H₁_val (p : Pt) : H₁.val p = (0, AP.horiz p.q) := rfl
theorem H₂_val (p : Pt) : H₂.val p = (0, Complex.I • AP.horiz p.q) := rfl

/-- The affine field commutes with all letters. -/
def Commuting (d : Dir) : Prop :=
  ∀ a : Letter, ∀ p, a.dir.lin (d.val p) = d.lin (a.dir.val p)

theorem T_commuting : T.Commuting := by
  rintro (_|_|i) p
  · rfl
  · rfl
  · exact Prod.ext rfl (map_zero (axis i))

theorem N_commuting : N.Commuting := by
  rintro (_|_|i) p
  · rfl
  · rfl
  · exact Prod.ext rfl (map_zero (axis i))

theorem H_commuting (z : Bool) : (H z).Commuting := by
  rintro (_|_|i) p
  · exact Prod.ext rfl (map_zero (horizontal z)).symm
  · exact Prod.ext rfl (map_zero (horizontal z)).symm
  · exact Prod.ext rfl (axis_horizontal i z p.q)

end Dir

end

/-! ## Norm estimates up to constants -/

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- `x ◁ A`: a bound on x up to constants. -/
def Costs (x : Hy E) (A : Hy ℝ) : Prop := ‖x‖ ≲ A

scoped infix:50 " ◁ " => Costs

namespace Costs

variable {e : E} {x y z : Hy E} {A B : Hy ℝ}

theorem bound (h : x ◁ A) : ‖x‖ ≲ A := h

theorem mono (h : x ◁ A) (hab : A ≲ B) : x ◁ B := h.bound.trans hab

theorem congr (h : x ◁ A) (he : Ev (y = x)) : y ◁ A :=
  (Bound.of_ev_eq (he.mono fun he => congrArg norm he)).trans h

theorem of_le (h : Ev (‖x‖ ≤ A)) : x ◁ A :=
  Bound.of_le (.of_forall (norm_nonneg _)) h

theorem zero : (0 : Hy E) ◁ A :=
  (Bound.of_ev_eq (.of_forall (norm_zero (E := E)))).trans .zero

theorem of_real (h : A ≲ B) : A ◁ B := h.abs

theorem real (h : A ◁ B) : A ≲ B := (abs_same _).2.trans h

theorem add (h : x ◁ A) (g : y ◁ A) : x + y ◁ A :=
  (of_le (.of_forall (norm_add_le ..))).mono (h.bound.add g)

theorem sub (h : x ◁ A) (g : y ◁ A) : x - y ◁ A :=
  (of_le (.of_forall (norm_sub_le ..))).mono (h.bound.add g)

theorem sum {ι : Type} {f : Hy (ι → E)} {s : Finset ι}
    (h : ∀ i ∈ s, f i ◁ A) : (∑ i ∈ s, f i) ◁ A :=
  (of_le (.of_forall (norm_sum_le ..))).mono (Bound.sum h)

theorem via (h : x - y ◁ A) (g : y ◁ A) : x ◁ A :=
  (h.add g).congr (.of_forall (sub_add_cancel ..).symm)

theorem trans (h : x - y ◁ A) (g : y - z ◁ A) : x - z ◁ A :=
  (h.add g).congr (.of_forall (sub_add_sub_cancel ..).symm)

theorem symm (h : x - y ◁ A) : y - x ◁ A :=
  (of_le (.of_forall (norm_sub_rev ..).le)).mono h

theorem sub_of_eq (he : Ev (x = y)) : x - y ◁ A :=
  zero.congr (he.mono fun e => sub_eq_zero.mpr e)

theorem prod {y : Hy F} (h : x ◁ A) (g : y ◁ A) : (x, y) ◁ A :=
  (of_le (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))))).mono (h.bound.add g)

theorem near_zero (hx : x ◁ A) (ha : A ≺ 1) : Near (𝓝 0) x := by
  rw [near_nhds_iff]
  simpa only [dist_zero_right] using hx.bound.trans_strict ha

theorem of_near (hx : Near (𝓝 e) x) : x ◁ 1 := by
  obtain ⟨C, -, h⟩ := hx.bounded
  exact (of_le (h.mono (fun h => h.le))).mono (.const C)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

variable {s : E → F}

theorem gap (hs : ContDiffAt ℝ ∞ s e) (hx : Near (𝓝 e) x) (hy : Near (𝓝 e) y) :
    s x - s y ◁ ‖x-y‖ := by
  obtain ⟨C, t, ht, h⟩ := (hs.of_le (by simp)).exists_lipschitzOnWith
  refine (of_le ?_).mono (Bound.rfl.const_mul C)
  filter_upwards [hx.mem ht, hy.mem ht] with _ hx hy
  exact h.norm_sub_le hx hy

theorem gap_zero (h : x ◁ A) (hs : ContDiffAt ℝ ∞ s e) (hx : Near (𝓝 e) x) :
    s x - s 0 ◁ A := by
  by_cases ha : 1 ≲ A
  · exact ((of_near (hx.map_nhds hs.continuousAt)).sub (of_near (.const _))).mono ha
  · obtain rfl := hx.unique (h.near_zero ha)
    exact (gap hs hx (.const _)).mono (by simpa only [sub_zero] using h.bound)

theorem act {L : Hy (E →L[ℝ] F)} (h : L ◁ A) (g : x ◁ B) : L x ◁ A * B :=
  (of_le (.of_forall (L.le_opNorm _))).mono (h.bound.mul g)

theorem act_one {L : Hy (E →L[ℝ] F)} (h : L ◁ 1) (g : x ◁ A) : L x ◁ A :=
  (h.act g).mono (.of_ev_eq (.of_forall (one_mul _)))

theorem map (h : x ◁ A) (L : E →L[ℝ] F) : L x ◁ A :=
  (of_le (.of_forall (L.le_opNorm _))).mono (h.bound.const_mul _)

theorem smul {r : Hy ℝ} (h : r ≲ A) (g : x ◁ B) : r • x ◁ A * B :=
  (of_le (.of_forall (norm_smul ..).le)).mono ((of_real h).bound.mul g)

theorem of_smul {r : Hy ℝ} (hr : Ev (r ≠ 0)) (h : r • x ◁ r * A) : x ◁ A :=
  ((smul (Bound.refl r⁻¹) h).mono
    (.of_ev_eq (hr.mono fun hr => inv_mul_cancel_left₀ hr _))).congr
      (hr.mono fun hr => (inv_smul_smul₀ hr _).symm)

theorem scale (h : x ◁ A) (c : ℝ) : c • x ◁ A :=
  (smul (.const c) h).mono (.of_ev_eq (.of_forall (one_mul _)))

end Costs

/-! ## Comparing principal and frame derivatives -/

variable {A : Hy ℝ} [NormedSpace ℝ E]

theorem regular_near {p : Hy Pt} (hp : Ev p.Regular) :
    ∃ q : Q, q ≠ 0 ∧ Near (𝓝 q) p.q := by
  obtain ⟨q, hq⟩ := exists_near_of_norm_le (hp.mono fun h => h.2)
  have h := (Near.const _).le hq.norm (hp.mono fun h => h.1)
  exact ⟨q, norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h), hq⟩

namespace Dir

/-- Principal *conormal* directions in the PDE (we treat ∂x separately). -/
inductive Principal : Dir → Prop
  | n : Principal N
  | t : Principal T
  | h {z} : Principal (H z)

theorem Principal.comm {r : Dir} (hr : Principal r) : r.Commuting := by
  cases hr
  · exact N_commuting
  · exact T_commuting
  · exact H_commuting _

variable {p : Hy Pt} {v : Hy (Pt → E)}

theorem cost_H (hp : Ev p.Regular)
    (h : ∀ i, (Letter.ang i).dir.D v p ◁ A) {z : Bool} :
    (H z).D v p ◁ A := by
  obtain ⟨q, hq, he⟩ := regular_near hp
  let L := horizontal z
  have eq : Ev ((H z).D v p =
      ∑ i, θ i p.q (L p.q) • (Letter.ang i).dir.D v p) :=
    (he.ev_ne (.const _) hq).mono fun hn => angular_deriv hn v _
  refine (Costs.sum ?_).congr eq
  intro i _
  have hθ := he.map_nhds (θ_cd i (n := 0) hq).continuousAt
  have hL := he.map_nhds L.continuous.continuousAt
  exact (Costs.smul (Costs.of_near (hθ.clm_apply hL)).real (h i)).mono
    (.of_ev_eq (.of_forall (one_mul _)))

theorem Principal.cost {r : Dir} (hr : Principal r) (hp : Ev p.Regular)
    (h : ∀ a : Letter, a.dir.D v p ◁ A) : r.D v p ◁ A := by
  cases hr
  · exact h .n
  · exact h .t
  · exact cost_H hp (fun i => h (.ang i))

end Dir

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy
