module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantChallenge
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Envelope
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.RenewShort
public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates

/-!
# Stretching a comparison

Given a pair of rows, we want to try a third row, on which
the usual (absolute-error) estimates, such as the Taylor
formula, may be more useful.

Stretch the short comparison of length σ to length L.
This file handles controls: we achieve exact secant alignment
on the *effective* controls. When L = σ we keep the short-end
input itself (not just through effective equivalence).
-/

open OAI.Analysis
open AsymptoticField.SeparatedParameters Calculus.JetBounds
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open PhysicalCascade
open scoped AsymptoticField.Hyperfinite NormEstimates VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.Calendar StableCascade.Mesh ReturningProfiles Set
open scoped Analysis.VectorCalculus.FastVector ContDiff

/-! ## Straight wires -/

structure Ruler where
  σ : ℝ
  L : ℝ
  pos : 0 < σ
  pair : σ ≤ L
  cap : L ≤ 1

namespace Ruler
variable (r : Ruler)

theorem L_pos : 0 < r.L := r.pos.trans_le r.pair

def price : Sec where
  t := r.σ / r.L
  cost
    | .fst => r.σ
    | .snd => r.L
  d := r.σ * r.L
  t_pos := div_pos r.pos r.L_pos
  t_le := (div_le_one r.L_pos).mpr r.pair
  cost_pos
    | .fst => r.pos
    | .snd => r.L_pos
  sq_fst := by rw [pow_two]; exact mul_le_mul_of_nonneg_left r.pair r.pos.le
  sq_snd := by
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ r.L_pos.ne']

theorem small : r.price.Small 1 :=
  ⟨fun
    | .fst => r.pair.trans r.cap
    | .snd => r.cap,
    (mul_le_of_le_one_left r.L_pos.le (r.pair.trans r.cap)).trans r.cap⟩

/-- Price at the port radius. -/
abbrev early [Scale] [Params] (i : ℕ) :=
  r.price.scale (Mesh.outer i) (scalePower_pos ..)

variable {E : Type*}

section
variable [AddCommGroup E] [Module ℝ E]

/-- The longer tip. -/
def far (y x : E) : E := y + (r.L / r.σ) • (x - y)

theorem far_same (e : r.L = r.σ) (y x : E) : r.far y x = x := by
  rw [far, e, div_self r.pos.ne', one_smul, add_sub_cancel]

def Straight (f : Fork → E) : Prop :=
  f (.tip .snd) = r.far (f .base) (f (.tip .fst))

variable {r} {f : Fork → E}

theorem Straight.chg_snd (h : r.Straight f) :
    chg .snd f = (r.L / r.σ) • chg .fst f := by
  rw [chg, h, far, add_sub_cancel_left]; rfl

theorem Straight.zero (h : r.Straight f) :
    bend (r.σ / r.L) f = 0 := by
  rw [bend, h.chg_snd, smul_smul, ← inv_div r.σ, mul_inv_cancel₀ (div_pos r.pos r.L_pos).ne',
    one_smul, sub_self]

end

theorem stretch (M : ℝ) :
    ‖r.L / r.σ‖ * (r.σ * M) = r.L * M := by
  rw [Real.norm_eq_abs, abs_of_pos (div_pos r.L_pos r.pos),
    ← mul_assoc, div_mul_cancel₀ _ r.pos.ne']

section
variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]
variable {A D : ℝ}

theorem norm_far {y x : E} (h₀ : ‖y‖ ≤ A) (h : ‖x - y‖ ≤ r.σ * D) (hD : 0 ≤ D) :
    ‖r.far y x‖ ≤ A + D := by
  refine (norm_add_le ..).trans (add_le_add h₀ ((norm_smul_le ..).trans ?_))
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
    ((r.stretch D).trans_le (mul_le_of_le_one_left hD r.cap))

theorem Straight.bill {r} [Scale] [Params] {i : ℕ} {f : Fork → E} {M : ℝ}
    (h : Straight r f) (hM : 0 ≤ M) (hd : ‖chg .fst f‖ ≤ r.σ * D)
    (pay : D ≤ Mesh.outer i * M) :
    (r.early i).Bill M f where
  diff l := by
    have h₁ : ‖chg l f‖ ≤ r.price.cost l * D := by
      cases l
      · exact hd
      · rw [h.chg_snd, norm_smul]
        exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq (r.stretch D)
    exact h₁.trans ((mul_le_mul_of_nonneg_left pay (r.price.cost_pos l).le).trans_eq
      (mul_assoc ..).symm)
  defect := by
    show ‖bend (r.σ / r.L) f‖ ≤ _
    rw [h.zero, norm_zero]; exact mul_nonneg (r.early i).d_pos.le hM

end

/-! ## Velocity and edit budgets -/

variable [Scale] [p : Params] {i : ℕ}

/-- Costs A (absolute), D (discrepancy), C (clip), M (wire). -/
private structure Margin (i : ℕ) (A D C M : ℝ) : Prop where
  Dnn : 0 ≤ D
  Mnn : 0 ≤ M
  start : A + A ≤ D
  clip : A + D ≤ C
  pay : D ≤ Mesh.outer i * M

section
variable {A D C M : ℝ}

private theorem far_jet {y x : Flow} (mrg : Margin i A D C M)
    (h₀ : JetBoundOn (m+2) 1 1 y univ A)
    (h : JetBoundOn (m+1) 1 1 (x - y) univ (r.σ * D)) :
    JetBoundOn m 1 1 (r.far y x) univ C := by
  refine ((h₀.order (show m ≤ _ by decide)).add ((h.const_smul (r.L / r.σ)).order (by decide))).weaken ?_
  rw [r.stretch]
  exact (add_le_add le_rfl (mul_le_of_le_one_left mrg.Dnn r.cap)).trans mrg.clip

private theorem Margin.cap (h : Margin i A D C M) : A ≤ C :=
  (le_add_of_nonneg_right h.Dnn).trans h.clip

theorem Straight.jets {r} {f : Fork → Flow} (h : Straight r f)
    (cap : A ≤ C) (hM : 0 ≤ M) (h₀ : JetBoundOn (m+2) 1 1 (f .base) univ A)
    (hd : JetBoundOn (m+1) 1 1 (chg .fst f) univ (r.σ * D)) (pay : D ≤ Mesh.outer i * M) :
    (r.early i).Jets (m+2) (m+1) m C M f univ where
  base := h₀.weaken cap
  diff l := by
    have h₁ : JetBoundOn (m+1) 1 1 (chg l f) univ (r.price.cost l * D) := by
      cases l
      · exact hd
      · rw [h.chg_snd]
        exact (hd.const_smul _).weaken (r.stretch D).le
    exact h₁.weaken ((mul_le_mul_of_nonneg_left pay (r.price.cost_pos l).le).trans_eq
      (mul_assoc ..).symm)
  defect := by
    show JetBoundOn _ _ _ (bend (r.σ / r.L) f) _ _
    rw [h.zero]
    exact fun _ _ => JetBoundAt.zero.weaken (mul_nonneg (r.early i).d_pos.le hM)

end

section
variable [Separated p] [Tropical.Funded i]

private theorem wind :
    Margin i (high 956.2 i)⁻¹ (high 956.1 i)⁻¹ (high 956 i)⁻¹ (high 955 i)⁻¹ := by
  constructor
  · exact (inv_pos.mpr (scalePower_pos ..)).le
  · exact (inv_pos.mpr (scalePower_pos ..)).le
  · bank []
  · bank []
  · unfold Mesh.outer
    bank []

private theorem core :
    Margin i (chilly 0.0028 i) (chilly 0.0026 i) (chilly 0.0025 i) (chilly 0.0025 i) := by
  unfold chilly
  constructor
  · exact (Real.exp_pos _).le
  · exact (Real.exp_pos _).le
  · bank []
  · bank []
  · unfold Mesh.outer
    bank []

private theorem marker :
    Margin i (Real.exp (-(xFund i ^ (0.992 : ℝ)))) (Real.exp (-(xFund i ^ (0.991 : ℝ))))
      (Real.exp (-(xFund i ^ (0.99 : ℝ)))) (Real.exp (-(xFund i ^ (0.985 : ℝ)))) := by
  have eq (a : ℝ) : xFund i ^ a = scalePower (p.S 165 * a) i :=
    (Real.rpow_mul (Scale.pos i).le _ _).symm
  simp only [eq]
  constructor
  · exact (Real.exp_pos _).le
  · exact (Real.exp_pos _).le
  · bank []
  · bank []
  · unfold Mesh.outer
    bank []

end

section
omit [Scale] p

variable {y x : Flow}

private theorem far_smooth (h₀ : ContDiff ℝ ∞ y) (h : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (r.far y x) :=
  h₀.add ((h.sub h₀).const_smul (r.L / r.σ))

private theorem far_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Flow → VectorCalculus.R3 → F} {A : Fin 3 → VectorCalculus.R3 →L[ℝ] F}
    (op : VectorCalculus.IsDiffOp D A)
    (h₀ : ContDiff ℝ ∞ y) (h : ContDiff ℝ ∞ x) (z) :
    D (r.far y x) z = r.far (D y z) (D x z) := by
  have dy := h₀.differentiable (by decide) z
  have dx := h.differentiable (by decide) z
  unfold far
  rw [op.add_pi dy ((dx.sub dy).const_smul _), op.const_smul_pi, Pi.smul_apply, op.sub_pi dx dy]

private theorem far_sol (h₀ : ContDiff ℝ ∞ y) (h : ContDiff ℝ ∞ x)
    (d₀ : VectorCalculus.coordDivergence y = 0) (d : VectorCalculus.coordDivergence x = 0) :
    VectorCalculus.coordDivergence (r.far y x) = 0 := by
  funext z
  rw [r.far_deriv VectorCalculus.coordDivergence_op h₀ h, d₀, d, Pi.zero_apply, far, sub_self, smul_zero, add_zero]

private theorem far_support {s : Set VectorCalculus.R3}
    (h₀ : Function.support y ⊆ s) (h : Function.support x ⊆ s) :
    Function.support (r.far y x) ⊆ s := by
  simp only [Function.support_subset_iff'] at *
  intro z hz
  simp [far, h₀ z hz, h z hz]

end

/-!
## Effective control

`probe`: a ballot for the long tip. When the two lengths coincide
we use the short-tip ballot, else we ask for the exact extrapolation.
Either way we have straightness on every needed component. In
particular filter clearance is only needed on the live markers.
-/

variable [Almanac] [Calendar]

private theorem curl_vent (a j : ℕ) (x y : Ctrl) (z) :
    VectorCalculus.curl (vent i a j x - vent i a j y) z = VectorCalculus.curl (vent i a j x) z - VectorCalculus.curl (vent i a j y) z :=
  VectorCalculus.curl_op.sub_pi ((admits_vent ..).smooth.differentiable (by decide) _)
    ((admits_vent ..).smooth.differentiable (by decide) _)

def probe (i a j : ℕ) (y x : Ctrl) : Ctrl :=
  if r.L = r.σ then x
  else (r.far (vent i a j y) (vent i a j x),
    fun b => r.far (edit i y b) (edit i x b))

theorem probe_same (e : r.L = r.σ) (a j) (y x) : r.probe i a j y x = x := ite_eq_left e

private abbrev chain (i a j) (y x) := Fork.triple y x (r.probe i a j y x)

variable [Markers] [Separated p] [Tropical.Funded i]
variable {a j : ℕ} {y x : Ctrl} (h₀ : CtrlHigh i a j y)
include h₀

/-- The unit test is automatic. -/
theorem start (h₁ : CtrlHigh i a j x) : CtrlStep i a j 1 x y where
  gust hj := by
    rw [one_mul]
    exact (((h₁.gust hj).sub (h₀.gust hj)).order (by decide)).weaken wind.start
  core hj mat z hz := by
    rw [one_mul, curl_vent]
    exact (norm_sub_le_of_le (h₁.core hj mat z hz) (h₀.core hj mat z hz)).trans core.start
  edits _ hl := by
    rw [one_mul]
    exact (((h₁.edits _ hl).sub (h₀.edits _ hl)).order (by decide)).weaken marker.start

variable (hs : CtrlStep i a j r.σ x y)
include hs

omit h₀ [Separated p] [Tropical.Funded i] in
private theorem core_short (hj : Positive i j) (mat : Mature i a j)
    (z) (hz : 0.75 ≤ Almanac.D i (time i a j) z) :
    ‖VectorCalculus.curl (vent i a j x) z - VectorCalculus.curl (vent i a j y) z‖ ≤ r.σ * chilly 0.0026 i := by
  rw [← curl_vent]
  exact hs.core hj mat z hz

private theorem s_vent (hj : Positive i j) :
    r.Straight (fun b => vent i a j (r.chain i a j y x b)) := by
  show vent i a j (r.probe i a j y x) = r.far (vent i a j y) (vent i a j x)
  by_cases ha : a ≤ active
  case neg => simp [vent, ha, far]
  by_cases e : r.L = r.σ
  · rw [probe_same _ e, far_same _ e]
  have vy := admits_vent i a j y
  have vx := admits_vent i a j x
  rw [probe, ite_eq_right e, vent]
  refine ite_eq_left ⟨ha, ⟨r.far_smooth vy.smooth vx.smooth,
    r.far_sol vy.smooth vx.smooth vy.sol vx.sol,
    r.far_support vy.support vx.support, r.far_jet wind (h₀.gust hj) (hs.gust hj), ?_⟩⟩
  intro z mat hz
  rw [r.far_deriv VectorCalculus.curl_op vy.smooth vx.smooth]
  exact (r.norm_far (h₀.core hj mat z hz) (r.core_short hs hj mat z hz)
    core.Dnn).trans core.clip

private theorem s_edit {l} (hl : Live i a j l) :
    r.Straight (fun b => edit i (r.chain i a j y x b) l) := by
  show edit i (r.probe i a j y x) l = r.far (edit i y l) (edit i x l)
  by_cases e : r.L = r.σ
  · rw [probe_same _ e, far_same _ e]
  have vy := admits_edit i y l
  have vx := admits_edit i x l
  rw [probe, ite_eq_right e, edit]
  exact ite_eq_left ⟨r.far_smooth vy.smooth vx.smooth, r.far_sol vy.smooth vx.smooth vy.sol vx.sol,
    r.far_support vy.support vx.support, r.far_jet marker (h₀.edits _ hl) (hs.edits _ hl)⟩

/-- At a knot: full wiring budget and effective chord identities. -/
theorem control :
    (r.early i).Cabling i a j (Fork.triple y x (r.probe i a j y x)) ∧
    CtrlAffine i a j (r.σ / r.L) (Fork.triple y x (r.probe i a j y x)) := by
  have V := r.s_vent h₀ hs
  have E l := r.s_edit h₀ hs (l := l)
  refine ⟨⟨fun hj => (V hj).jets wind.cap wind.Mnn (h₀.gust hj) (hs.gust hj) wind.pay, ?_,
    fun _ hl => (E _ hl).jets marker.cap marker.Mnn (h₀.edits _ hl) (hs.edits _ hl) marker.pay⟩,
    ⟨fun hj => (V hj).zero, fun _ hl => (E _ hl).zero⟩⟩
  intro hj mat z hz
  refine Straight.bill ?_ core.Mnn (r.core_short hs hj mat z hz) core.pay
  exact (congrArg (fun f => VectorCalculus.curl f z) (V hj)).trans
    (r.far_deriv VectorCalculus.curl_op (admits_vent ..).smooth (admits_vent ..).smooth _)

end Ruler
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
