module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Along
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorSecondChain

-- end internal

/-!
# Second fundamental form and constraints of an immersed hypersurface

Transformation laws and Weingarten formula, then the hypersurface setting
`HypersurfaceAt` with timelike normal. We derive Codazzi, and contract
Gauss and Codazzi to relate constraints to the ambient Einstein tensor.
`Along` has common setup with `Naturality` (including the Gauss formula).

Sign convention: restricted to tangent vectors, the Lie derivative of
the metric along a normal is twice `second` (`lie_pull_normal`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

open scoped TensRing

open Filter Topology

/-! ## Any codimension -/

-- begin internal

open Along (D)

private theorem orth_pd {d e : ℕ} {x : X d} {F : X d → X e} {g : Mat e} {n : X e}
    (ho : ∀ v, g.bil n ((jac F x).mv v) = 0) (j : Fin d) :
    g.bil n (pd j F x) = 0 := by
  have eq : pd j F x = (jac F x).mv (axis (X d) j) :=
    funext fun _ => (Mat.mv_axis_apply (jac F x) j _).symm
  rw [eq, ho]

-- end internal

variable {d e : ℕ} {x : X d}

section General

variable {F : X d → X e} {g : X e → Mat e}

theorem second_symm (hF : CAt 2 F x) (hg : MetricAt 1 g (F x)) (n : X e) :
    (second F g x n).Symm := /-impl-/ by
  intro i j
  rw [Along.second_eq, Along.second_eq, Along.symm hF hg]

-- begin internal

/-- Chain rule for the ambient second covariant derivative. -/
private theorem D_comp {m : ℕ} {φ : X m → X d} {z : X m}
    (hF : CAt 2 F (φ z)) (hφ : CAt 2 φ z) (i j : Fin m) :
    D (F ∘ φ) g i (pd j (F ∘ φ)) z =
      (jac F (φ z)).mv (pd i (pd j φ) z) +
        fun c => ∑ a, ∑ b, jac φ z a i * jac φ z b j * D F g a (pd b F) (φ z) c := by
  have C (i : Fin m) : pd i (F ∘ φ) z = ∑ a, pd i φ z a • pd a F (φ z) :=
    pd_comp i (hF.diff (by decide)) (hφ.diff (by decide))
  funext c
  simp only [D, Mat.mv, Mat.bil, pd_pd_comp hF hφ, C, jac_apply, Function.comp_apply,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

-- end internal

theorem second_precomp {m : ℕ} {φ : X m → X d} {z : X m} {n : X e}
    (hF : CAt 2 F (φ z)) (hφ : CAt 2 φ z)
    (ho : ∀ v, (g (F (φ z))).bil n ((jac F (φ z)).mv v) = 0) :
    second (F ∘ φ) g z n = (second F g (φ z) n).pull (jac φ z) := /-impl-/ by
  funext i j
  rw [Along.second_eq, D_comp hF hφ, Function.comp_apply, Mat.bil_add_right, ho]
  simp only [Mat.pull_apply, Along.second_eq]
  unfold Mat.bil
  tens_ring

theorem second_postcomp {ψ : X e → X e} {g' : X e → Mat e}
    (hψ : CAt 2 ψ (F x)) (hF : CAt 2 F x) (hne : (jac ψ (F x)).det ≠ 0)
    (hg : g (F x) = pullMetric ψ g' (F x))
    (hΓ : christ g (F x) = pullChrist ψ (F x) (christ g' (ψ (F x)))) (n : X e) :
    second (ψ ∘ F) g' x ((jac ψ (F x)).mv n) = second F g x n := /-impl-/ by
  funext i j
  rw [Along.second_eq, Along.second_eq, hg, pullMetric, Mat.pull_bil]
  apply congrArg (fun v => -(g' (ψ (F x))).bil ((jac ψ (F x)).mv n) v)
  rw [D_comp hψ hF]
  funext c
  unfold D
  simp only [pd_pd_of_pullChrist hne hΓ, Pi.add_apply, Pi.sub_apply, jac_apply]
  unfold Mat.mv Mat.bil
  tens_ring

theorem second_weingarten {n : X d → X e} (hF : CAt 2 F x) (hg : MetricAt 1 g (F x))
    (hn : CAt 1 n x)
    (ho : ∀ᶠ y in 𝓝 x, ∀ v, (g (F y)).bil (n y) ((jac F y).mv v) = 0) (i j : Fin d) :
    second F g x (n x) i j = (g (F x)).bil
      (fun a => pd i n x a + (christ g (F x) a).bil (pd i F x) (n x)) (pd j F x) := /-impl-/ by
  have e : (fun y => (g (F y)).bil (n y) (pd j F y)) =ᶠ[𝓝 x] fun _ => 0 :=
    ho.mono fun _ hy => orth_pd hy j
  have h := pd_congr i e
  rw [Along.metric (hF.lower (by decide)) hg hn (hF.pd j le_rfl), pd_const,
    ← eq_neg_iff_add_eq_zero] at h
  exact h.symm

theorem lie_pull_normal {V : X e → X e} (hF : CAt 2 F x) (hg : MetricAt 1 g (F x))
    (hV : CAt 1 V (F x))
    (ho : ∀ᶠ y in 𝓝 x, ∀ v, (g (F y)).bil (V (F y)) ((jac F y).mv v) = 0) :
    pullMetric F (lie V g) x = (2 : ℝ) • second F g x (V (F x)) := /-impl-/ by
  funext i j
  have h1 : CAt 1 F x := hF.lower (by decide)
  have e := second_weingarten hF hg (n := fun y => V (F y)) (hV.comp x h1) ho
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, two_mul]
  conv_rhs =>
    rhs
    rw [second_symm hF hg _ i j]
  rw [e, e]
  simp only [pullMetric_apply, lie_nablaV hg,
    pd_comp _ (hV.diff le_rfl) (h1.diff le_rfl), nablaV, Mat.bil,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Axes.coord_pi]
  tens_ring [hg.isMetric.symm]

end General

/-! ## Codimension one with timelike normal -/

theorem Mat.inv_decomp {g : Mat (d+1)} {A : Mat (d+1) d} {n : X (d+1)}
    (hg : g.IsMetric) (hd : (g.pull A).det ≠ 0)
    (hu : g.bil n n = -1) (ho : ∀ v, g.bil n (A.mv v) = 0) (a b : Fin (d+1)) :
    g.inv a b = (∑ i, ∑ j, A a i * A b j * (g.pull A).inv i j) - n a * n b := /-impl-/ by
  -- B has as columns n and the columns of A. Write down an inverse via metric duality.
  let h := g.pull A
  let B : Mat (d+1) := fun a => Fin.cons (n a) (A a)
  let C : Mat (d+1) := Fin.cons (fun a => -n a) (h.inv.mm A.tp)
  have orth (j : Fin d) : ∑ a, ∑ b, g a b * n a * A b j = 0 := by
    simpa only [bil, mv_axis_apply] using ho (axis (X d) j)
  have eval (i j : Fin d) : ∑ a, ∑ b, g a b * A a i * A b j = h i j :=
    (g.pull_eq_bil A i j).symm
  have hl : (C.mm g).mm B = one (d+1) := by
    have hi := inv_mm_sum (A := h) hd
    unfold bil at hu
    funext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    all_goals
      simp only [C, B, mm, Fin.cons_zero, Fin.cons_succ, tp_apply, one, Fin.succ_ne_zero,
        Ne.symm (Fin.succ_ne_zero _), Fin.succ_inj, ↓reduceIte]
    · tens_ring [hu]
    · tens_ring [orth]
    · tens_ring [orth, hg.symm]
    · tens_ring [eval, hi]
  have hr : (B.mm C).mm g = one (d+1) := by
    rw [mm_assoc, ← inv_eq_left_inv hl, mm_inv (det_ne_of_left_inv hl)]
  rw [inv_eq_left_inv hr, mm_apply, Fin.sum_univ_succ]
  change _ = ∑ i, ∑ j, A a i * A b j * h.inv i j - n a * n b
  simp only [B, C, Fin.cons_zero, Fin.cons_succ, mm_apply, tp_apply]
  tens_ring

/-- Local setup for Gauss–Codazzi, with unit normal of norm squared −1. -/
structure HypersurfaceAt (F : X d → X (d+1)) (g : X (d+1) → Mat (d+1))
    (n : X d → X (d+1)) (x : X d) : Prop where
  reg : CAt 3 F x
  metric : MetricAt 2 g (F x)
  det : (pullMetric F g x).det ≠ 0
  reg_normal : CAt 1 n x
  unit : ∀ᶠ y in 𝓝 x, (g (F y)).bil (n y) (n y) = -1
  ortho : ∀ᶠ y in 𝓝 x, ∀ v, (g (F y)).bil (n y) ((jac F y).mv v) = 0

namespace HypersurfaceAt

variable {F : X d → X (d+1)} {g : X (d+1) → Mat (d+1)} {n : X d → X (d+1)}

local notation "h" => pullMetric F g
local notation "K" => fun y => second F g y (n y)

variable (H : HypersurfaceAt F g n x)
include H

-- begin internal

private theorem f2 : CAt 2 F x := H.reg.lower (by decide)

private theorem g1 : MetricAt 1 g (F x) := H.metric.lower (by decide)

private theorem h1 : MetricAt 1 h x := H.g1.pull_of_det H.f2 H.det

private theorem split : Along.Split F g x (n x) :=
  Mat.inv_decomp H.metric.isMetric H.det H.unit.self_of_nhds H.ortho.self_of_nhds

private theorem k1 : CAt 1 K x :=
  second_reg H.reg H.metric.reg H.metric.det H.reg_normal

private theorem ks : ∀ᶠ y in 𝓝 x, (K y).Symm := by
  filter_upwards [H.f2.ev (by decide), H.reg.continuousAt (H.g1.ev (by decide))]
    with y hF hg
  exact second_symm hF hg _

-- end internal

theorem gauss (a b i j : Fin d) :
    (riem g (F x)).pull (jac F x) a b i j =
      riem h x a b i j + K x a i * K x b j - K x a j * K x b i := /-impl-/ by
  rw [Along.gauss H.reg H.metric H.det H.split]
  tens_ring [H.ks.self_of_nhds]

theorem codazzi (b i j : Fin d) :
    (riem g (F x)).eval (n x) (pd b F x) (pd i F x) (pd j F x) =
      nabla2 h K x j i b - nabla2 h K x i j b := /-impl-/ by
  have un (i : Fin d) : (g (F x)).bil (D F g i n x) (n x) = 0 := by
    have e : (fun y => (g (F y)).bil (n y) (n y)) =ᶠ[𝓝 x] fun _ => -1 := H.unit
    have r := pd_congr i e
    rw [Along.metric (H.reg.lower (by decide)) H.g1 H.reg_normal H.reg_normal, pd_const,
      H.metric.isMetric.symm.bil (n x)] at r
    linarith only [r]
  have wn (i k : Fin d) : (g (F x)).bil (D F g i n x) (pd k F x) = K x i k :=
    (second_weingarten H.f2 H.g1 H.reg_normal H.ortho i k).symm
  have dk (i j : Fin d) :
      pd i (fun y => (g (F y)).bil (n y) (D F g j (pd b F) y)) x = -pd i K x j b := by
    have e : (fun y => (g (F y)).bil (n y) (D F g j (pd b F) y)) =
        (fun y => -K y j b) := by
      simp only [Along.second_eq, neg_neg]
    rw [e, pd_neg, pd_mat_entry i (H.k1.diff le_rfl)]
  rw [Along.riem_slot H.f2 H.metric (H.reg.pd b le_rfl) H.reg_normal, dk, dk]
  unfold Mat.bil at un wn ⊢
  unfold nabla2
  tens_ring [Along.split_D H.f2 H.g1 H.det H.split, un, wn, christ_symm H.h1]

/-! Contract twice tangentially in Gauss, respectively once in Codazzi.
Each time, evaluate our contraction T intrinsically using that equation,
and ambiently using the splitting formula for the inverse metric. -/

theorem hamilton_ein :
    hamilton h K x = 2 * (ein g (F x)).bil (n x) (n x) := /-impl-/ by
  let T := ∑ a, ∑ b, ∑ i, ∑ j, (h x).inv a i * (h x).inv b j *
    (riem g (F x)).pull (jac F x) a b i j
  apply Eq.trans (b := T)
  · unfold T hamilton scal Mat.trace Mat.pair
    tens_ring [H.gauss, ric_riem H.det, H.ks.self_of_nhds, H.h1.isMetric.inv.symm]
  · rw [ein, Mat.sub_bil, Mat.smul_bil, H.unit.self_of_nhds, smul_eq_mul]
    simp only [T, Arr4.pull, jac_col]
    unfold scal Mat.trace Arr4.eval Mat.bil
    tens_ring [H.split, riem_skew_left H.metric, riem_skew_right g (F x),
      H.h1.isMetric.inv.symm, ric_riem H.metric.det]

theorem momentum_ein (j : Fin d) :
    momentum h K x j = (ein g (F x)).bil (n x) (pd j F x) := /-impl-/ by
  let T := - ∑ b, ∑ i, (h x).inv b i *
    (riem g (F x)).eval (n x) (pd b F x) (pd i F x) (pd j F x)
  apply Eq.trans (b := T)
  · simp only [T, H.codazzi, momentum_eq H.h1 H.k1, Pi.sub_apply, gradCov,
      pd_trace_nabla H.h1 H.k1]
    unfold div2 Mat.trace
    tens_ring [nabla2_symm h H.ks, H.h1.isMetric.inv.symm]
  · rw [ein, Mat.sub_bil, Mat.smul_bil, orth_pd H.ortho.self_of_nhds, smul_zero, sub_zero]
    unfold T Arr4.eval Mat.bil
    tens_ring [H.split, riem_skew_left H.metric, H.h1.isMetric.inv.symm, ric_riem H.metric.det]

theorem constraints_iff (Λ : ℝ) :
    ConstraintsAt Λ h K x ↔ (ein g (F x) + Λ • g (F x)).mv (n x) = 0 := /-impl-/ by
  let w := (ein g (F x) + Λ • g (F x)).mv (n x)
  have eval (v : X (d+1)) : v ⬝ᵥ w =
      (ein g (F x)).bil (n x) v + Λ * (g (F x)).bil (n x) v := by
    dsimp only [w]
    rw [← Mat.bil_eq_dot, Mat.add_bil, Mat.smul_bil, smul_eq_mul,
      (ein_symm H.metric).bil, H.metric.isMetric.symm.bil]
  have ham : hamilton h K x = 2 * Λ ↔ n x ⬝ᵥ w = 0 := by
    rw [H.hamilton_ein, eval, H.unit.self_of_nhds]
    constructor <;> intro e <;> linarith only [e]
  have mom (j : Fin d) : momentum h K x j = pd j F x ⬝ᵥ w := by
    rw [H.momentum_ein, eval, orth_pd H.ortho.self_of_nhds, mul_zero, add_zero]
  change ConstraintsAt Λ h K x ↔ w = 0
  rw [ConstraintsAt, ham]
  constructor
  · rintro ⟨hn, hm⟩
    have ht (j : Fin d) : pd j F x ⬝ᵥ w = 0 := (mom j).symm.trans (congrFun hm j)
    apply Mat.mv_injective H.metric.isMetric.inv.det
    rw [Mat.mv_zero]
    funext a
    rw [Pi.zero_apply]
    unfold Mat.mv
    unfold dotProduct at hn ht
    tens_ring [H.split, ht, hn]
  · intro hw
    constructor
    · simp [hw]
    · funext j
      simp [mom, hw]

end HypersurfaceAt

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
