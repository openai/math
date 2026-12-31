module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale

-- end internal

/-!
# Identities of differential geometry

First-order facts; curvature symmetries, Einstein condition; commutators
and Bianchi. Concrete, pointwise, with regularity hypotheses.

Many identities (especially higher-order ones) are transferred: lift the fields to formal jets at x (`Diff.exists_pair`,
etc.), rewrite both sides in terms of differential-ring operations
on those jets using `Bridge`, then apply the identity for that ring
(`take_jet_value` does the final extraction at order 0). E.g.,
`Diff.matches_nabla1 1` computes through order 1 a covariant derivative;
`.val` gets the identity at order 0. In such arguments, `.lower` simply
truncates a matching result to the requested order.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

open scoped PD TensRing

open Filter Topology

variable {d : ℕ} {x : X d} {g T : X d → Mat d}
  {f : X d → ℝ} {ω V : X d → X d}

-- begin internal

open scoped Diff
local notation "Δ" => Diff.jet (Fin d) ℝ

-- end internal

theorem pd_symm (hT : ∀ᶠ y in 𝓝 x, (T y).Symm) (i : Fin d) :
    (pd i T x).Symm := /-impl-/ by
  by_cases h : DifferentiableAt ℝ T x
  · rw [Mat.symm_iff_tp, ← pd_tp i h]
    exact pd_congr i (hT.mono fun _ hy => hy.tp_eq)
  · rw [pd, fderiv_zero_of_not_differentiableAt h]
    exact Mat.Symm.zero

theorem lie_symm (V : X d → X d) (hT : ∀ᶠ y in 𝓝 x, (T y).Symm) :
    (lie V T x).Symm := /-impl-/ by
  intro i j
  unfold lie
  tens_ring [pd_symm hT, hT.self_of_nhds]

theorem nabla2_symm (g : X d → Mat d)
    (hT : ∀ᶠ y in 𝓝 x, (T y).Symm) (i : Fin d) :
    (nabla2 g T x i).Symm := /-impl-/ by
  intro j k
  unfold nabla2
  tens_ring [pd_symm hT, hT.self_of_nhds]

theorem christ_symm (hg : MetricAt 1 g x) (k : Fin d) :
    (christ g x k).Symm := /-impl-/ by
  intro i j
  unfold christ
  tens_ring [pd_symm hg.symm]

theorem christ_lower (hg : MetricAt 1 g x) (a i j : Fin d) :
    ∑ k, g x a k * christ g x k i j =
      (pd i g x j a + pd j g x i a - pd a g x i j) / 2 := /-impl-/ by
  unfold christ
  tens_ring [Mat.mm_inv_sum hg.det]

theorem pd_metric (hg : MetricAt 1 g x) (i j k : Fin d) :
    pd i g x j k = ∑ a, (christ g x a i j * g x a k + christ g x a i k * g x j a) := /-impl-/ by
  tens_ring [pd_symm hg.symm, hg.isMetric.symm, christ_lower hg]

theorem nabla2_metric (hg : MetricAt 1 g x) : nabla2 g g x = 0 := /-impl-/ by
  funext i j k
  exact sub_eq_zero.mpr (pd_metric hg i j k)

theorem pd_metric_inv (hg : MetricAt 1 g x) (i j k : Fin d) :
    pd i (fun y => (g y).inv) x j k =
      -∑ a, (christ g x j i a * (g x).inv a k + christ g x k i a * (g x).inv j a) := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  rw [(gi'.pd (l := 0) i le_rfl).val, gi'.val, (Diff.matches_christ 0 g' gi'.lower).val]
  take_jet_value (Δ).metric_compat_inv P i j k

theorem pd_trace_nabla (hg : MetricAt 1 g x) (hT : CAt 1 T x) (i : Fin d) :
    pd i (fun y => (g y).trace (T y)) x = (g x).trace (nabla2 g T x i) := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨U, u⟩ := Diff.exists_J2 hT
  have tr := Diff.matches_trace 0 gi'.lower (Diff.matches_nabla2 0 g' gi'.lower u i)
  rw [((Diff.matches_trace 1 gi' u).pd (l := 0) i le_rfl).val, tr.val]
  take_jet_value (Δ).trace_nabla P U i

theorem nabla1_lower (hg : MetricAt 1 g x) (hV : CAt 1 V x) :
    nabla1 g (fun y => (g y).mv (V y)) x = (nablaV g V x).mm (g x) := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨W, w⟩ := Diff.exists_J1 hV
  rw [(Diff.matches_nabla1 0 g' gi'.lower (Diff.matches_mv 1 g' w)).val,
    (Diff.matches_nablaV 0 g' gi'.lower w).val, g'.val]
  funext i j
  take_jet_value (Δ).nabla1_lower P W i j

theorem nablaV_raise (hg : MetricAt 1 g x) (hω : CAt 1 ω x) :
    nablaV g (fun y => (g y).inv.mv (ω y)) x = (nabla1 g ω x).mm (g x).inv := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨W, w⟩ := Diff.exists_J1 hω
  rw [(Diff.matches_nablaV 0 g' gi'.lower (Diff.matches_mv 1 gi' w)).val,
    (Diff.matches_nabla1 0 g' gi'.lower w).val, gi'.val]
  funext i j
  take_jet_value (Δ).nablaV_raise P W i j

theorem lie_nablaV (hg : MetricAt 1 g x) (V : X d → X d) (i j : Fin d) :
    lie V g x i j = ∑ k, (nablaV g V x i k * g x k j + nablaV g V x j k * g x i k) := /-impl-/ by
  unfold nablaV lie
  tens_ring [pd_metric hg, christ_symm hg]

theorem lie_raise (hg : MetricAt 1 g x) (hω : CAt 1 ω x) :
    lie (fun y => (g y).inv.mv (ω y)) g x = nabla1 g ω x + (nabla1 g ω x).tp := /-impl-/ by
  funext i j
  simp only [lie_nablaV hg, nablaV_raise hg hω, Pi.add_apply, Mat.mm_apply, Mat.tp_apply]
  tens_ring [Mat.inv_mm_sum hg.det, hg.isMetric.symm]

theorem trace_lie (hg : MetricAt 1 g x) (V : X d → X d) :
    (g x).trace (lie V g x) = 2 * divV g V x := /-impl-/ by
  unfold Mat.trace divV Mat.tr
  simp_rw [lie_nablaV hg]
  tens_ring [Mat.inv_mm_sum hg.det, hg.isMetric.symm, hg.isMetric.inv.symm]

theorem hess_symm (hg : MetricAt 1 g x) (hf : CAt 2 f x) :
    (hess g f x).Symm := /-impl-/ by
  intro i j
  unfold hess
  tens_ring [pd_comm i j hf, christ_symm hg]

theorem nabla1_gradCov (g : X d → Mat d) (hf : CAt 2 f x) :
    nabla1 g (gradCov f) x = hess g f x := /-impl-/ by
  funext i j
  unfold nabla1 gradCov hess
  pdiff
  rfl

theorem lie_gradVec (hg : MetricAt 1 g x) (hf : CAt 2 f x) :
    lie (gradVec g f) g x = (2 : ℝ) • hess g f x := /-impl-/ by
  unfold gradVec
  rw [lie_raise hg (gradCov_reg (k := 1) hf), nabla1_gradCov g hf,
    (hess_symm hg hf).tp_eq, two_smul ℝ]

theorem divV_gradVec (hg : MetricAt 1 g x) (hf : CAt 2 f x) :
    divV g (gradVec g f) x = box g f x := /-impl-/ by
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [← trace_lie hg, lie_gradVec hg hf, Mat.trace_smul]
  rfl

theorem div2_smul_metric (hg : MetricAt 1 g x) (hf : CAt 1 f x) :
    div2 g (fun y => f y • g y) x = gradCov f x := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  rw [(Diff.matches_div2 0 g' gi'.lower (g'.smul hf.matchesJet)).val,
    (Diff.matches_gradCov 0 hf.matchesJet).val]
  funext i
  take_jet_value (Δ).div2_smul_metric P (jetAt f x) i

-- begin internal

private theorem div2_sub (g : X d → Mat d) {S : X d → Mat d}
    (hT : CAt 1 T x) (hS : CAt 1 S x) :
    div2 g (fun y => T y - S y) x = div2 g T x - div2 g S x := by
  funext i
  unfold div2 nabla2
  simp only [pd_sub _ hT.diff1 hS.diff1, Pi.sub_apply]
  tens_ring

-- end internal

theorem momentum_eq (hg : MetricAt 1 g x) (hT : CAt 1 T x) :
    momentum g T x = div2 g T x - gradCov (fun y => (g y).trace (T y)) x := /-impl-/ by
  have h := hg.reg.trace hg.det hT
  rw [← div2_smul_metric hg h]
  exact div2_sub g hT (h.smul hg.reg)

/-! ## Scalar operator linearity -/

theorem hess_add (g : X d → Mat d) {u v : X d → ℝ} (hu : CAt 2 u x) (hv : CAt 2 v x) :
    hess g (u + v) x = hess g u x + hess g v x := /-impl-/ by
  have h1 (i : Fin d) : pd i (u + v) x = pd i u x + pd i v x :=
    pd_add i (hu.diff (by decide)) (hv.diff (by decide))
  have h2 (i j : Fin d) :
      pd i (pd j (u + v)) x = pd i (pd j u) x + pd i (pd j v) x :=
    pds_add [i, j] hu hv
  funext i j
  simp only [hess, Pi.add_apply, h1, h2]
  tens_ring

theorem hess_const_smul (g : X d → Mat d) (c : ℝ) (f : X d → ℝ) :
    hess g (c • f) = c • hess g f := /-impl-/ by
  funext x i j
  simp only [hess, pd_const_real_smul, Pi.smul_apply, smul_eq_mul]
  tens_ring

theorem hess_const (g : X d → Mat d) (c : ℝ) :
    hess g (fun _ => c) = 0 := /-impl-/ by
  have h (i : Fin d) : pd i (fun _ : X d => c) = (fun _ => 0) := funext fun _ => pd_const i c
  funext x i j
  simp [hess, h]

theorem box_add (g : X d → Mat d) {u v : X d → ℝ} (hu : CAt 2 u x) (hv : CAt 2 v x) :
    box g (u + v) x = box g u x + box g v x := /-impl-/ by
  rw [box, hess_add g hu hv, Mat.trace_add]
  rfl

theorem box_const_smul (g : X d → Mat d) (c : ℝ) (f : X d → ℝ) :
    box g (c • f) = c • box g f := /-impl-/ by
  funext x
  rw [box, hess_const_smul, Pi.smul_apply, Mat.trace_smul]
  rfl

theorem box_const (g : X d → Mat d) (c : ℝ) :
    box g (fun _ => c) = 0 := /-impl-/ by
  funext x
  simp [box, hess_const]

/-! ## Curvature symmetries and contractions -/

theorem curvature_riem (hne : (g x).det ≠ 0) (a b i j : Fin d) :
    curvature (christ g) x a b i j = ∑ c, (g x).inv a c * riem g x c b i j := /-impl-/ by
  unfold riem
  tens_ring [Mat.inv_mm_sum hne]

theorem ric_riem (hne : (g x).det ≠ 0) (b j : Fin d) :
    ric g x b j = ∑ i, ∑ a, (g x).inv i a * riem g x a b i j := /-impl-/ by
  simp only [ric, curvature_riem hne]

theorem riem_formula (hg : MetricAt 2 g x) (a b i j : Fin d) :
    riem g x a b i j =
      (pd i (pd b g) x a j - pd i (pd a g) x b j -
       pd j (pd b g) x a i + pd j (pd a g) x b i) / 2 +
      ∑ c, ∑ k, g x c k * (christ g x c a j * christ g x k b i -
        christ g x c a i * christ g x k b j) := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  have dd (u v : Fin d) :=
    ((g'.pd (l := 1) v le_rfl).pd (l := 0) u le_rfl).val
  simp only [(Diff.matches_riem 0 g' gi'.lower).val, dd, g'.val,
    (Diff.matches_christ 1 g' gi'.lower).val]
  take_jet_value (Δ).riem_formula P a b i j

theorem riem_skew_left (hg : MetricAt 2 g x) (a b i j : Fin d) :
    riem g x a b i j = -riem g x b a i j := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  rw [(Diff.matches_riem 0 g' gi'.lower).val]
  take_jet_value (Δ).riem_skew_left P a b i j

theorem riem_skew_right (g : X d → Mat d) (x : X d) (a b i j : Fin d) :
    riem g x a b i j = -riem g x a b j i := /-impl-/ by
  unfold riem curvature
  tens_ring

theorem riem_exchange (hg : MetricAt 2 g x) (a b i j : Fin d) :
    riem g x a b i j = riem g x i j a b := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  rw [(Diff.matches_riem 0 g' gi'.lower).val]
  take_jet_value (Δ).riem_exchange P a b i j

theorem riem_cyclic (hg : MetricAt 2 g x) (a b i j : Fin d) :
    riem g x a b i j + riem g x a i j b + riem g x a j b i = 0 := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  rw [(Diff.matches_riem 0 g' gi'.lower).val]
  take_jet_value (Δ).riem_cyclic P a b i j

theorem ric_symm (hg : MetricAt 2 g x) :
    (ric g x).Symm := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  intro i j
  rw [(Diff.matches_ric 0 g' gi'.lower).val]
  take_jet_value (Δ).ric_symm P i j

theorem ein_symm (hg : MetricAt 2 g x) :
    (ein g x).Symm := /-impl-/
  (ric_symm hg).sub (hg.isMetric.symm.smul _)

theorem trace_ein (hg : (g x).IsMetric) :
    (g x).trace (ein g x) = (1 - (d : ℝ) / 2) * scal g x := /-impl-/ by
  rw [ein, Mat.trace_sub, Mat.trace_smul, hg.trace_self]
  unfold scal
  ring

theorem ein_add_eq_zero_iff_four {g : X 4 → Mat 4} {x : X 4}
    (hg : (g x).IsMetric) (Λ : ℝ) :
    ein g x + Λ • g x = 0 ↔ ric g x = Λ • g x := /-impl-/ by
  constructor
  · intro h
    have t := congrArg (g x).trace h
    rw [Mat.trace_add, trace_ein hg, Mat.trace_smul, hg.trace_self, Mat.trace_zero] at t
    norm_num at t
    have s : scal g x / 2 = 2 * Λ := by linarith only [t]
    rwa [ein, s, two_mul, add_smul, ← sub_sub, sub_add_cancel, sub_eq_zero] at h
  · intro h
    have s : scal g x / 2 = Λ + Λ := by
      rw [scal, h, Mat.trace_smul, hg.trace_self]
      norm_num
      ring
    rw [ein, h, s, add_smul, ← sub_sub, sub_add_cancel, sub_self]

/-! ## Ricci identities and Bianchi -/

theorem nabla1_comm (hg : MetricAt 2 g x) (hω : CAt 2 ω x) (i j k : Fin d) :
    nabla2 g (nabla1 g ω) x i j k - nabla2 g (nabla1 g ω) x j i k =
      -∑ a, curvature (christ g) x a k i j * ω x a := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨W, w⟩ := Diff.exists_J1 hω
  rw [(Diff.matches_nabla2 0 g'.lower gi'.lower (Diff.matches_nabla1 1 g' gi'.lower w)).val,
    (Diff.matches_curvature 0 (Diff.matches_christ 1 g' gi'.lower)).val, w.val]
  take_jet_value (Δ).nabla1_comm P W i j k

theorem nabla2_comm (hg : MetricAt 2 g x) (hT : CAt 2 T x) (i j k l : Fin d) :
    nabla3 g (nabla2 g T) x i j k l - nabla3 g (nabla2 g T) x j i k l =
      -∑ a, (curvature (christ g) x a k i j * T x a l +
        curvature (christ g) x a l i j * T x k a) := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  obtain ⟨U, u⟩ := Diff.exists_J2 hT
  rw [(Diff.matches_nabla3 0 g'.lower gi'.lower (Diff.matches_nabla2 1 g' gi'.lower u)).val,
    (Diff.matches_curvature 0 (Diff.matches_christ 1 g' gi'.lower)).val, u.val]
  take_jet_value (Δ).nabla2_comm P U i j k l

theorem riem_bianchi (hg : MetricAt 3 g x) (a b i j k : Fin d) :
    nabla4 g (riem g) x k a b i j + nabla4 g (riem g) x i a b j k +
      nabla4 g (riem g) x j a b k i = 0 := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  rw [(Diff.matches_nabla4 0 g'.lower gi'.lower (Diff.matches_riem 1 g' gi'.lower)).val]
  take_jet_value (Δ).riem_bianchi P a b i j k

theorem div_riem (hg : MetricAt 3 g x) (b i j : Fin d) :
    ∑ k, ∑ a, (g x).inv k a * nabla4 g (riem g) x k a b i j =
      nabla2 g (ric g) x i b j - nabla2 g (ric g) x j b i := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  rw [(Diff.matches_nabla4 0 g'.lower gi'.lower (Diff.matches_riem 1 g' gi'.lower)).val,
    (Diff.matches_nabla2 0 g'.lower gi'.lower (Diff.matches_ric 1 g' gi'.lower)).val, gi'.val]
  take_jet_value (Δ).div_riem P b i j

theorem div2_ric (hg : MetricAt 3 g x) (j : Fin d) :
    div2 g (ric g) x j = pd j (scal g) x / 2 := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  rw [(Diff.matches_div2 0 g'.lower gi'.lower (Diff.matches_ric 1 g' gi'.lower)).val,
    ((Diff.matches_scal 1 g' gi'.lower).pd (l := 0) j le_rfl).val]
  take_jet_value (Δ).div2_ric P j

theorem div2_ein_add (hg : MetricAt 3 g x) (Λ : ℝ) :
    div2 g (fun y => ein g y + Λ • g y) x = 0 := /-impl-/ by
  obtain ⟨G, Gi, P, g', gi'⟩ := Diff.exists_pair hg
  have e := (Diff.matches_ein 1 g' gi'.lower).add (g'.const_smul Λ).lower
  change div2 g (ein g + Λ • g) x = _
  rw [(Diff.matches_div2 0 g'.lower gi'.lower e).val,
    (Δ).div2_ein_add P (fun i => Jet.diff_const i Λ)]
  rfl

theorem div2_ein (hg : MetricAt 3 g x) :
    div2 g (ein g) x = 0 := /-impl-/ by
  simpa using div2_ein_add hg 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
