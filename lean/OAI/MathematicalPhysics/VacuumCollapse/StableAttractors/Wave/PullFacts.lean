module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WP -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorSecondChain

-- internal

/-!
# Alignment: residuals intertwine

With `φ`, `u`, `v = u ∘ φ`, `A`, `A'` as in `Wave.Pull`, we need

```
A' : Hess v = A : Hess u - ∑ k, (A : Hess ψᵏ) ∂ₖv
```

(`principal`), where we plug the formal inverse jet into the correction
term. Rewrite that term (`tr_inv_grad`) as

```
∑ k, (A : Hess ψᵏ) ∂ₖv = - ∑ k, (A' : Hess φᵏ) ∂ₖu;
```

then it's just the forward chain rule (`trace_comp`). Adding back in the
lower order terms gives `QSym.acc_align` and `LinearEq.acc_align`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Filter Topology
open scoped Accelerate FastAdditive

variable {c : Change} {φ : X 4 → X 4} {x : X 4}

public theorem changeJet_time (hφ : DifferentiableAt ℝ φ x)
    (ht : ∀ᶠ z in 𝓝 x, φ z 0 = z 0) : (changeJet φ x).time := /-impl-/ by
  ext j
  rw [← jac_id x]
  change pd j φ x 0 = pd j id x 0
  rw [← pd_apply j hφ, ← pd_apply j differentiableAt_id]
  exact pd_congr _ ht

public theorem Change.time.invert (hc : c.time) (hd : c.1.det ≠ 0) :
    c.invert.time := /-impl-/ by
  ext j
  rw [← Mat.mm_inv hd, Mat.mm_apply, show c.1 0 = _ from hc]
  simp [Change.invert, Mat.one]

/-- Principal-form pull: no components lost (mixed time-space symmetry persists). -/
public theorem WP.pull_ell (p : WP) (hc : c.time) :
    (p.pull c).ell = p.ell.pull c.1.tp := /-impl-/ by
  have h0 : c.1 0 = _ := hc
  have hs : ∀ i, p.ell i 0 = p.ell 0 i := by
    intro i
    cases i using Fin.cases <;> simp [ell, X.cons]
  rw [ell]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [pull, X.cons, d, WP.c, Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, neg_neg]
  · simpa [Mat.pull, Mat.mm, h0, Mat.one] using show (1 : ℝ) = p.ell 0 0 from rfl
  · simp [Mat.pull, Mat.mm, h0, Mat.one, hs, mul_comm]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {u : X 4 → V}

public theorem Change.grad_cancel {b : Change} (hi : c.1.mm b.1 = Mat.one 4)
    (v : Option (Fin 4) → V) : b.grad (c.grad v) = v := /-impl-/ by
  ext (_ | i)
  · rfl
  simp only [grad, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (b.1 _ i), ← Finset.sum_smul, ← Mat.mm_apply, hi]
  simp [Mat.one, ite_smul]

public theorem jet_comp (hu : DifferentiableAt ℝ u (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    jet (u ∘ φ) (pd 0 (u ∘ φ)) x =
      (changeJet φ x).grad (jet u (pd 0 u) (φ x)) := /-impl-/ by
  ext (_ | i)
  · rfl
  simp_rw [Change.grad, jet_pd]
  exact pd_comp i hu hφ

/-- Second-order chain rule, contracted form. -/
public theorem trace_comp (p : Mat 4) (hu : CAt 2 u (φ x)) (hφ : CAt 2 φ x) :
    (∑ i, ∑ j, p i j • pds [i, j] (u ∘ φ) x) =
    (∑ i, ∑ j, p.pull (jac φ x).tp i j • pds [i, j] u (φ x)) +
    ∑ k, (∑ i, ∑ j, p i j * pd i (jac φ) x k j) • pd k u (φ x) := /-impl-/ by
  simp only [pd_jac_apply hφ, pds_cons, pds_nil, Mat.tr_pd_pd_comp hu hφ]
  rw [add_comm]
  refine congrArg (_ + ·) ?_
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm_cycle]

-- begin internal

private theorem tr_inv (p : WP) {b : Change} (ht : b.invert.time) (k : Fin 4) :
    b.invert.tr p k = -∑ a, b.1.inv k a * b.tr (p.pull b.invert) a := by
  have hh (a) : (∑ i, ∑ j, p.ell i j * (b.hess a).pull b.1.inv i j) =
      b.tr (p.pull b.invert) a := by
    rw [Mat.sum_mul_pull, Change.tr, WP.pull_ell _ ht]
    rfl
  simp_rw [← hh, Finset.mul_sum]
  simp only [Change.tr, Change.invert, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm_cycle]
  simp only [mul_left_comm]

private theorem tr_inv_grad (p : WP) {b : Change} (hd : b.1.det ≠ 0) (ht : b.invert.time)
    (v : Option (Fin 4) → V) :
    (∑ k, b.invert.tr p k • b.grad v (some k)) =
      -(∑ a, b.tr (p.pull b.invert) a • v (some a)) := by
  simp only [tr_inv p ht, neg_smul, Finset.sum_smul, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
  simp_rw [mul_comm _ (b.tr _ _), ← smul_smul, ← Finset.smul_sum]
  exact congrArg (_ • ·) <| congrFun
    (Change.grad_cancel (b := b.invert) (Mat.mm_inv hd) v) (some a)

-- end internal

/-- Principal part of residual in Hessian form. -/
public theorem WP.acc_eq_trace (p : WP) (hu : CAt 2 u x) :
    pd 0 (pd 0 u) x - p.acc u x =
      ∑ i, ∑ j, p.ell i j • pd i (pd j u) x := /-impl-/ by
  have sym (i : Fin 3) := pd_comm (0 : Fin 4) i.succ hu
  simp only [acc, vel, pds_cons, pds_nil, two_mul, add_smul, Finset.sum_add_distrib,
    ell, X.cons, Fin.sum_univ_succ (n := 3), Fin.cons_zero, one_smul, Fin.cons_succ,
    Pi.neg_apply, sym, neg_smul, Finset.sum_neg_distrib]
  abel

section
variable (hu : CAt 2 u (φ x)) (hφ : CAt 2 φ x) (hd : (jac φ x).det ≠ 0)
include hu hφ hd

public theorem grad_jet_comp :
    (invChange φ x).grad (jet (u ∘ φ) (pd 0 (u ∘ φ)) x) =
      jet u (pd 0 u) (φ x) := /-impl-/ by
  rw [jet_comp (hu.diff (by decide)) (hφ.diff (by decide))]
  apply Change.grad_cancel
  simpa only [invChange, Change.invert, changeJet] using Mat.mm_inv hd

-- begin internal

private theorem principal (ht : (changeJet φ x).time) (p : WP) :
    pd 0 (pd 0 (u ∘ φ)) x - (p.pull (invChange φ x)).acc (u ∘ φ) x =
      pd 0 (pd 0 u) (φ x) - p.acc u (φ x) -
      ∑ k, (invChange φ x).tr p k • jet (u ∘ φ) (pd 0 (u ∘ φ)) x (some k) := by
  have ti := ht.invert hd
  rw [WP.acc_eq_trace _ (hu.comp _ hφ), WP.acc_eq_trace _ hu,
    jet_comp (hu.diff (by decide)) (hφ.diff (by decide)), invChange,
    tr_inv_grad p (b := changeJet φ x) hd ti, sub_neg_eq_add]
  have hi : (jac φ x).mm (changeJet φ x).invert.1 = _ := Mat.mm_inv hd
  have cancel : (p.pull (changeJet φ x).invert).ell.pull (jac φ x).tp = p.ell := by
    rw [WP.pull_ell _ ti, ← Mat.pull_mm, ← Mat.tp_mm, hi, Mat.tp_one, Mat.pull_one]
  simp_rw [jet_pd]
  have h := trace_comp (p.pull (changeJet φ x).invert).ell hu hφ
  rw [cancel] at h
  exact h

-- end internal

end

variable {ι : Type} [Fintype ι]

/-- A quasilinear residual is preserved upon realignment. -/
public theorem QSym.acc_align (Q : QEq ι)
    {u : X 4 → ι → ℝ} (hu : CAt 2 u (φ x)) (hφ : CAt 2 φ x)
    (hd : (jac φ x).det ≠ 0) (ht : (changeJet φ x).time) :
    pd 0 (pd 0 (u ∘ φ)) x - (Q.align φ).acc (u ∘ φ) x =
    pd 0 (pd 0 u) (φ x) - Q.acc u (φ x) := /-impl-/ by
  let p := Q.wp (φ x, u (φ x))
  change _ - ((p.pull (invChange φ x)).acc (u ∘ φ) x +
      (Q.low (φ x, _) - ∑ k, (invChange φ x).tr p k • jet (u ∘ φ) (pd 0 (u ∘ φ)) x (some k))) =
    _ - (p.acc u (φ x) + Q.low (φ x, _))
  rw [← sub_sub, principal hu hφ hd ht p, grad_jet_comp hu hφ hd]
  abel

variable [DecidableEq ι]

/-- Lower-order term on jets under a formal coordinate pull. -/
public theorem Coeff.lower_pull (a : Coeff ι) (b : Change)
    (v : Option (Fin 4) → ι → V) :
    (a.pull b).lower v = a.lower (b.grad v) - ∑ k, b.tr a.p k • v (some k) := /-impl-/ by
  ext i
  simp only [lower, Fintype.sum_option, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    pull, low, Change.grad, sub_smul, Finset.sum_sub_distrib,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [add_sub_assoc]
  refine congrArg (_ + ·) (congrArg₂ (·-·) ?_ ?_)
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_comm]
  · simp [ite_smul]

/-- A linear residual (even on a `V`-valued field) is preserved upon realignment. -/
public theorem LinearEq.acc_align (L : LinearEq ι)
    {u : X 4 → ι → V} (hu : CAt 2 u (φ x)) (hφ : CAt 2 φ x)
    (hd : (jac φ x).det ≠ 0) (ht : (changeJet φ x).time) :
    pd 0 (pd 0 (u ∘ φ)) x - (L.align φ x).acc (u ∘ φ) x =
    pd 0 (pd 0 u) (φ x) - (L (φ x)).acc u (φ x) := /-impl-/ by
  let a := L (φ x)
  change _ - ((a.p.pull (invChange φ x)).acc (u ∘ φ) x +
      (a.pull (invChange φ x)).lower _) =
    _ - (a.p.acc u (φ x) + a.lower _)
  rw [← sub_sub, principal hu hφ hd ht a.p, Coeff.lower_pull, grad_jet_comp hu hφ hd]
  abel

/-! ## Smooth dependence -/

variable {k : ℕ∞}

public theorem cAt_changeJet (hφ : CAt (k + 2) φ x) :
    CAt k (changeJet φ) x := /-impl-/ by
  have h : CAt (k + 1) (jac φ) x := jac_reg (by rwa [add_assoc])
  exact (h.lower le_self_add).prodMk (CAt.pi_iff.mpr fun i => h.pd i le_rfl)

variable {z : V} {c : V → Change} {p : V → WP}

public theorem Change.cAt_tr (hc : CAt k c z) (hp : CAt k p z) :
    CAt k (fun z => (c z).tr (p z)) z := /-impl-/ by
  have he := WP.ell_smooth.contDiffAt.comp z hp
  unfold tr CAt
  unfold Function.comp at he
  fun_prop

public theorem WP.cAt_pull (hp : CAt k p z) (hc : CAt k c z) :
    CAt k (fun z => (p z).pull (c z)) z := /-impl-/ by
  have he := WP.ell_smooth.contDiffAt.comp z hp
  unfold Function.comp at he
  have hm : CAt k (fun z => (p z).ell.pull (c z).1.tp) z := by
    unfold Mat.pull Mat.mm Mat.tp CAt
    fun_prop
  unfold pull CAt
  fun_prop

public theorem Change.cAt_grad {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {v : V → Option (Fin 4) → W} (hc : CAt k c z) (hv : CAt k v z) :
    CAt k (fun z => (c z).grad (v z)) z := /-impl-/ by
  refine CAt.pi_iff.mpr fun i => ?_
  cases i <;> simp only [grad, CAt] <;> fun_prop

public theorem Coeff.cAt_pull {a : V → Coeff ι} (ha : CAt k a z) (hc : CAt k c z) :
    CAt k (fun z => (a z).pull (c z)) z := /-impl-/ by
  have ht := Change.cAt_tr hc ha.fst
  refine (WP.cAt_pull ha.fst hc).prodMk (CAt.pi_iff.mpr fun i =>
    CAt.pi_iff.mpr fun j => CAt.pi_iff.mpr fun l => ?_)
  cases i <;> simp only [CAt, low, p]
  · fun_prop
  · split_ifs <;> fun_prop

section
variable {P : Type} {Q : QSym ι P} {b : V → P}
omit [DecidableEq ι]

omit [Fintype ι] in
public theorem QSym.cAt_pull_wp {y : V → ι → ℝ}
    (hc : CAt k c z) (hp : CAt k (fun z => Q.wp (b z, y z)) z) :
    CAt k (fun z => Q.pull.wp ((b z, c z), y z)) z := /-impl-/ WP.cAt_pull hp hc

public theorem QSym.cAt_pull_low {v : V → Option (Fin 4) → ι → ℝ}
    (hc : CAt k c z) (hv : CAt k v z)
    (hp : CAt k (fun z => Q.wp (b z, v z none)) z)
    (hl : CAt k (fun z => Q.low (b z, (c z).grad (v z))) z) :
    CAt k (fun z => Q.pull.low ((b z, c z), v z)) z := /-impl-/ by
  have ht := Change.cAt_tr hc hp
  simp only [pull, CAt]
  fun_prop

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
