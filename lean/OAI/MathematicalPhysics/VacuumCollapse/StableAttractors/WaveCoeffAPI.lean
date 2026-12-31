module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

-- internal

/-!
# Classical acceleration: linearity, locality and smoothness

Both `WP` (principal part) and `Coeff ι` (finite system, including lower terms)
get a matching calculus for

* `a.vel u v x` (acceleration with independent velocity `v`), then
* `a.acc u x` (substitute the actual time derivative for `v`).

`add_acc` etc. express linearity in coefficients (always at the point, not
differentiated); `acc_add` etc., linearity in fields; in particular `acc_clm`
commutes with a fixed continuous real-linear map (acting on each component).
The field-linear identities may require regularity of inputs at the point
(recall default derivatives), but locality `acc_congr` does not.

Everything here is on spacetime `X 4`. For smoothness, `CAt` methods are
`wpVel`, `wpAcc` for `WP`, `vel`, `acc` for `Coeff`, using *variable*
coefficients also smooth at the point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Wave

open Filter Topology

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : X 4} {n : ℕ∞}

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]

section Jet

variable {u u' v v' : X 4 → E}

@[simp] theorem jet_none (u v : X 4 → E) (x : X 4) : jet u v x none = u x := rfl

@[simp] theorem jet_some_zero (u v : X 4 → E) (x : X 4) : jet u v x (some 0) = v x := rfl

@[simp] theorem jet_some_succ (u v : X 4 → E) (x : X 4) (i : Fin 3) :
    jet u v x (some i.succ) = pd i.succ u x := by simp only [jet, Fin.cases_succ]

theorem jet_pd (u : X 4 → E) (x : X 4) (i : Fin 4) :
    jet u (pd 0 u) x (some i) = pd i u x := by
  cases i using Fin.cases
  · rfl
  · exact jet_some_succ ..

private theorem jet_ext {α : Type} {a b : Option (Fin 4) → α}
    (h₀ : a none = b none) (h₁ : a (some 0) = b (some 0))
    (hs : ∀ i : Fin 3, a (some i.succ) = b (some i.succ)) : a = b := by
  funext k
  cases k with
  | none => exact h₀
  | some i => exact Fin.cases h₁ hs i

theorem jet_congr (hu : u =ᶠ[𝓝 x] u') (hv : v x = v' x) : jet u v x = jet u' v' x := by
  refine jet_ext hu.eq_of_nhds hv (fun i => ?_)
  rw [jet_some_succ, jet_some_succ]
  exact pd_congr _ hu

@[simp] theorem jet_zero (x : X 4) : jet (0 : X 4 → E) 0 x = 0 := by
  refine jet_ext rfl rfl (fun i => ?_)
  rw [jet_some_succ]
  exact pd_const _ _

theorem jet_neg (u v : X 4 → E) (x : X 4) : jet (-u) (-v) x = -jet u v x := by
  refine jet_ext rfl rfl (fun i => ?_)
  rw [Pi.neg_apply, jet_some_succ, jet_some_succ]
  exact pd_neg _

theorem jet_add (hu : CAt 1 u x) (hu' : CAt 1 u' x) (v v' : X 4 → E) :
    jet (u + u') (v + v') x = jet u v x + jet u' v' x := by
  refine jet_ext rfl rfl (fun i => ?_)
  rw [Pi.add_apply, jet_some_succ, jet_some_succ, jet_some_succ]
  exact pd_add _ hu.diff1 hu'.diff1

theorem jet_clm (L : E →L[ℝ] F) (hu : CAt 1 u x) (v : X 4 → E) :
    jet (fun y => L (u y)) (fun y => L (v y)) x = fun k => L (jet u v x k) := by
  refine jet_ext rfl rfl (fun i => ?_)
  rw [jet_some_succ, jet_some_succ]
  exact pd_clm _ _ hu.diff1

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.jet (hu : CAt (n + 1) u x) (hv : CAt n v x) :
    CAt n (jet u v) x := by
  apply CAt.pi_iff.mpr
  rintro (_ | i)
  · exact hu.lower le_self_add
  cases i using Fin.cases
  · exact hv
  · simp only [jet_some_succ]
    exact hu.pd _ le_rfl

end Jet

namespace Coeff
variable [Fintype ι]

@[simp] theorem lower_zero (a : Coeff ι) : a.lower (E := E) 0 = 0 := by
  funext i; simp [lower]

theorem lower_neg (a : Coeff ι) (Y : Option (Fin 4) → ι → E) :
    a.lower (-Y) = -a.lower Y := by
  funext i
  simp only [lower, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

theorem lower_add (a : Coeff ι) (Y Z : Option (Fin 4) → ι → E) :
    a.lower (Y + Z) = a.lower Y + a.lower Z := by
  funext i
  simp only [lower, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem lower_clm (a : Coeff ι) (L : E →L[ℝ] F) (Y : Option (Fin 4) → ι → E) :
    a.lower (fun k i => L (Y k i)) = fun i => L (a.lower Y i) := by
  funext i; simp only [lower, map_sum, map_smul]

theorem add_lower (a b : Coeff ι) (Y : Option (Fin 4) → ι → E) :
    (a + b).lower Y = a.lower Y + b.lower Y := by
  funext i
  simp only [lower, low, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem smul_lower (r : ℝ) (a : Coeff ι) (Y : Option (Fin 4) → ι → E) :
    (r • a).lower Y = r • a.lower Y := by
  funext i
  simp only [lower, low, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.waveLower {a : X 4 → Coeff ι} {Y : X 4 → Option (Fin 4) → ι → E}
    (ha : CAt n a x) (hY : CAt n Y x) :
    CAt n (fun y => (a y).lower (Y y)) x := by
  apply CAt.pi_iff.mpr
  intro i
  refine ContDiffAt.sum fun k _ => ContDiffAt.sum fun j _ => ?_
  exact (CAt.pi_iff.mp (CAt.pi_iff.mp (CAt.pi_iff.mp ha.snd k) i) j).smul
    (CAt.pi_iff.mp (CAt.pi_iff.mp hY k) j)

end Coeff

/-- Pass from additivity to the sum rule for a classical second-order operator. -/
theorem map_field_sum {κ : Type*} {s : Finset κ} {f : κ → X 4 → E}
    (hf : ∀ i ∈ s, CAt 2 (f i) x) (A : (X 4 → E) → X 4 → E)
    (ha : ∀ {u v}, CAt 2 u x → CAt 2 v x → A (u + v) x = A u x + A v x) :
    A (∑ i ∈ s, f i) x = ∑ i ∈ s, A (f i) x := /-impl-/
  map_sum_on (fun v => CAt 2 v x) (fun v => A v x) (fun h => h.add) (CAt.const _) ha hf

namespace WP
variable {u u' v v' : X 4 → E}

theorem vel_congr (a : WP) (hu : u =ᶠ[𝓝 x] u') (hv : v =ᶠ[𝓝 x] v') :
    a.vel u v x = a.vel u' v' x := by
  simp only [vel, pds_congr _ hu, pd_congr _ hv]

@[simp] theorem vel_zero (a : WP) (x : X 4) : a.vel (0 : X 4 → E) 0 x = 0 := by
  change a.vel (fun _ => (0 : E)) (fun _ => 0) x = 0
  simp [vel]

theorem vel_neg (a : WP) (u v : X 4 → E) (x : X 4) :
    a.vel (-u) (-v) x = -a.vel u v x := by
  change a.vel (fun y => -u y) (fun y => -v y) x = _
  simp only [vel, pds_neg, pd_neg, smul_neg, Finset.sum_neg_distrib, neg_add]

theorem vel_add (a : WP) (hu : CAt 2 u x) (hu' : CAt 2 u' x)
    (hv : CAt 1 v x) (hv' : CAt 1 v' x) :
    a.vel (u + u') (v + v') x = a.vel u v x + a.vel u' v' x := by
  change a.vel (fun y => u y + u' y) (fun y => v y + v' y) x = _
  simp only [vel, pds_add [_, _] hu hu', pd_add _ hv.diff1 hv'.diff1,
    smul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

theorem vel_sub (a : WP) (hu : CAt 2 u x) (hu' : CAt 2 u' x)
    (hv : CAt 1 v x) (hv' : CAt 1 v' x) :
    a.vel (u - u') (v - v') x = a.vel u v x - a.vel u' v' x := by
  simp only [sub_eq_add_neg, ← vel_neg]
  exact a.vel_add hu hu'.neg hv hv'.neg

theorem vel_clm (a : WP) (L : E →L[ℝ] F) (hu : CAt 2 u x) (hv : CAt 1 v x) :
    a.vel (fun y => L (u y)) (fun y => L (v y)) x = L (a.vel u v x) := by
  simp only [vel, map_add, map_sum, map_smul, pds_clm _ [_, _] hu, pd_clm _ _ hv.diff1]

theorem vel_smul (a : WP) (r : R) (hu : CAt 2 u x) (hv : CAt 1 v x) :
    a.vel (r • u) (r • v) x = r • a.vel u v x :=
  a.vel_clm (ContinuousLinearMap.lsmul ℝ R r) hu hv

theorem add_vel (a b : WP) (u v : X 4 → E) (x : X 4) :
    (a + b).vel u v x = a.vel u v x + b.vel u v x := by
  simp only [vel, c, d, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
    add_smul, Finset.sum_add_distrib]
  exact add_add_add_comm ..

theorem smul_vel (r : ℝ) (a : WP) (u v : X 4 → E) (x : X 4) :
    (r • a).vel u v x = r • a.vel u v x := by
  simp only [vel, c, d, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_left_comm (2 : ℝ) r, mul_smul, smul_add, Finset.smul_sum]

@[simp] theorem zero_vel (u v : X 4 → E) (x : X 4) : (0 : WP).vel u v x = 0 := by
  simpa only [zero_smul] using smul_vel 0 (0 : WP) u v x

theorem neg_vel (a : WP) (u v : X 4 → E) (x : X 4) :
    (-a).vel u v x = -a.vel u v x := by
  simpa only [neg_one_smul] using smul_vel (-1) a u v x

theorem sub_vel (a b : WP) (u v : X 4 → E) (x : X 4) :
    (a - b).vel u v x = a.vel u v x - b.vel u v x := by
  simp only [sub_eq_add_neg, add_vel, neg_vel]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.wpVel {a : X 4 → WP} (ha : CAt n a x)
    (hu : CAt (n + 2) u x) (hv : CAt (n + 1) v x) :
    CAt n (fun y => (a y).vel u v y) x := by
  unfold WP.vel
  apply ContDiffAt.add
  · refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
    exact (CAt.pi_iff.mp (CAt.pi_iff.mp ha.fst i) j).smul (hu.pds _ le_rfl)
  · refine ContDiffAt.sum fun i _ => ?_
    exact ((CAt.const (2 : ℝ)).mul (CAt.pi_iff.mp ha.snd i)).smul (hv.pd _ le_rfl)

theorem acc_congr (a : WP) (hu : u =ᶠ[𝓝 x] u') :
    a.acc u x = a.acc u' x :=
  a.vel_congr hu (pd_congr_ev _ hu)

@[simp] theorem acc_zero (a : WP) (x : X 4) : a.acc (0 : X 4 → E) x = 0 := by
  have h : pd 0 (0 : X 4 → E) = 0 := funext fun _ => pd_const _ _
  rw [acc, h, vel_zero]

theorem acc_neg (a : WP) (u : X 4 → E) (x : X 4) :
    a.acc (-u) x = -a.acc u x := by
  have h : pd 0 (-u) = -pd 0 u := funext fun _ => pd_neg _
  rw [acc, acc, h, vel_neg]

theorem acc_add (a : WP) (hu : CAt 2 u x) (hu' : CAt 2 u' x) :
    a.acc (u + u') x = a.acc u x + a.acc u' x := by
  refine Eq.trans ?_ (a.vel_add hu hu' (hu.pd 0 le_rfl) (hu'.pd 0 le_rfl))
  refine a.vel_congr .rfl ?_
  filter_upwards [hu.ev (by decide), hu'.ev (by decide)] with y h h'
  exact pd_add _ (h.diff (by decide)) (h'.diff (by decide))

theorem acc_sub (a : WP) (hu : CAt 2 u x) (hu' : CAt 2 u' x) :
    a.acc (u - u') x = a.acc u x - a.acc u' x := by
  simp only [sub_eq_add_neg, ← acc_neg]
  exact a.acc_add hu hu'.neg

theorem acc_clm (a : WP) (L : E →L[ℝ] F) (hu : CAt 2 u x) :
    a.acc (fun y => L (u y)) x = L (a.acc u x) := by
  refine Eq.trans ?_ (a.vel_clm L hu (hu.pd 0 le_rfl))
  refine a.vel_congr .rfl ?_
  filter_upwards [hu.ev (by decide)] with y h
  exact pd_clm _ L (h.diff (by decide))

theorem acc_smul (a : WP) (r : R) (hu : CAt 2 u x) :
    a.acc (r • u) x = r • a.acc u x :=
  a.acc_clm (ContinuousLinearMap.lsmul ℝ R r) hu

theorem acc_sum (a : WP) {κ : Type*} {s : Finset κ} {f : κ → X 4 → E}
    (hf : ∀ i ∈ s, CAt 2 (f i) x) :
    a.acc (∑ i ∈ s, f i) x = ∑ i ∈ s, a.acc (f i) x :=
  map_field_sum hf a.acc a.acc_add

@[simp] theorem zero_acc (u : X 4 → E) (x : X 4) : (0 : WP).acc u x = 0 := zero_vel ..

theorem add_acc (a b : WP) (u : X 4 → E) (x : X 4) :
    (a + b).acc u x = a.acc u x + b.acc u x := add_vel ..

theorem smul_acc (r : ℝ) (a : WP) (u : X 4 → E) (x : X 4) :
    (r • a).acc u x = r • a.acc u x := smul_vel ..

theorem neg_acc (a : WP) (u : X 4 → E) (x : X 4) :
    (-a).acc u x = -a.acc u x := neg_vel ..

theorem sub_acc (a b : WP) (u : X 4 → E) (x : X 4) :
    (a - b).acc u x = a.acc u x - b.acc u x := sub_vel ..

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.wpAcc {a : X 4 → WP} (ha : CAt n a x)
    (hu : CAt (n + 2) u x) :
    CAt n (fun y => (a y).acc u y) x :=
  ha.wpVel hu (hu.pd _ (by rw [add_assoc]; exact le_rfl))

end WP

namespace Coeff
variable [Fintype ι]
variable {u u' v v' : X 4 → ι → E}

theorem vel_congr (a : Coeff ι) (hu : u =ᶠ[𝓝 x] u') (hv : v =ᶠ[𝓝 x] v') :
    a.vel u v x = a.vel u' v' x := by
  rw [vel, vel, a.p.vel_congr hu hv, jet_congr hu hv.eq_of_nhds]

@[simp] theorem vel_zero (a : Coeff ι) (x : X 4) : a.vel (0 : X 4 → ι → E) 0 x = 0 := by
  rw [vel, WP.vel_zero, jet_zero, lower_zero, add_zero]

theorem vel_neg (a : Coeff ι) (u v : X 4 → ι → E) (x : X 4) :
    a.vel (-u) (-v) x = -a.vel u v x := by
  rw [vel, vel, WP.vel_neg, jet_neg, lower_neg, neg_add]

theorem vel_add (a : Coeff ι) (hu : CAt 2 u x) (hu' : CAt 2 u' x)
    (hv : CAt 1 v x) (hv' : CAt 1 v' x) :
    a.vel (u + u') (v + v') x = a.vel u v x + a.vel u' v' x := by
  rw [vel, vel, vel, a.p.vel_add hu hu' hv hv',
      jet_add (hu.lower (by decide)) (hu'.lower (by decide)), lower_add]
  exact add_add_add_comm ..

theorem vel_sub (a : Coeff ι) (hu : CAt 2 u x) (hu' : CAt 2 u' x)
    (hv : CAt 1 v x) (hv' : CAt 1 v' x) :
    a.vel (u - u') (v - v') x = a.vel u v x - a.vel u' v' x := by
  simp only [sub_eq_add_neg, ← vel_neg]
  exact a.vel_add hu hu'.neg hv hv'.neg

theorem vel_clm (a : Coeff ι) (L : E →L[ℝ] F) (hu : CAt 2 u x) (hv : CAt 1 v x) :
    a.vel (fun y i => L (u y i)) (fun y i => L (v y i)) x = fun i => L (a.vel u v x i) := by
  let M : (ι → E) →L[ℝ] (ι → F) := .pi fun i => L.comp (.proj i)
  change a.vel (fun y => M (u y)) (fun y => M (v y)) x = M (a.vel u v x)
  rw [vel, vel, a.p.vel_clm M hu hv, jet_clm M (hu.lower (by decide)), map_add]
  exact congrArg (_ + ·) (a.lower_clm L _)

theorem vel_smul (a : Coeff ι) (r : R) (hu : CAt 2 u x) (hv : CAt 1 v x) :
    a.vel (r • u) (r • v) x = r • a.vel u v x :=
  a.vel_clm (ContinuousLinearMap.lsmul ℝ R r) hu hv

theorem add_vel (a b : Coeff ι) (u v : X 4 → ι → E) (x : X 4) :
    (a + b).vel u v x = a.vel u v x + b.vel u v x := by
  have hp : (a + b).p = a.p + b.p := rfl
  rw [vel, vel, vel, hp, WP.add_vel, add_lower]
  exact add_add_add_comm ..

theorem smul_vel (r : ℝ) (a : Coeff ι) (u v : X 4 → ι → E) (x : X 4) :
    (r • a).vel u v x = r • a.vel u v x := by
  have hp : (r • a).p = r • a.p := rfl
  rw [vel, vel, hp, WP.smul_vel, smul_lower, smul_add]

@[simp] theorem zero_vel (u v : X 4 → ι → E) (x : X 4) : (0 : Coeff ι).vel u v x = 0 := by
  simpa only [zero_smul] using smul_vel 0 (0 : Coeff ι) u v x

theorem neg_vel (a : Coeff ι) (u v : X 4 → ι → E) (x : X 4) :
    (-a).vel u v x = -a.vel u v x := by
  simpa only [neg_one_smul] using smul_vel (-1) a u v x

theorem sub_vel (a b : Coeff ι) (u v : X 4 → ι → E) (x : X 4) :
    (a - b).vel u v x = a.vel u v x - b.vel u v x := by
  simp only [sub_eq_add_neg, add_vel, neg_vel]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.vel {a : X 4 → Coeff ι} (ha : CAt n a x)
    (hu : CAt (n + 2) u x) (hv : CAt (n + 1) v x) :
    CAt n (fun y => (a y).vel u v y) x := by
  unfold Coeff.vel
  refine (CAt.wpVel ha.fst hu hv).add (ha.waveLower (CAt.jet (hu.lower ?_) (hv.lower le_self_add)))
  rw [show (2 : ℕ∞) = 1 + 1 from rfl, ← add_assoc]; exact le_self_add

theorem acc_congr (a : Coeff ι) (hu : u =ᶠ[𝓝 x] u') :
    a.acc u x = a.acc u' x :=
  a.vel_congr hu (pd_congr_ev _ hu)

@[simp] theorem acc_zero (a : Coeff ι) (x : X 4) : a.acc (0 : X 4 → ι → E) x = 0 := by
  have h : pd 0 (0 : X 4 → ι → E) = 0 := funext fun _ => pd_const _ _
  rw [acc, h, vel_zero]

theorem acc_neg (a : Coeff ι) (u : X 4 → ι → E) (x : X 4) :
    a.acc (-u) x = -a.acc u x := by
  have h : pd 0 (-u) = -pd 0 u := funext fun _ => pd_neg _
  rw [acc, acc, h, vel_neg]

theorem acc_add (a : Coeff ι) (hu : CAt 2 u x) (hu' : CAt 2 u' x) :
    a.acc (u + u') x = a.acc u x + a.acc u' x := by
  refine Eq.trans ?_ (a.vel_add hu hu' (hu.pd 0 le_rfl) (hu'.pd 0 le_rfl))
  refine a.vel_congr .rfl ?_
  filter_upwards [hu.ev (by decide), hu'.ev (by decide)] with y h h'
  exact pd_add _ (h.diff (by decide)) (h'.diff (by decide))

theorem acc_sub (a : Coeff ι) (hu : CAt 2 u x) (hu' : CAt 2 u' x) :
    a.acc (u - u') x = a.acc u x - a.acc u' x := by
  simp only [sub_eq_add_neg, ← acc_neg]
  exact a.acc_add hu hu'.neg

theorem acc_clm (a : Coeff ι) (L : E →L[ℝ] F) (hu : CAt 2 u x) :
    a.acc (fun y i => L (u y i)) x = fun i => L (a.acc u x i) := by
  refine Eq.trans ?_ (a.vel_clm L hu (hu.pd 0 le_rfl))
  refine a.vel_congr .rfl ?_
  filter_upwards [hu.ev (by decide)] with y h
  let M : (ι → E) →L[ℝ] (ι → F) := .pi fun i => L.comp (.proj i)
  exact pd_clm _ M (h.diff (by decide))

theorem acc_smul (a : Coeff ι) (r : R) (hu : CAt 2 u x) :
    a.acc (r • u) x = r • a.acc u x :=
  a.acc_clm (ContinuousLinearMap.lsmul ℝ R r) hu

theorem acc_sum (a : Coeff ι) {κ : Type*} {s : Finset κ} {f : κ → X 4 → ι → E}
    (hf : ∀ i ∈ s, CAt 2 (f i) x) :
    a.acc (∑ i ∈ s, f i) x = ∑ i ∈ s, a.acc (f i) x :=
  map_field_sum hf a.acc a.acc_add

@[simp] theorem zero_acc (u : X 4 → ι → E) (x : X 4) : (0 : Coeff ι).acc u x = 0 := zero_vel ..

theorem add_acc (a b : Coeff ι) (u : X 4 → ι → E) (x : X 4) :
    (a + b).acc u x = a.acc u x + b.acc u x := add_vel ..

theorem smul_acc (r : ℝ) (a : Coeff ι) (u : X 4 → ι → E) (x : X 4) :
    (r • a).acc u x = r • a.acc u x := smul_vel ..

theorem neg_acc (a : Coeff ι) (u : X 4 → ι → E) (x : X 4) :
    (-a).acc u x = -a.acc u x := neg_vel ..

theorem sub_acc (a b : Coeff ι) (u : X 4 → ι → E) (x : X 4) :
    (a - b).acc u x = a.acc u x - b.acc u x := sub_vel ..

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt.acc {a : X 4 → Coeff ι} (ha : CAt n a x)
    (hu : CAt (n + 2) u x) :
    CAt n (fun y => (a y).acc u y) x :=
  ha.vel hu (hu.pd _ (by rw [add_assoc]; exact le_rfl))

end Coeff

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
