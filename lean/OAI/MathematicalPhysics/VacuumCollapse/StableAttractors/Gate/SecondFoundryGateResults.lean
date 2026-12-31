module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.SecondFoundryGate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.SecondFoundryGate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core.SecondFoundryGateAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Properties of gate readings

The public interface (at end): smoothness as function of finite tapes,
polynomial chart with specified linearization, flatness test for
approximate vacuum metrics (Foundry.2).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate

open scoped Accelerate FastAdditive

noncomputable section
open scoped EO Est

set_option autoImplicit false

-- begin internal

section
namespace Core

/-!
## The top symbol of Ricci

At a point with metric value `η`, the order-`j` coefficient of twice Ricci is
`linRic` on the top metric coefficient plus a smooth function of the
order-`j+1` tape. We prove this by factoring through two quasilinear
first-order operators, comparing with Taylor truncation.

-/

section
open scoped PD TensRing

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f g : X 4 → E}

theorem htape_pair {x : X 4} {g : X 4 → F} (hf : CAt k f x) (hg : CAt k g x)
    (a : Fin k → I) :
    htape k (fun y => (f y, g y)) x a = (htape k f x a, htape k g x a) :=
  pds_prod _ (List.length_ofFn ▸ hf) (List.length_ofFn ▸ hg)

def first (f : X 4 → E) (x : X 4) : E × (I → E) :=
  (f x, fun i => pd i f x)

theorem first_joint {u : F → X 4 → E} {p : F}
    (hu : CAt ⊤ (Function.uncurry u) (p, 0)) :
    CAt ⊤ (Function.uncurry fun t => first (u t)) (p, 0) :=
  hu.prodMk (CAt.pi_iff.mpr fun i => hu.pds_joint [i] le_top)

theorem first_reg (hf : CAt (k+1 : ℕ) f 0) : CAt k (first f) 0 :=
  (hf.lower (by enat_omega)).prodMk (CAt.pi_iff.mpr fun i => hf.pd i (by enat_omega))

theorem first_part (hf : CAt (k+1 : ℕ) f 0) (a : Fin k → I) :
    htape k (first f) 0 a =
      (htape k f 0 a, fun i => (htape (k+1) f 0).slice i a) := by
  have hs : CAt k (fun x i => pd i f x) 0 := (first_reg hf).snd
  unfold first
  rw [htape_pair (hf.lower (by enat_omega)) hs]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [htape_apply hs, slice_htape hf]

theorem first_match (hf : CAt (k+1 : ℕ) f 0) (hg : CAt (k+1 : ℕ) g 0)
    (he : tape (k+1) f 0 = tape (k+1) g 0) :
    tape k (first f) 0 = tape k (first g) 0 := by
  refine Tape.ext_part fun j hj => ?_
  funext a
  rw [part_tape, part_tape,
    first_part (hf.lower (by enat_omega)), first_part (hg.lower (by enat_omega)),
    lower_part he (Nat.succ_le_succ hj), lower_part he (Nat.le_succ_of_le hj)]

theorem vert_deriv {φ : E × (I → E) → F} {x : E} {v : I → E} (A : (I → E) → F)
    (hr : CAt 1 φ (x, v))
    (ha : ∀ v (t : ℝ) w, φ (x, v + t • w) = φ (x, v) + t • A w)
    (w : I → E) :
    fderiv ℝ φ (x, v) (0, w) = A w := by
  rw [line_pd hr]
  have e (t : ℝ) : φ ((x, v) + t • (0, w)) = φ (x, v) + t • A w := by
    change φ (x + t • 0, v + t • w) = _
    rw [smul_zero, add_zero, ha]
  rw [funext e]
  pdiff
  simp

/-- Top coefficient comparison for a first-order quasilinear operator `φ`.
If inputs match through order `k`, the difference of order-`k` outputs
reads only the principal part applied to the order-(`k+1`) difference.
For `k = 0`, this is by affineness; for higher `k`, by the chain rule. -/
theorem op_symbol {φ : E × (I → E) → F}
    (hf : CAt (k+1 : ℕ) f 0) (hg : CAt (k+1 : ℕ) g 0)
    (he : tape k f 0 = tape k g 0)
    (hr : CAt ⊤ φ (first f 0)) (A : (I → E) → F)
    (ha : ∀ v (t : ℝ) w, φ (f 0, v + t • w) = φ (f 0, v) + t • A w)
    (a : Fin k → I) :
    htape k (φ ∘ first f) 0 a - htape k (φ ∘ first g) 0 a =
      A (fun i => (htape (k+1) f 0).slice i a - (htape (k+1) g 0).slice i a) := by
  let w := fun i => (htape (k+1) f 0).slice i a - (htape (k+1) g 0).slice i a
  have ew : htape k (first f) 0 a - htape k (first g) 0 a = (0, w) := by
    rw [first_part hf, first_part hg, lower_part he le_rfl]
    exact Prod.ext (sub_self _) rfl
  cases k with
  | zero =>
    have e : (first f 0).2 = (first g 0).2 + (1 : ℝ) • w := by
      rw [one_smul, add_comm]
      exact sub_eq_iff_eq_add.mp (congrArg Prod.snd ew)
    change φ (f 0, (first f 0).2) - φ (g 0, (first g 0).2) = A w
    rw [e, ha, one_smul, show g 0 = f 0 from congrArg Tape.value he.symm, add_sub_cancel_left]
  | succ k =>
    calc
      _ = fderiv ℝ φ (first f 0)
          (htape (k+1) (first f) 0 a - htape (k+1) (first g) 0 a) :=
        (pds_comp_sub (List.ofFn a) List.length_ofFn (hr.lower le_top)
          (first_reg hf) (first_reg hg)
          (first_match (hf.lower (by enat_omega)) (hg.lower (by enat_omega)) he) :)
      _ = _ := by
        rw [ew]
        exact vert_deriv A (hr.lower le_top) ha w

def Γ (z : Mat 4 × Arr3 4) : Arr3 4 := fun k i j =>
  ∑ l, z.1.inv k l * (z.2 i j l + z.2 j i l - z.2 l i j) / 2

def R (z : Arr3 4 × Arr4 4) : Mat 4 := fun i j =>
  ∑ k, (z.2 k k j i - z.2 j k k i +
    ∑ c, (z.1 k k c * z.1 c j i - z.1 k j c * z.1 c k i))

def traceR (v : Arr4 4) : Mat 4 := fun i j =>
  ∑ k, (v k k j i - v j k k i)

theorem Γ_reg {z : Mat 4 × Arr3 4} (hz : z.1.det ≠ 0) : CAt ⊤ Γ z := by
  have hi : CAt ⊤ (fun z => z.1.inv) z := CAt.matInv contDiffAt_fst hz
  unfold Γ
  est

theorem R_reg (z) : CAt ⊤ R z := by unfold R; est

theorem Γ_affine (x v) (t : ℝ) (w) :
    Γ (x, v + t • w) = Γ (x, v) + t • Γ (x, w) := by
  funext k i j
  simp only [Γ, Pi.add_apply, Pi.smul_apply]
  tens_ring

theorem R_affine (x v) (t : ℝ) (w) :
    R (x, v + t • w) = R (x, v) + t • traceR w := by
  funext i j
  simp only [R, traceR, Pi.add_apply, Pi.smul_apply]
  tens_ring

theorem christ_eq (g : X 4 → Mat 4) : christ g = Γ ∘ first g := rfl

theorem ric_eq (g : X 4 → Mat 4) : ric g = R ∘ first (christ g) := rfl

theorem factor (h : H (k+2)) (hs : h.Symm) (hm : ∀ a, (h a).Symm)
    (a : Fin k → I) :
    (2 : ℝ) • traceR (fun i => Γ (η, fun j => (h.slice j).slice i a)) =
      linRic h a := by
  have hm' (i j : I) : ((h.slice i).slice j a).Symm := hm _
  have hsw (i j r s : I) :
      (h.slice i).slice j a r s = (h.slice j).slice i a r s := by
    rw [HTape.slice_comm hs i j]
  funext i j
  simp only [Γ, traceR, linRic, Pi.smul_apply, show η.inv = η from mink_inv 3]
  tens_ring [η_symm, hm', hsw]

theorem ric_joint {g : E → X 4 → Mat 4} {p : E}
    (hg : CAt ⊤ (Function.uncurry g) (p, 0)) (hd : (g p 0).det ≠ 0) :
    CAt ⊤ (Function.uncurry fun q => ric (g q)) (p, 0) := by
  have hc : CAt ⊤ (Function.uncurry fun q => christ (g q)) (p, 0) :=
    (Γ_reg (z := first (g p) 0) hd).chain
      (f := Function.uncurry fun q => first (g q)) (first_joint hg)
  exact (R_reg _).chain
    (f := Function.uncurry fun q => first (christ (g q))) (first_joint hc)

/-- Ricci reading on the metric Taylor polynomial one order short. -/
def ricLow (t : Data (k+1)) : H k :=
  (2 : ℝ) • htape k (ric t.eval) 0

theorem ricLow_reg {t : Data (k+1)} (hd : t.value.det ≠ 0) :
    CAt ⊤ ricLow t := by
  have h : CAt ⊤ (Function.uncurry fun t : Data (k+1) => ric t.eval) (t, 0) :=
    ric_joint (Tape.cAt_eval_joint _) ((Tape.eval_zero t).symm ▸ hd)
  exact (show CAt ⊤ (fun _ => (2 : ℝ)) t from contDiffAt_const).smul
    ((h.htape_joint k le_top).chain
      (f := fun t => (t, 0)) (contDiffAt_id.prodMk contDiffAt_const))

theorem christ_smooth {g : X 4 → Mat 4} (hg : CAt (k+1 : ℕ) g 0)
    (hd : (g 0).det ≠ 0) : CAt k (christ g) 0 :=
  ((Γ_reg (z := first g 0) hd).lower le_top).chain (first_reg hg)

-- Compare against a truncation `g` (missing top coefficient). One use of
-- `op_symbol` each for Christoffel symbols and for Ricci.

theorem christ_both {f g : X 4 → Mat 4}
    (hf : CAt (k+2 : ℕ) f 0) (hg : CAt (k+2 : ℕ) g 0)
    (he : tape (k+1) f 0 = tape (k+1) g 0)
    (hd : f 0 = η)
    (hz : htape (k+2) g 0 = 0) :
    tape k (christ f) 0 = tape k (christ g) 0 ∧
      ∀ b, htape (k+1) (christ f) 0 b - htape (k+1) (christ g) 0 b =
        Γ (η, fun i => (htape (k+2) f 0).slice i b) := by
  have hv : g 0 = η := (congrArg Tape.value he).symm.trans hd
  have ef := Γ_reg (z := first f 0) (show (f 0).det ≠ 0 by rw [hd]; exact η_det)
  have eg := Γ_reg (z := first g 0) (show (g 0).det ≠ 0 by rw [hv]; exact η_det)
  rw [christ_eq, christ_eq]
  constructor
  · have lf : CAt (k+1 : ℕ) f 0 := hf.lower (by enat_omega)
    have lg : CAt (k+1 : ℕ) g 0 := hg.lower (by enat_omega)
    unfold Function.comp
    rw [tape_comp (ef.lower le_top) (first_reg lf),
      tape_comp (eg.lower le_top) (first_reg lg), first_match lf lg he]
  · intro b
    rw [op_symbol hf hg he ef (fun w => Γ (f 0, w)) (Γ_affine _), hd, hz]
    simp only [HTape.slice, Pi.zero_apply, sub_zero]

theorem ric_both {f g : X 4 → Mat 4}
    (hf : MetricAt (k+2 : ℕ) f 0) (hg : CAt (k+2 : ℕ) g 0)
    (he : tape (k+1) f 0 = tape (k+1) g 0)
    (hd : f 0 = η)
    (hz : htape (k+2) g 0 = 0) :
    (2 : ℝ) • (htape k (ric f) 0 - htape k (ric g) 0) =
      linRic (htape (k+2) f 0) := by
  have dg : (g 0).det ≠ 0 := by
    rw [show g 0 = f 0 from congrArg Tape.value he.symm]
    exact hf.det
  obtain ⟨hc, hd'⟩ := christ_both hf.reg hg he hd hz
  funext a
  rw [ric_eq, ric_eq, Pi.smul_apply, Pi.sub_apply,
    op_symbol (christ_smooth hf.reg hf.det) (christ_smooth hg dg)
      hc (R_reg _) traceR (R_affine _),
    ← factor _ (htape_symm hf.reg) (htape_mat_symm hf.reg hf.symm)]
  simp only [HTape.slice, hd']

/-- Isolate the principal part: lower terms measured using the truncation. -/
theorem principal {f : X 4 → Mat 4}
    (hf : MetricAt (k+2 : ℕ) f 0) (hd : f 0 = η) :
    linRic (htape (k+2) f 0) =
      (2 : ℝ) • htape k (ric f) 0 - ricLow (tape (k+1) f 0) := by
  unfold ricLow
  rw [← smul_sub]
  have hs : (tape (k+1) f 0).Symm := tape_symm (hf.reg.lower (by enat_omega))
  refine (ric_both hf (Tape.cAt_eval _ _) (Tape.tape_eval hs).symm hd ?_).symm
  funext a
  exact Tape.pds_eval_higher hs (w := List.ofFn a) (by simp) _

end

/-!
## Passing to the normalized metric

Identification with the actual coefficients, naturality and transfer of the
defect. Also elementary chart properties.

-/

section

open Filter Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k d : ℕ} {m : ℕ∞} {x : X 4}

theorem tape_pair_right {u : X 4 → E} {f g : X 4 → F}
    (hu : CAt k u x) (hf : CAt k f x) (hg : CAt k g x)
    (he : tape k f x = tape k g x) :
    tape k (fun y => (u y, f y)) x = tape k (fun y => (u y, g y)) x := by
  refine Tape.ext_part fun j hj => ?_
  funext a
  have hj' := Nat.cast_le (α := ℕ∞) |>.mpr hj
  rw [part_tape, part_tape, htape_pair (hu.lower hj') (hf.lower hj'),
    htape_pair (hu.lower hj') (hg.lower hj'), lower_part he hj]

theorem tape_scale_match {u : X 4 → ℝ} {f g : X 4 → F}
    (hu : CAt k u x) (hf : CAt k f x) (hg : CAt k g x)
    (he : tape k f x = tape k g x) :
    tape k (fun y => u y • f y) x = tape k (fun y => u y • g y) x := by
  have h (p : ℝ × F) : CAt k (fun p => p.1 • p.2) p := by est
  have ef := tape_comp (h _) (hu.prodMk hf)
  have eg := tape_comp (h _) (hu.prodMk hg)
  rw [tape_pair_right hu hf hg he] at ef
  exact ef.trans eg.symm

-- Multiplying by a vanishing scalar kills any discrepancy at top order.

theorem htape_zero_scale {u : X 4 → ℝ} {f g : X 4 → F}
    (hu : CAt (k+1 : ℕ) u x) (hz : u x = 0)
    (hf : CAt (k+1 : ℕ) f x) (hg : CAt (k+1 : ℕ) g x)
    (he : tape k f x = tape k g x) :
    htape (k+1) (fun y => u y • f y) x = htape (k+1) (fun y => u y • g y) x := by
  let s (p : ℝ × F) := p.1 • p.2
  have h (p : ℝ × F) : CAt ⊤ s p := by unfold s; est
  have hk := Nat.cast_le (α := ℕ∞) |>.mpr (Nat.le_succ k)
  funext a
  apply sub_eq_zero.mp
  calc
    _ = fderiv ℝ s (u x, f x)
        (htape (k+1) (fun y => (u y, f y)) x a - htape (k+1) (fun y => (u y, g y)) x a) :=
      (pds_comp_sub (List.ofFn a) List.length_ofFn ((h _).lower le_top)
        (hu.prodMk hf) (hu.prodMk hg)
        (tape_pair_right (hu.lower hk) (hf.lower hk) (hg.lower hk) he) :)
    _ = 0 := by
      rw [htape_pair hu hf, htape_pair hu hg, line_pd ((h _).lower le_top)]
      simp [s, hz, pd_const]

variable {g : X 4 → Mat 4}

theorem physical_self (g : X 4 → Mat 4) (x) : physical g x x = g x := by
  simp [physical]

theorem physical_ok (hg : TemporalAt m g x) : TemporalAt m (physical g x) x := by
  unfold physical
  exact hg.smul (by est) (Real.exp_pos _)

theorem physical_coeff (hg : TemporalAt (k+1 : ℕ) g x) :
    htape (k+1) (physical g x) x =
      htape (k+1) g x + scaleCorrection (tape k g x) := by
  let u (z : X 4) := Real.exp (-2 * z 0) - 1
  let f (z : X 4) := g (z + x)
  have eq : (fun z => physical g x (z + x)) = fun z => f z + u z • f z := by
    funext z
    have e : 2 * (x 0 - (z+x) 0) = -2 * z 0 := by rw [Pi.add_apply]; ring
    unfold u f
    rw [physical, e, sub_smul, one_smul, add_sub_cancel]
  have hu : CAt (k+1 : ℕ) u 0 := by unfold u; est
  have hf : CAt (k+1 : ℕ) f 0 :=
    CAt.chain (f := fun z => z + x) (by rw [zero_add]; exact hg.smooth) (by est)
  have hk : CAt k g x := hg.smooth.lower (by enat_omega)
  have slide (n) (a : X 4 → Mat 4) : tape n (fun z => a (z+x)) 0 = tape n a x := by
    rw [tape_comp_add_right, zero_add]
  have ht : tape k f 0 = tape k (tape k g x).eval 0 :=
    (slide k g).trans (Tape.tape_eval (tape_symm hk)).symm
  rw [← lower_part (slide _ (physical g x)) le_rfl, eq,
    htape_add (g := fun z => u z • f z) hf (hu.smul hf),
    htape_zero_scale hu (by simp [u]) hf (Tape.cAt_eval _ _) ht]
  exact congrArg₂ (· + ·) (lower_part (slide _ g) le_rfl) rfl

def pullMatL (A : Mat 4) : Mat 4 →L[ℝ] Mat 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B => B.pull A
    map_add' := fun B C => Mat.add_pull B C A
    map_smul' := fun r B => Mat.smul_pull r B A
  }

theorem pull_coeff (A : Mat 4) {f : X 4 → X 4}
    (hf : CAt k f x) (hj : ∀ z, jac f z = A)
    (hg : CAt k g (f x)) :
    htape k (pullMetric f g) x = pull A (htape k g (f x)) := by
  have eq : pullMetric f g = fun z => pullMatL A (g (f z)) := by
    funext z; rw [pullMetric, hj]; rfl
  have e : htape k (fun z => g (f z)) x = (htape k g (f x)).pre A :=
    htape_pre A (Eventually.of_forall fun z i j => congrFun (congrFun (hj z) j) i) hf hg
  rw [eq, htape_clm _ (hg.chain hf), e]
  rfl

/-! ### Normalize coordinates

Move to the orthonormal frame at x via a linear change and translation.
In these coordinates the actual physical metric coefficients of positive
orders are exactly `normalized`; the chart gives a model metric `flat`
which has the same zero-order value and whose Ricci vanishes.
-/

def enter (g : X 4 → Mat 4) (x z : X 4) : X 4 :=
  x + (frame (g x)).mv z

def leave (g : X 4 → Mat 4) (x y : X 4) : X 4 :=
  (g x).coframe.mv (y - x)

def localMetric (g : X 4 → Mat 4) (x : X 4) : X 4 → Mat 4 :=
  pullMetric (enter g x) (physical g x)

section
variable (g x)

theorem enter_zero : enter g x 0 = x := by simp [enter]
theorem leave_self : leave g x x = 0 := by simp [leave]

theorem enter_reg (z) : CAt m (enter g x) z := by unfold enter; est
theorem leave_reg (y) : CAt m (leave g x) y := by unfold leave; est

theorem jac_enter (z) : jac (enter g x) z = frame (g x) := by
  unfold enter
  rw [jac_eq, fderiv_const_add]
  exact jac_mat _ _

theorem jac_leave (y) : jac (leave g x) y = (g x).coframe := by
  unfold leave
  simp only [Mat.mv_sub]
  rw [jac_eq, fderiv_sub_const]
  exact jac_mat _ _

end

theorem frame_det {g : Mat 4} (hg : Temporal g) : (frame g).det ≠ 0 := by
  rw [frame, Mat.det_inv]
  exact inv_ne_zero (ne_of_gt hg.det_coframe_pos)

theorem local_ok (hg : TemporalAt m g x) : MetricAt m (localMetric g x) 0 :=
  MetricAt.pull (by rw [enter_zero]; exact (physical_ok hg).metricAt)
    (enter_reg _ _ _) (by rw [jac_enter]; exact frame_det hg.temporal)

theorem local_zero (hg : TemporalAt m g x) : localMetric g x 0 = η := by
  rw [localMetric, pullMetric, enter_zero, jac_enter, physical_self]
  exact hg.temporal.pull_coframe_inv

theorem local_coeff (hg : TemporalAt (k+1 : ℕ) g x) :
    htape (k+1) (localMetric g x) 0 = normalized (tape (k+1) g x) := by
  rw [localMetric, pull_coeff _ (enter_reg _ _ _) (jac_enter _ _)
      (by rw [enter_zero]; exact (physical_ok hg).smooth),
    enter_zero, physical_coeff hg]
  rfl

theorem local_ric (hg : TemporalAt (k+2 : ℕ) g x) :
    htape k (ric (localMetric g x)) 0 =
      pull (frame (g x)) (htape k (ric (physical g x)) x) := by
  have hp : MetricAt (↑k+2) (physical g x) (enter g x 0) := by
    rw [enter_zero]
    exact (physical_ok hg).metricAt.lower (by simp)
  have he : ric (localMetric g x) =ᶠ[𝓝 0] pullMetric (enter g x) (ric (physical g x)) :=
    ((enter_reg (m := ⊤) _ _ _).continuousAt.eventually (hp.ev (by simp))).mono
      fun y hy => ric_pull (hy.lower (by enat_omega)) (enter_reg _ _ _)
        (by rw [jac_enter]; exact frame_det hg.temporal)
  rw [htape_congr he, pull_coeff _ (enter_reg _ _ _) (jac_enter _ _)
    (ric_reg hp.reg hp.det), enter_zero]

theorem local_undo (hg : TemporalAt m g x) :
    physical g x = pullMetric (leave g x) (localMetric g x) := by
  have hd := ne_of_gt hg.temporal.det_coframe_pos
  funext y
  rw [pullMetric, jac_leave, localMetric, pullMetric, jac_enter,
    enter, leave, frame, Mat.inv_mv_mv hd, add_sub_cancel, Mat.inv_pull_cancel _ hd]

variable {P : X 4 → X 4}

theorem η_metric (x) : MetricAt m (fun _ => η) x :=
  ⟨contDiffAt_const, Eventually.of_forall fun _ => η_symm, η_det⟩

theorem η_ric (x) : ric (fun _ => η) x = 0 := by
  have hc : christ (fun _ => η) = fun _ => 0 := by
    funext y i j k; simp [christ, pd_const]
  funext i j; simp [ric, curvature, hc, pd_const]

theorem flat_ok (hp : CAt ⊤ P x) (hd : (jac P x).det ≠ 0) :
    MetricAt m (flat P) x :=
  (η_metric _).pull (hp.lower le_top) hd

theorem flat_ric (hp : CAt ⊤ P x) (hd : (jac P x).det ≠ 0) :
    ric (flat P) =ᶠ[𝓝 x] fun _ => 0 := by
  have hj : CAt ⊤ (jac P) x := jac_reg (hp.lower le_top)
  have hc : ContinuousAt (fun y => (jac P y).det) x := hj.det.continuousAt
  filter_upwards [hc.eventually_ne hd,
    (show CAt (↑(3 : ℕ)) P x from hp.lower le_top).ev_nat] with y hdy hy
  exact (ric_pull (η_metric _) hy hdy).trans (by rw [η_ric, Mat.zero_pull])

theorem chart_det (t : Data d) : (jac (chartNorm d t) 0).det ≠ 0 := by
  rw [(chart_start t).2, Mat.det_one]
  exact one_ne_zero

theorem chart_ok (t : Data d) : MetricAt m (flat (chartNorm d t)) 0 :=
  flat_ok (chart_reg _ _) (chart_det t)

theorem chart_ric (t : Data d) (k : ℕ) :
    htape k (ric (flat (chartNorm d t))) 0 = 0 :=
  (htape_congr (flat_ric (chart_reg _ _) (chart_det t))).trans htape_zero

section
variable (D : ℕ) (G : X 4 → Mat 4) (p : X 4)

theorem chart_eq : chart D G p = chartNorm D (tape D G p) ∘ leave G p := Eq.refl _

theorem flat_undo :
    flat (chart D G p) = pullMetric (leave G p) (flat (chartNorm D (tape D G p))) := by
  funext y
  rw [chart_eq, flat, jac_comp (chart_reg _ _).diff1 (leave_reg _ _ _).diff1, Mat.pull_mm]
  rfl

end

/-! ### The discrepancy -/

/-- Difference of the degree `k` metric coefficients, in normalized coordinates,
between physical metric and model (chart built from depth `d`).
Its measurements: gauge part zero, sense exactly readings, linear Ricci
related to physical Ricci up to lower orders. -/
def miss (d k : ℕ) (g : X 4 → Mat 4) (x : X 4) : H k :=
  htape k (localMetric g x) 0 - htape k (flat (chartNorm d (tape d g x))) 0

theorem miss_transfer (d : ℕ) (hg : TemporalAt k g x) :
    htape k (physical g x) x - htape k (flat (chart d g x)) x =
      pull (g x).coframe (miss d k g x) := by
  have hn := (local_ok hg).reg
  have hc := (chart_ok (m := k) (tape d g x)).reg
  rw [← leave_self x g] at hn hc
  rw [local_undo hg, flat_undo,
    pull_coeff _ (leave_reg _ _ _) (jac_leave _ _) hn,
    pull_coeff _ (leave_reg _ _ _) (jac_leave _ _) hc, leave_self]
  exact ((pullL _).map_sub _ _).symm

theorem miss_zero (d : ℕ) (hg : TemporalAt m g x) :
    miss d 0 g x = 0 := by
  apply sub_eq_zero.mpr
  funext a
  rw [htape_zero_apply, htape_zero_apply, local_zero hg, flat_start]

theorem miss_eq (hg : TemporalAt (k+1 : ℕ) g x) (h : k+1 ≤ d) :
    miss d (k+1) g x = defect (tape d g x) h := by
  rw [miss, local_coeff hg]
  rfl

theorem residual_miss (hg : TemporalAt (k+1 : ℕ) g x) (h : k+1 ≤ d) :
    Residual (miss d (k+1) g x) := by
  rw [miss_eq hg h]
  exact residual_defect _ _ (local_ok hg).reg (local_ok hg).symm (local_coeff hg)

theorem miss_one (hg : TemporalAt 1 g x) (h : 1 ≤ d) : miss d 1 g x = 0 :=
  (residual_miss hg h).zero_of_one

theorem miss_sense (hg : TemporalAt (k+2 : ℕ) g x) (h : k+2 ≤ d)
    (i : Fin (rowRank k)) :
    sense (miss d (k+2) g x) i = readTape d (tape d g x) (subidx h i) := by
  rw [miss_eq hg h, defect_sense, read_subidx]

theorem linRic_sub (h g : H (k+2)) : linRic (h-g) = linRic h - linRic g :=
  linRicL.map_sub h g

theorem miss_ric (hg : TemporalAt (k+2 : ℕ) g x) (d : ℕ) :
    linRic (miss d (k+2) g x) =
      (2 : ℝ) • pull (frame (g x)) (htape k (ric (physical g x)) x) -
        (ricLow (tape (k+1) (localMetric g x) 0) -
          ricLow (tape (k+1) (flat (chartNorm d (tape d g x))) 0)) := by
  rw [miss, linRic_sub, principal (local_ok hg) (local_zero hg),
    principal (chart_ok _) (flat_start _), local_ric hg, chart_ric, smul_zero]
  abel

end

/-!
## Concluding the gate test

Matching by induction via recovery on the residual subspace. Formal
flatness implies flatness of the reading functions since they vanish for
the matching polynomial pullbacks.

-/

section

open Filter Topology

variable {K : Scale} {d k : ℕ}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem negl_diff {x y : ℋ E} {y₀ : E} {f : E → F}
    (hy : Cv y y₀) (hf : CAt ⊤ f y₀) (hx : K.Negl (x - y)) :
    K.Negl (f x - f y) :=
  (Scale.PolyAt.of_cv hf hy).negl le_top hx

end

theorem negl_tape {t : ℋ (Data d)}
    (h : ∀ k (h : k ≤ d), K.Negl (t.part h)) : K.Negl t := by
  apply Scale.Negl.of_pi
  rintro ⟨w, hw⟩
  refine ((h _ hw).apply w.get).congr (Ev.all ?_)
  intro
  simp only [Tape.part, List.ofFn_get]

theorem negl_part {t : ℋ (Data d)} (h : K.Negl t) (hk : k ≤ d) : K.Negl (t.part hk) :=
  Scale.Negl.of_pi fun _ => h.apply _

theorem pull_zero (F : Mat 4) : pull F (0 : H k) = 0 :=
  (pullL F).map_zero

theorem negl_pull {F : ℋ (Mat 4)} {F₀ : Mat 4} {x : ℋ (H k)}
    (hF : Cv F F₀) (hx : K.Negl x) :
    K.Negl (pull F x) := by
  have e : K.Negl ((F, x) - (F, 0)) := by
    have h' : K.Negl (x - 0) := by simpa only [sub_zero] using hx
    exact Scale.Negl.refl.prodMk h'
  have h : CAt ⊤ (Function.uncurry (pull (k := k))) (F₀, 0) :=
    pull_reg contDiffAt_fst contDiffAt_snd
  simpa only [Function.uncurry, pull_zero, sub_zero] using
    negl_diff (hF.prodMk_nhds tendsto_const_nhds) h e

variable {G : ℋ (X 4 → Mat 4)} {p : ℋ (X 4)} {t : Data d}

/-- If mismatches are negligible at lower orders, so is discrepancy in
`ricLow` (use smoothness at the limit model's tape). -/
theorem negl_lower
    (ht : Temporal t.value) (hlim : Cv (tape d G p) t)
    (hl : ∀ j ≤ k+1, K.Negl (miss d j G p)) :
    K.Negl (ricLow (tape (k+1) (localMetric G p) 0) -
      ricLow (tape (k+1) (flat (chartNorm d (tape d G p))) 0)) := by
  let b (t : Data d) := tape (k+1) (flat (chartNorm d t)) 0
  have hr : CAt ⊤ b t :=
    ((flat_joint (chart_joint ht 0)).tape_joint (k+1) le_top).chain
      (f := fun t => (t, 0)) (contDiffAt_id.prodMk contDiffAt_const)
  have hd : (b t).value.det ≠ 0 := by
    unfold b
    rw [value_tape, flat_start]
    exact η_det
  exact negl_diff (y := b (tape d G p))
    (hlim.post hr.continuousAt) (ricLow_reg hd) (negl_tape hl)

variable {g : X 4 → Mat 4} {x : X 4}

/-! ### Formal-flatness test

Any Minkowski pullback gives zero readings (after converting to cylinder
scale). In the normalized coordinates this assumption gives a constant
multiple of a pullback; by translation and a linear change, this is
also `flat P` with `P` normalized as required for `read_of_pull`.

Later (`read_flat`): if readings and Ricci vanish to all the required
orders at the point, compare the metric with such a pullback matching
sufficiently many coefficients. Nearby, all readings for the pullback
vanish; their jets control the jets for the original metric at the point.
-/

theorem read_pull_aux (hg : TemporalAt d g x) (Q : X 4 → X 4)
    (hr : ∀ y, CAt ⊤ Q y) (c : ℝ)
    (he : ∀ z, localMetric g x z = c • flat Q z) :
    read d g x = 0 := by
  let A := jac Q 0
  have ha : (c • η).pull A = η := by
    rw [Mat.smul_pull]
    exact (he 0).symm.trans (local_zero hg)
  have hd : A.det ≠ 0 := by
    intro h
    apply η_det
    rw [← ha, Mat.det_pull, h]
    simp
  have hi : η.pull A.inv = c • η := by
    calc η.pull A.inv = ((c • η).pull A).pull A.inv := by rw [ha]
         _ = _ := Mat.pull_inv_cancel _ hd
  let P := fun z => A.inv.mv (Q z - Q 0)
  have hj (z) : jac P z = A.inv.mm (jac Q z) := by
    unfold P
    simp only [Mat.mv_sub, jac_eq, fderiv_sub_const]
    have e : jac (A.inv.mv ∘ Q) z = A.inv.mm (jac Q z) := by
      rw [jac_comp (G := A.inv.mv) A.inv.clm.differentiableAt ((hr _).diff le_top), jac_mat]
    exact e
  have heq : flat P = localMetric g x := by
    funext z
    rw [flat, hj, Mat.pull_mm, hi, Mat.smul_pull, he]
    rfl
  have hp : CAt ⊤ P 0 :=
    CAt.mv contDiffAt_const ((hr _).sub contDiffAt_const)
  have hv : P 0 = 0 := by simp [P]
  have hI : jac P 0 = Mat.one 4 := (hj 0).trans (Mat.inv_mm_self hd)
  refine read_of_pull (tape d g x) hp hv hI fun k hk => ?_
  rw [heq, trunc_tape]
  exact local_coeff (hg.of_le (Nat.cast_le.mpr hk))

/-- Model cylinder metric for exact chart `Q`, based at `x`. -/
def mimic (Q : X 4 → X 4) (x y : X 4) : Mat 4 :=
  Real.exp (2 * (y 0 - x 0)) • flat Q y

theorem mimic_phys (Q : X 4 → X 4) (x y z : X 4) :
    physical (mimic Q x) y z = Real.exp (2 * (y 0 - x 0)) • flat Q z := by
  rw [physical, mimic, smul_smul, ← Real.exp_add]
  rw [← mul_add, sub_add_sub_cancel]

theorem mimic_zero (Q : X 4 → X 4) (hr : ∀ z, CAt ⊤ Q z)
    (x y : X 4) (hg : TemporalAt d (mimic Q x) y) :
    read d (mimic Q x) y = 0 := by
  let g := mimic Q x
  refine read_pull_aux hg (Q ∘ enter g y) (fun z => (hr _).chain (enter_reg _ _ _))
    (Real.exp (2 * (y 0 - x 0))) fun z => ?_
  rw [localMetric, pullMetric, mimic_phys, Mat.smul_pull]
  unfold flat
  rw [jac_comp ((hr _).diff le_top) (enter_reg _ _ _).diff1, Mat.pull_mm]

theorem read_match {g' : X 4 → Mat 4}
    (hg : TemporalAt ⊤ g x) (hg' : TemporalAt ⊤ g' x)
    (he : tape (d+k) g x = tape (d+k) g' x) :
    tape k (read d g) x = tape k (read d g') x := by
  have hm : tape k (tape d g) x = tape k (tape d g') x := by
    refine tape_eq_iff.mpr fun w hw => ?_
    funext j
    rw [← pds_apply w (hg.smooth.tape d le_top), ← pds_apply w (hg'.smooth.tape d le_top)]
    change pds w (pds j.val g) x = pds w (pds j.val g') x
    rw [← pds_append, ← pds_append]
    exact tape_eq_iff.mp he _ (by rw [List.length_append]; have := j.property; omega)
  have e {g} (hg : TemporalAt ⊤ g x) :
      tape k (read d g) x = Tape.post (Gate.readTape d) (tape k (tape d g) x) :=
    tape_comp ((read_reg (t := tape d g x) hg.temporal).lower le_top)
      (hg.smooth.tape d le_top)
  exact (e hg).trans ((congrArg _ hm).trans (e hg').symm)

end

end Core
end

-- end internal

/-! ## Public results -/

public section

open Filter Topology
open Core -- internal

variable {d : ℕ} {g : X 4 → Mat 4} {x : X 4} {t : Data d}

theorem cAt_readTape (ht : Temporal t.value) : CAt ⊤ (readTape d) t := /-impl-/
  Core.read_reg ht

theorem cAt_chartTape (ht : Temporal t.value) (z : X 4) :
    CAt ⊤ (Function.uncurry (chartTape d)) (t, z) := /-impl-/ by
  have cf : CAt ⊤ (fun y => y.1.value.coframe) (t, z) :=
    ht.coframe_reg.chain (x := (t, z)) (f := fun y => y.1.value)
      ((Tape.cAt_value _).chain contDiffAt_fst)
  exact (chart_joint ht _).chain (x := (t, z)) (f := fun y => (y.1, y.1.value.coframe.mv y.2))
    (contDiffAt_fst.prodMk (cf.mv contDiffAt_snd))

variable (d g x) in
theorem chart_self : chart d g x x = 0 := /-impl-/ by
  rw [chart_eq, Function.comp_apply, leave_self, (chart_start _).1]

variable (d g x) in
theorem jac_chart : jac (chart d g x) x = (g x).coframe := /-impl-/ by
  rw [chart_eq, jac_comp (chart_reg _ _).diff1 (leave_reg _ _ _).diff1,
    leave_self, (chart_start _).2, Mat.one_mm, jac_leave]

variable (d g x) in
theorem cAt_chart (y : X 4) : CAt ⊤ (chart d g x) y := /-impl-/ by
  rw [chart_eq]
  exact (chart_reg _ _).chain (leave_reg _ _ _)

variable (g x) in
theorem pds_chart_eq_zero (w : List (Fin 4)) (hw : d+1 < w.length) (y : X 4) :
    pds w (chart d g x) y = 0 := /-impl-/ by
  suffices h : htape w.length (chart d g x) y = htape w.length (fun _ => 0) y from
    (htape_eq_iff.mp h w rfl).trans (pds_zero _)
  have hj : ∀ᶠ z in 𝓝 y, ∀ i j, Axes.coord j (pd i (leave g x) z) = (g x).coframe j i :=
    Eventually.of_forall fun z i j => congrFun (congrFun (jac_leave _ _ z) j) i
  rw [chart_eq, Function.comp_def,
    htape_pre _ hj (leave_reg _ _ _) (chart_reg _ _), high_zero _ hw, htape_zero]
  funext a; simp [HTape.pre]

/-- Already an exact match through order 1, regardless of readings. -/
theorem tape_one_chart (hd : 1 ≤ d) (hg : TemporalAt 1 g x) :
    tape 1 (physical g x) x =
      tape 1 (pullMetric (chart d g x) (fun _ => mink 3)) x := /-impl-/ by
  change _ = tape 1 (flat _) x
  refine Tape.ext_part fun j hj => sub_eq_zero.mp ?_
  have hj' : TemporalAt j g x := hg.of_le (by enat_omega)
  have hz : miss d j g x = 0 := by
    interval_cases j
    · exact miss_zero d hg
    · exact miss_one hg hd
  rw [part_tape, part_tape, miss_transfer d hj', hz]
  exact pull_zero _

/-- Negligible readings and Ricci imply matching to negligible errors,
in bounded regular jet regimes. -/
theorem negl_chart {K : Scale} {G : ℋ (X 4 → Mat 4)} {p : ℋ (X 4)}
    (hG : Ev (TemporalAt d G p))
    (hlim : Tendsto (fun (i : Cur) => tape d (@G i) (@p i)) curU (𝓝 t))
    (ht : Temporal t.value)
    (hread : K.Negl (read d G p))
    (hric : K.Negl (tape (d-2) (ric (physical G p)) p)) :
    K.Negl (tape d (physical G p) p -
      tape d (pullMetric (chart d G p) (fun _ => mink 3)) p) := /-impl-/ by
  change K.Negl (_ - tape d (flat _) p)
  change Cv (tape d G p) t at hlim
  have hg {k : ℕ} (h : k ≤ d) : Ev (TemporalAt k G p) :=
    hG.mono fun h' => h'.of_le (Nat.cast_le.mpr h)
  have hv : Cv (G p) t.value := hlim.post (Tape.cAt_value (k := ⊤) t).continuousAt
  -- Inductive step: the two measurements vanish (modulo negligible data).
  have step {k : ℕ} (hk : k+2 ≤ d) (hl : ∀ j ≤ k+1, K.Negl (miss d j G p)) :
      K.Negl (miss d (k+2) G p) := by
    have hz : K.Negl (pull (frame (G p)) (htape k (ric (physical G p)) p)) :=
      negl_pull (hv.post (frame_reg ht).continuousAt) (negl_part hric (by omega))
    have h2 := hz.fixL ((2 : ℝ) • ContinuousLinearMap.id ℝ _)
    have lr : K.Negl (linRic (miss d (k+2) G p)) :=
      (h2.sub (negl_lower ht hlim hl)).congr ((hg hk).mono fun h => (miss_ric h d).symm)
    have sn : K.Negl (sense (miss d (k+2) G p)) :=
      Scale.Negl.of_pi fun i => (hread.apply (subidx hk i)).congr
        ((hg hk).mono fun h => (miss_sense h hk i).symm)
    obtain ⟨L, hL⟩ := recovery k
    exact ((lr.prodMk sn).fixL L).congr
      ((hg hk).mono fun h => hL _ (residual_miss h hk))
  have hm (k) (h : k ≤ d) : K.Negl (miss d k G p) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => exact Scale.Negl.zero.congr (hG.mono fun h => (miss_zero d h).symm)
      | 1 => exact Scale.Negl.zero.congr ((hg h).mono fun h' => (miss_one h' h).symm)
      | k+2 =>
        exact step h fun j hj => ih j (by omega) (by omega)
  refine negl_tape fun k h => ?_
  exact (negl_pull (hv.post ht.coframe_reg.continuousAt) (hm k h)).congr
    ((hg h).mono fun h => (miss_transfer d h).symm)

/-- Exact version, by applying the approximate test on constant data. -/
theorem chart_matches (hg : TemporalAt d g x) (hread : read d g x = 0)
    (hric : tape (d-2) (ric (physical g x)) x = 0) :
    tape d (physical g x) x =
      tape d (pullMetric (chart d g x) (fun _ => mink 3)) x := /-impl-/ by
  have h := negl_chart (G := g) (p := x) (K := Ep.K) (Ev.all hg) tendsto_const_nhds
    hg.temporal (Scale.Negl.zero.congr (Ev.all hread.symm))
    (Scale.Negl.zero.congr (Ev.all hric.symm))
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h.cv)

/-- For a formally vacuum metric and readings vanishing at every order,
the readings also vanish to infinite order as functions of position. -/
theorem read_flat (hg : TemporalAt ⊤ g x)
    (hread : ∀ d, read d g x = 0)
    (hric : ∀ d, tape d (ric (physical g x)) x = 0)
    (d : ℕ) (w : List (Fin 4)) : pds w (read d g) x = 0 := /-impl-/ by
  let Q := chart (d+w.length) g x
  have hq : ∀ z, CAt ⊤ Q z := cAt_chart _ _ _
  have hf : CAt ⊤ (flat Q) x :=
    CAt.pull contDiffAt_const (jac_reg ((hq _).lower le_top))
  let g' := mimic Q x
  let u (y : X 4) := Real.exp (2 * (y 0 - x 0))
  have hu : CAt ⊤ u x := by unfold u; est
  have he : tape (d+w.length) g x = tape (d+w.length) g' x := by
    have eq : g = fun y => u y • physical g x y := by
      funext y
      rw [physical, smul_smul]
      unfold u
      rw [← Real.exp_add, ← mul_add, sub_add_sub_cancel, sub_self,
        mul_zero, Real.exp_zero, one_smul]
    conv_lhs => rw [eq]
    exact tape_scale_match (hu.lower le_top) ((physical_ok hg).smooth.lower le_top)
      (hf.lower le_top) (chart_matches (hg.of_le le_top) (hread _) (hric _))
  have hv : g x = g' x := congrArg Tape.value he
  have hg' : TemporalAt ⊤ g' x :=
    TemporalAt.of_symm (hu.smul hf) (show Temporal (g' x) from hv ▸ hg.temporal)
      (Eventually.of_forall fun y => (η_symm.pull _).smul _)
  have hz : read d g' =ᶠ[𝓝 x] fun _ => 0 :=
    ((hg'.of_le (j := d) le_top).eventually (by simp)).mono fun y hy =>
      mimic_zero Q hq x y hy
  rw [tape_eq_iff.mp (read_match hg hg' he) w le_rfl, pds_congr _ hz]
  exact pds_zero _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate
