module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRealCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoRealAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace

/-!
# Real secular response

Operator laws (`Echo.RealTheory`) for the secular solve for linearized Einstein
on exact AdS (ADS qres, qecho). Complex linear, time-translation equivariant
and tame. There are three operators:

* Free metrics with prescribed Weyl curvature and zero drive;
* Forced affine-periodic metrics with zero drive;
* Affine-periodic vacuum metrics with prescribed drive.

Here “drive” refers to prescribing the compact wall metric. The secular
increments (slopes) in the latter two results are **free metrics**, as
returned by the first operator.

The spatial inversion symmetry is important in this theory. For example,
the second operator is equivariant for inversion and time translation; thus
on projectively even sources its increment is a projectively even free metric.
Such an increment is then actually zero, by further results concerning free fields.

In this interface the spacetime is the closed tube, but the fields are
defined globally. Some statements are global in these conventions,
such as the linearity and equivariance statements.

For complex conjugation we write `star`. Note that this takes the conjugate
transpose on matrices; on symmetric matrices this is entrywise conjugation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Real ContDiff Matrix Matrix.Norms.Elementwise

namespace RSec
open SmoothBranching.Extensions

/-- Weyl datum for the free metric. Periodicity is needed only
on the physical half of the cylinder. -/
structure Free (w : TWeyl) : Prop extends TT.WeakFree w where
  per : ∀ x ∈ ESU.half, w (ESU.shift (2 * π) x) = w x

def asDisk (w : TWeyl) (x : V 4) := w (ESU.stereo.symm x)

/-- Weyl data as a covariant 4-tensor field in disk coordinates. -/
def four (w : TWeyl) (x : V 4) := WCart.disk x (asDisk w x)

/-- A free metric. -/
def Slope [Echo.RealOps] (k : TDisk) : Prop :=
  ∃ w, Free w ∧ Echo.realFree w = k

/-- A radial, time-periodic, wall-zero primitive of the Cartan flux.
We include existence in the interface to allow use of the primitive
even independently of the free metric. -/
structure Primitive (w : TWeyl) (a : V 4 → WCart.Form1 ℂ) : Prop where
  smooth : ContDiff ℝ ∞ a
  skew (x) : WCart.Skew1 (a x)
  per : shiftT (2 * π) a = a
  d : Set.EqOn (WCart.d1 a) (WCart.flux 0 (asDisk w)) tube
  vanishes (x) : Collar.z x = 0 → a x = 0
  radial (x) : x ∈ tube → 9/10 < Collar.radius (Collar.tail x) → WCart.Radial a x

/-! ## Bounds on the tube -/

theorem tube_uniqueDiffOn : UniqueDiffOn ℝ tube :=
  uniqueDiffOn_convex
    (convex_disk.linear_preimage (spCLM 3).toLinearMap)
    ⟨0, (preimage_interior_subset_interior_preimage continuous_sp)
      (by simpa using zero_mem_interior_disk)⟩

theorem TGood.toLocal {h} (H : TGood h) : TLocal h where
  smooth _ _ := H.smooth.contDiffAt
  symm x _ := H.symm x
  per := fun x _ => congrFun H.per x

theorem TNorm_nonneg (n h) : 0 ≤ TNorm n h :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => jnorm_nonneg ..

theorem TNorm_le {n h C} (hc : 0 ≤ C) (hh : ∀ x ∈ tube, jnorm n h x ≤ C) :
    TNorm n h ≤ C :=
  ciSup_le fun x => Real.iSup_le (hh x) hc

theorem shiftT_eq {A : Type*} (s : ℝ) (h : V 4 → A) :
    shiftT s h = (fun x => h (x + tx s 0)) := by
  funext x
  simpa only [shiftT, tx_sp, add_zero] using congrArg h (tx_add (x 0) s (sp x) 0)

theorem TLocal.jnorm_le_TNorm {h} (H : TLocal h) (n x) (hx : x ∈ tube) :
    jnorm n h x ≤ TNorm n h := by
  have sm {x} (hx : x ∈ tube) : ContDiffAt ℝ n h x :=
    (H.smooth x hx).of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have per {v} (hv : v ∈ disk) :
      Function.Periodic (fun t => jnorm n h (tx t v)) (2 * π) := by
    intro t
    dsimp only
    have he : tx (t + 2*π) v = tx t v + tx (2*π) 0 := by rw [← tx_add, add_zero]
    have sp : ContDiffAt ℝ n (fun y => h (y + tx (2*π) 0)) (tx t v) := by
      refine ContDiffAt.comp (f := fun y => y + tx (2*π) 0) _ (sm ?_)
        (contDiffAt_id.add contDiffAt_const)
      rw [← he]
      exact tx_mem_tube.mpr hv
    have hx : tx t v ∈ tube := tx_mem_tube.mpr hv
    rw [he, ← jnorm_comp_add_right, ← jnormWithin_eq_jnorm tube_uniqueDiffOn hx sp,
      ← jnormWithin_eq_jnorm tube_uniqueDiffOn hx (sm hx), ← shiftT_eq]
    exact jnormWithin_congr H.per.eventuallyEq_nhdsWithin hx
  have hc : ContinuousOn (fun q : ℝ × V 3 => jnorm n h (tx q.1 q.2))
      (Set.Icc 0 (0 + 2*π) ×ˢ disk) := fun q hq =>
    ((sm (tx_mem_tube.mpr hq.2)).continuousAt_jnorm.comp (f := fun q : ℝ × V 3 => tx q.1 q.2)
      (continuous_fst.tx continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_disk).bddAbove_image hc
  refine le_ciSup₂ (f := fun x (_ : x ∈ tube) => jnorm n h x) ⟨C, ?_⟩ x hx
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Set.mem_iUnion.mp hz
  obtain ⟨s, hs, e⟩ := (per hy).exists_mem_Ico (by positivity) (y 0) 0
  exact hC ⟨(s, sp y), ⟨⟨hs.1, hs.2.le⟩, hy⟩, by simpa only [tx_sp] using e.symm⟩

end RSec

namespace Echo

open RSec

class RealTheory [RealOps] : Prop where
  -- Free metrics
  free {w} : Free w → Exact (realFree w)
  free_L {w} : Free w → ∀ x ∈ tube, L (realFree w) x = 0
  free_four {w} : Free w → ∀ x ∈ tube,
    Ext.EE.Spot.linWeyl baseB (realFree w) x = Collar.z x • four w x

  free_zero : realFree 0 = 0
  free_add {w w'} : Free w → Free w' → realFree (w + w') = realFree w + realFree w'
  free_smul {w} : Free w → ∀ c : ℂ, realFree (c • w) = c • realFree w
  free_star {w} : Free w → realFree (star w) = star (realFree w)
  free_time {w} : Free w → ∀ s, realFree (w ∘ ESU.shift s) = shiftT s (realFree w)
  free_congr {w w'} : Set.EqOn w w' ESU.half → realFree w = realFree w'
  free_rotate {w v} {O : Mat 3 3} :
    Free w → Free v → Oᵀ * O = 1 →
    (∀ x ∈ tube, four v x =
      WCart.pull ((Collar.border O).map Complex.ofReal) (four w (Collar.border O *ᵥ x))) →
    realFree v = rotate O (realFree w)

  free_bound (n : ℕ) : ∃ C > 0, ∀ w, Free w → ∀ x,
    jnorm n (realFree w) x ≤ C * eSup (n+100) w ESU.half

  primitive : ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ w, Free w → ∃ a, Primitive w a ∧
    ∀ n x, jnorm n a x ≤ C n * eSup (n+100) w ESU.half

  -- Forced solve
  sec {F} : TCompatible F → Exact (realSec F).1
  sec_L {F} : TCompatible F → ∀ x ∈ tube,
    L (affine (realSec F).1 (realSec F).2) x = (Collar.z x)^4 • F x

  sec_zero : realSec 0 = 0
  sec_add {F G} : TCompatible F → TCompatible G → realSec (F + G) = realSec F + realSec G
  sec_smul {F} : TCompatible F → ∀ c : ℂ, realSec (c • F) = c • realSec F
  sec_star {F} : TCompatible F → realSec (star F) = star (realSec F)
  sec_time {F} : TCompatible F → ∀ s, realSec (shiftT s F) =
    (shiftT s (realSec F).1, shiftT s (realSec F).2)
  sec_congr {F G} : Set.EqOn F G tube → realSec F = realSec G
  sec_invert {F} : TCompatible F →
    realSec (invert F) = (invert (realSec F).1, invert (realSec F).2)

  sec_bound (n : ℕ) : ∃ C > 0, ∀ F, TCompatible F → ∀ x,
    jnorm n (realSec F).1 x ≤ C * TNorm (4*n+1000) F ∧
    jnorm n (realSec F).2 x ≤ C * TNorm (4*n+1000) F

  sec_slope_bound : ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ F, TCompatible F →
    ∃ w, Free w ∧ realFree w = (realSec F).2 ∧
      ∀ n, eSup n w ESU.half ≤ C n * TNorm (4*n+1000) F

  -- Driven vacuum
  drive {Λ} : Drive Λ →
    TGood (realDrive Λ).1 ∧ Radial (realDrive Λ).1 ∧ Clean (realDrive Λ).1
  drive_wall {Λ} : Drive Λ → wall (realDrive Λ).1 = Λ
  drive_L {Λ} : Drive Λ → ∀ x ∈ tube,
    L (affine (realDrive Λ).1 (realDrive Λ).2) x = 0

  drive_zero : realDrive 0 = 0
  drive_add {Λ Λ'} : Drive Λ → Drive Λ' → realDrive (Λ + Λ') = realDrive Λ + realDrive Λ'
  drive_smul {Λ} : Drive Λ → ∀ c : ℂ, realDrive (c • Λ) = c • realDrive Λ
  drive_star {Λ} : Drive Λ → realDrive (star Λ) = star (realDrive Λ)
  drive_time {Λ} : Drive Λ → ∀ s, realDrive (wallShift s Λ) =
    (shiftT s (realDrive Λ).1, shiftT s (realDrive Λ).2)

  drive_bound (n : ℕ) : ∃ C > 0, ∀ Λ, Drive Λ → ∀ x,
    jnorm n (realDrive Λ).1 x ≤ C * bSup (4*n+1100) Λ Set.univ ∧
    jnorm n (realDrive Λ).2 x ≤ C * bSup (4*n+1100) Λ Set.univ

  drive_slope_bound : ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ Λ, Drive Λ →
    ∃ w, Free w ∧ realFree w = (realDrive Λ).2 ∧
      ∀ n, eSup n w ESU.half ≤ C n * bSup (4*n+1100) Λ Set.univ

namespace RealTheory

variable [RealOps] [RealTheory]

theorem sec_slope {F} (h : TCompatible F) : Slope (realSec F).2 := by
  obtain ⟨C, -, hC⟩ := sec_slope_bound
  obtain ⟨w, hw, e, -⟩ := hC F h
  exact ⟨w, hw, e⟩

theorem drive_slope {Λ} (h : Drive Λ) : Slope (realDrive Λ).2 := by
  obtain ⟨C, -, hC⟩ := drive_slope_bound
  obtain ⟨w, hw, e, -⟩ := hC Λ h
  exact ⟨w, hw, e⟩

end RealTheory

end Echo

namespace RSec.Slope

open Echo

variable [RealOps] [RealTheory] {k : TDisk}

theorem exactDisk (h : Slope k) : Exact k := by
  obtain ⟨_, hw, rfl⟩ := h
  exact RealTheory.free hw

theorem L_zero (h : Slope k) : ∀ x ∈ tube, L k x = 0 := by
  obtain ⟨_, hw, rfl⟩ := h
  exact RealTheory.free_L hw

end RSec.Slope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
