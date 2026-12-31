module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondConicBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeDeskAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone

-- internal

/-!
# Transport operator as a commutator

Exact formulas across the two conventions used with the axial model
and the ray pencil. For the front (using true aligned components) we
may apply the operator commutator with multiplication by the phase,
using the lab-component operator in aligned variables, then convert
the components of the result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Accelerate -- internal

open ER Wedge Cyl
open Source (Config)

variable {c : Config}

namespace ER.Frozen
open scoped ER.Tensor PD
open ER.Raw
variable {x : X 4} {Φ : ScalF} {g A : TenF}

-- begin internal

private def diffHess (Φ : ScalF) (A : TenF) (x : X 4) (i j : Fin 4) :=
  hes4 Φ x i j • A x + grad4 Φ x i • grad4 A x j + grad4 Φ x j • grad4 A x i

private lemma diffInput (hp : CAt 2 Φ x) (ha : CAt 2 A x) :
    (0 : Frozen).input (Φ • A) x - Φ x • (0 : Frozen).input A x =
      Inp.mk 0 (fun i => grad4 Φ x i • A x) (diffHess Φ A x) 0 := by
  rw [input, input, data_zero]
  funext i
  cases i with
  | g i => exact sub_self _
  | p i j =>
    exact congrFun (show grad4 (Φ • A) x i - Φ x • grad4 A x i = _ by
      unfold grad4
      pdiff
      abel) j
  | q i j k =>
    exact congrFun (show hes4 (Φ • A) x i j - Φ x • hes4 A x i j = diffHess Φ A x i j by
      unfold diffHess hes4 grad4
      pdiff
      abel) k
  | data i =>
    change (0 : ℝ) - Φ x * 0 = 0
    simp

-- end internal

/-- Amplitude transport on tensors as commutator with the phase.
No eikonal assumption; uses actual (not lab) components. -/
theorem front_commutator (s : Frozen) (hg : Mat.det (unpack (g x)) ≠ 0)
    (hp : CAt 2 Φ x) (ha : CAt 2 A x) :
    s.linF g (Φ • A) x - Φ x • s.linF g A x =
      normalizer (g x) • s.front g Φ A x := /-impl-/ by
  let j := s.input g x
  let u := invTen (g x)
  let r := normalizer (g x)
  let δ := Inp.mk 0 (fun i => grad4 Φ x i • A x) (diffHess Φ A x) 0
  have L := j.linF_linear u r
  have e : Inp.mk δ.g 0 0 δ.data = 0 := by funext i; cases i <;> rfl
  change j.linF u r ((0 : Frozen).input _ x) - Φ x • j.linF u r _ = _
  rw [← L.map_smul, ← L.map_sub, diffInput hp ha]
  rw [Inp.linF_decomp (j := j) (u := u) (invTen_isInv hg) r δ, e, L.map_zero, add_zero]
  unfold front Raw.front
  refine congrArg (r • ·) (congrArg (· + _) ?_)
  change wave u (diffHess Φ A x) =
      (2 : ℝ) • (∑ i, mv u (grad4 Φ x) i • grad4 A x i) +
      (∑ i, ∑ j, unpack u i j * hes4 Φ x i j) • A x
  ein_tensor [wave, diffHess, mv]

end ER.Frozen

namespace Wedge.Desk

variable {D : Desk c} {g h : TenF} {x : X 4}

/-- Change Eulerian components to components in the aligned chart. -/
def reclad (D : Desk c) (x : X 4) : Ten ℝ →L[ℝ] Ten ℝ :=
  (pullSym (jac D.phi x)).toContinuousLinearMap

/-- Local hypotheses for the frame change on the linearized operator. -/
structure Clothed (D : Desk c) (g : TenF) (x : X 4) : Prop where
  pose : CAt 3 D.pose (x 0)
  valid : (D.pose (x 0)).Valid
  aux : CAt 1 D.f.a (D.phi x)
  field : CAt 2 g x
  temporal : Temporal (unpack (g x))

namespace Clothed
variable (hd : D.Clothed g x)
include hd

-- begin internal

private theorem aligned : D.Aligned x := ⟨hd.pose.lower (by decide), hd.valid⟩
private theorem phi : CAt 3 D.phi x := Source.chart_reg hd.pose hd.valid

private theorem time : jac D.phi x 0 = Pi.single 0 1 := by
  have e : jac D.phi x 0 = Mat.one 4 0 := hd.aligned.time
  rw [e]
  funext i
  simp [Mat.one, Pi.single_apply, eq_comm]

private theorem labreg (hh : CAt 2 h x) :
    CAt 2 (h ∘ D.psi) (D.phi x) :=
  ((show CAt 2 h (D.psi (D.phi x)) by rwa [hd.aligned.cancel])).chain hd.aligned.psi

private theorem germ (u : TenF) :
    (fun y => D.reclad y (u y)) =ᶠ[𝓝 x] pullTen D.phi (u ∘ D.psi) := by
  filter_upwards [hd.aligned.germ] with y hy
  change D.psi (D.phi y) = y at hy
  rw [pullTen_eq, Function.comp_apply, hy]; rfl

-- end internal

theorem change_frame (hh : CAt 2 h x) :
    (pullFrozen D.phi D.f).linF (fun y => D.reclad y (g y)) (fun y => D.reclad y (h y)) x =
      D.reclad x (D.linF g h x) := /-impl-/ by
  have t : Temporal (tensor (g ∘ D.psi) (D.phi x)) := by
    change Temporal (unpack (g (D.psi (D.phi x))))
    rw [hd.aligned.cancel]
    exact hd.temporal
  rw [Frozen.linF_congr_at (hd.germ g) rfl (hd.germ h)]
  rw [linF_pull hd.phi hd.aligned.det (hd.labreg hd.field) t.lorentz.det (hd.labreg hh)
    hd.aux hd.time (normalizer_ne t), pullTen_eq]
  rfl

theorem reclad_reg (hh : CAt 2 h x) :
    CAt 2 (fun y => D.reclad y (h y)) x := /-impl-/
  (cAt_pullTen hd.phi (hd.labreg hh)).congr_of_eventuallyEq (hd.germ h)

/-- Express the transport in true components using the commutator
in lab components. -/
theorem front {Φ : ScalF} (hp : CAt 2 Φ x) (hh : CAt 2 h x) :
    normalizer (D.reclad x (g x)) •
      (pullFrozen D.phi D.f).front (fun y => D.reclad y (g y)) Φ
        (fun y => D.reclad y (h y)) x =
    D.reclad x (D.linF g (Φ • h) x - Φ x • D.linF g h x) := /-impl-/ by
  have det : Mat.det (unpack (D.reclad x (g x))) ≠ 0 := by
    change Mat.det (unpack (pullSym _ _)) ≠ 0
    rw [unpack_pullSym, Mat.det_pull]
    exact mul_ne_zero hd.temporal.lorentz.det (pow_ne_zero _ hd.aligned.det)
  have e : Φ • (fun y => D.reclad y (h y)) = fun y => D.reclad y ((Φ • h) y) :=
    funext fun y => (map_smul (D.reclad y) (Φ y) (h y)).symm
  refine (Frozen.front_commutator (g := fun y => D.reclad y (g y)) _ det hp
    (hd.reclad_reg hh)).symm.trans ?_
  rw [map_sub, (D.reclad x).map_smul]
  congr 1
  · exact (congrArg (fun A => (pullFrozen D.phi D.f).linF _ A x) e).trans
      (hd.change_frame (show CAt 2 (Φ • h) x from hp.smul hh))
  · exact congrArg (Φ x • ·) (hd.change_frame hh)

end Clothed
end Wedge.Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
