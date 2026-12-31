module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Lift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorVariation

-- internal

/-!
# Differential identities (V A2, E1), local fields

Bridges from jet formulas to field operators and to ordinary coordinate
geometry. Throughout this API, g is in wave variables, the physical
metric is `tensor (physical ell g)`. Here ell is log scale; `einPhys`,
`divPhys`, `JPhys`, `linEinPhys` just need ell. To match all the frozen
operators to this geometry, we require that their scale input z is
indeed the gradient of ell near the point.

Core bridges:
* For Ricci, stress variations and auxiliaries we exploit the formulas over
  differential rings. `Lift` specializes them to real jets (`Geo.Tensor`
  has bridges to pointwise differential operators like Ricci).
* For divergence identities we now can mostly appeal to the ordinary
  field-level Bianchi and variations. In particular we can work directly
  with a local equation holding near x, not on the whole jet.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped PolyRel.Tactic Tensor

open Filter Topology
open scoped Accelerate FastAdditive

lemma Raw.ricPhys_symmDZ {R : Type} [CommRing R] [Algebra ℚ R] {g u : Ten R}
    (hu : IsInv g u) (p : Four (Ten R)) (q : Four (Four (Ten R)))
    (z : Four R) (dz : Four (Four R)) :
    ricPhys g u p q z dz = ricPhys g u p q z (unpack (pack dz)) := /-impl-/ by
  delta ricPhys ric
  ein_tensor [physDDlow, dLorenz, wave, lorenz] with [hu]

lemma physical_zero (g : TenF) : physical 0 g = g := /-impl-/ by
  funext x
  simp [physical]

variable {g h : TenF} {x : X 4} {c v : VecF} {s ds : Frozen}
    {ell : ScalF} {Λ : ℝ} {k : ℕ∞}

local notation "G" => (tensor (physical ell g))
local notation "U" => (invTen (g x))

/-! ## Connections and curvatures -/

lemma physical_cAt (hg : CAt k g x) (he : CAt k ell x) :
    CAt k (physical ell g) x := /-impl-/
  (contDiffAt_const.mul he).exp.smul hg

lemma tensor_metricAt (hg : CAt k g x) (hd : (tensor g x).det ≠ 0) :
    MetricAt k (tensor g) x := /-impl-/
  ⟨hg.tensor, Eventually.of_forall (tensor_symm _), hd⟩

lemma ev_tensor_det (hg : CAt k g x) (hd : (tensor g x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (tensor g y).det ≠ 0 := /-impl-/
  (tensor_metricAt hg hd).ev_isMetric.mono fun _ m => m.det

lemma tensor_temporalAt (hg : CAt k g x) (ht : Temporal (tensor g x)) :
    TemporalAt k (tensor g) x := /-impl-/
  TemporalAt.of_metricAt (tensor_metricAt hg ht.lorentz.det) ht

lemma physical_metricAt (hg : CAt k g x) (hd : (tensor g x).det ≠ 0)
    (he : CAt k ell x) :
    MetricAt k G x := /-impl-/ by
  exact (tensor_metricAt hg hd).conformal
    ((contDiffAt_const (c := (2 : ℝ))).mul he).exp (Real.exp_ne_zero _)

lemma physical_temporal (ht : Temporal (tensor g x)) :
    Temporal (G x) := /-impl-/
  ht.smul (Real.exp_pos _)

lemma unpack_gamma (g : TenF) (x : X 4) (k : Fin 4) :
    unpack (Raw.gamma (invTen (g x)) (grad4 g x) k) = christ (tensor g) x k := /-impl-/ by
  delta christ
  simp only [pd_tensor, tensor, ← invTen_unpack]
  ein_tensor [Raw.gamma, grad4]

lemma invTen_smul (c : ℝ) (g : Ten ℝ) :
    invTen (c • g) = c⁻¹ • invTen g := /-impl-/ by
  apply unpack_injective
  rw [invTen_unpack, unpack_smul, Mat.inv_smul, unpack_smul, invTen_unpack]

lemma pd_exp2 (he : CAt 1 ell x) (i : Fin 4) :
    pd i (fun y => Real.exp (2 * ell y)) x =
      2 * Real.exp (2 * ell x) * pd i ell x := /-impl-/ by
  rw [pd_scalar i (a := fun y => 2 * ell y) (Real.hasDerivAt_exp _)
      ((differentiableAt_const _).mul he.diff1),
    pd_mul _ (differentiableAt_const _) he.diff1, pd_const]
  ring

lemma grad4_physical (hg : CAt 1 g x) (he : CAt 1 ell x) :
    grad4 (physical ell g) x =
      Real.exp (2 * ell x) • Raw.physD (g x) (grad4 g x) (grad4 ell x) := /-impl-/ by
  funext i
  delta physical
  rw [grad4, pd_smul _ (a := fun y => Real.exp (2 * ell y))
      ((differentiableAt_const _).mul he.diff1).exp hg.diff1, pd_exp2 he]
  ein_tensor [grad4, Raw.physD]

-- The determinant hypothesis is unnecessary but retained for API stability.

set_option linter.unusedVariables false in
lemma unpack_gammaPhys (hg : CAt 1 g x) (hd : (tensor g x).det ≠ 0)
    (he : CAt 1 ell x) (k : Fin 4) :
    unpack (Raw.gamma U (Raw.physD (g x) (grad4 g x) (grad4 ell x)) k) =
      christ G x k := /-impl-/ by
  clear hd
  rw [← unpack_gamma, grad4_physical hg he]
  simp only [physical, invTen_smul]
  ein_tensor [Raw.gamma] with [inv_mul_cancel₀ (Real.exp_ne_zero (2 * ell x))]

lemma Frozen.ofScale_a (he : CAt (k+1) ell x) :
    CAt k (Frozen.ofScale ell).a x := /-impl-/ by
  change CAt k (fun y => Raw.aux (grad4 ell y) 0 0 0) x
  polysmooth
  exact grad4_cAt he

lemma Frozen.z_dz (ha : CAt 1 s.a x)
    (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell) :
    (s.input g x).z = grad4 ell x ∧ (s.input g x).dz = hes4 ell x := /-impl-/ by
  refine ⟨hz.eq_of_nhds, ?_⟩
  funext i j
  have eq : (fun y => s.a y (.z j)) =ᶠ[𝓝 x] (fun y => grad4 ell y j) :=
    hz.mono fun _ h => congrFun h _
  exact (pd_apply i ha.diff1 (.z j)).symm.trans (pd_congr i eq)

lemma unpack_ricPhys (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0)
    (he : CAt 2 ell x) :
    unpack (Raw.ricPhys (g x) U (grad4 g x) (hes4 g x)
      (grad4 ell x) (hes4 ell x)) = ric G x := /-impl-/ by
  have a := Frozen.ofScale_a (k := 1) he
  have e := (Lift.curvatures hg hd a he .rfl).1
  obtain ⟨z, dz⟩ := Frozen.z_dz (g := g) a (ell := ell) .rfl
  rw [z, dz] at e
  exact e

lemma unpack_ric (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0) :
    unpack (Raw.ric U (grad4 g x) (hes4 g x)) = ric (tensor g) x := /-impl-/ by
  have e := unpack_ricPhys hg hd (ell := 0) contDiffAt_const
  have d : Raw.physD (g x) (grad4 g x) 0 = grad4 g x := by
    funext i; simp [Raw.physD]
  have q : Raw.physDDlow (g x) (grad4 g x) 0 0 = 0 := by
    funext i j; simp [Raw.physDDlow]
  rw [physical_zero, grad4_zero, hes4_zero, Pi.zero_apply, Pi.zero_apply,
      Raw.ricPhys, d, q, add_zero] at e
  exact e

/-! ## The physical operators -/

lemma JPhys_eq_lie (hg : CAt 1 g x) (he : CAt 1 ell x) (v : VecF) :
    tensor (physical ell (JPhys ell g v)) x = lie v G x := /-impl-/ by
  delta lie
  have d (i) : pd i (tensor (physical ell g)) x =
      unpack (grad4 (physical ell g) x i) := congrFun (pd_tensor i _) x
  simp only [d]
  rw [grad4_physical hg he]
  change unpack (Real.exp (2 * ell x) •
    Raw.J (g x) (grad4 g x) (grad4 ell x) (v x) (grad4 v x)) = _
  ein_tensor [Raw.J, Raw.mv, tensor, physical, grad4]

lemma physical_inv :
    (G x).inv = (Real.exp (2 * ell x))⁻¹ • unpack U := /-impl-/ by
  rw [tensor, ← invTen_unpack, physical, invTen_smul]
  rfl

-- As for unpack_gammaPhys, this could dispense with the determinant hypothesis.

lemma divPhys_eq_div2 (hg : CAt 1 g x) (hd : (tensor g x).det ≠ 0)
    (he : CAt 1 ell x) (h : TenF) :
    divPhys ell g h x = Real.exp (2 * ell x) • div2 G (tensor h) x := /-impl-/ by
  change Raw.div U (Raw.gamma U
    (Raw.physD (g x) (grad4 g x) (grad4 ell x))) (h x) (grad4 h x) = _
  delta div2 nabla2
  simp only [pd_tensor, ← unpack_gammaPhys hg hd he]
  rw [physical_inv]
  ein_tensor [tensor, grad4, Raw.div] with [inv_mul_cancel₀ (Real.exp_ne_zero (2*ell x))]

lemma unpack_einPhys (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0)
    (he : CAt 2 ell x) :
    unpack (einPhys ell g x) = ein G x := /-impl-/ by
  exact (Lift.curvatures hg hd (Frozen.ofScale_a (k := 1) he) he .rfl).2

lemma physical_rev (f : Ten ℝ) :
    unpack (Raw.rev (g x) U f) =
      unpack f - ((G x).trace (unpack f) / 2) • G x := /-impl-/ by
  rw [Mat.trace, physical_inv]
  ein_tensor [tensor, physical, Raw.rev, Raw.tr] with [inv_mul_cancel₀ (Real.exp_ne_zero (2*ell x))]

lemma einPhys_vacuum_iff (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0)
    (he : CAt 2 ell x) :
    einPhys ell g x + (Λ * Real.exp (2 * ell x)) • g x = 0 ↔
      ric G x = Λ • G x := /-impl-/ by
  rw [← unpack_injective.eq_iff, unpack_add, unpack_einPhys hg hd he, mul_smul]
  exact ein_add_eq_zero_iff_four (physical_metricAt hg hd he).isMetric Λ

lemma unpack_linEinPhys (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0)
    (he : CAt 2 ell x) (hh : CAt 2 h x) :
    unpack (linEinPhys ell g h x) = dEin G (tensor (physical ell h)) x := /-impl-/ by
  have a := Frozen.ofScale_a (k := 1) he
  have z : Raw.z ∘ (0 : Frozen).a =ᶠ[𝓝 x] grad4 0 := by rw [grad4_zero]; exact .rfl
  have e := Lift.variation (l := 0) (ds := 0) hg hd a he .rfl hh contDiffAt_const contDiffAt_const z
  simp only [Pi.zero_apply, mul_zero, zero_smul, add_zero] at e
  exact e

lemma linEinPhys_rev (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0)
    (he : CAt 2 ell x) (hh : CAt 2 h x)
    (heq : ric G x = Λ • G x) :
    unpack (Raw.rev (g x) U (linEinPhys ell g h x + Λ • physical ell h x)) =
      dRic G (tensor (physical ell h)) x - Λ • tensor (physical ell h) x := /-impl-/ by
  rw [physical_rev (ell := ell), unpack_add, unpack_linEinPhys hg hd he hh]
  change dEin G _ x + Λ • tensor (physical ell h) x - _ = _
  delta dEin dScal scal
  rw [heq]
  simp only [Mat.trace, Mat.dInv, physical_inv]
  ein_tensor [tensor, physical, Mat.mm] with [invTen_isInv hd,
    inv_mul_cancel₀ (Real.exp_ne_zero (2*ell x))]

lemma Frozen.ofScale_data (he : CAt (k+2) ell x) :
    CAt k (Frozen.ofScale ell).data x := /-impl-/ by
  rw [show k+2 = k+1+1 from (add_assoc k 1 1).symm] at he
  exact data_cAt (ofScale_a he) contDiffAt_const contDiffAt_const

lemma einPhys_cAt (hg : CAt (k+2) g x) (hd : (tensor g x).det ≠ 0)
    (he : CAt (k+2) ell x) :
    CAt k (einPhys ell g) x := /-impl-/ by
  have j := Frozen.input_cAt hg (Frozen.ofScale_data he)
  have d : Mat.det (unpack ((Frozen.ofScale ell).input g x).g) ≠ 0 := hd
  exact ((Inp.localEin_cAt d).lower le_top).comp x j

lemma linEinPhys_cAt (hg : CAt (k+2) g x) (hd : (tensor g x).det ≠ 0)
    (he : CAt (k+2) ell x) (hh : CAt (k+2) h x) :
    CAt k (linEinPhys ell g h) x := /-impl-/ by
  have j := Frozen.input_cAt hg (Frozen.ofScale_data he)
  have js := Frozen.input_cAt (s := 0) hh (by rw [Frozen.data_zero]; exact contDiffAt_const)
  change CAt k (fun y => ((Frozen.ofScale ell).input g y).linEin (invTen (g y))
    ((0 : Frozen).input h y)) x
  polysmooth
  exact ((invTen_cAt hd).lower le_top).chain (hg.lower le_self_add)

lemma JPhys_cAt (hg : CAt (k+1) g x) (he : CAt (k+1) ell x)
    (hv : CAt (k+1) v x) :
    CAt k (JPhys ell g v) x := /-impl-/
  Frozen.J_cAt hg (Frozen.ofScale_a he) hv

section Bianchi
variable (hg : CAt 3 g x) (hd : (tensor g x).det ≠ 0) (he : CAt 3 ell x)
include hg hd he

lemma einPhys_germ :
    tensor (einPhys ell g) =ᶠ[𝓝 x] ein G := /-impl-/ by
  filter_upwards [hg.ev (by simp), he.ev (by simp), ev_tensor_det hg hd]
    with y g3 e3 d using unpack_einPhys (g3.lower (by decide)) d (e3.lower (by decide))

lemma linEinPhys_J (hv : CAt 3 v x) :
    unpack (linEinPhys ell g (JPhys ell g v) x) =
      lie v (tensor (einPhys ell g)) x := /-impl-/ by
  have j : tensor (physical ell (JPhys ell g v)) =ᶠ[𝓝 x] lie v G := by
    filter_upwards [hg.ev (by simp), he.ev (by simp)] with y g3 e3
    exact JPhys_eq_lie (g3.lower (by decide)) (e3.lower (by decide)) v
  rw [unpack_linEinPhys (hg.lower (by decide)) hd (he.lower (by decide))
        (JPhys_cAt (k := 2) hg he hv),
    dEin_congr .rfl j, dEin_lie (physical_metricAt hg hd he) hv]
  exact lie_congr .rfl (einPhys_germ hg hd he).symm

lemma div_einPhys_add (Λ : ℝ) :
    divPhys ell g (einPhys ell g + Λ • physical ell g) x = 0 := /-impl-/ by
  have p := (einPhys_germ hg hd he).add (.refl _ (Λ • G))
  rw [divPhys_eq_div2 (hg.lower (by decide)) hd (he.lower (by decide)),
    tensor_add, tensor_smul, div2_congr .rfl p]
  have z : div2 G (ein G + Λ • G) x = 0 := div2_ein_add (physical_metricAt hg hd he) _
  rw [z, smul_zero]

lemma div_einPhys :
    divPhys ell g (einPhys ell g) x = 0 := /-impl-/ by
  simpa only [zero_smul, add_zero] using div_einPhys_add hg hd he 0

/-- Off-shell linearized Bianchi. Vanishing of this RHS on vacuum
is below. -/
lemma div_linEinPhys_off (hh : CAt 3 h x) :
    divPhys ell g (linEinPhys ell g h) x =
      Real.exp (2 * ell x) •
        -dDiv2 G (tensor (physical ell h)) (tensor (einPhys ell g)) x := /-impl-/ by
  have j : tensor (linEinPhys ell g h) =ᶠ[𝓝 x] dEin G (tensor (physical ell h)) := by
    filter_upwards [hg.ev (by simp), he.ev (by simp), hh.ev (by simp), ev_tensor_det hg hd]
      with y g3 e3 h3 d
    exact unpack_linEinPhys (g3.lower (by decide)) d (e3.lower (by decide)) (h3.lower (by decide))
  rw [divPhys_eq_div2 (hg.lower (by decide)) hd (he.lower (by decide)),
    div2_congr .rfl j, dEin_bianchi (physical_metricAt hg hd he)
      (physical_cAt hh he).tensor (Eventually.of_forall (tensor_symm _)),
    dDiv2_congr .rfl .rfl (einPhys_germ hg hd he)]

lemma div_linEinPhys (hh : CAt 3 h x)
    (heq : ∀ᶠ y in 𝓝 x, einPhys ell g y = 0) :
    divPhys ell g (linEinPhys ell g h) x = 0 := /-impl-/ by
  have z : tensor (einPhys ell g) =ᶠ[𝓝 x] 0 := by
    filter_upwards [heq] with y h
    rw [tensor, h]; rfl
  rw [div_linEinPhys_off hg hd he hh, dDiv2_congr .rfl .rfl z]
  funext i
  have p (a : Fin 4) : pd a (0 : X 4 → Mat 4) x = 0 := pd_const ..
  simp [dDiv2, nabla2, p]

end Bianchi

namespace Frozen

/-! ## Geometry with frozen settings -/

lemma trace_christ (hg : CAt 1 g x) (hd : (tensor g x).det ≠ 0)
    (he : CAt 1 ell x) (hz : Raw.z (s.a x) = grad4 ell x) (k : Fin 4) :
    (tensor g x).trace (christ G x k) =
      Raw.trConn U (s.a x) (s.C g x) k := /-impl-/ by
  rw [C, Raw.trConn_C (invTen_isInv hd), hz, ← unpack_gammaPhys hg hd he,
    Mat.trace]
  have e : (tensor g x).inv = unpack U := (invTen_unpack _).symm
  rw [e]
  rfl

lemma C_zero_iff (hg : CAt 1 g x) (hd : (tensor g x).det ≠ 0)
    (ha : s.a x = 0) :
    s.C g x = 0 ↔ ∀ k, (tensor g x).trace (christ (tensor g) x k) = 0 := /-impl-/ by
  have hz : Raw.z (s.a x) = grad4 (0 : ScalF) x := by rw [ha, grad4_zero]; rfl
  have t := trace_christ (ell := 0) hg hd contDiffAt_const hz
  have e (w : X 4) : Raw.trConn U 0 w = Raw.mv U w := by
    ein_tensor [Raw.trConn, Raw.gSourceUpper, Raw.conn, Raw.b, Raw.T, Raw.tr, Raw.mv]
  rw [physical_zero, ha, e] at t
  have mv0 (v : Ten ℝ) : Raw.mv v 0 = 0 := by ein_tensor [Raw.mv]
  simp_rw [t]
  constructor
  · intro h k; rw [h, mv0]; rfl
  · intro h
    rw [← (invTen_isInv hd).mv_mv (s.C g x), show Raw.mv U (s.C g x) = 0 from funext h, mv0]

lemma J_eq (hz : Raw.z (s.a x) = grad4 ell x) :
    s.J g v x = JPhys ell g v x := /-impl-/ by
  rw [J, hz]
  rfl

lemma div_eq (hz : Raw.z (s.a x) = grad4 ell x) :
    s.div g h x = divPhys ell g h x := /-impl-/ by
  have z : (s.input g x).z = grad4 ell x := hz
  simp only [div, z]
  rfl

lemma ein_eq (ha : CAt 1 s.a x) (he : CAt 2 ell x)
    (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell) :
    s.ein g x = einPhys ell g x := /-impl-/ by
  obtain ⟨z, dz⟩ := z_dz (g := g) ha hz
  obtain ⟨w, dw⟩ := z_dz (g := g) (ell := ell) (ofScale_a (k := 1) he) .rfl
  simp only [ein, einPhys, Inp.ein, z, dz, w, dw]
  rfl

lemma linEin_eq (ha : CAt 1 s.a x) (he : CAt 2 ell x)
    (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell) :
    s.linEin g h x = linEinPhys ell g h x := /-impl-/ by
  obtain ⟨z, dz⟩ := z_dz (g := g) ha hz
  obtain ⟨w, dw⟩ := z_dz (g := g) (ell := ell) (ofScale_a (k := 1) he) .rfl
  have v (i j : Inp ℝ) : Inp.z (withVar i j) = withVar i.z j.z := rfl
  have d (i j : Inp ℝ) : Inp.dz (withVar i j) = fun k => withVar (i.dz k) (j.dz k) := rfl
  simp only [linEinPhys, linEin, varEin, Inp.linEin, Inp.ein, v, d, z, w, dz, dw]
  rfl

/-- Allow variation of ell. -/
lemma varEin_eq {l : ScalF}
    (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0)
    (ha : CAt 1 s.a x) (he : CAt 2 ell x) (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell)
    (hh : CAt 2 h x)
    (hda : CAt 1 ds.a x) (hl : CAt 2 l x) (hdz : Raw.z ∘ ds.a =ᶠ[𝓝 x] grad4 l) :
    s.varEin g ds h x = linEinPhys ell g (fun y => h y + (2 * l y) • g y) x := /-impl-/ by
  apply unpack_injective
  rw [Lift.variation hg hd ha he hz hh hda hl hdz, unpack_linEinPhys hg hd he]
  exact hh.add ((contDiffAt_const.mul hl).smul hg)

/-! ## Stress and auxiliaries -/

section
variable (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0) (ha : CAt 1 s.a x)
include hg hd ha

lemma grad4_C :
    grad4 (s.C g) x = (s.input g x).dC U := /-impl-/
  Lift.gradC hg hd ha

lemma stress_eq :
    s.stress g x = s.ein g x + s.lam x • g x + s.B g (s.C g) x - s.f x := /-impl-/ by
  rw [B, grad4_C hg hd ha]
  rfl

lemma varStress_eq (hh : CAt 2 h x) (hda : CAt 1 ds.a x) :
    s.varStress g ds h x =
      s.varEin g ds h x + s.lam x • h x + ds.lam x • g x +
      Raw.deltaB (g x) U (s.a x) (h x) (ds.a x) (s.C g x) (grad4 (s.C g) x) +
      s.B g (s.varC g ds h) x - ds.f x := /-impl-/
  Lift.varStress hg hd ha hh hda

lemma cF_raw (hc : CAt 2 c x) (r : ℝ) :
    (s.input g x).cF U r (c x) (grad4 c x) (hes4 c x) =
      (-2 * r) • s.div g (s.B g c) x := /-impl-/
  Lift.cF hg hd ha hc r

/-- cF is indeed the divergence equation. -/
lemma cF_eq (hc : CAt 2 c x) :
    s.cF g c x = (-2 * normalizer (g x)) • s.div g (s.B g c) x := /-impl-/
  cF_raw hg hd ha hc _

variable (he : CAt 2 ell x) (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell)
include he hz

lemma xF_raw (hv : CAt 2 v x) (r : ℝ) :
    (s.input g x).xF U r (v x) (grad4 v x) (hes4 v x) =
      r • Raw.mv U (s.linC g (s.J g v) x) := /-impl-/
  Lift.xF hg hd ha hv he hz r

/-- xF is the constraint variation on a Lie derivative. -/
lemma xF_eq (hv : CAt 2 v x) :
    s.xF g v x = normalizer (g x) • Raw.mv U (s.linC g (s.J g v) x) := /-impl-/
  xF_raw hg hd ha he hz hv _

lemma linStress_vacuum (hh : CAt 2 h x)
    (hC : s.C g x = 0) (hC' : grad4 (s.C g) x = 0) :
    s.linStress g h x =
      linEinPhys ell g h x + s.lam x • h x + s.B g (s.linC g h) x := /-impl-/ by
  rw [← linEin_eq ha he hz, linStress, linEin, linC,
    varStress_eq (ds := 0) hg hd ha hh contDiffAt_const, hC, hC', Raw.deltaB_zero]
  rw [show (0 : Frozen).lam x = 0 from rfl, show (0 : Frozen).f x = 0 from rfl,
    zero_smul, add_zero, add_zero, sub_zero]

end

/-! ## Recovery of vacuum and constraint propagation -/

lemma B_zero (hc : c x = 0) (dc : grad4 c x = 0) :
    s.B g c x = 0 := /-impl-/ by
  rw [B, hc, dc]
  ein_tensor [Raw.B, Raw.symMul, Raw.rev, Raw.tr]

lemma div_add (s : Frozen) (g : TenF) {k' : TenF} (hh : CAt 1 h x) (hk : CAt 1 k' x) :
    s.div g (h+k') x = s.div g h x + s.div g k' x := /-impl-/ by
  simp only [div, grad4_add hh hk]
  ein_tensor [Raw.div]

lemma div_congr (s : Frozen) (g : TenF) {k' : TenF} (e : h =ᶠ[𝓝 x] k') :
    s.div g h x = s.div g k' x := /-impl-/ by
  have d : grad4 h x = grad4 k' x := funext fun i => pd_congr i e
  simp only [div, d, e.eq_of_nhds]

lemma div_zero : s.div g 0 x = 0 := /-impl-/ by
  simp only [div, grad4_zero]
  ein_tensor [Raw.div]

/-- Once in gauge (to first order), F=0 is vacuum. -/
lemma vacuum_iff (hg : CAt 2 g x) (ht : Temporal (tensor g x))
    (ha : CAt 1 s.a x)
    (he : CAt 2 ell x) (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell)
    (hl : s.lam x = Λ * Real.exp (2 * ell x)) (hf : s.f x = 0)
    (hC : s.C g x = 0) (hC' : grad4 (s.C g) x = 0) :
    s.F g x = 0 ↔ ric G x = Λ • G x := /-impl-/ by
  have hd := ht.lorentz.det
  rw [F_zero_iff _ ht, stress_eq hg hd ha, ein_eq ha he hz, hl, hf, B_zero hC hC',
    add_zero, sub_zero]
  exact einPhys_vacuum_iff hg hd he

lemma vacuum_iff_unscaled (hg : CAt 2 g x) (ht : Temporal (tensor g x))
    (ha : CAt 1 s.a x) (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] 0)
    (hl : s.lam x = Λ) (hf : s.f x = 0)
    (hC : s.C g x = 0) (hC' : grad4 (s.C g) x = 0) :
    s.F g x = 0 ↔ ric (tensor g) x = Λ • tensor g x := /-impl-/ by
  have l : s.lam x = Λ * Real.exp (2 * (0 : ScalF) x) := by simp [hl]
  rw [vacuum_iff (ell := 0) hg ht ha contDiffAt_const
    (by rw [grad4_zero]; exact hz) l hf hC hC', physical_zero]

variable (hg : CAt 3 g x) (ha : CAt 2 s.a x)
include hg ha

lemma bianchi_aux (hd : (tensor g x).det ≠ 0)
    (he : CAt 3 ell x) (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell)
    (hl : ∀ᶠ y in 𝓝 x, s.lam y = Λ * Real.exp (2 * ell y)) :
    CAt 1 (s.stress g + s.f) x ∧
    s.div g (s.stress g + s.f) x = s.div g (s.B g (s.C g)) x := /-impl-/ by
  have reg : CAt 1 (einPhys ell g + Λ • physical ell g) x :=
    (einPhys_cAt hg hd he).add
      (((physical_cAt hg he).lower (by decide)).const_smul Λ)
  have rb := B_cAt_det (k := 1) (hg.lower (by decide)) hd (ha.lower (by decide))
    (C_cAt_det (k := 2) hg hd ha)
  have eq : s.stress g + s.f =ᶠ[𝓝 x]
      einPhys ell g + Λ • physical ell g + s.B g (s.C g) := by
    filter_upwards [hg.ev (by simp), he.ev (by simp), ha.ev (by simp), ev_tensor_det hg hd,
      hz.eventually_nhds, hl] with y g3 e3 a2 d z l
    have a := a2.lower (show (1 : ℕ∞) ≤ 2 by decide)
    rw [Pi.add_apply, stress_eq (g3.lower (by decide)) d a,
      ein_eq a (e3.lower (by decide)) z, l, mul_smul, sub_add_cancel]
    rfl
  refine ⟨(reg.add rb).congr_of_eventuallyEq eq, ?_⟩
  rw [div_congr s g eq, div_add s g reg rb,
    div_eq hz.eq_of_nhds, div_einPhys_add hg hd he Λ, zero_add]

lemma bianchi_raw (hd : (tensor g x).det ≠ 0)
    (he : CAt 3 ell x) (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell)
    (hl : ∀ᶠ y in 𝓝 x, s.lam y = Λ * Real.exp (2 * ell y)) (r : ℝ) :
    (s.input g x).cF U r (s.C g x) (grad4 (s.C g) x) (hes4 (s.C g) x) =
      (-2 * r) • s.div g (s.stress g + s.f) x := /-impl-/ by
  rw [(bianchi_aux hg ha hd he hz hl).2]
  exact cF_raw (hg.lower (by decide)) hd (ha.lower (by decide))
    (C_cAt_det (k := 2) hg hd ha) _

/-- Constraint propagation identity, off shell. -/
lemma bianchi (hd : (tensor g x).det ≠ 0)
    (he : CAt 3 ell x) (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell)
    (hl : ∀ᶠ y in 𝓝 x, s.lam y = Λ * Real.exp (2 * ell y)) :
    s.cF g (s.C g) x =
      (-2 * normalizer (g x)) • s.div g (s.stress g + s.f) x := /-impl-/
  bianchi_raw hg ha hd he hz hl _

/-- For homogeneous solutions F=0, the actual gauge residual
solves the homogeneous C auxiliary equation. -/
lemma propagate (ht : Temporal (tensor g x))
    (he : CAt 3 ell x) (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell)
    (hl : ∀ᶠ y in 𝓝 x, s.lam y = Λ * Real.exp (2 * ell y))
    (hf : s.f =ᶠ[𝓝 x] 0) (hF : s.F g =ᶠ[𝓝 x] 0) :
    s.cF g (s.C g) x = 0 := /-impl-/ by
  have z : s.stress g + s.f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hF, hf, hg.continuousAt.eventually (temporal_eventually ht)]
      with y f e t
    rw [Pi.add_apply, e, (F_zero_iff s t).mp f, zero_add]
  rw [bianchi hg ha ht.lorentz.det he hz hl, div_congr s g z, div_zero, smul_zero]

lemma propagate_unscaled (ht : Temporal (tensor g x))
    (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] 0)
    (hl : ∀ᶠ y in 𝓝 x, s.lam y = Λ)
    (hf : s.f =ᶠ[𝓝 x] 0) (hF : s.F g =ᶠ[𝓝 x] 0) :
    s.cF g (s.C g) x = 0 := /-impl-/ by
  refine propagate (ell := 0) (Λ := Λ) hg ha ht contDiffAt_const
    (by rw [grad4_zero]; exact hz) ?_ hf hF
  simpa using hl

end Frozen

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
