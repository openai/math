module

public import Mathlib.Basic.Real.Sign
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.MidInverse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Window
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ZoomFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyJetCur
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySolve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSeam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSeamAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Compare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Quiet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Wrap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-!
# Reduced evolution and gauge

Contents:

* `Solves`: reduced Einstein evolution in a flat gauge.
* `freeze`: bridge to the ER system; Cauchy completion aligns.
* `agree` and `vacuum`: domain of dependence results on outflow windows.
* Torus stability in compact point tests: first generic (`Approx.solve`),
  then reduced Einstein (`Ready.solve`).
* `Problem.patch`: solve on spatial patches by capping and periodizing.
  Here `Problem` packages our assumptions after the data step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open Set Filter Topology SmoothStep
open Cyl (rad)

/-! ## Reduced Einstein evolution in a flat gauge -/

@[expose] public section

/-- Contracted connection in lower-index form. -/
def gaugeVec (g : Ten) (p : X 4) : X 4 :=
  fun i => ∑ j, ∑ k, (g p).inv j k *
    (pd j g p k i - (1/2) * pd i g p j k)

def charge (β g : Ten) : X 4 → X 4 :=
  gaugeVec g - gaugeVec β

def deformation (c : X 4 → X 4) (p : X 4) : Mat 4 :=
  fun i j => (1/2) * (pd i c p j + pd j c p i)

def reverseTrace (a h : Mat 4) :=
  h - ((1/2) * a.trace h) • a

def reduced (β g : Ten) (p : X 4) : Mat 4 :=
  ein g p - reverseTrace (g p) (deformation (charge β g) p)

/-- Evolution with forcing f, gauge and initial lapse/shift from β. -/
structure Solves (β : Ten) (u : Data) (f g : Ten) (p : X 4) : Prop where
  metric : TemporalAt 4 g p
  equation : reduced β g p = f p
  seed (h : p 0 = 0) :
    (g p).inv 0 = (β p).inv 0 ∧
    (slice g 0).eval (X.tail p) = u.eval (X.tail p) ∧
    charge β g p = 0

end

section

variable {β β' g g' f f' : Ten} {u u' : Data} {p : X 4}

theorem gaugeVec_congr (h : g =ᶠ[𝓝 p] g') : gaugeVec g p = gaugeVec g' p := by
  funext i
  simp only [gaugeVec, h.self_of_nhds, pd_congr _ h]

theorem charge_congr (hb : β =ᶠ[𝓝 p] β') (hg : g =ᶠ[𝓝 p] g') :
    charge β g =ᶠ[𝓝 p] charge β' g' := by
  filter_upwards [hb.eventuallyEq_nhds, hg.eventuallyEq_nhds] with _ hb hg
  exact congrArg₂ (· - ·) (gaugeVec_congr hg) (gaugeVec_congr hb)

theorem reduced_congr (hb : β =ᶠ[𝓝 p] β') (hg : g =ᶠ[𝓝 p] g') :
    reduced β g p = reduced β' g' p := by
  unfold reduced deformation
  simp only [ein_congr hg, hg.self_of_nhds,
    pd_congr _ (charge_congr hb hg)]

theorem zero_cons (hp : p 0 = 0) : X.cons (0 : ℝ) (X.tail p) = p := by
  rw [← hp, X.cons_tail]

public theorem Solves.congr (h : Solves β u f g p)
    (hb : β' =ᶠ[𝓝 p] β) (hu : p 0 = 0 → u'.eval (X.tail p) = u.eval (X.tail p))
    (hf : f' p = f p) (hg : g' =ᶠ[𝓝 p] g) :
    Solves β' u' f' g' p := by
  refine ⟨h.metric.congr hg, (reduced_congr hb hg).trans (h.equation.trans hf.symm),
    fun hp => ?_⟩
  have hz : g' =ᶠ[𝓝 (X.cons (0 : ℝ) (X.tail p))] g := by rwa [zero_cons hp]
  rw [hg.self_of_nhds, hb.self_of_nhds, slice_congr hz, hu hp, (charge_congr hb hg).self_of_nhds]
  exact h.seed hp

theorem charge_self (β : Ten) : charge β β = 0 := sub_self _

theorem reduced_self (β : Ten) : reduced β β = ein β := by
  funext x
  have h : deformation 0 x = 0 := by funext i j; simp [deformation, pd]
  simp [reduced, charge_self, h, reverseTrace, Mat.trace_zero]

theorem solves_self (h : TemporalAt 4 β p) :
    Solves β (slice β 0) (ein β) β p :=
  ⟨h, congrFun (reduced_self β) p, fun _ => ⟨rfl, rfl, congrFun (charge_self β) p⟩⟩

end

theorem twin_gaugeVec {k : ℕ} {ε : ℋ ℝ} {g g' : ℋ Ten} {p q : ℋ (X 4)}
    (h : Twin (k+1) ε g g' p q) {a : Mat 4}
    (hc : Cv (g' q) a) (hd : a.det ≠ 0) :
    Twin k ε (gaugeVec g) (gaugeVec g') p q := by
  have b := h.down.matInv hc hd
  exact Twin.pi fun i => Twin.sum _ fun j _ => Twin.sum _ fun k _ =>
    (b.entry j k).mul (((h.slope j).entry k i).sub
      ((Twin.fixed_const (1/2)).mul ((h.slope i).entry j k)))

theorem reg_gaugeVec {k : ℕ} {g : Ten} {p : X 4}
    (hg : TemporalAt (↑(k+1)) g p) :
    CAt k (gaugeVec g) p := by
  have h := twin_gaugeVec (k := k)
    ((ob_fixed cv_const hg.smooth).refl (ε := 1)) cv_const hg.metricAt.det
  exact Ev.const_iff.mp h.reg

section

/-! ### Diagonal zoom formulas -/

variable {D : ℝ}

def zeta (D : ℝ) (i : Fin 4) := if i = 0 then 1 else D

theorem zeta_ne (hd : 0 < D) (i : Fin 4) : zeta D i ≠ 0 := by
  unfold zeta; split
  · exact one_ne_zero
  · exact hd.ne'

theorem zeta_inv (D : ℝ) (i : Fin 4) : zeta D⁻¹ i = (zeta D i)⁻¹ := by
  unfold zeta; split <;> simp

theorem zoom_entry (D : ℝ) (p : X 4) (i : Fin 4) :
    zoom D p i = zeta D i * p i := by
  cases i using Fin.cases with
  | zero => simp [zoom_zero, zeta]
  | succ i => rw [zeta, ite_eq_right (Fin.succ_ne_zero _)]; rfl

theorem Z_entry (D : ℝ) (i j : Fin 4) :
    Z D i j = if i = j then zeta D i else 0 := by
  simp [Z_apply, zoom_entry, axis_apply]

public theorem Z_tp (D : ℝ) : (Z D).tp = Z D := by
  funext i j
  rw [Mat.tp_apply, Z_entry, Z_entry]
  by_cases h : i = j
  · rw [h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem Z_pull_entry (D : ℝ) (a : Mat 4) (i j : Fin 4) :
    a.pull (Z D) i j = (zeta D i * zeta D j) * a i j := by
  simp [Mat.pull_apply, Z_entry, ite_mul, mul_ite]

theorem Z_inv (hd : 0 < D) : (Z D).inv = Z D⁻¹ := by
  apply Mat.inv_eq_left_inv
  exact Mat.ext_mv fun v => by rw [Mat.mm_mv, Z_mv, Z_mv, inv_zoom _ _ hd, Mat.one_mv]

theorem shrink_inv_entry (hd : 0 < D) (a : Mat 4) (i j : Fin 4) :
    (shrink D a).inv i j = D^2 * ((zeta D i)⁻¹ * (zeta D j)⁻¹ * a.inv i j) := by
  rw [shrink, Mat.inv_smul, Mat.inv_pull, Z_inv hd, Z_tp, inv_inv]
  change D^2 * (_ : Mat 4) i j = _
  rw [Z_pull_entry, zeta_inv, zeta_inv]

def shrinkL (D : ℝ) : Mat 4 →L[ℝ] Mat 4 := LinearMap.toContinuousLinearMap {
  toFun := shrink D
  map_add' := by intros; simp [shrink, smul_add]
  map_smul' := by
    intro c a; simp only [shrink, Mat.smul_pull, RingHom.id_apply]; exact smul_comm .. }

variable {p : X 4}

theorem pd_zoom {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X 4 → F}
    (hf : DifferentiableAt ℝ f (zoom D p)) (i : Fin 4) :
    pd i (f ∘ zoom D) p = zeta D i • pd i f (zoom D p) := by
  refine (pd_comp i hf diff_zoom).trans ?_
  change ∑ j, jac (zoom D) p j i • _ = _
  simp [jac_zoom, Z_entry, ite_smul]

variable {g β f : Ten}

theorem pd_scaled (hg : DifferentiableAt ℝ g (zoom D p)) (i j k : Fin 4) :
    pd i (scaled D g) p j k =
      zeta D i * ((D^2)⁻¹ * (zeta D j * zeta D k * pd i g (zoom D p) j k)) := by
  have he : scaled D g = fun y => shrinkL D ((g ∘ zoom D) y) :=
    funext (scaled_eq D g)
  rw [he, pd_clm _ _ (hg.comp p diff_zoom), pd_zoom hg, map_smul]
  change zeta D i * ((D^2)⁻¹ * (pd i g _).pull (Z D) j k) = _
  rw [Z_pull_entry]

theorem gaugeVec_scaled (hd : 0 < D) (hg : DifferentiableAt ℝ g (zoom D p)) :
    gaugeVec (scaled D g) p = zoom D (gaugeVec g (zoom D p)) := by
  funext i
  rw [zoom_entry, gaugeVec, gaugeVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_scaled hg, pd_scaled hg, scaled_eq, shrink_inv_entry hd]
  field_simp [zeta_ne hd]

theorem charge_scaled (hd : 0 < D)
    (hb : TemporalAt 2 β (zoom D p)) (hg : TemporalAt 2 g (zoom D p)) :
    charge (scaled D β) (scaled D g) =ᶠ[𝓝 p]
      fun y => zoom D (charge β g (zoom D y)) := by
  have ht := (zoom_diff D p).continuousAt
  filter_upwards [ht.eventually (hb.smooth.ev (by decide)),
    ht.eventually (hg.smooth.ev (by decide))] with y hb hg
  simp only [charge, Pi.sub_apply, gaugeVec_scaled hd (hb.diff (by decide)),
    gaugeVec_scaled hd (hg.diff (by decide))]
  simp only [← zoomL_apply]
  exact (map_sub (zoomL D) _ _).symm

theorem deformation_scaled (hd : 0 < D)
    (hb : TemporalAt 2 β (zoom D p)) (hg : TemporalAt 2 g (zoom D p)) :
    deformation (charge (scaled D β) (scaled D g)) p =
      (deformation (charge β g) (zoom D p)).pull (Z D) := by
  have hc : DifferentiableAt ℝ (charge β g) (zoom D p) :=
    (reg_gaugeVec (k := 1) hg).diff1.sub (reg_gaugeVec (k := 1) hb).diff1
  have h (i j : Fin 4) :
      pd i (charge (scaled D β) (scaled D g)) p j =
        zeta D i * (zeta D j * pd i (charge β g) (zoom D p) j) := by
    rw [pd_congr _ (charge_scaled hd hb hg)]
    change pd i (fun y => zoomL D ((charge β g ∘ zoom D) y)) p j = _
    rw [pd_clm _ _ (hc.comp p diff_zoom), pd_zoom hc, map_smul, zoomL_apply,
      Pi.smul_apply, smul_eq_mul, zoom_entry]
  funext i j
  rw [Z_pull_entry, deformation, deformation, h, h]
  ring

theorem reverse_scaled (hd : 0 < D) (a h : Mat 4) :
    reverseTrace (shrink D a) (h.pull (Z D)) = (reverseTrace a h).pull (Z D) := by
  have ht : (shrink D a).trace (h.pull (Z D)) = D^2 * a.trace h := by
    nth_rw 1 [← one_smul ℝ (h.pull (Z D))]
    rw [shrink, Mat.trace_smul₂, Z, Mat.trace_pull _ _ (det_zoom_ne hd.ne' _), inv_inv, mul_one]
  rw [reverseTrace, reverseTrace, ht, shrink, Mat.sub_pull, Mat.smul_pull, smul_smul]
  congr 2
  field_simp

theorem ein_scaled (hd : 0 < D) (hg : TemporalAt 2 g (zoom D p)) :
    ein (scaled D g) p = pullMetric (zoom D) (ein g) p := by
  rw [scaled, ein_smul (inv_ne_zero (pow_ne_zero _ hd.ne'))]
  exact ein_pull hg.metricAt reg_zoom (det_zoom_ne hd.ne' _)

theorem reduced_scaled (hd : 0 < D)
    (hb : TemporalAt 2 β (zoom D p)) (hg : TemporalAt 2 g (zoom D p)) :
    reduced (scaled D β) (scaled D g) p = pullMetric (zoom D) (reduced β g) p := by
  rw [reduced, ein_scaled hd hg, deformation_scaled hd hb hg, scaled_eq, reverse_scaled hd,
    pullMetric, pullMetric, jac_zoom, reduced, Mat.sub_pull]

variable {u : Data}

theorem Solves.scale (h : Solves β u f g (zoom D p)) (hd : 0 < D)
    (hb : TemporalAt 2 β (zoom D p)) :
    Solves (scaled D β) (rescaleData D u) (pullMetric (zoom D) f) (scaled D g) p := by
  have hg := h.metric.of_le (by decide : (2 : ℕ∞) ≤ 4)
  refine ⟨scaled_temporalAt hd h.metric, ?_, fun hp => ?_⟩
  · rw [reduced_scaled hd hb hg, pullMetric, pullMetric, h.equation]
  obtain ⟨hr, hs, hz⟩ := h.seed hp
  rw [zoom_tail] at hs
  refine ⟨?_, ?_, ?_⟩
  · funext j
    rw [scaled_eq, scaled_eq, shrink_inv_entry hd, shrink_inv_entry hd, hr]
  · have he : X.cons 0 (D • X.tail p) = zoom D p := by rw [← zoom_cons, zero_cons hp]
    rw [slice_scaled hd, rescale_eval, rescale_eval, hs]
    exact he.symm ▸ hg.of_le (by decide)
  · rw [(charge_scaled hd hb hg).self_of_nhds]
    change zoom D _ = _
    rw [hz, ← zoomL_apply, map_zero]

/-- Bring an evolution constructed after zooming back to the original box. -/
theorem Solves.unscale
    (h : Solves (scaled D β) (rescaleData D u) (pullMetric (zoom D) f) g (zoom D⁻¹ p))
    (hd : 0 < D) (hb : TemporalAt 2 β p) :
    Solves β u f (scaled D⁻¹ g) p := by
  have hb' : TemporalAt 2 (scaled D β) (zoom D⁻¹ p) :=
    scaled_temporalAt hd (by rwa [zoom_inv _ _ hd])
  have hs := h.scale (inv_pos.mpr hd) hb'
  rw [scaled_inv hd, rescale_mul, zoom_pull_inv hd, mul_inv_cancel₀ hd.ne', rescale_one] at hs
  exact hs

end

/-!
## Bridge to the frozen reduced Einstein system
-/

section

open ER

/-! ### Specializing the equations

Use zero log scale, zero connection, T=0; b = minus contracted
connection of the background.
-/

def packField (g : Ten) : TenF := fun p => pack (g p)

def gaugeSource (v : X 4) : Aux ℝ
  | .b i => -v i
  | _ => 0

def aux (β : Ten) : AuxF := fun p => gaugeSource (gaugeVec β p)

def freeze (β f : Ten) : Frozen where
  a := aux β
  lam := 0
  f := packField f

variable {β g f : Ten} {p : X 4} {u : Data}

theorem aux_z : Raw.z (aux β p) = 0 := rfl
theorem aux_T : Raw.T (aux β p) = 0 := rfl
theorem aux_conn : Raw.conn (aux β p) = 0 := rfl
theorem aux_b : Raw.b (aux β p) = -gaugeVec β p := rfl

theorem tensor_pack {k : ℕ∞} (hg : TemporalAt k g p) :
    tensor (packField g) =ᶠ[𝓝 p] g := by
  filter_upwards [hg.metricAt.symm] with _ hs using unpack_pack_eq hs

theorem pack_temporal {k : ℕ∞} (hg : TemporalAt k g p) :
    TemporalAt k (tensor (packField g)) p :=
  hg.congr (tensor_pack hg)

theorem mv_zero (a : ER.Ten ℝ) : Raw.mv a 0 = 0 := by
  funext i; simp [Raw.mv]

theorem tr_zero (a : ER.Ten ℝ) : Raw.tr a 0 = 0 := by
  simp [Raw.tr, unpack_zero]

theorem half_val : (half : ℝ) = 1/2 := by norm_num [half]

theorem freeze_C (β f : Ten) (w : TenF) :
    (freeze β f).C w = charge β (tensor w) := by
  funext p
  have hu : Raw.gSourceUpper (invTen (w p)) (aux β p) = 0 := by
    funext k; simp [Raw.gSourceUpper, aux_conn, aux_T, tr_zero]
  have hd : Raw.physD (w p) (grad4 w p) (Raw.z (aux β p)) = grad4 w p := by
    funext i; simp [Raw.physD, aux_z]
  simp only [Frozen.C, freeze, Raw.C, Raw.gSource, hu, mv_zero, aux_b, sub_zero, hd]
  have he : Raw.lorenz (invTen (w p)) (grad4 w p) = gaugeVec (tensor w) p := by
    funext i
    simp only [Raw.lorenz, invTen_unpack, grad4, half_val, gaugeVec, pd_tensor]
    rfl
  rw [he, ← sub_eq_add_neg]
  rfl

theorem unpack_rev (a h : ER.Ten ℝ) :
    unpack (Raw.rev a (invTen a) h) = reverseTrace (unpack a) (unpack h) := by
  rw [Raw.rev, unpack_sub, unpack_smul, Raw.tr, invTen_unpack, half_val]
  rfl

theorem symMul_zero (c : X 4) : Raw.symMul 0 c = 0 := by
  rw [Raw.symMul, show (fun i j => (0 : X 4) i * c j) = 0 from by
    funext i j; simp, pack_zero]

theorem freeze_B (β f : Ten) (w : TenF) (c : X 4 → X 4) (p : X 4) :
    unpack ((freeze β f).B w c p) =
      -reverseTrace (tensor w p) (deformation c p) := by
  have he : unpack (pack (grad4 c p)) = deformation c p := by
    funext i j; rw [unpack_pack, half_val]; rfl
  simp only [Frozen.B, Raw.B, freeze, aux_T, mv_zero, symMul_zero, aux_conn,
    Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero,
    zero_sub, unpack_neg, unpack_rev, he]
  rfl

theorem gaugeSource_smooth : ContDiff ℝ (⊤ : ℕ∞) gaugeSource := by
  apply contDiff_pi.mpr
  intro i
  cases i <;> simp only [gaugeSource]
  all_goals fun_prop

theorem reg_aux {k : ℕ} (hb : TemporalAt (↑(k+1)) β p) : CAt k (aux β) p :=
  (CAt.lower gaugeSource_smooth.contDiffAt le_top).comp p (reg_gaugeVec hb)

variable {w : TenF}

theorem freeze_stress (hb : TemporalAt 2 β p) (hw : TemporalAt 2 (tensor w) p)
    (hf : (f p).Symm) :
    unpack ((freeze β f).stress w p) = reduced β (tensor w) p - f p := by
  have ha : CAt 1 (freeze β f).a p := reg_aux (k := 1) hb
  have hg := cAt_tensor_iff.mp hw.smooth
  have he : CAt 2 (0 : ScalF) p := contDiffAt_const
  have hz : Raw.z ∘ (freeze β f).a =ᶠ[𝓝 p] grad4 0 :=
    Eventually.of_forall fun q => by funext i; change 0 = _; simp [grad4, pd]
  have hph : physical 0 w = w := by funext q; simp [physical]
  rw [Frozen.stress_eq hg hw.metricAt.det ha, Frozen.ein_eq ha he hz,
    show (freeze β f).lam p = 0 from rfl, zero_smul, add_zero, unpack_sub, unpack_add,
    unpack_einPhys hg hw.metricAt.det he, hph, freeze_C, freeze_B,
    show unpack ((freeze β f).f p) = f p from unpack_pack_eq hf,
    ← sub_eq_add_neg]
  rfl

theorem freeze_zero (hb : TemporalAt 2 β p) (hw : TemporalAt 2 (tensor w) p)
    (hf : (f p).Symm) :
    (freeze β f).F w p = 0 ↔ reduced β (tensor w) p = f p := by
  rw [Frozen.F_zero_iff _ hw.temporal, ← unpack_injective.eq_iff,
    unpack_zero, freeze_stress hb hw hf, sub_eq_zero]

theorem Solves.F (h : Solves β u f g p) (hb : TemporalAt 2 β p) (hf : (f p).Symm) :
    (freeze β f).F (packField g) p = 0 := by
  rw [freeze_zero hb (pack_temporal (h.metric.of_le (by decide))) hf,
    reduced_congr .rfl (tensor_pack h.metric)]
  exact h.equation

/-! ### Completion

`initial`: a solution launches from the displacement and velocity
`(start β u, speed β u)`. And `solves_of` in the other direction:
F = 0 with that launch condition implies `Solves`.
-/

def start (β : Ten) (u : Data) (x : X 3) : ER.Ten ℝ :=
  pack (Mat.adm (β (X.cons 0 x)).lapse (β (X.cons 0 x)).shift (u.1 x))

def speed (β : Ten) (u : Data) : X 3 → ER.Ten ℝ :=
  sliceVelocity (start β u) u.2 (aux β ∘ X.cons 0)

theorem lapse_eq {a b : Mat 4} (h : a.inv 0 = b.inv 0) :
    a.lapse = b.lapse ∧ a.shift = b.shift := by
  unfold Mat.lapse Mat.shift; rw [h]; exact ⟨rfl, rfl⟩

theorem same_lapse {a b : Mat 4} (ha : Temporal a) (hb : Temporal b) :
    a.inv 0 = b.inv 0 ↔ a.lapse = b.lapse ∧ a.shift = b.shift := by
  constructor
  · exact lapse_eq
  · rintro ⟨hn, hs⟩
    funext j
    cases j using Fin.cases with
    | zero => rw [ha.inv_zero, hb.inv_zero, hn]
    | succ j => rw [ha.inv_zero_succ, hb.inv_zero_succ, hn, hs]

variable {x : X 3}

theorem Solves.start (h : Solves β u f g (X.cons 0 x)) :
    packField g (X.cons 0 x) = start β u x := by
  obtain ⟨hn, hd, _⟩ := h.seed rfl
  rw [X.tail_cons] at hd
  have hi : (slice g 0).1 x = u.1 x := congrArg Prod.fst hd
  obtain ⟨hl, hs⟩ := lapse_eq hn.symm
  rw [packField, Mid.start, ← hi, slice_fst, hl, hs, h.metric.temporal.adm_eq]

theorem speed_iff (hu : GoodDataAt u x)
    (hw : TemporalAt 1 (tensor w) (X.cons 0 x))
    (he : w ∘ X.cons 0 =ᶠ[𝓝 x] start β u) :
    pd 0 w (X.cons 0 x) = speed β u x ↔
      (slice (tensor w) 0).2 x = u.2 x ∧ charge β (tensor w) (X.cons 0 x) = 0 := by
  rw [← freeze_C β 0]
  refine sliceVelocity_iff_unscaled (cAt_tensor_iff.mp hw.smooth) aux_z ?_ hu.2 he rfl
  rw [← he.self_of_nhds]
  exact hw.temporal

/-- Completion on any germ of the initial slice. -/
theorem initial (h : ∀ᶠ y in 𝓝 x, Solves β u f g (X.cons 0 y)) :
    packField g (X.cons 0 x) = start β u x ∧
      pd 0 (packField g) (X.cons 0 x) = speed β u x := by
  have hs := h.self_of_nhds
  have hg := tensor_pack hs.metric
  obtain ⟨_, hd, hz⟩ := hs.seed rfl
  rw [X.tail_cons] at hd
  have hu : GoodDataAt u x := (slice_good (hs.metric.of_le (by decide))).congr hd.symm
  refine ⟨hs.start, (speed_iff hu (pack_temporal (hs.metric.of_le (by decide)))
    (h.mono fun _ hy => hy.start)).mpr ?_⟩
  exact ⟨congrArg Prod.snd ((slice_congr hg).trans hd),
    ((charge_congr .rfl hg).self_of_nhds).trans hz⟩

theorem solves_of (hb : TemporalAt 2 β p) (hf : (f p).Symm)
    (hw : TemporalAt 4 (tensor w) p)
    (hz : (freeze β f).F w p = 0)
    (hs : ∀ x, p = X.cons 0 x →
      GoodDataAt u x ∧ w ∘ X.cons 0 =ᶠ[𝓝 x] start β u ∧ pd 0 w p = speed β u x) :
    Solves β u f (tensor w) p := by
  refine ⟨hw, (freeze_zero hb (hw.of_le (by decide)) hf).mp hz, fun hp => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, p = X.cons 0 x := ⟨_, (zero_cons hp).symm⟩
  obtain ⟨hu, he, hv⟩ := hs x rfl
  obtain ⟨hk, hc⟩ := (speed_iff hu (hw.of_le (by decide)) he).mp hv
  have ha : tensor w (X.cons 0 x) =
      Mat.adm (β (X.cons 0 x)).lapse (β (X.cons 0 x)).shift (u.1 x) :=
    (congrArg unpack he.self_of_nhds).trans (unpack_adm _ _ hu.1.symm)
  rw [X.tail_cons]
  refine ⟨(same_lapse hw.temporal hb.temporal).mpr ?_, Prod.ext ?_ hk, hc⟩
  · rw [ha]
    exact ⟨Mat.lapse_adm hb.temporal.lapse_pos _ hu.1,
      Mat.shift_adm hb.temporal.lapse_pos _ hu.1⟩
  · change (slice (tensor w) 0).1 x = u.1 x
    rw [slice_fst, ha, Mat.slice_adm]

theorem initial_self (hb : TemporalAt 4 β (X.cons 0 x)) :
    packField β ∘ X.cons 0 =ᶠ[𝓝 x] start β (slice β 0) ∧
    pd 0 (packField β) ∘ X.cons 0 =ᶠ[𝓝 x] speed β (slice β 0) := by
  have hs := (reg_plane (t := 0) (k := 1)).continuousAt.eventually (hb.eventually (by decide))
  have hi := (eventually_eventually_nhds.mpr hs).mono fun y hy =>
    initial (hy.mono fun _ h => solves_self h)
  exact ⟨hi.mono fun _ h => h.1, hi.mono fun _ h => h.2⟩

/-! ### Jet bounds -/

variable {β β' g g' f f' : ℋ Ten} {p : ℋ (X 4)} {k : ℕ} {ε : ℋ ℝ}

theorem twin_pack (hg : Twin k ε g g' p p) :
    Twin k ε (packField g) (packField g') p p :=
  hg.lin packCLM

theorem twin_tensor {w w' : ℋ TenF} (hw : Twin k ε w w' p p) :
    Twin k ε (tensor w) (tensor w') p p :=
  hw.lin unpackCLM

theorem twin_aux (hb : Twin (k+1) ε β β' p p) (hs : Stable (β' p)) :
    Twin k ε (aux β) (aux β') p p :=
  let ⟨_, cv, ht⟩ := hs
  (twin_gaugeVec hb cv ht.lorentz.det).post _ gaugeSource_smooth

theorem twin_source (hb : Twin (k+2) ε β β' p p) (hs : Stable (β' p))
    (hf : Twin k ε f f' p p) :
    Twin k ε (freeze β f).data (freeze β' f').data p p := by
  have ha := twin_aux hb hs
  apply Twin.pi
  intro i
  cases i with
  | a i => exact ha.down.apply i
  | da j i => exact (ha.slope j).apply i
  | lam => exact Twin.fixed_const (0 : ℝ)
  | f i => exact (twin_pack hf).apply i

variable {x : ℋ (X 3)} {u u' : ℋ Data}

theorem twin_start
    (hb : Twin k ε (β ∘ X.cons 0) (β' ∘ X.cons 0) x x)
    (hs : Stable (β' (X.cons 0 x))) (hu : Twin k ε u.eval u'.eval x x) :
    Twin k ε (start β u) (start β' u') x x := by
  obtain ⟨_, cv, ht⟩ := hs
  have hz := (hb.smooth Mat.lapse cv (ht.lapse_reg.lower le_top)).prod
    ((hb.smooth Mat.shift cv (ht.shift_reg.lower le_top)).prod hu.fst)
  exact (hz.post (fun z : ℝ × X 3 × Mat 3 => Mat.adm z.1 z.2.1 z.2.2)
    (contDiff_iff_contDiffAt.mpr Mat.adm_reg)).lin packCLM

abbrev Arguments :=
  ER.Ten ℝ × (Fin 3 → ER.Ten ℝ) × Mat 3 × Aux ℝ

theorem velocity_reg {r : ℕ∞} (a : Arguments) (ht : Temporal (unpack a.1)) :
    CAt r (fun t : Arguments => velocity t.1 t.2.1 t.2.2.1 t.2.2.2) a :=
  velocity_cAt (g := Prod.fst) (dg := fun t : Arguments => t.2.1)
    (k := fun t : Arguments => t.2.2.1) (a := fun t : Arguments => t.2.2.2)
    contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd ht

theorem twin_speed
    (ha : Twin (k+1) ε (start β u) (start β' u') x x)
    (hs : Stable (unpack (start β' u' x)))
    (hb : Twin k ε (aux β ∘ X.cons 0) (aux β' ∘ X.cons 0) x x)
    (hu : Twin k ε u.eval u'.eval x x) :
    Twin k ε (speed β u) (speed β' u') x x := by
  have hv := ha.down.prod ((Twin.pi ha.slope).prod (hu.snd.prod hb))
  obtain ⟨a, _, cv⟩ := hv.val.cv
  have ht : Temporal (unpack a.1) := by
    obtain ⟨m, hm, ht⟩ := hs
    have hi : Cv (start β' u' x) a.1 := cv.fst_nhds
    rwa [tendsto_nhds_unique (hi.post continuous_unpack.continuousAt) hm]
  exact hv.smooth (fun t : Arguments => velocity t.1 t.2.1 t.2.2.1 t.2.2.2)
    cv (velocity_reg a ht)

theorem twin_initial
    (hx : Close ε x x)
    (hm : Ev (TemporalAt 4 β (X.cons 0 x)))
    (hs : Stable (β (X.cons 0 x)))
    (hb : OB (↑(k+1)) β (X.cons 0 x) 1)
    (hu : Twin (k+1) ε u.eval (slice β 0).eval x x) :
    Twin (k+1) ε (start β u) (packField β ∘ X.cons 0) x x ∧
    Twin k ε (speed β u) (pd 0 (packField β) ∘ X.cons 0) x x := by
  have hi : Twin (k+1) ε (X.cons 0) (X.cons 0) x x :=
    (Twin.fixed_const _).cons (Twin.id hx)
  have ht := twin_start (hb.refl.comp hi) hs hu
  have ha := (twin_aux hb.refl hs).comp hi.down
  have hs' : Stable (unpack (start β (slice β 0) x)) := by
    apply hs.congr
    evt [hm]
    have he : packField β (X.cons 0 x) = start β (slice β 0) x :=
      (initial_self hm).1.self_of_nhds
    rw [← he]
    exact (tensor_pack hm).self_of_nhds.symm
  have hv := twin_speed ht hs' ha hu.down
  exact ⟨ht.congr_right (hm.mono fun h => (initial_self h).1),
    hv.congr_right (hm.mono fun h => (initial_self h).2)⟩

end

/-! ## Domains of dependence -/

section

open ER Wave Wave.Energy

/-- A germ of reduced solution, with additional regularity on background and stress. -/
public structure Solution (β : Ten) (u : Data) (f g : Ten) (p : X 4) : Prop where
  nearby : ∀ᶠ q in 𝓝 p, Solves β u f g q
  bg : TemporalAt 4 β p
  reg : CAt 2 f p
  symm : (f p).Symm

variable {β f g g' : Ten} {u : Data} {p : X 4} {s : Set (X 4)} {t : ℝ}

namespace Solution

variable (h : Solution β u f g p)
include h

public theorem solves : Solves β u f g p := h.nearby.self_of_nhds

public theorem metric : TemporalAt 4 g p := h.solves.metric

theorem pack_eq : tensor (packField g) =ᶠ[𝓝 p] g := tensor_pack h.metric

theorem temp : Temporal (tensor (packField g) p) := (pack_temporal h.metric).temporal

theorem smooth : CAt 4 (packField g) p :=
  cAt_tensor_iff.mp (pack_temporal h.metric).smooth

theorem two : CAt 2 (packField g) p := h.smooth.lower (by decide)

theorem aux_reg : CAt 3 (freeze β f).a p := reg_aux (k := 3) h.bg

theorem F : (freeze β f).F (packField g) p = 0 :=
  h.solves.F (h.bg.of_le (by decide)) h.symm

theorem q_reg : (freeze β f).qeq.Reg 1 p (packField g p) := by
  refine Frozen.qeq_reg ?_ h.temp
  refine Frozen.data_cAt (h.aux_reg.lower (by decide)) contDiffAt_const ?_
  exact packCLM.contDiff.contDiffAt.comp p (h.reg.lower (by decide))

theorem seed_near (hp : p 0 = 0) :
    ∀ᶠ y in 𝓝 (X.tail p), Solves β u f g (X.cons 0 y) := by
  have ht : Tendsto (X.cons 0) (𝓝 (X.tail p)) (𝓝 (X.cons 0 (X.tail p))) :=
    (by fun_prop : Continuous (X.cons 0 : X 3 → X 4)).tendsto _
  rw [zero_cons hp] at ht
  exact ht.eventually h.nearby

theorem data_eq (hp : p 0 = 0) :
    packField g p = start β u (X.tail p) ∧ pd 0 (packField g) p = speed β u (X.tail p) := by
  simpa only [zero_cons hp] using initial (h.seed_near hp)

end Solution

theorem escapes_pack (h : ∀ p ∈ closure s, Solution β u f g p) (he : Escapes g t s) :
    Escapes (fun x => (wpOf (tensor (packField g) x)).metric) t s := by
  intro x hx hn v hv
  have ht := (h x hx).temp.wpOf_timelike.mp hv
  rw [(h x hx).pack_eq.self_of_nhds] at ht
  exact he x hx hn v ht

/-- Uniqueness on an outflow window, with no smallness assumption there. -/
public theorem agree (hs : Window (uIcc 0 t) s)
    (h : ∀ p ∈ closure s, Solution β u f g p)
    (h' : ∀ p ∈ closure s, Solution β u f g' p)
    (he : Escapes g (Real.sign t) s) :
    EqOn g g' (closure s) := by
  have hj := quasi_agree (Q := (freeze β f).qeq) hs
    (fun p hp => (h p hp).two) (fun p hp => (h' p hp).two)
    (fun p hp => (h p hp).q_reg.wp)
    (fun p hp => (h p hp).temp.wpOf_good)
    (fun p hp => (h p hp).q_reg.low _ rfl)
    (by
      intro p hp
      have h₁ := h p (subset_closure hp)
      have h₂ := h' p (subset_closure hp)
      exact ((Frozen.F_eq_acc _ h₁.temp h₁.two).symm.trans h₁.F).trans
        (h₂.F.symm.trans (Frozen.F_eq_acc _ h₂.temp h₂.two)))
    (escapes_pack h (by simpa using he))
    (fun p hp ht =>
      let ⟨a, b⟩ := (h p (subset_closure hp)).data_eq ht
      let ⟨c, d⟩ := (h' p (subset_closure hp)).data_eq ht
      ⟨a.trans c.symm, b.trans d.symm⟩)
  intro p hp
  rw [← (h p hp).pack_eq.self_of_nhds, ← (h' p hp).pack_eq.self_of_nhds]
  exact congrArg unpack (congrFun (hj hp) none)

/-! ### Recovering vacuum -/

local notation "S" => (freeze β f)
local notation "w" => (packField g)

theorem pack_zero_near (hf : f =ᶠ[𝓝 p] 0) : (S).f =ᶠ[𝓝 p] 0 := by
  filter_upwards [hf] with q hq
  exact (congrArg pack hq).trans pack_zero

namespace Solution

variable (h : Solution β u f g p) (hf : f =ᶠ[𝓝 p] 0)
include h

theorem C_reg : CAt 2 ((S).C w) p :=
  Frozen.C_cAt (h.smooth.lower (by decide)) h.temp (h.aux_reg.lower (by decide))

theorem wave_reg : CAt 1 ((S).cWave w) p :=
  Frozen.cWave_cAt (h.smooth.lower (by decide)) h.temp (h.aux_reg.lower (by decide))

include hf

theorem wave : pds [0, 0] ((S).C w) p = ((S).cWave w p).acc ((S).C w) p := by
  have hF : (S).F w =ᶠ[𝓝 p] 0 := by
    filter_upwards [hf, h.nearby, h.bg.eventually (by decide)] with q hf hq hb
    exact hq.F (hb.of_le (by decide)) (by rw [hf]; exact fun _ _ => rfl)
  exact sub_eq_zero.mp (((S).cF_eq_acc h.temp h.C_reg).symm.trans
    (Frozen.propagate_unscaled (Λ := 0) (h.smooth.lower (by decide))
      (h.aux_reg.lower (by decide)) h.temp .rfl (.of_forall fun _ => rfl)
      (pack_zero_near hf) hF))

theorem C_seed (ht : p 0 = 0) (hc : ConstraintsAt 0 u.1 u.2 (X.tail p)) :
    (S).C w p = 0 ∧ pd 0 ((S).C w) p = 0 := by
  obtain ⟨x, rfl⟩ : ∃ x, X.cons 0 x = p := ⟨_, zero_cons ht⟩
  have hn := h.seed_near ht
  rw [X.tail_cons] at hc hn
  have hC : ∀ᶠ y in 𝓝 x, (S).C w (X.cons 0 y) = 0 := by
    filter_upwards [hn] with y hy
    rw [freeze_C, (charge_congr .rfl (tensor_pack hy.metric)).self_of_nhds]
    exact (hy.seed rfl).2.2
  refine ⟨hC.self_of_nhds, Frozen.pd_C_zero_unscaled (Λ := 0) h.two h.temp
    (h.aux_reg.lower (by decide)) (.of_forall fun _ => rfl) rfl
    (pack_zero_near hf).self_of_nhds (constraints_germ hc ?_) hC h.F⟩
  filter_upwards [hn] with y hy
  apply (slice_congr (tensor_pack hy.metric)).trans
  simpa only [X.tail_cons] using (hy.seed rfl).2.1

theorem vacuum (hz : Wave.jet ((S).C w) (pd 0 ((S).C w)) p = 0) : ric g p = 0 := by
  rw [← ric_congr h.pack_eq]
  refine ((Frozen.vacuum_iff_unscaled (Λ := 0) h.two h.temp (h.aux_reg.lower (by decide))
    .rfl rfl (pack_zero_near hf).self_of_nhds (congrFun hz none) ?_).mp h.F).trans (zero_smul ..)
  exact funext (Fin.cases (congrFun hz (some 0)) (fun j => congrFun hz (some j.succ)))

end Solution

/-- Vacuum on outflow windows with vanishing forcing and constrained data. -/
public theorem vacuum (hs : Window (uIcc 0 t) s)
    (h : ∀ p ∈ closure s, Solution β u f g p)
    (he : Escapes g (Real.sign t) s)
    (hf : ∀ p ∈ closure s, f =ᶠ[𝓝 p] 0)
    (hc : ∀ p ∈ s, p 0 = 0 → ConstraintsAt 0 u.1 u.2 (X.tail p)) :
    EqOn (ric g) 0 (closure s) := by
  have hr : Energy.Regular ((S).cWave w).prin (closure s) :=
    ⟨fun _ hp => (h _ hp).wave_reg.fst, fun _ hp => (h _ hp).temp.wpOf_good⟩
  have hq := Quiet.of_linear hr
    (fun _ hp => (h _ hp).wave_reg.snd.continuousAt.continuousWithinAt)
    (fun _ hp => (h _ hp).C_reg)
    (fun _ hp => (h _ hp).wave (hf _ hp))
  have hz := hq.zero hs (escapes_pack h (by simpa using he))
    (fun _ hp ht => (h _ (subset_closure hp)).C_seed (hf _ (subset_closure hp)) ht (hc _ hp ht))
  exact fun _ hp => (h _ hp).vacuum (hf _ hp) (hz hp)

end

/-! ## Torus Cauchy stability

Convert point tests to uniform bounds by periodicity + spillback.
E.g., `Approx.tube` tests coefficients at the approximate solution jet + o(1),
allowing arbitrary divergent bound M; gives an actual tube of standard radius
with standard bounds. Then `cauchy_near_classical`.
-/

section

open Wave

section

variable {E F : Type}

def deck (k : Torus.Z 3) : X 4 := X.cons 0 (Torus.step k)

def Repeat (f : X 4 → E) : Prop := ∀ p k, f (p + deck k) = f p

theorem cons_deck (t : ℝ) (x : X 3) (k : Torus.Z 3) :
    X.cons t (x + Torus.step k) = X.cons t x + deck k := by
  rw [deck, ← X.cons_add, add_zero]

theorem Repeat.post {f : X 4 → E} (h : Repeat f) (g : E → F) : Repeat (g ∘ f) :=
  fun p k => congrArg g (h p k)

theorem Repeat.per {f : X 4 → E} (h : Repeat f) (t : ℝ) :
    Torus.Per (f ∘ X.cons t) := by
  intro x k
  simpa only [Function.comp_apply, cons_deck] using h (X.cons t x) k

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 4 → E}

theorem Repeat.fderiv (h : Repeat f) : Repeat (_root_.fderiv ℝ f) := by
  intro p k
  rw [← fderiv_comp_add_right]
  exact congrArg (fun g => _root_.fderiv ℝ g p) (funext fun x => h x k)

theorem Repeat.diff (h : Repeat f) (i) : Repeat (pd i f) :=
  h.fderiv.post (· (axis _ i))

theorem Repeat.jet (h : Repeat f) : Repeat (Wave.jet f (pd 0 f)) := by
  intro p k
  exact funext fun
    | none => h p k
    | some i => Fin.cases (h.diff 0 p k) (fun j => h.diff _ p k) i

end

namespace Approx

theorem cube (x : ℋ (X 3)) : ∃ k : ℋ (Torus.Z 3), ∃ y, Cv (x + Torus.step k) y := by
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp (.all (Torus.existsUnique_cube x).exists)
  obtain ⟨y, _, hy⟩ := exists_cv_mem (Torus.isBounded_cube 3).isCompact_closure
    (hk.mono fun h => subset_closure h)
  exact ⟨k, y, hy⟩

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε M : ℋ ℝ}

theorem data_uniform (hM : Follows M atTop) {f : ℋ (X 3 → E)}
    (hp : Ev (Torus.Per f))
    (hb : ∀ {x : ℋ (X 3)} {x₀}, Cv x x₀ → OB n f x ε) :
    Ev (∀ x, JetBound n f x (M * |ε|)) := by
  refine Ev.forall_iff.mpr fun x => ?_
  obtain ⟨k, y, hy⟩ := cube x
  evt [hp, (hb hy).jetBound hM] with hp hb
  exact hb.translate.congr (.of_forall fun x => (hp x k).symm)

theorem y_uniform [FiniteDimensional ℝ E] {d : ℋ (YData E)}
    (hp : Ev (Torus.Per d.1)) (hp' : Ev (Torus.Per d.2))
    (hb : ∀ {x : ℋ (X 3)} {x₀}, Cv x x₀ →
      OB n d.1 x ε ∧ OB (↑(n - 1)) d.2 x ε) :
    ∃ K > 0, Ev (YHas n d ∧ ynorm n d ≤ K * |ε|) := by
  obtain ⟨C, hC, h⟩ := yHas_of_jetBound E n
  have hs : ∃ M > 0, Ev (YHas n d ∧ ynorm n d ≤ (C * M) * |ε|) := by
    apply spill_large
    intro M hM
    evt [hp, hp', data_uniform hM hp (fun hx => (hb hx).1),
      data_uniform hM hp' (fun hx => (hb hx).2)] with hp hp' h₁ h₂
    rw [mul_assoc]
    exact h hp hp' h₁ h₂
  obtain ⟨_, hM, h'⟩ := hs
  exact ⟨_, mul_pos hC hM, h'⟩

variable {ι : Type} [Fintype ι]

def residual (Q : QEq ι) (v : X 4 → ι → ℝ) : X 4 → ι → ℝ :=
  fun x => pds [0, 0] v x - Q.acc v x

theorem residual_repeat {Q : QEq ι} {v} (hp : QPer univ Q) (hv : Repeat v) :
    Repeat (residual Q v) := by
  intro p k
  obtain ⟨t, x, rfl⟩ : ∃ t x, X.cons t x = p := ⟨_, _, X.cons_tail p⟩
  let q := X.cons t x

  have hw z : Q.wp (q + deck k, z) = Q.wp (q, z) := by
    simpa only [cons_deck] using hp.wp t trivial z x k
  have hl z : Q.low (q + deck k, z) = Q.low (q, z) := by
    simpa only [cons_deck] using hp.low t trivial z x k
  have hd i j := (hv.diff j).diff i q k
  change residual Q v (q + deck k) = residual Q v q
  simp only [residual, QSym.acc, QSym.vel, WP.vel, hv q k, hv.jet q k, hw, hl,
    pds_cons, pds_nil, hd]

end Approx

variable {ι : Type} [Fintype ι]

/-- Near-solution hypotheses for torus stability. -/
structure Approx (n : ℕ) (I : Set ℝ) (ε : ℋ ℝ) (Q : ℋ (QEq ι))
    (v : ℋ (X 4 → ι → ℝ)) (d : ℋ (YData (ι → ℝ))) : Prop where
  rep : Ev (Repeat v)
  qper : Ev (QPer univ Q)
  per : Ev (Torus.Per d.1)
  per' : Ev (Torus.Per d.2)
  field {p : ℋ (X 4)} {p₀} : Cv p p₀ → p₀ 0 ∈ I →
    OB (↑(n+1)) v p 1 ∧ OB (↑(n-1)) (0 - Approx.residual Q v) p ε
  tube {p : ℋ (X 4)} {p₀} : Cv p p₀ → p₀ 0 ∈ I →
    ∀ {z : ℋ (Option (Fin 4) → ι → ℝ)}, Cv (z - Wave.jet v (pd 0 v) p) 0 →
    ∀ {M : ℋ ℝ}, Follows M atTop → Ev (QBound n Q p z M)
  data {x : ℋ (X 3)} {x₀} : Cv x x₀ →
    Twin n ε d.1 (ydata v 0).1 x x ∧ Twin (n-1) ε d.2 (ydata v 0).2 x x

namespace Approx

variable {n : ℕ} {I : Set ℝ} {ε M : ℋ ℝ} {Q : ℋ (QEq ι)}
  {v : ℋ (X 4 → ι → ℝ)} {d : ℋ (YData (ι → ℝ))}

section

variable (h : Approx n I ε Q v d)
include h

theorem initial :
    ∃ K > 0, Ev (YHas n d ∧ ynorm n (d - ydata v 0) ≤ K * |ε|) := by
  obtain ⟨_, _, hd⟩ := y_uniform h.per h.per' (fun hx => ⟨(h.data hx).1.ob, (h.data hx).2.ob⟩)
  obtain ⟨K, hK, herr⟩ := y_uniform (d := d - ydata v 0)
    (by evt [h.per, h.rep] with hp hv; exact hp.sub (hv.per 0))
    (by evt [h.per', h.rep] with hp hv; exact hp.sub ((hv.diff 0).per 0))
    (fun hx => ⟨(h.data hx).1.error, (h.data hx).2.error⟩)
  refine ⟨K, hK, ?_⟩
  evt [hd, herr]
  exact ⟨hd.1, herr.2⟩

theorem point (hi : IsCompact I) (hM : Follows M atTop) :
    Ev (∀ t ∈ I, ∀ x,
        let p := X.cons t x
        JetBound (n+1) v p M ∧
        JetBound (n-1) (0 - residual Q v) p (M * |ε|) ∧
        ∀ z, ‖z - Wave.jet v (pd 0 v) p‖ ≤ M⁻¹ → QBound n Q p z M) := by
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => Ev.forall_iff.mpr fun x => ?_
  obtain ⟨a, ha, hcv⟩ := exists_cv_mem hi ht
  obtain ⟨k, y, hy⟩ := cube x
  obtain ⟨hb, hr⟩ := h.field (cv_cons hcv hy) ha
  have hq : Ev (∀ z, ‖z - Wave.jet v (pd 0 v) (X.cons t x)‖ ≤ M⁻¹ →
      QBound n Q (X.cons t x) z M) := by
    refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
    have hc : Cv (z - Wave.jet v (pd 0 v) (X.cons t (x + Torus.step k))) 0 := by
      refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp hM)
      evt [hz, h.rep] with hz hp
      rw [cons_deck, hp.jet _ _]; exact hz
    evt [h.tube (cv_cons hcv hy) ha hc hM, h.qper] with hq hp
    exact QBound.of_step hp univ_mem hq

  evt [hq, hb.jetBound hM, hr.jetBound hM, h.rep, h.qper] with hq hb hr hp hqp
  rw [cons_deck, abs_one, mul_one] at hb
  rw [cons_deck] at hr
  refine ⟨hb.translate.congr (.of_forall fun p => (hp p k).symm),
    hr.translate.congr (.of_forall fun p => ?_), hq⟩
  simp only [Pi.sub_apply, Pi.zero_apply, residual_repeat hqp hp p k]

theorem uniform (hi : IsCompact I) :
    ∃ M > 0, Ev (
      (∀ p ∈ slab I, JetBound (n+1) v p M) ∧
      (∀ p ∈ slab I, JetBound (n-1) (0 - residual Q v) p (M * |ε|)) ∧
      QTube n I Q (ydata v) M⁻¹ M) := by
  apply spill_large
  intro M hM
  evt [h.point hi hM] with hp
  refine ⟨fun p ht => ?_, fun p ht => ?_, fun t ht x z => ?_⟩
  · rw [← X.cons_tail p]
    exact (hp _ ht _).1
  · rw [← X.cons_tail p]
    exact (hp _ ht _).2.1
  · rw [jet_ydata ((hp t ht x).1.smooth.differentiableAt (by simp))]
    exact (hp t ht x).2.2 z

end

theorem solve {a b : ℝ} (h : Approx n (Icc a b) ε Q v d)
    (hn : 10 ≤ n) (h0 : (0 : ℝ) ∈ Ioo a b) (hε : Cv ε 0) :
    ∃ w : ℋ (X 4 → ι → ℝ),
      Ev (QSol n (Icc a b) Q 0 w ∧ ydata w 0 = d) ∧
      ∀ {p : ℋ (X 4)} {p₀}, Cv p p₀ → p₀ 0 ∈ Ioo a b → Twin (n-3) ε w v p p := by
  obtain ⟨K, hK, hd⟩ := h.initial
  obtain ⟨M, hM, hb⟩ := h.uniform isCompact_Icc
  let L := max M K
  obtain ⟨C, hC, δ, hδ, hsol⟩ := cauchy_near_classical ι n hn (h0.1.trans h0.2)
    M⁻¹ M (inv_pos.mpr hM)
  have hc : Cv (L * |ε|) 0 := by simpa using hε.abs.const_mul L
  have hw : Ev (∃ w, (QSol n (Icc a b) Q 0 w ∧ ydata w 0 = d) ∧
      ∀ p ∈ slab (Ioo a b), JetBound (n-3) (w-v) p (C * (L * |ε|))) := by
    evt [hd, hb, h.rep, h.qper, hc.ev (ge_mem_nhds hδ)] with hd hb hv hq hc
    have hu : QPer (Icc a b) Q := ⟨fun t _ => hq.wp t trivial, fun t _ => hq.low t trivial⟩
    obtain ⟨w, hw, hi, _, hj⟩ := hsol (Ioo_subset_Icc_self h0) (f := 0) hb.1 (fun t _ => hv.per t)
      hu hb.2.2 rfl hc
      (fun p hp => (hb.2.1 p hp).mono
        (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)))
      (fun _ _ _ _ => rfl) hd.1 (hd.2.trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _)))
    exact ⟨w, ⟨hw, hi⟩, hj⟩
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp hw
  refine ⟨w, hw.mono (·.1), fun {p p₀} hp ht => ?_⟩
  have hv := (h.field hp (Ioo_subset_Icc_self ht)).1
  refine Twin.of_error hε (hv.lower (by exact_mod_cast (by omega : n-3 ≤ n+1))) ?_
  apply Gauge.Sym.of_jetBound (M := C * (L * |ε|))
  · evt [hw, (cv_time hp).ev (isOpen_Ioo.mem_nhds ht)] with hw ht
    exact hw.2 _ ht
  · refine ⟨C * L, .all ?_⟩
    have hL : 0 < L := lt_max_of_lt_left hM
    intro
    rw [Real.norm_of_nonneg (mul_nonneg hC.le (mul_nonneg hL.le (abs_nonneg _))), mul_assoc]

end Approx
end

/-! ## Torus stability, reduced Einstein version -/

section

open Wave ER

section

variable {β f : Ten} {u : Data}

theorem Repeat.conn (h : Repeat β) : Repeat (christ β) := by
  intro p k
  simp +unfoldPartialApp only [christ, h p k, h.diff _ p k]

theorem Repeat.einstein (h : Repeat β) : Repeat (ein β) := by
  intro p k
  simp +unfoldPartialApp only [ein, scal, ric, curvature, h p k, h.conn.diff _ p k, h.conn p k]

theorem Repeat.on_slice (h : Repeat β) (t : ℝ) : Torus.Per (slice β t).eval := by
  intro x k
  have hd (i : Fin 3) : pd i (X.cons t) = fun _ => X.cons 0 (axis (X 3) i) := by
    funext y; rw [pd, ← jac_mv, jac_cons_mv]
  have hj : jac (X.cons t) (x + Torus.step k) = jac (X.cons t) x := by
    funext i j
    change pd j (X.cons t) (x + Torus.step k) i = pd j (X.cons t) x i
    rw [hd]
  simp +unfoldPartialApp only [CData.eval, slice, induced, second, pullMetric,
    cons_deck, hj, hd, pd_const,
    h (X.cons t x) k, h.conn (X.cons t x) k]

theorem Repeat.source_aux (h : Repeat β) : Repeat (aux β) := by
  intro p k
  simp +unfoldPartialApp only [aux, gaugeVec, h p k, h.diff _ p k]

theorem Repeat.qper (h : Repeat β) (hf : Repeat f) :
    QPer univ (freeze β f).qeq := by
  refine ⟨fun _ _ _ _ _ => rfl, fun t _ z x k => ?_⟩
  have hd : Repeat (freeze β f).data := by
    intro p j
    funext i
    cases i with
    | a i => exact congrFun (h.source_aux p j) i
    | da m i => exact congrFun (h.source_aux.diff m p j) i
    | lam => exact Eq.refl 0
    | f i => exact congrFun (congrArg pack (hf p j)) i
  exact congrArg (fun d => qsym.low (d, z)) (hd.per t x k)

theorem Repeat.position (h : Repeat β) (hu : Torus.Per u.eval) :
    Torus.Per (start β u) := by
  intro x k
  have he : u.1 (x + Torus.step k) = u.1 x := congrArg Prod.fst (hu x k)
  rw [start, start, cons_deck, h _ _, he]

theorem Repeat.velocity (h : Repeat β) (hu : Torus.Per u.eval) :
    Torus.Per (speed β u) := by
  intro x k
  have he : u.2 (x + Torus.step k) = u.2 x := congrArg Prod.snd (hu x k)
  have hp := h.position hu
  rw [speed, sliceVelocity, sliceVelocity, he, h.source_aux.per _ _ _, hp x k,
    show (fun i => pd i (start β u) (x + Torus.step k)) =
      fun i => pd i (start β u) x from funext fun i => hp.pd i x k]

end

/-- One point test for regular background and small residual. -/
structure Test (ε : ℋ ℝ) (β f : ℋ Ten) (p : ℋ (X 4)) : Prop where
  bg : Ev (TemporalAt 4 β p)
  stable : Stable (β p)
  ob : OB 820 β p 1
  symm : Ev ((f p).Symm)
  twin : Twin 810 ε f (ein β) p p

/-- Background β on the torus; initial data O(ε)-close to induced; stress
O(ε)-close to Einstein(β); all in high jets in compact point tests. -/
structure Ready (I : Set ℝ) (ε : ℋ ℝ) (β : ℋ Ten) (u : ℋ Data) (f : ℋ Ten) : Prop where
  per : Ev (Repeat β ∧ Torus.Per u.eval ∧ Repeat f)
  test {p : ℋ (X 4)} {p₀} : Cv p p₀ → p₀ 0 ∈ I → Test ε β f p
  data {x : ℋ (X 3)} {x₀} : Cv x x₀ →
    Ev (GoodDataAt u x) ∧ Twin 810 ε u.eval (slice β 0).eval x x

variable {I : Set ℝ} {ε : ℋ ℝ} {β f : ℋ Ten} {u : ℋ Data} {p : ℋ (X 4)}

local notation "v" => (packField β)
local notation "q" => (Frozen.qeq (freeze β f))
local notation "j" => (Wave.jet v (pd 0 v))

namespace Test

open scoped Wave.Nested

variable (h : Test ε β f p)
include h

theorem base : Twin 811 ε v v p p :=
  twin_pack (h.ob.refl.lower (by decide))

theorem source : Twin 810 ε (freeze β f).data (freeze β (ein β)).data p p :=
  twin_source (h.ob.refl.lower (by decide)) h.stable h.twin

theorem jet_pair : Twin 810 ε j j p p := by
  apply Twin.pi
  rintro (_ | i)
  · exact h.base.down
  · cases i using Fin.cases with
    | zero => exact h.base.slope 0
    | succ i => exact h.base.slope i.succ

theorem limit_jet :
    ∃ z₀, Cv (j p) z₀ ∧ Temporal (unpack (z₀ none)) := by
  obtain ⟨z₀, hz, _⟩ := h.jet_pair.val.cv
  obtain ⟨g₀, hg, ht⟩ := h.stable
  have he : z₀ none = pack g₀ := tendsto_nhds_unique
    (hz.post (continuous_apply none).continuousAt)
    (hg.post packCLM.continuous.continuousAt)
  refine ⟨z₀, hz, ?_⟩
  rwa [he, unpack_pack_eq ht.lorentz.symm]

/-- The quasilinear wave residual is small: only the low term changes when we
replace the stress by Einstein(β), and we know how to estimate the change. -/
theorem error : OB 809 (0 - Approx.residual q v) p ε := by
  obtain ⟨z₀, hz, ht⟩ := h.limit_jet
  obtain ⟨d₀, _, hd⟩ := h.source.val.cv
  let q₀ : ℋ (QEq IdS) := (freeze β (ein β)).qeq
  have hl : Twin 810 ε (fun x => (q).low (x, j x)) (fun x => q₀.low (x, j x)) p p :=
    (h.source.prod h.jet_pair).smooth qsym.low (cv_pair hd hz)
      (((qsym_reg ht d₀).low z₀ rfl).lower le_top)
  apply hl.down.error.congr
  evt [h.bg] with hb
  filter_upwards [hb.eventually (by decide)] with x hx
  have hy : TemporalAt 2 β x := hx.of_le (by decide)
  have hp := pack_temporal hy
  have he : pds [0, 0] v x = q₀.acc v x :=
    sub_eq_zero.mp ((Frozen.F_eq_acc (freeze β (ein β)) hp.temporal
      (cAt_tensor_iff.mp hp.smooth)).symm.trans
        ((solves_self hx).F hy (ein_symm hy.metricAt)))
  rw [Pi.sub_apply, Approx.residual, he]
  change 0 - ((wp (v x)).vel v (pd 0 v) x + q₀.low (x, j x) -
    ((wp (v x)).vel v (pd 0 v) x + (q).low (x, j x))) = _
  rw [add_sub_add_left_eq_sub, zero_sub, neg_sub]

theorem tube {p₀} (hp : Cv p p₀) {z : ℋ (Option (Fin 4) → ER.Ten ℝ)}
    (hc : Cv (z - j p) 0) {M : ℋ ℝ} (hM : Follows M atTop) :
    Ev (QBound 810 q p z M) := by
  obtain ⟨z₀, hj, ht⟩ := h.limit_jet
  obtain ⟨d₀, _, hd⟩ := h.source.val.cv
  have hz : Cv z z₀ := by simpa using hc.add hj
  have hn : Cv (z none) (z₀ none) := hz.post (continuous_apply none).continuousAt
  have hr := qsym_reg ht d₀
  have hw : OB (↑(810 : ℕ)) (q).wp (p, z none) 1 :=
    ob_fixed (cv_pair hp hn) (((wp_cAt ht).lower le_top).comp _ (f := Prod.snd) contDiffAt_snd)
  have hl : OB (↑(810 : ℕ)) (q).low (p, z) 1 := by
    have hi := Twin.id (ε := ε) (k := 810) (.refl (cv_pair hp hz))
    have src := h.source.comp (x := (p, z)) (y := (p, z)) (f := Prod.fst) (g := Prod.fst) hi.fst
    exact ((src.prod hi.snd).smooth qsym.low (cv_pair hd hz) ((hr.low z₀ rfl).lower le_top)).ob
  have hu : Cv (unpack (z none)) (unpack (z₀ none)) :=
    hn.post unpackCLM.continuous.continuousAt
  have hs : Stable (unpack (z none)) := ⟨_, hu, ht⟩

  let K := temporalSize (unpack (z₀ none)) ^ 2 + 1
  have hk : Ev (temporalSize (unpack (z none)) ^ 2 ≤ K) :=
    ((hu.post ht.temporalSize_cont).pow 2).eventually (ge_mem_nhds (lt_add_one _))
  evt [hw.jetBound hM, hl.jetBound hM, hs.temporal (.all (unpack_symm _)),
    hk, hM.eventually (eventually_ge_atTop K)] with hw hl ht hk hm
  rw [abs_one, mul_one] at hw hl
  exact ⟨hw, hl, ht.wpOf_good, fun ξ => (ht.wpOf_quad_lo ξ).trans
    (mul_le_mul_of_nonneg_right (hk.trans hm) (ht.wpOf_good.quad_nonneg _))⟩

end Test

theorem Ready.approx (h : Ready I ε β u f) (h0 : 0 ∈ I) :
    Approx 810 I ε q v (start β u, speed β u) where
  rep := h.per.mono fun hp => hp.1.post pack
  qper := h.per.mono fun hp => hp.1.qper hp.2.2
  per := h.per.mono fun hp => hp.1.position hp.2.1
  per' := h.per.mono fun hp => hp.1.velocity hp.2.1
  field hp ht := ⟨(h.test hp ht).base.ob, (h.test hp ht).error⟩
  tube hp ht := fun {_} hc {_} hM => (h.test hp ht).tube hp hc hM
  data hx := by
    have ht := h.test (cv_cons tendsto_const_nhds hx) h0
    have hd := twin_initial (k := 809) (.refl hx) ht.bg ht.stable
      (ht.ob.lower (by decide)) (h.data hx).2
    exact hd

/-- Reduced Einstein near-solution theorem with compact point tests, on a
fixed background lifespan. 810 derivatives for Cauchy theory; retain 800. -/
theorem Ready.solve {a b : ℝ} (h : Ready (Icc a b) ε β u f) (h0 : (0 : ℝ) ∈ Ioo a b)
    (hε : Cv ε 0) :
    ∃ g : ℋ Ten, ∀ {p : ℋ (X 4)} {p₀}, Cv p p₀ → p₀ 0 ∈ Ioo a b →
      Ev (Solves β u f g p) ∧ Twin 800 ε g β p p := by
  obtain ⟨w, hw, htw⟩ := (h.approx (Ioo_subset_Icc_self h0)).solve (by decide) h0 hε
  refine ⟨tensor w, fun {p p₀} hp ht => ?_⟩
  have hb := h.test hp (Ioo_subset_Icc_self ht)
  have ht' := htw hp ht
  have he : Twin 800 ε (tensor w) β p p :=
    ((twin_tensor ht').lower (by decide)).congr_right (hb.bg.mono fun h => (tensor_pack h).symm)
  refine ⟨?_, he⟩
  have hg := (hb.stable.close he.val).temporal (.all (unpack_symm _))
  evt [hw, ht'.reg, hg, hb.bg, hb.symm, (h.data (cv_tail hp)).1,
    (cv_time hp).ev (isOpen_Ioo.mem_nhds ht)] with hw hr hg hb hf hd ht
  refine solves_of (hb.of_le (by decide)) hf (tensor_temporalAt (hr.lower (by decide)) hg) ?_ ?_
  · rw [Frozen.F_eq_acc _ hg (hr.lower (by decide)), sub_eq_zero]
    exact (hw.1.eqn p (Ioo_subset_Icc_self ht)).trans (add_zero _)
  · intro x hx
    rw [hx, X.tail_cons] at hd
    rw [hx]
    exact ⟨hd, EventuallyEq.of_eq (congrArg Prod.fst hw.2),
      congrFun (congrArg Prod.snd hw.2) x⟩

end

/-! ## Torus patches

Want to evolve in r < |x| < 1. Can already be in zoom coordinates, in which case
estimates may be lost near the spatial origin and we take r positive.

* `wrap`: periodic spatial argument extending id on the unit ball.
* `dye`: 1 on wanted patch. Damping using this cutoff means we need estimates
  only on its support — where, if r > 0, `wrap` stays away from 0.
* Build extended stress/data around the **extended** background, using dye
  on the discrepancies at wrapped points. This preserves the accuracy
  and, as a bonus, gives automatic positivity in `good` (the spatial metric
  is just a convex combination). Gives `Ready` from `Spec`.
-/

namespace Patch

lemma wave : ∃ w : X 3 → X 3, Wave.Energy.Wrap.Clamp 2 w ∧ Torus.Per w :=
  Wave.Energy.Wrap.wave (by norm_num) Real.two_le_pi

def wrap := wave.choose
def wrap4 (p : X 4) := X.cons (p 0) (wrap (X.tail p))

def cutoff (r : ℝ) (x : X 3) :=
  if 0 < r then step (r / 2) r (len x) else 1
def dye (r : ℝ) := cutoff r ∘ wrap
def dye4 (r : ℝ) := dye r ∘ (X.tail : X 4 → X 3)

/-- Damped extension of the background. -/
def extend (r : ℝ) (β : Ten) (p : X 4) :=
  damp (dye4 r p) (β (wrap4 p))

/-- The extended forcing and initial data are built around the extended
background so as to retain small residuals everywhere. -/
def stress (r : ℝ) (β f : Ten) (p : X 4) :=
  ein (extend r β) p + dye4 r p • (f (wrap4 p) - ein β (wrap4 p))

def data (r : ℝ) (β : Ten) (u : Data) : Data :=
  datum fun x => (slice (extend r β) 0).eval x +
    dye r x • (u.eval (wrap x) - (slice β 0).eval (wrap x))

section

variable {r : ℝ} {x : X 3} {p : X 4}

lemma wrap_id (hx : len x < 1) : wrap x = x :=
  wave.choose_spec.1.eq x (by norm_num; exact (norm_le_len x).trans hx.le)

lemma wrap4_id (hp : rad p < 1) : wrap4 p = p := by
  rw [wrap4, wrap_id hp, X.cons_tail]

lemma wrap_reg : ContDiff ℝ (⊤ : ℕ∞) wrap := wave.choose_spec.1.smooth

lemma dye_one (hx : len x ∈ Ioo r 1) : dye r x = 1 := by
  rw [dye, Function.comp_apply, cutoff, wrap_id hx.2]
  split
  · exact step_one (half_lt_self ‹_›) hx.1.le
  · rfl

lemma dye_mem : dye r x ∈ Icc (0 : ℝ) 1 := by
  rw [dye, Function.comp_apply, cutoff]
  split
  · exact step_mem ..
  · exact right_mem_Icc.mpr zero_le_one

lemma dye_reg : ContDiff ℝ (⊤ : ℕ∞) (dye r) := by
  refine ContDiff.comp (contDiff_iff_contDiffAt.mpr ?_) wrap_reg
  intro x
  by_cases hr : 0 < r
  · simpa +unfoldPartialApp only [cutoff, ite_eq_left hr] using
      reg_step_len (k := ⊤) (x := x) (half_pos hr) (half_lt_self hr)
  · simp +unfoldPartialApp only [cutoff, ite_eq_right hr]; exact contDiffAt_const

lemma dye4_reg : ContDiff ℝ (⊤ : ℕ∞) (dye4 r) :=
  dye_reg.comp X.contDiff_tail

lemma wrap4_reg : ContDiff ℝ (⊤ : ℕ∞) wrap4 :=
  contDiff_iff_contDiffAt.mpr fun _ => reg_cons ((contDiff_apply ℝ ℝ 0).contDiffAt)
    (wrap_reg.comp X.contDiff_tail).contDiffAt

lemma wrap_per : Torus.Per wrap := wave.choose_spec.2

lemma dye_per : Torus.Per (dye r) := fun x k => congrArg (cutoff r) (wrap_per x k)

lemma wrap4_rep : Repeat wrap4 := by
  intro p k
  simp only [wrap4, deck, X.tail_add, X.tail_cons, Pi.add_apply, X.cons_zero, add_zero, wrap_per _ _]

lemma dye4_rep : Repeat (dye4 r) := by
  intro p k
  simp only [dye4, Function.comp_apply, deck, X.tail_add, X.tail_cons, dye_per _ _]

variable {β f : Ten} {u : Data}

lemma periodic : Repeat (extend r β) ∧ Torus.Per (data r β u).eval ∧ Repeat (stress r β f) := by
  have h : Repeat (extend r β) := by
    intro p k; rw [extend, extend, dye4_rep _ _, wrap4_rep _ _]
  refine ⟨h, fun x k => ?_, fun p k => ?_⟩
  · simp only [data, datum_eval, h.on_slice _ _ _, dye_per _ _, wrap_per _ _]
  · rw [stress, stress, h.einstein _ _, dye4_rep _ _, wrap4_rep _ _]

lemma metric (h : TemporalAt 4 β (wrap4 p)) : TemporalAt 4 (extend r β) p := by
  have hm : TemporalAt 4 (β ∘ wrap4) p :=
    ⟨h.smooth.comp p (CAt.lower wrap4_reg.contDiffAt le_top),
      wrap4_reg.continuous.continuousAt.eventually h.eventually_temporal⟩
  exact damp_at hm (CAt.lower dye4_reg.contDiffAt le_top) (fun _ => dye_mem)

lemma symm (h : TemporalAt 4 β (wrap4 p)) (hf : (f (wrap4 p)).Symm) : (stress r β f p).Symm :=
  (ein_symm ((metric h).of_le (by decide)).metricAt).add
    ((hf.sub (ein_symm (h.of_le (by decide)).metricAt)).smul _)

lemma wrap4_cons : wrap4 (X.cons 0 x) = X.cons 0 (wrap x) := by simp [wrap4]

lemma good (h : TemporalAt 4 β (X.cons 0 (wrap x))) (hu : GoodDataAt u (wrap x)) :
    GoodDataAt (data r β u) x := by
  have he : TemporalAt 4 (extend r β) (X.cons 0 x) := metric (by rwa [wrap4_cons])
  constructor
  · change ((slice (extend r β) 0).1 x + dye r x •
      (u.1 (wrap x) - (slice β 0).1 (wrap x))).PosDef
    rw [slice_fst, slice_fst, extend, wrap4_cons, dye4, Function.comp_apply, X.tail_cons,
      damp, Mat.slice_adm, add_assoc, ← smul_add, add_comm (_ - Mat.one _), sub_add_sub_cancel]
    exact Mat.convex_posDef.add_smul_sub_mem Mat.PosDef.one hu.1 dye_mem
  · exact (slice_good (he.of_le (by decide))).2.add
      ((hu.2.sub (slice_good (h.of_le (by decide))).2).smul _)

lemma local_eq (hr : rad p ∈ Ioo r 1) (h : TemporalAt 4 β p) :
    extend r β =ᶠ[𝓝 p] β := by
  filter_upwards [cont_rad.continuousAt.eventually (isOpen_Ioo.mem_nhds hr),
    h.eventually_temporal] with q hr hq
  rw [extend, wrap4_id hr.2, dye4, Function.comp_apply, dye_one hr, damp_one hq]

lemma local_solves {g : Ten} (hs : Solves (extend r β) (data r β u) (stress r β f) g p)
    (hr : rad p ∈ Ioo r 1) (h : TemporalAt 4 β p) : Solves β u f g p := by
  have he := local_eq hr h
  refine hs.congr he.symm (fun hp => ?_) ?_ .rfl
  · rw [data, datum_eval, wrap_id hr.2, dye_one hr]
    have ht : extend r β =ᶠ[𝓝 (X.cons 0 (X.tail p))] β := by rwa [zero_cons hp]
    rw [slice_congr ht, one_smul, add_sub_cancel]
  · rw [stress, wrap4_id hr.2, dye4, Function.comp_apply, dye_one hr,
      ein_congr he, one_smul, add_sub_cancel]

end

lemma fixed {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {ε : ℋ ℝ} {x : ℋ E} {x₀} (hx : Cv x x₀)
    {L : E → F} (hl : ContDiff ℝ (⊤ : ℕ∞) L) : Twin k ε L L x x :=
  Twin.fixed L (.refl hx) hx (CAt.lower hl.contDiffAt le_top)

lemma extend_twin {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {ε : ℋ ℝ} {x : ℋ E} {x₀} (hx : Cv x x₀)
    {w : E → E} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    {d : E → ℝ} (hd : ContDiff ℝ (⊤ : ℕ∞) d)
    {a b c : ℋ (E → F)} (ha : Twin k ε a a x x)
    (hb : ¬ d =ᶠ[𝓝 x₀] 0 → Twin k ε b c (w x) (w x)) :
    Twin k ε (fun y => a y + d y • (b (w y) - c (w y))) a x x := by
  by_cases h : d =ᶠ[𝓝 x₀] 0
  · apply ha.congr_left
    evt [hx.ev (eventually_eventually_nhds.mpr h)] with he
    filter_upwards [he] with y hy
    rw [hy, Pi.zero_apply, zero_smul, add_zero]
  have ht := (hb h).comp (fixed hx hw)
  have ht' := ht.symm.trans ht
  simpa only [sub_self, smul_zero, add_zero] using ha.add ((fixed hx hd).smul (ht.sub ht'))

/-- Need tests everywhere when r ≤ 0, only away from the axis when r > 0. -/
def active (r l : ℝ) := 0 < r → 0 < l

lemma active_dye {r : ℝ} {x : X 3} (h : ¬ dye r =ᶠ[𝓝 x] 0) : active r (len (wrap x)) := by
  intro hr
  by_contra! hl
  apply h
  have hc := continuous_len.comp wrap_reg.continuous
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (hl.trans_lt (half_pos hr)))]
    with y hy
  rw [dye, Function.comp_apply, cutoff, ite_eq_left hr]
  exact step_zero (half_lt_self hr) hy.le

lemma active_dye4 {r : ℝ} {p : X 4} (h : ¬ dye4 r =ᶠ[𝓝 p] 0) :
    active r (rad (wrap4 p)) := by
  rw [wrap4, Cyl.rad, X.tail_cons]
  exact active_dye fun he => h (he.comp_tendsto X.continuous_tail.continuousAt)

/-- Have basic well-formedness including near spatial origin, and tests with uniform
bounds (if r > 0, only away from spatial origin). -/
structure Spec (I : Set ℝ) (r : ℝ) (ε : ℋ ℝ) (β : ℋ Ten) (u : ℋ Data) (f : ℋ Ten) : Prop where
  shape {p : ℋ (X 4)} {p₀} : Cv p p₀ → p₀ 0 ∈ I →
    Ev (TemporalAt 4 β p ∧ (f p).Symm)
  good : Ev (∀ x, GoodDataAt u x)
  test {p : ℋ (X 4)} {p₀} : Cv p p₀ → p₀ 0 ∈ I → active r (rad p₀) →
    Test ε β f p
  initial {x : ℋ (X 3)} {x₀} : Cv x x₀ → active r (len x₀) →
    Twin 810 ε u.eval (slice β 0).eval x x

variable {I : Set ℝ} {r : ℝ} {ε : ℋ ℝ} {β f : ℋ Ten} {u : ℋ Data}

lemma bounds (h : Spec I r ε β u f) {p : ℋ (X 4)} {p₀} (hp : Cv p p₀) (ht : p₀ 0 ∈ I) :
    Twin 820 ε (extend r β) (extend r β) p p ∧ Stable (extend r β p) := by
  by_cases hz : dye4 r =ᶠ[𝓝 p₀] 0
  · have he : Ev (extend r β =ᶠ[𝓝 p] fun _ => mink 3) := by
      evt [hp.ev (eventually_eventually_nhds.mpr hz)] with hd
      filter_upwards [hd] with q hq
      rw [extend, hq, Pi.zero_apply, damp_zero]
    exact ⟨(Twin.fixed_const _).congr he he, Stable.congr ⟨_, cv_const, temporal_mink _⟩
      (he.mono fun h => h.self_of_nhds.symm)⟩
  have hw := h.test (hp.post wrap4_reg.continuous.continuousAt) ht (active_dye4 hz)
  obtain ⟨g₀, hg, hm⟩ := hw.stable
  have hi : Twin 820 ε (fun p => (dye4 r p, β (wrap4 p)))
      (fun p => (dye4 r p, β (wrap4 p))) p p :=
    (fixed hp dye4_reg).prod (hw.ob.refl.comp (fixed hp wrap4_reg))
  have hd := hp.post (dye4_reg (r := r)).continuous.continuousAt
  have ho := hi.smooth _ (cv_pair hd hg) ((reg_damp hm).lower le_top)
  exact ⟨ho, hw.stable.damp (.all dye_mem)⟩

lemma ready (h : Spec I r ε β u f) (h0 : 0 ∈ I) :
    Ready I ε (extend r β) (data r β u) (stress r β f) where
  per := .all periodic
  test hp ht := by
    obtain ⟨hb, hs⟩ := bounds h hp ht
    have hw := hp.post wrap4_reg.continuous.continuousAt
    have hm := h.shape hw ht
    refine ⟨hm.mono (fun m => metric m.1), hs, hb.ob,
      hm.mono (fun m => symm m.1 m.2), ?_⟩
    obtain ⟨_, hg, ht'⟩ := hs
    exact extend_twin hp wrap4_reg dye4_reg
      ((hb.lower (by decide)).einstein hg ht'.lorentz.det)
      (fun hz => (h.test hw ht (active_dye4 hz)).twin)
  data hx := by
    obtain ⟨hb, hs⟩ := bounds h (cv_cons (t := 0) cv_const hx) h0
    have hw := hx.post wrap_reg.continuous.continuousAt
    refine ⟨?_, extend_twin hx wrap_reg dye_reg
      ((hb.lower (by decide)).on_slice hs (.refl hx))
      (fun hz => h.initial hw (active_dye hz))⟩
    evt [h.shape (cv_cons (t := 0) cv_const hw) h0, h.good] with hm hg
    exact good hm.1 (hg _)

lemma solve {a b : ℝ} (h : Spec (Icc a b) r ε β u f) (h0 : (0 : ℝ) ∈ Ioo a b) (he : Cv ε 0) :
    ∃ g : ℋ Ten, ∀ {p : ℋ (X 4)} {p₀}, Cv p p₀ → p₀ 0 ∈ Ioo a b → rad p₀ ∈ Ioo r 1 →
      Ev (Solves β u f g p) ∧ Twin 800 ε g β p p := by
  obtain ⟨g, hg⟩ := (ready h (Ioo_subset_Icc_self h0)).solve h0 he
  refine ⟨g, fun {p p₀} hp ht hr => ?_⟩
  obtain ⟨hs, hb⟩ := hg hp ht
  have hm := h.shape hp (Ioo_subset_Icc_self ht)
  have hx := (cv_rad hp).ev (isOpen_Ioo.mem_nhds hr)
  refine ⟨?_, hb.congr_right ?_⟩
  · evt [hs, hm, hx]; exact local_solves hs hx hm.1
  · evt [hm, hx]; exact (local_eq hx hm.1).symm

end Patch

/-! ### Local zoom solutions of the original plan. -/

public structure Problem (B : RefBox) (β : Ten) (δ : ℋ ℝ) (d u : ℋ Data) (f : ℋ Ten) : Prop where
  valid : B.Valid
  tiny : Tiny δ
  base : Base B β
  plan : Plan B β δ d u f

variable {B : RefBox} {β : Ten} {δ : ℋ ℝ} {d u : ℋ Data} {f : ℋ Ten}

theorem Problem.symm (h : Problem B β δ d u f) :
    Ev (∀ p, p 0 ∈ B.time → (f p).Symm) := by
  evt [h.plan.stress] with hs
  intro p ht
  obtain ⟨_, he⟩ := (hs p ht).1
  rw [he]
  exact (ein_symm ((h.base.metric _ ht).of_le (by decide)).metricAt).smul _

theorem GoodDataAt.rescale {D : ℝ} {x : X 3} {a : Data}
    (h : GoodDataAt a (D • x)) : GoodDataAt (rescaleData D a) x :=
  ⟨h.1, h.2.smul _⟩

public theorem Wide.weaken {D : ℋ ℝ} {r s : ℝ} (h : Wide D r) (hs : 0 < r → 0 < s) : Wide D s := by
  cases h with
  | compact hc h => exact .compact hc h
  | tail hc h => exact .tail hc (hs h)

namespace Problem

variable {D : ℋ ℝ} {r : ℝ}
variable (h : Problem B β δ d u f)
include h

lemma spec {I : Set ℝ} (hi : I ⊆ B.time) (hd : Wide D r) :
    Patch.Spec I r (err (δ^3) D) (scaled D β) (rescaleData D u) (pullMetric (zoom D) f) := by
  have shape {p : ℋ (X 4)} {p₀} (hp : Cv p p₀) (ht : p₀ 0 ∈ I) :
      Ev (TemporalAt 4 (scaled D β) p ∧ (pullMetric (zoom D) f p).Symm) := by
    evt [hd.pos, h.symm, (cv_time hp).ev (time_open.mem_nhds (hi ht))] with hd hf ht
    exact ⟨scaled_temporalAt hd ((h.base.metric (zoom D p) ht).of_le (by decide)),
      (hf (zoom D p) ht).pull _⟩
  refine ⟨shape, h.plan.good.mono (fun hg _ => (hg _).1.rescale), ?_,
    fun hx hr => (h.plan.initial (hd.weaken hr) hx).lower (by decide)⟩
  intro p p₀ hp ht hr
  obtain ⟨hb, hs⟩ := h.base.bound (hd.weaken hr) hp (hi ht)
  refine ⟨(shape hp ht).mono (·.1), hs, hb.lower (by decide), (shape hp ht).mono (·.2),
    ((h.plan.forcing (hd.weaken hr) hp (hi ht)).lower (by decide)).congr_right ?_⟩
  evt [hd.pos, (cv_time hp).ev (time_open.mem_nhds (hi ht))] with hd ht
  exact (time_nhds ht).mono fun q hq =>
    ein_scaled hd ((h.base.metric (zoom D q) hq).of_le (by decide))

lemma patch_unit {a b : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b)
    (hi : Icc a b ⊆ B.time) (hd : Wide D r) :
    ∃ g : ℋ Ten, ∀ {p : ℋ (X 4)} {p₀}, Cv p p₀ → p₀ 0 ∈ Ioo a b → rad p₀ ∈ Ioo r 1 →
      Ev (Solution β u f g (zoom D p)) ∧
      Twin 800 (err (δ^3) D) (scaled D g) (scaled D β) p p := by
  obtain ⟨g, hg⟩ := Patch.solve (h.spec hi hd) h0 (((h.tiny.pow (by decide)).err hd).cv)
  refine ⟨scaled D⁻¹ g, fun {p p₀} hp ht hr => ⟨?_,
    (hg hp ht hr).2.congr_left (hd.pos.mono fun hd => .of_eq (inv_scaled hd g))⟩⟩
  have hs : Ev (∀ᶠ q in 𝓝 p, Solves (scaled D β) (rescaleData D u)
      (pullMetric (zoom D) f) g q) := Spillover.germ (fun _ hq => (hg hq ht hr).1) hp
  have htp := hi (Ioo_subset_Icc_self ht)
  have hf := (h.plan.forcing (hd.weaken fun h => h.trans hr.1) hp htp).reg
  evt [hd.pos, (cv_time hp).ev (time_open.mem_nhds htp), h.symm, hs, hf]
    with hd ht hm hs hf
  change zoom D p 0 ∈ B.time at ht
  refine ⟨?_, (h.base.metric _ ht).of_le (by decide), ?_, hm _ ht⟩
  · have hc : Tendsto (zoom D⁻¹) (𝓝 (zoom D p)) (𝓝 p) := by
      simpa only [inv_zoom D p hd] using
        (reg_zoom (k := 0) (d := D⁻¹) (q := zoom D p)).continuousAt.tendsto
    filter_upwards [hc.eventually hs, time_nhds ht] with x hx ht
    exact hx.unscale hd ((h.base.metric _ ht).of_le (by decide))
  · rw [← zoom_pull_inv hd f]
    apply pullMetric_reg reg_zoom
    rw [inv_zoom D p hd]
    exact hf.lower (by decide)

/-- Solution on any fixed spatial patch in zoom coordinates, avoiding the
axis if in a far-out zoom. -/
public theorem patch {a b R : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b) (hi : Icc a b ⊆ B.time)
    (hd : Wide D r) (hR : 0 < R) :
    ∃ g : ℋ Ten, ∀ {p : ℋ (X 4)} {p₀}, Cv p p₀ → p₀ 0 ∈ Ioo a b → rad p₀ ∈ Ioo r R →
      Ev (Solution β u f g (zoom D p)) ∧
      Twin 800 (err (δ^3) D) (scaled D g) (scaled D β) p p := by
  have hR' := inv_pos.mpr hR
  have hw : Wide (R * D) (R⁻¹ * r) := by
    cases hd with
    | compact hc h => exact .compact (hc.const_mul R) (mul_pos hR h)
    | tail hc h => exact .tail (hc.const_mul_atTop hR) (mul_pos hR' h)
  obtain ⟨g, hg⟩ := h.patch_unit h0 hi hw
  refine ⟨g, fun {p p₀} hp ht hr => ?_⟩
  have hr' : rad (zoom R⁻¹ p₀) ∈ Ioo (R⁻¹ * r) 1 := by
    rw [zoom_rad _ _ hR']
    exact ⟨mul_lt_mul_of_pos_left hr.1 hR', (inv_mul_lt_one₀ hR).mpr hr.2⟩
  obtain ⟨hs, hc⟩ := hg (cv_zoom cv_const hp) ht hr'
  have he (d : ℝ) : R * d * R⁻¹ = d := by
    rw [mul_comm R, mul_assoc, mul_inv_cancel₀ hR.ne', mul_one]

  constructor
  · simpa only [← zoom_mul, he] using hs
  · have hc' := twin_scale cv_const hR' (.refl hp) (hc.mono (err_enlarge hd.pos hR))
    simpa only [← scaled_mul, he] using hc'

end Problem

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid
