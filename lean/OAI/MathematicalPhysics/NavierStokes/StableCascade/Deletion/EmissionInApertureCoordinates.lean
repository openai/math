module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deletion.Ignition
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Snapshot
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.SpatialIntegral.SpaceIntegralRepresentatives
import OAI.Analysis.AsymptoticField.Piola

/-!
# Emission in aperture coordinates

Single column and one component (base or variation). Lab formula:
at a mic cell the real wet `lab` splits by columns, and each integral
in cell coordinates represents the aperture `emit` with unit `Λ`
through the contact. Convert from full space coordinates by the
aperture similarity. The determinant in the two-form push cancels the
Jacobian; only one power of the emitting frame remains.

IV §§CA.1, CA.3.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.Deletion
open Analysis.AsymptoticField StableCascade ChronologicalExpansion RegularStages CascadeTransport
open CapsuleExposure SensingAperture Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

open PacketTravel TwoRegionControl Ribbon
open _root_.MeasureTheory
section Real

/-- A Biot–Savart density pulled back to seat coordinates. -/
def mist (p : Seat) (y : R3) (f : Wind) : Wind :=
  fun v => bsKernel 0 (y - p.place v) (p.lin (f v))

variable {p : Seat} {y : R3} {r : ℝ} {m : ℕ}

lemma mist_out (f : Pkt m r) {v} (hv : r < ‖v‖) : mist p y f v = 0 := by
  simp [mist, f.vanishes hv]

structure Range (p : Seat) (y : R3) (r : ℝ) : Prop where
  det : 0 < p.det
  gap {v} : ‖v‖ ≤ r → y - p.place v ≠ 0

variable [KernelTheory] (h : Range p y r)
include h

lemma mist_cont (f : Pkt m r) : Continuous (mist p y f) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases le_or_gt ‖v‖ r with hv | hv
  · have a := ((bsKernel_bound (𝕜 := ℝ)).jetNorm 0 (h.gap hv) 0).smooth.continuousAt
    exact (a.comp (f := fun v => y - p.place v)
      (continuousAt_const.sub (p.place_smooth (k := 0)).continuous.continuousAt)).clm_apply
      (p.lin.continuous.comp f.contDiff.continuous).continuousAt
  · exact continuousAt_const.congr_of_eventuallyEq
      ((continuous_norm.continuousAt.eventually (lt_mem_nhds hv)).mono fun _ => mist_out f)

/-- Integrability and change of variables when sampling outside the source seat packet. -/
private lemma seat_int (f : Pkt m r) :
    let g x := bsKernel 0 (y - x) (p.push f x)
    Integrable g ∧ (∫ x, g x) = ∫ v, mist p y f v := by
  intro g
  have d : ∀ v ∈ univ, HasFDerivWithinAt p.place p.lin univ v :=
    fun _ _ => (p.lin.hasFDerivAt.add_const _).hasFDerivWithinAt
  have i := (LeftInverse.injective p.home_place).injOn (s := univ)
  have e (v) : |p.lin.det| • g (p.place v) = mist p y f v := by
    change |p.det| • _ = _
    rw [abs_of_pos h.det]
    dsimp only [g]
    rw [p.push_place, Seat.coeff, smul_apply, map_smul, smul_inv_smul₀ p.det_ne]
    rfl
  have a := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume .univ d i g
  have b := integral_image_eq_integral_abs_det_fderiv_smul volume .univ d i g
  simp only [image_univ, p.place_surjective.range_eq, e, integrableOn_univ, setIntegral_univ] at a b
  refine ⟨a.mpr ((mist_cont h f).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (isCompact_closedBall (0 : R3) r) ?_)), b⟩
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun hz => hv (mist_out f hz)

omit h

def drizzle (a : ℝ) (q p : Seat) (u : R3) (f : Wind) : R3 :=
  a • q.inv (∫ v, mist p (q.place u) f v)

/-- A receiving seat reads the sum of seat-by-seat integrals. -/
lemma rain {ι : Type} [Fintype ι] (a : ℝ) (q : Seat) (p : ι → Seat) (u)
    (f : ι → Pkt m r)
    (h : ∀ j, Range (p j) (q.place u) r) :
    q.turn (biotSavart 0 (∑ j, a • (p j).push (f j))) u =
      ∑ j, drizzle a q (p j) u (f j) := by
  rw [Seat.turn, ← Finset.smul_sum, biotSavart_smul, Pi.smul_apply, biotSavart_eq_conv, kconv]
  simp only [Finset.sum_apply, map_sum]
  rw [integral_finsetSum _ (fun j _ => (seat_int (h j) (f j)).1),
    map_smul, map_sum, Finset.smul_sum]
  simp_rw [fun j => (seat_int (h j) (f j)).2]
  rfl
end Real

/-! ## Units and kernel -/

section
variable [Scale]

local notation "π₄" => (fixed (4 * Real.pi) : 𝓡)

private lemma rotate_cross (x y : AsymptoticVector3) :
    (axesᵀ *ᵥ x) ⨯₃ (axesᵀ *ᵥ y) = axesᵀ *ᵥ (x ⨯₃ y) := by
  have h := inv_axes
  rw [Matrix.inv_def, det_axes, Ring.inverse_one, one_smul] at h
  rw [cross_mulVec, Matrix.transpose_transpose, h]

private lemma npow_scale (a b : ℝ) (n) : scalePower (a * b) n = scalePower b n ^ a := by
  rw [mul_comm]
  exact Real.rpow_mul (Scale.pos n).le ..

variable [Params]

private lemma global_ne {x} (h : x ≠ 0) : globalMat *ᵥ x ≠ 0 := fun e => h (by
  rw [← Matrix.one_mulVec x, ← local_global, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero])

/-- To world units: kernel-density multiplier. -/
def unitMap : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  (π₄ * (rSide) ^ 2)⁻¹ • globalMat.mulVecLin.toContinuousLinearMap

private lemma kernel_units (x y : AsymptoticVector3) :
    (π₄ * clen (globalMat *ᵥ x) ^ 3)⁻¹ • ((globalMat *ᵥ y) ⨯₃ (globalMat *ᵥ x)) =
      unitMap (y ⨯₃ colForce x) := by
  have hr := (cpowN_pos _ : 0 < rSide)
  have h : clen (globalMat *ᵥ x) = rSide * clen x := by
    rw [globalMat, Matrix.smul_mulVec, clen_smul, abs_of_pos hr]
    unfold clen
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      axes_ortho', Matrix.one_mulVec]
  change _ = (π₄ * (rSide) ^ 2)⁻¹ • (globalMat *ᵥ _)
  rw [h, globalMat, Matrix.smul_mulVec, Matrix.smul_mulVec, map_smul, map_smul,
    LinearMap.smul_apply, rotate_cross, colForce, map_smul, Matrix.smul_mulVec, Matrix.mulVec_smul]
  simp only [smul_smul, mul_pow, mul_inv]
  congr 1
  field_simp [hr.ne']

private lemma kernel_rep [KernelTheory] {x y v w}
    (hx : VRep v (globalMat *ᵥ x)) (hy : VRep w (globalMat *ᵥ y)) (h : x ≠ 0) :
    VRep (fun n => bsKernel 0 (v n) (w n)) (unitMap (y ⨯₃ colForce x)) := by
  rw [← kernel_units]
  have p : π₄ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_fixed (by positivity)]
    exact one_ne_zero
  have q := clen_pos.mpr (global_ne h)
  apply ((hy.cross hx).smul (((represents_fixed _).mul (hx.clen.pow 3)).inv
    (mul_ne_zero p (pow_ne_zero _ q.ne')))).congr
  filter_upwards [Represents.zero.lt hx.clen q] with n hn
  rw [bsKernel_zero_radius (norm_pos_iff.mp hn), ofRealVec_real,
    cross_skew (v n), neg_smul_neg]

/-- System flux multiplier. -/
def color := cpowN (-(3.05) * (Expo.memOrd - 2 * Ex.N)) * markPitch ^ 3

private lemma color_represents : Represents (fun n => (MemoryGeometry.Root.system n).flux) color := by
  refine ((represents_cpowN _).mul ((represents_cpowN _).pow 3)).congr (holds_of_all fun n => ?_)
  rw [npow_scale, scalePower_add_apply, npow_scale, ← neg_div]

private lemma back (F : AsymptoticMatrix3) (v : AsymptoticVector3) :
    color • ((globalMat * F)⁻¹ *ᵥ unitMap v) = Λ • H⁻¹ • (F⁻¹ *ᵥ v) := by
  change color • (_ *ᵥ ((π₄ * rSide ^ 2)⁻¹ • (globalMat *ᵥ v))) = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, mount_inv, mul_assoc, local_global, mul_one,
    smul_smul, smul_smul]
  congr 1
  have h : markPitch ≠ 0 := (cpowN_pos _).ne'
  have k : rSide ≠ 0 := (cpowN_pos _).ne'
  unfold Λ H color colorUnit
  field_simp

end

section
variable [Scale] [p : Params]

private lemma deck_mem {v v₀} (hv : VRep v₀ (v : AsymptoticVector3)) {d}
    (hr : Ev n, ‖v₀ n‖ ≤ CapsuleExposure.radius d n) : ‖v‖ ≤ wickRadius 0.35 := by
  rw [dock_radius_eq] at hr
  have h : ‖v‖ ≤ wickRadius d.power := hv.norm_le_exp_iff.mpr (Growth.of_le_scalePower hr)
  exact h.trans (wickRadius_mono.monotone (by cases d <;> norm_num [Dock.power]))
end

/-! ## Seat snapshot through the aperture -/

section
wvariable Layout.Sound

/-- Snapshot of the real seat frames and places giving an aperture marker. -/
structure Positioned (p : RepresentativeSequence Seat)
    (l : Lease) (t : 𝓡) (z : AsymptoticVector3) : Prop where
  det : Ev n, 0 < (p n).det
  lin : MRep (fun n => (p n).lin) (globalMat * cues.frame l z t)
  place {u u₀} : VRep u₀ u → VRep (fun n => (p n).place (u₀ n))
    (globalMat *ᵥ cues.point l z t u)

variable {l : Lease} {t : 𝓡} (hl : l.Valid) (ht : t ∈ times)
  {i : Ultra ca.Row} {j : Ultra ca.ColIx} {u : AsymptoticVector3} (hu : u ∈ tight)
include hl ht hu

/-- Outside the smaller support but up to real track size, still separate. -/
private lemma lane_gap {v} (hv : ‖v‖ ≤ wickRadius 0.35) :
    cues.point l (cues.rx i) t u - cues.point l (cues.tx j) t v ≠ 0 := by
  intro e
  have g := caps.point_apart hl i j ht (tight_subset_buffer hu)
    (tight_subset_buffer zero_mem_tight)
  rw [sub_eq_zero.mp e, Cues.point_eq, Cues.point_eq,
    Matrix.mulVec_zero, add_zero, add_sub_cancel_left] at g
  trop [g, hv, caps.frame_bound hl (caps.domain_tx j) ht, caps.upper]

variable {p q} (hq : Positioned q l t (cues.rx i)) (hp : Positioned p l t (cues.tx j))
  {u₀} (hu₀ : VRep u₀ u)
include hq hp hu₀

omit hl ht hu [Layout.Sound] in
private lemma ray_rep {v v₀} (hv : VRep v₀ v) :
    VRep (fun n => (q n).place (u₀ n) - (p n).place (v₀ n)) (globalMat *ᵥ
      (cues.point l (cues.rx i) t u - cues.point l (cues.tx j) t v)) := by
  rw [Matrix.mulVec_sub]
  exact (hq.place hu₀).sub (hp.place hv)

/-- Real separation on the relevant support. -/
lemma range_real (d) : Ev n, Range (p n) ((q n).place (u₀ n)) (CapsuleExposure.radius d n) := by
  have h : Ev n, ∀ v, ‖v‖ ≤ CapsuleExposure.radius d n → (q n).place (u₀ n) - (p n).place v ≠ 0 := by
    refine holds_all.mpr fun v₀ => holds_imp.mpr fun hr => holds_not.mpr fun e => ?_
    obtain ⟨v, hv⟩ := VRep.of_poly ((dock_radius_poly d).mono
      (hr.mono fun n h => h.trans (le_abs_self _)))
    exact global_ne (lane_gap hl ht hu (deck_mem hv hr))
      (((ray_rep hq hp hu₀ hv).congr e).eq .zero)
  exact (hp.det.and h).mono fun n hn => ⟨hn.1, hn.2 _⟩

variable [KernelTheory] {d : Dock} {Z : Plume} (hz : Wick Z)
  {f : ∀ n, capsule d n}
  (hf : ∀ {v v₀}, VRep v₀ v → VRep (fun n => f n (v₀ n)) (Z v))
include hz hf

private lemma mist_rep {v v₀} (hv : VRep v₀ v) :
    VRep (fun n => mist (p n) ((q n).place (u₀ n)) (f n) (v₀ n))
      (unitMap (emitDensity cues l i j t Z u v)) := by
  by_cases hr : ‖v‖ ≤ wickRadius 0.35
  · apply kernel_rep (ray_rep hq hp hu₀ hv) _ (lane_gap hl ht hu hr)
    rw [Matrix.mulVec_mulVec]
    exact hp.lin.apply (hf hv)
  · rw [density_out hz (fun h => hr (le_trans h (wickRadius_mono (by norm_num)).le)), map_zero]
    have h : Ev n, ¬ ‖v₀ n‖ ≤ CapsuleExposure.radius d n :=
      holds_not.mpr fun h => hr (deck_mem hv h)
    exact VRep.zero.congr (h.mono fun n h => (mist_out _ (not_le.mp h)).symm)

private lemma mist_integral :
    VRep (fun n => ∫ v, mist (p n) ((q n).place (u₀ n)) (f n) v)
      (unitMap (spaceIntegral (emitDensity cues l i j t Z u))) := by
  rw [← spaceIntegral_clm (density_spaceable caps hl i j ht hz (tight_subset_buffer hu))]
  let L : R3 ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  change Represents (fun n => L (∫ v, _)) _
  simp_rw [← L.integral_comp_comm]
  refine spaceIntegral_represents_v (fun v _ hv => mist_rep hl ht hu hq hp hu₀ hz hf hv)
    (dock_radius_poly d) ?_ ?_
  · exact holds_of_all fun n x hx => by rw [mist_out _ hx, map_zero]
  · exact (range_real hl ht hu hq hp hu₀ d).mono fun n h =>
      L.continuous.comp (mist_cont h (f n))

/-- After pulling the integral back through the receiving frame,
we have exactly Λ times the aperture-language emission. -/
lemma drizzle_rep :
    VRep (fun n => drizzle (MemoryGeometry.Root.system n).flux (q n) (p n) (u₀ n) (f n))
      (Λ • emit cues l i j t Z u) := by
  have hdet : (globalMat * cues.frame l (cues.rx i) t).det ≠ 0 := by
    have h : localMat.det * globalMat.det ≠ 0 := by
      rw [← Matrix.det_mul, local_global, Matrix.det_one]
      exact one_ne_zero
    rw [Matrix.det_mul]
    exact mul_ne_zero (right_ne_zero_of_mul h)
      (caps.unit_frame hl (caps.domain_rx i) ht).ne_zero
  unfold drizzle emit
  rw [show cues.H = H from rfl, ← back]
  simp only [Seat.inv_eq]
  exact ((hq.lin.inverse hdet).apply (mist_integral hl ht hu hq hp hu₀ hz hf)).smul color_represents
end

/-! ## Lab mount -/

lemma active_seq {g : Leg} {t : Hyper ℝ} (ha : t ∈ g.active) :
    Ev n, t.seq n ∈ Ico g.start g.stop := by
  exact (g.mk_active t.seq).mp (by rwa [Hyper.mk_seq])

wvariable MemoryGeometry.Roster.Sound Census Secure DirectOk PodLaw Layout.Sound
section

variable {l : Lease} {g : Leg} {t : Hyper ℝ}
  (ha : t ∈ g.active) (ht : t.col ∈ times)
include ha ht
variable {k : Crew} {r : rides g k} {z : AsymptoticVector3} {j : Ultra (Idx k)}

omit [Layout.Sound] in
lemma positioned (h : Berth l z r j) {j₀} (hj : Represents j₀ j) :
    Positioned (fun n => Raw.unposed g n (t.seq n) (port r (j₀ n))) l t.col z := by
  have hf := Ico_subset_Icc_self ha
  have hw : Represents t.seq t := t.mk_seq
  have e : Ev n, (lodgings r n (j₀ n)).Sound (MemoryGeometry.Root.system n) g ∧
      t.seq n ∈ Icc g.start g.stop :=
    ((Atlas.sound (Atlas.late_ok g)).and (active_seq ha)).mono
      (fun n hn => ⟨hn.1 _, Ico_subset_Icc_self hn.2⟩)
  change Positioned (fun n => (lodgings r n (j₀ n)).seat _) _ _ _
  constructor
  · apply e.mono
    rintro n ⟨k, g⟩; rw [Seat.det, k.seat_lin g]
    exact k.det_pos _ g
  · rw [← h.mount_eq hf ht]
    exact (mount_represents r hj hw hf).congr (e.mono fun n hn => (hn.1.seat_lin hn.2).symm)
  · intro _ _ hu
    rw [← h.venue_eq hf ht]
    exact (venue_represents r hj hw hu hf).congr (e.mono fun n hn => by
      rw [hn.1.place hn.2, bay, add_comm])
end

wvariable Wet.SnapLaw Wet.Price Exhibitor
variable [KernelTheory]

variable {b : Bool} {l : Lease} {t : Hyper ℝ}
local notation "g" => hop b
local notation "r" => rides_hop mic_side b
local notation "s" => rides_hop sign_side b

/-- Read one lab component at mic: `positioned` on both ends gives `range_real`
and `drizzle_rep` columnwise; apply `rain` and transfer the sum. -/
lemma lab_exchange {f : Film} (hl : Display f l)
    (ha : t ∈ (hop b).active) (ht : t.col ∈ times) {u} (hu : u ∈ tight)
    (i : Ultra ca.Row) (w : (Track g .sign).X)
    (Z : Ultra ca.ColIx → Plume) (hz : ∀ j, Wick (Z j))
    (hw : ∀ j, Z j = printField (PktStream.trace t (cget w (seat j)))) :
    gust (cget (Wet.lab g .sign w) (uport r i)) u t =
      total (fun j => Λ • emit cues l i j t.col (Z j) u) := by
  let P n := Raw.unposed g n (t.seq n)
  obtain ⟨u₀, hu₀⟩ := VRep.exists_rep u
  obtain ⟨i₀, hi⟩ := exists_represents i
  have hw₀ : Represents t.seq t := t.mk_seq
  obtain ⟨f₀, hf⟩ := exists_represents w
  have rep := gust_represents (((Wet.Price.desc _ _).rep hf).cget
    (show Represents (fun n => port r (i₀ n)) (uport r i) from Ultra.represents_map _ hi)) hu₀ hw₀
  let q n := P n (port r (i₀ n))
  have hq : Positioned q l t.col (cues.rx i) := positioned ha ht (berth_mic hl i b) hi
  let p n (j : Idx .sign n) := P n (port s j)
  let coat (n) (j) := (f₀ n j).pkt (t.seq n)
  let e (n) : ca.ColIx n ≃ Idx .sign n := (toColumn n).symm
  have hp {j j₀} (hj : Represents j₀ j) :
    Positioned (fun n => p n (e n (j₀ n))) l t.col (cues.tx j) :=
    positioned ha ht (berth_sign hl j b) (represents_seat hj)
  let F n j := (drizzle (MemoryGeometry.Root.system n).flux (q n) (p n j) (u₀ n) (coat n j)).ofLp
  have k := represents_total (f₀ := fun n j => F n (e n j)) (fun j j₀ hj =>
    drizzle_rep hl.valid ht hu hq (hp hj) hu₀ (hz j) (f := fun n => coat n (e n (j₀ n))) (by
      rw [hw]
      exact fun hv => printField_represents
        (PktStream.trace_represents (hf.cget (represents_seat hj)) hw₀) hv))
  have gap : Ev n, ∀ j, Range (p n (e n j))
    ((q n).place (u₀ n)) (CapsuleExposure.radius (lands g) n) :=
    holds_all_dep.mpr fun _ => range_real hl.valid ht hu hq (hp (j := Ultra.mk _) rfl) hu₀ _
  have core : Ev n, ‖u₀ n‖ ≤ Raw.core n := by
    rw [show Raw.core = scalePower _ from funext fun _ => (npow_scale ..).symm]
    exact (hu₀.eventually_lt (lt_of_le_of_lt hu (wickRadius_mono (by norm_num)))).mono
      (fun _ => le_of_lt)
  apply Represents.eq_of_eq rep k
  filter_upwards [active_seq ha, core, gap, Wet.SnapLaw.good] with n hn hc hg hs
  have w := hs g .sign
  rw [w.lab_formula s _ hn, w.shade_one hc, one_smul, (e n).sum_comp]
  have z := rain (MemoryGeometry.Root.system n).flux (q n) (p n) (u₀ n) (coat n)
    ((e n).surjective.forall.mpr hg)
  exact (congrArg WithLp.ofLp z).trans (WithLp.ofLp_sum ..)

/-- Base and variation together, scaling by the dual number `(1, clock)`
to recover the full aperture forcing, including the clock term. -/
lemma dual_exchange {f : Film} (hl : Display f l)
    (ha : t ∈ (hop b).active) (ht : t.col ∈ times) {u} (hu : u ∈ tight)
    (i : Ultra ca.Row) {d : Cast ca} (hd : d.OK)
    (v w : (Track g .sign).X)
    (hz : ∀ j, publish (d := lands g) (PktStream.trace t (cget v (seat j)),
        PktStream.trace t (cget w (seat j))) = (d.tx j).wave t.col) :
    dscale (1, l.clock t.col)
      (gust (cget (Wet.lab g .sign v) (uport r i)) u t,
       gust (cget (Wet.lab g .sign w) (uport r i)) u t)
      = d.wind cues l i t.col u := by
  let X j := d.puff cues l i j t.col u
  have h : NearlyInternal X := (hd.cloud caps hl.valid i).ni.comp (f := fun j => ((j, t.col), u))
    ((NearlyInternalOn.id.prod (.const t.col)).prod (.const u))
    (fun _ hj => ⟨⟨hj, ht⟩, tight_subset_buffer hu⟩)
  have total_map (L : Dot AsymptoticVector3 →ₗ[𝓡] AsymptoticVector3) :
      total (fun j => L (X j)) = L (total X) :=
    isum_linear (h.after (key_ni _)) _
  have lit j : Lit ((d.tx j).wave t.col) := (hd.ferry j).lit (times_flight ht)
  rw [lab_exchange hl ha ht hu i v _ (fun j => (lit j).stem) (fun j => congrArg stem (hz j).symm),
      lab_exchange hl ha ht hu i w _ (fun j => (lit j).tip) (fun j => congrArg tip (hz j).symm)]
  have a : total (fun j => Λ • emit cues l i j t.col (stem ((d.tx j).wave t.col)) u)
      = Λ • (total X).1 := total_map (Λ • LinearMap.fst 𝓡 AsymptoticVector3 AsymptoticVector3)
  have k : total (fun j => Λ • emit cues l i j t.col (tip ((d.tx j).wave t.col)) u)
      = Λ • ((total X).2 - l.clock t.col • (total X).1) := by
    refine Eq.trans ?_ (total_map (Λ •
      (LinearMap.snd 𝓡 AsymptoticVector3 AsymptoticVector3 -
        l.clock t.col • LinearMap.fst 𝓡 AsymptoticVector3 AsymptoticVector3)))
    congr 1
    funext j
    change _ = Λ • (_ + l.clock t.col • (X j).1 - l.clock t.col • (X j).1)
    rw [add_sub_cancel_right]
  rw [a, k]
  change ((1 : 𝓡) • _, (1 : 𝓡) • _ + _) = _
  rw [one_smul, one_smul, smul_sub, smul_comm Λ, sub_add_cancel]
  rfl

open ClampProbe

/-- Unscaled near mic emissions, for comparison via visible regularity. -/
def sprite (f : Film) : (b : Bool) → Dot (CascadeTransport.Near (route (hop b))).X
  | false => f.splash1.l.l.l
  | true => f.splash2.l.l.l

def blast (x : Dot (Col ParabolicEvolution.Lane))
    (u : AsymptoticVector3) (t : Hyper ℝ) : Dot AsymptoticVector3 :=
  (gust x.1 u t, gust x.2 u t)

def sprayAt (x : Dot (CascadeTransport.Near (route g)).X) (i : Ultra (Idx .mic))
    (u : AsymptoticVector3) (t : Hyper ℝ) : Dot AsymptoticVector3 :=
  blast (dget x (uport r i)) u t

wvariable SignedPlay Running SignedShots SignChoice Adapter GimbalLaw Legacy

abbrev chosenFrame (a : Shot space) := signedFrame chosenSign a

def signedWind (a : Shot space) (l : Lease) := (sample chosenSign a).wind cues l

/-- Thus on the chosen sign frame we read exactly the aperture forcing,
via the two unscaled near lanes. -/
lemma signed_exchange {a : Shot space} (hl : Display (plusRef.frame a) l)
    (ha : t ∈ (hop b).active) (ht : t.col ∈ times) {u} (hu : u ∈ tight) (i) :
    dscale (1, l.clock t.col) (sprayAt (b := b) (sprite (chosenFrame a) b) i u t) =
      signedWind a l i t.col u := by
  let f := chosenFrame a
  let x := ⦗winds (tx f) b, cargo (tx f) b⦘
  have h := signed_valid chosenSign a
  let y := (track g .sign).run x
  have e : sprite f b = (Wet.lab g .sign y.val, Wet.lab g .sign y.vel) := by
    unfold y x
    cases b
    · unfold sprite
      rw [← h.splash1.run, GimbalLaw.one]; rfl
    · unfold sprite
      rw [tx_pass h, ← h.splash2.run, GimbalLaw.two]; rfl
  rw [e]
  exact dual_exchange hl ha ht hu i (sample_ok chosenSign a) y.1 y.2 (fun j =>
    ((SignedPlay.transmit chosenSign a).wave (seat j) b (Ico_subset_Icc_self ha)).2)

end StableCascade.Deletion

end

end OAI.MathematicalPhysics.NavierStokes
