module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Stability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRGeometryGeodProofAction

/-!
# Sensitivity of geodesic shooting

Here we control the genuine linearized phase field in the local units,
using the paired estimates prepared in `Stability`. Gronwall gives us
uniform bounds on first derivatives of shooting; then applied again,
an estimate on the discrepancy of these derivatives between two problems.
Both bounds use an allowance (an envelope for scaled curvatures, controlled
in L¹). This proves the sensitivity API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Set Filter ZoomCalc DSL
open ZoomCalc.Cart (size)
open scoped Matrix

attribute [local irreducible] HasDifZ HolAt High Low

variable [Zoom]

variable {w : Scale}

/-! ## First-order formula in local units -/

namespace Regular

variable [ArcTheory]

theorem scaledDif {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (hw : w.Positive) {f : K4 → A} {x} (hf : HolAt f x) (v : Phase K) :
    difZ f x v.1 =
      ∑ i, (w.un v).1 i • (w.x • difZ f x (Pi.single i 1)) := by
  rw [dif_eq_sum hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Scale.un]
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, mul_comm _ (v.1 i), mul_assoc,
    inv_mul_cancel₀ hw.hx.ne', mul_one]

variable [GenericTheory] {g : Background K} {z} (h : Regular g z) (hw : w.Positive)
include h hw

theorem velDif (v : Phase K) (s : K) :
    w.p⁻¹ • difZ (vel g) z v = (spot w g s z).dv (w.un v) := by
  rw [Spot.dv, spot_v, Matrix.mulVec_smul]
  change _ = -((g z.1)⁻¹ *ᵥ (w.p⁻¹ • v.2 + w.p⁻¹ •
    ((∑ i, (w.un v).1 i • (w.x • difZ g z.1 (Pi.single i 1))) *ᵥ vel g z)))
  rw [← scaledDif hw h.hol, ← smul_add, Matrix.mulVec_smul,
    show v.2 + difZ g z.1 v.1 *ᵥ vel g z = -(g z.1 *ᵥ difZ (vel g) z v) from by
      rw [← add_eq_zero_iff_eq_neg, add_assoc, h.dvel_relation, add_neg_cancel],
    Matrix.mulVec_neg, vm_inv h.det, smul_neg, neg_neg]

theorem rhsDif (s : K) (v : Phase K) (u : K) :
    w.un (u • ham g z + s • difZ (ham g) z v) =
      (spot w g s z).dRhs (hessG w g z.1) (w.un v) (w.time u) := by
  have id := HasDifZ.id (x := (z,s)) (v := (v,u))
  refine (((id.snd.smul (id.fst.comp h.hol_ham)).linear w.unL).difZ).symm.trans ?_
  simp only [Scale.unL_apply, ← spot_rhs hw]
  apply HasDifZ.difZ
  have hv : HasDifZ (fun p => (spot w g p.2 p.1).v) (z,s) (v,u)
      ((spot w g s z).dv (w.un v)) := by
    simp only [spot_v, ← h.velDif hw]
    exact (id.fst.comp h.hol_vel).const_smul _
  refine (id.snd.const_smul (w.p / w.x)).smul (hv.pair (hasDifZ_pi_iff.mpr fun i => ?_))
  have hg : HolAt (gradG w g) z.1 :=
    holAt_pi_iff.mpr fun i => (HolAt.const _).smul (h.hol.holAt_difZ_const _)
  have hD := id.fst.fst.comp hg
  change HasDifZ _ _ _ (difZ (gradG w g) z.1 v.1) at hD
  rw [scaledDif hw hg] at hD
  refine ((hv.dotZ ((hD.apply i).mulVecZ hv)).neg.divConstGeo 2).congr_value ?_
  simp only [bil, hessG, spot, dotProduct_add]
  ring

theorem rhsField (s : K) :
    HolAt (fun y => w.un (s • ham g y)) z ∧
    ∀ v, difZ (fun y => w.un (s • ham g y)) z (w.re v) =
      (spot w g s z).dRhs (hessG w g z.1) v 0 := by
  refine ⟨((HolAt.const s).smul h.hol_ham).linear w.unL, fun v => ?_⟩
  refine (((HasDifZ.const s).smul (h.hol_ham.hasDifZ (w.re v))).linear w.unL).difZ.trans ?_
  rw [Scale.unL_apply, h.rhsDif hw, hw.un_re, Scale.time, mul_zero]

end Regular

/-! ## Gronwall and first-variation estimates -/

namespace Sense
open ZoomCalc.Cart hiding uIcc

variable {B : ℝ} {L : K → K} {t D : K}

def cost (B : ℝ) : ℝ := (max 8 B)^39

omit [Zoom] in
theorem cost_one : 1 ≤ cost B :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 8).trans (le_max_left _ _))

def loss (B : ℝ) : ℝ := max 1 (Real.exp (cost B * B) * 2)

omit [Zoom] in
theorem loss_one : 1 ≤ loss B := le_max_left _ _

variable [GenericTheory] [SolveTheory] [IntegrationTheory]

theorem grow (h : Allowance B L)
    {y f : K → Phase K} (hy : LiftsOn y (Icc 0 1)) (hf : LiftsOn f (Icc 0 1))
    (he : ∀ u ∈ Icc (0 : K) 1, y u - y 0 = ∫ᶻ t in (0 : K)..u, f t)
    (hi : size (y 0) ≤ D)
    (hb : ∀ u ∈ Icc (0 : K) 1, size (f u) ≤ K.real (cost B) * L u * (D + size (y u)))
    (ht : t ∈ Icc (0 : K) 1) :
    D + size (y t) ≤ K.real (loss B) * D := by
  have d := (size_nonneg _).trans hi
  have m := h.scale (zero_le_one.trans (cost_one (B := B)))
  have fy := (LiftsOn.const D).add (lifts_size.comp hy (mapsTo_univ ..))
  have e := (ExpOK.real _).of_le (m.slice (segment ht))
  refine (gronwallZ (M := 2 * D) (fy.mono (segment ht))
    (fun _ _ => add_nonneg d (size_nonneg _))
    (m.lifts.mono (segment ht)) (fun _ hx => m.nonneg _ (segment ht hx)) e ?_).trans ?_
  swap
  · rw [mul_comm, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ d
    apply le_trans (mul_le_mul_of_nonneg_right (m.growth (segment ht)) (by norm_num))
    simpa only [map_mul, map_ofNat] using K.real_strictMono.monotone
      (show Real.exp (cost B * B) * 2 ≤ loss B from le_max_right _ _)
  intro u hu0
  have hu := segment ht hu0
  refine (add_le_add (le_refl _) (size_le_plus (y u) (y 0))).trans ?_
  rw [← add_assoc, size_sub_comm, he u hu]
  refine add_le_add (by rw [two_mul]; exact add_le_add le_rfl hi)
    (le_trans ?_ (le_abs_self _))
  have hm : 0 ≤ (boxZ 0 u).mass := by rw [boxZ_mass_k, sub_zero]; exact hu.1
  have := pos_of_mass_nonneg hm
  have hh := hf.mono (segment' hu)
  refine (size_integralZ_le_integralZ_size hh.integrableZ).trans ?_
  exact integralZ_mono_finite hm (lifts_size.comp hh (mapsTo_univ ..))
    ((m.lifts.mul fy).mono (segment' hu)) (fun _ hx => hb _ (segment' hu hx))

-- Internal lemmas below take all local contracts

set_option linter.unusedSectionVars false

variable [TravelAPI] [ArcTheory] [StabilityAPI]

structure Trip (B : ℝ) (w : Scale) (L : K → K) (D : K) where
  g : Background K
  a : Data
  v : Data
  h : Budget w (K.real B) L g a
  hv : w.norm v ≤ D

theorem eight : (8 : K) ≤ K.real (max 8 B) :=
  (map_ofNat K.real 8).symm.trans_le (K.real_strictMono.monotone (le_max_left _ _))

namespace Trip
variable (j : Trip B w L D)

def z := track j.g j.a.1 j.a.2
def J (t) := spot w j.g j.a.2 (j.z t)
def H (t) := hessG w j.g (j.z t).1
def σ := w.time j.v.2
def y (t) := w.un (variation j.g j.a.1 j.a.2 j.v t)
def F (t) (u) := (j.J t).dRhs (j.H t) u j.σ
def V (t) := (j.J t).dv (j.y t)

include j

theorem pos : w.Positive :=
  let ⟨_,s⟩ := j.h.safe
  let ⟨_,_,_,t,_⟩ := s.tank
  t.positive

theorem d : 0 ≤ D := (size_nonneg _).trans ((max_le_iff.mp j.hv).1)

theorem y0 : j.y 0 = w.un j.v.1 := by
  rw [y, variation_zero j.h.safe.choose_spec]

theorem init : size (j.y 0) ≤ D := by rw [j.y0]; exact (max_le_iff.mp j.hv).1

theorem clock : |j.σ| ≤ D := (max_le_iff.mp j.hv).2

theorem solves : SolvesZ j.F j.y (Icc 0 1) :=
  let ⟨_,s⟩ := j.h.safe
  solves_linear (variation_solves s j.v) w.unL fun _ ht =>
    ((regularTrack s ht).rhsDif j.pos ..).symm

theorem end_y : w.un (tangent j.g j.a j.v) = j.y 1 := by rw [y, variation_one]

theorem end_v : w.p⁻¹ • tangentVel j.g j.a j.v = j.V 1 := by
  obtain ⟨_,s⟩ := j.h.safe
  have R := regularEnd s
  rw [V, J, z, track_one, ← j.end_y, ← R.velDif j.pos]
  exact congrArg _ (((s.ode.1.hasDifZ _).comp R.hol_vel).difZ)

theorem allowance : Allowance B L :=
  ⟨j.h.lifts_major, fun _ ht => zero_le_one.trans (j.h.major ht), j.h.budget⟩

theorem fits (ht : t ∈ Icc (0 : K) 1) : Spot.Fits (K.real (max 8 B)) (j.J t) :=
  let b := j.h.bounds ht
  let h := K.real_strictMono.monotone (le_max_right 8 B)
  ⟨j.h.time.trans h, ((size_inv_smul_le j.pos.hp).mpr (j.h.momentum ht)).trans h,
    b.det_ne, b.inv.trans h, b.grad.trans h⟩

theorem hess (ht : t ∈ Icc (0 : K) 1) : size (j.H t) ≤ L t := (j.h.bounds ht).hess

theorem single (ht : t ∈ Icc (0 : K) 1) :
    size (j.V t) ≤ K.real (cost B) * (D + size (j.y t)) ∧
    size (j.F t (j.y t)) ≤ K.real (cost B) * L t * (D + size (j.y t)) := by
  have sy : size (j.y t) ≤ D + size (j.y t) := le_add_of_nonneg_left j.d
  have cl := j.clock.trans (le_add_of_nonneg_right (size_nonneg (j.y t)))
  have h := ((j.fits ht).similar_self eight (j.h.major ht)).variation (j.hess ht)
    (j.hess ht) (by simp [size_zero]) sy sy cl cl (by simp)
  rw [cost, map_pow]
  exact ⟨h.1, h.2.1⟩

theorem y_plus (ht : t ∈ Icc (0 : K) 1) :
    D + size (j.y t) ≤ K.real (loss B) * D :=
  grow j.allowance j.solves.lifts j.solves.lifts_rhs
    (fun _ hu => j.solves.sub (segment hu)) j.init (fun _ hu => (j.single hu).2) ht

theorem y_bound (ht : t ∈ Icc (0 : K) 1) : size (j.y t) ≤ K.real (loss B) * D :=
  (le_add_of_nonneg_left j.d).trans (j.y_plus ht)

theorem growD : D ≤ K.real (loss B) * D :=
  le_mul_of_one_le_left j.d (one_real loss_one)

end Trip

variable {j k : Trip B w L D} {ε : K}

structure Pairing (j k : Trip B w L D) (ε : K) : Prop where
  dt : |w.time (j.a.2 - k.a.2)| ≤ ε
  tether (t : K) : t ∈ Icc (0 : K) 1 → Tether w (L t) j.g (j.z t) k.g (k.z t) ε
  dv : w.norm (j.v - k.v) ≤ ε * D

namespace Pairing
variable (p : Pairing j k ε)
include p

theorem nonneg : 0 ≤ ε := (abs_nonneg _).trans p.dt

theorem similar (ht : t ∈ Icc (0 : K) 1) :
    Spot.Similar (K.real (max 8 B)) ε (L t) (j.J t) (k.J t) := by
  have h := p.tether t ht
  have hb : (1 : K) ≤ K.real (max 8 B) := (by norm_num : (1 : K) ≤ 8).trans eight
  have e := le_mul_of_one_le_left p.nonneg hb
  have dt := p.dt
  rw [w.time_sub] at dt
  exact ⟨eight, p.nonneg, j.h.major ht, j.fits ht, k.fits ht, dt.trans e,
    (by simpa only [Trip.J, spot, smul_sub] using
      ((size_inv_smul_le j.pos.hp).mpr h.momentum).trans e),
    h.metric.trans e, h.grad.trans (le_mul_of_one_le_left
      (mul_nonneg p.nonneg (j.allowance.nonneg t ht)) hb)⟩

theorem growD : ε * D ≤ ε * (K.real (loss B) * D) :=
  mul_le_mul_of_nonneg_left j.growD p.nonneg

theorem both (ht : t ∈ Icc (0 : K) 1) :
    let b := K.real (cost B) * L t * (ε * (K.real (loss B) * D) + size (j.y t - k.y t))
    size (j.V t - k.V t) ≤ b ∧
    size (j.F t (j.y t) - k.F t (k.y t)) ≤ b := by
  rw [cost, map_pow]
  have ds := ((max_le_iff.mp p.dv).2).trans p.growD
  rw [Prod.snd_sub, w.time_sub] at ds
  exact ((p.similar ht).variation (j.hess ht) (k.hess ht) (p.tether t ht).hess
    (j.y_bound ht) (k.y_bound ht) (j.clock.trans j.growD) (k.clock.trans k.growD) ds).2.2

theorem y_plus (ht : t ∈ Icc (0 : K) 1) :
    ε * (K.real (loss B) * D) + size (j.y t - k.y t) ≤
      K.real (loss B) * (ε * (K.real (loss B) * D)) := by
  refine grow j.allowance (y := fun t => j.y t - k.y t)
    (j.solves.lifts.sub k.solves.lifts)
    (j.solves.lifts_rhs.sub k.solves.lifts_rhs) ?_ ?_ (fun _ hu => (p.both hu).2) ht
  · intro u hu
    rw [integralZ_sub, ← j.solves.sub (segment hu), ← k.solves.sub (segment hu)]
    abel
  · rw [j.y0, k.y0, ← w.un_sub]
    exact (max_le_iff.mp p.dv).1.trans p.growD

end Pairing

def total (B : ℝ) := cost B * loss B * loss B

theorem Trip.results (j : Trip B w L D) :
    size (w.un (tangent j.g j.a j.v)) ≤ K.real (total B) * D ∧
    size (tangentVel j.g j.a j.v) ≤ K.real (total B) * D * w.p := by
  have hc := one_real (cost_one (B := B))
  have hl := one_real (loss_one (B := B))
  have ht := right_mem_Icc.mpr (zero_le_one' K)
  have h := zero_le_one.trans hc
  have hd := j.d.trans j.growD
  rw [j.end_y, ← size_inv_smul_le j.pos.hp, j.end_v, total, map_mul, map_mul,
    mul_assoc, mul_assoc]
  constructor
  · exact (j.y_bound ht).trans (by
      calc
        _ ≤ _ := le_mul_of_one_le_left hd hl
        _ ≤ _ := le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hl) hd) hc)
  · exact (j.single ht).1.trans (mul_le_mul_of_nonneg_left
      ((j.y_plus ht).trans (le_mul_of_one_le_left hd hl)) h)

theorem Pairing.results (p : Pairing j k ε) :
    size (w.un (tangent j.g j.a j.v - tangent k.g k.a k.v)) ≤ K.real (total B) * ε * D ∧
    size (tangentVel j.g j.a j.v - tangentVel k.g k.a k.v) ≤
      K.real (total B) * ε * D * L 1 * w.p := by
  have hc := one_real (cost_one (B := B))
  have ht := right_mem_Icc.mpr (zero_le_one' K)
  rw [w.un_sub, j.end_y, k.end_y, ← size_inv_smul_le j.pos.hp, smul_sub, j.end_v, k.end_v,
    total, map_mul, map_mul]
  constructor
  · have h := (le_add_of_nonneg_left (mul_nonneg p.nonneg (j.d.trans j.growD))).trans (p.y_plus ht)
    exact h.trans ((le_mul_of_one_le_left ((size_nonneg _).trans h) hc).trans_eq (by ac_rfl))
  · exact (p.both ht).1.trans ((mul_le_mul_of_nonneg_left (p.y_plus ht)
      (mul_nonneg (zero_le_one.trans hc) (j.allowance.nonneg 1 ht))).trans_eq (by ac_rfl))

omit [Zoom] in
theorem sensitivityAPI : SensitivityAPI where
  sensitivity B := by
    refine ⟨total B, one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le cost_one loss_one) loss_one, ?_, ?_⟩
    · intro _ w L g a h v
      have hh := Trip.results ⟨g,a,v,h,le_refl _⟩
      exact hh
    · intro _ w L g g' a a' ε h h' dt tether D v v' hv hv' dv
      have hh := Pairing.results (show Pairing ⟨g,a,v,h,hv⟩ ⟨g',a',v',h',hv'⟩ ε
        from ⟨dt,tether,dv⟩)
      exact hh

end Sense

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Proof
