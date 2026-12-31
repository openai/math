module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deletion.Press
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.SpatialJetAndRateCalculus

/-!
# Tracking by frame-freezing

Aperture increments for the positive sample. We freeze the cell
frame and the velocity evaluation point; the possibly kinked booking
velocities are integrated exactly, and no time continuity estimate
on instantaneous velocity is needed. We also integrate diffusion
to first order.

Paper IV, §§CA.3–5.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.Deletion
open Analysis.AsymptoticField StableCascade ChronologicalExpansion RegularStages CascadeTransport
open CapsuleExposure SensingAperture Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise
open PacketTravel TwoRegionControl

/-!
## Registering through the aperture

A mic or sign rider indeed travels with the frame of its marker.
We also check exact time-integral identities (FTC) for the booked
points.
-/

section
variable {g : Leg} {k : Crew}

/-- Real pod evaluation and velocity. -/
def bay (p : Pod) (t : ℝ) (u) := p.center t + p.arm t u
def baySpeed (p : Pod) (t : ℝ) (u) := p.velocity t + p.speed t u

private lemma bay_history {p : Pod} (hp : p.Runs) (u) :
    ∃ f : Cad (Fin 3 → ℝ),
      (∀ v, f v = if v ∈ Ico g.start g.stop then (baySpeed p v u).ofLp else 0) ∧
      ∀ s ∈ Icc g.start g.stop, ∀ t ∈ Icc g.start g.stop,
        Cad.ii s t f = (bay p t u).ofLp - (bay p s u).ofLp := by
  let L : R3 →L[ℝ] (Fin 3 → ℝ) := (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
  have hc : IsCad (fun t => L (baySpeed p t u)) :=
    (hp.velocity_cad.prod hp.speed_cad).map
      (show Continuous (fun z => L (z.1 + z.2 u)) by fun_prop)
  refine ⟨Cad.segment g.start g.stop ⟨_, hc⟩, fun _ => Cad.segment_apply .., fun s hs t ht => ?_⟩
  rw [Cad.ii_apply]
  have b : Continuous (fun t => bay p t u) :=
    hp.center_cont.add (hp.arm_cont.clm_apply continuous_const)
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (L.continuous.comp b).continuousOn (fun v hv => ?_) (Cad.intervalIntegrable ..)
  erw [Cad.segment_apply, ite_eq_left (Ioo_subset_Ico_self (uIoo_subset_Ioo hs ht hv))]
  apply L.hasFDerivAt.comp_hasDerivWithinAt
  apply HasDerivWithinAt.mono _ Ioi_subset_Ici_self
  apply (hp.center_deriv v).add
  simpa using (hp.arm_deriv v).clm_apply (hasDerivWithinAt_const _ _ u)

variable [Scale]

lemma image_full (g : Leg) : Hyper.col '' g.full = ChronologicalExpansion.leg g := by
  have h := (Hyper.moderate_std g.start).image_col_uIcc (Hyper.moderate_std g.stop)
  rw [uIcc_of_le (watch_le _), Hyper.col_std, Hyper.col_std, uIcc_of_le (leg_le _)] at h
  exact h

variable [Params]

/-- CO to world, and inverse. -/
def globalMat := rSide • axesᵀ
def localMat := (rSide)⁻¹ • axes

lemma local_global : localMat * globalMat = 1 := by
  rw [localMat, globalMat, smul_mul_assoc, mul_smul_comm,
    inv_smul_smul₀ (cpowN_pos _).ne', axes_ortho']

lemma ofSide_out (x) : ofSide (out x) = globalMat *ᵥ x := by
  rw [ofSide_loc, loc_out, globalMat, Matrix.smul_mulVec]

section
wvariable PacketTravel.Direct Reservation MemoryGeometry.Roster

def lodgings (r : rides g k) (i) (j : Idx k i) :=
  (Atlas.late g).pod i (port r j)

section
variable (r : rides g k) (j : Ultra (Idx k))
local notation "h" => house (route g) k
local notation "e" => Atlas.entry (Atlas.late g) h

/-- Booked frame. -/
def mount (t) := (e).arm h t (site r j)

/-- Position at reference displacement `u`, and velocity. -/
def venue (t) (u) := (e).pos t (site r j) + mount r j t *ᵥ u
def pace (t) (u) := (e).vel t (site r j) + (e).speed h t (site r j) *ᵥ u

wvariable DirectOk Secure Census MemoryGeometry.Roster.Sound
variable {t₀ : RepresentativeSequence ℝ} {t : Hyper ℝ} {j j₀}
  (hj : Represents j₀ (j : Ultra (Idx k))) (ht : Represents t₀ t)
include hj ht

lemma mount_represents (hf : t ∈ g.full) :
    MRep (fun i => (lodgings r i (j₀ i)).arm (t₀ i)) (mount r j t) := by
  simp only [lodgings, Atlas.pod_port]
  exact (Atlas.late_ok g _ (opens g k)).represents_arm ht hf (site_represents _ hj) (site_abroad _ _)

variable {u₀ u} (hu : VRep u₀ (u : AsymptoticVector3))
include hu

lemma venue_represents (hf : t ∈ g.full) :
    VRep (fun i => bay (lodgings r i (j₀ i)) (t₀ i) (u₀ i)) (venue r j t u) := by
  have ok := Atlas.late_ok g _ (opens g k)
  refine VRep.add ?_ ((mount_represents r hj ht hf).apply hu)
  simp only [lodgings, Atlas.pod_port]
  exact ok.represents_center ht hf (site_represents _ hj) (site_abroad _ _)

lemma pace_represents (hf : t ∈ g.active) :
    VRep (fun i => baySpeed (lodgings r i (j₀ i)) (t₀ i) (u₀ i)) (pace r j t u) := by
  have ok := Atlas.late_ok g _ (opens g k)
  simp only [lodgings, Atlas.pod_port]
  exact VRep.add (ok.represents_velocity ht hf (site_represents _ hj) (site_abroad _ _))
    ((ok.represents_speed ht hf (site_represents _ hj) (site_abroad _ _)).apply hu)
end

section
wvariable DirectOk Secure Census MemoryGeometry.Roster.Sound

/-- FTC identity over the booked interval. -/
lemma pace_history (r : rides g k) (j) (u) :
    ∃ f : MCad AsymptoticVector3, (∀ v ∈ g.active, f v = pace r j v u) ∧
      ∀ s ∈ g.full, ∀ t ∈ g.full,
        MCad.ii s.col t.col f = venue r j t u - venue r j s u := by
  let u₀ i := WithLp.toLp 2 (reprSeq u i)
  have hu : VRep u₀ u := represents_reprSeq _
  let j₀ := reprSeq j
  have hj : Represents j₀ j := represents_reprSeq _
  have ho i : (lodgings r i (j₀ i)).Runs := by
    rw [lodgings, Atlas.pod_port]
    exact (Atlas.late_ok g _ (opens g k)).carries ..
  choose f hf hh using fun i => bay_history (g := g) (ho i) (u₀ i)
  let p (v : Hyper ℝ) := if v ∈ g.active then pace r j v u else 0
  have rep (v) : Represents (fun i => f i (v i)) (p (Hyper.mk v)) := by
    have m : Hyper.mk v ∈ g.active ↔ (Ev i, v i ∈ Ico g.start g.stop) := by
      unfold Leg.active; transfer i; rfl
    unfold p
    split
    · rename_i hv
      apply Represents.congr (pace_represents r hj (show Represents v (Hyper.mk v) from rfl) hu hv)
      filter_upwards [m.mp hv] with i hv
      rw [hf i, ite_eq_left hv]
    · rename_i hv
      apply Represents.zero.congr
      filter_upwards [holds_not.mpr (m.not.mp hv)] with i hv
      rw [hf i, ite_eq_right hv]
  refine ⟨MCad.lift f, fun v hv => (MCad.lift_apply p rep v).trans (ite_eq_left hv), ?_⟩
  intro s hs t ht
  have k : Represents f (MCad.lift f : MCad AsymptoticVector3) :=
    MCad.represents_lift (MCad.poly_iff.mpr fun v => (rep v).poly)
  apply (MCad.represents_ii (Leg.full_mod hs).rep (Leg.full_mod ht).rep k).eq_of_eq
    (Represents.sub (venue_represents r hj (show Represents t.seq t from t.mk_seq) hu ht)
      (venue_represents r hj (show Represents s.seq s from s.mk_seq) hu hs))
  have m (v) (hv : v ∈ g.full) : Ev i, v.seq i ∈ Icc g.start g.stop := by
    unfold Leg.full at hv; transfer i [hv]; exact hv
  filter_upwards [m s hs, m t ht] with i hs ht
  exact hh i _ hs _ ht

end

/-! ## Aligning -/

wvariable Width.Poly Width.Sized FarApart
variable {l : Lease}

/-- The rider's frame and point match the aperture marker. -/
structure Berth (l : Lease) (z : AsymptoticVector3) (r : rides g k) (j : Ultra (Idx k)) : Prop where
  domain : z ∈ a.domain
  mount_eq {t} : t ∈ g.full → t.col ∈ times →
    mount r j t = globalMat * cues.frame l z t.col
  venue_eq {t} : t ∈ g.full → t.col ∈ times → ∀ u,
    venue r j t u = globalMat *ᵥ cues.point l z t.col u

wvariable Exhibitor
variable {f : Film} (hl : Display f l)
include hl

private lemma to_berth (hg : g = .sail ∨ g = .issue) {z} (hz : z ∈ a.domain)
    (r : rides g k) (j)
    (h : Layout.Aligned cues z k.side (site r j)) :
    Berth l z r j := by
  let e := (Atlas.late g).entry (house (route g) k)
  have eq (t) (ht : t ∈ g.full) (hc : t.col ∈ times) :
      e.pos t (site r j) = globalMat *ᵥ l.X t.col z ∧
      mount r j t = globalMat * cues.frame l z t.col := by
    have a := h.agree hl.valid hl.chart Exhibitor.aligned hg ht hc
    rw [globalMat, Matrix.smul_mulVec, smul_mul_assoc]
    rcases hg with rfl | rfl <;> exact a
  refine ⟨hz, fun ht hc => (eq _ ht hc).2, ?_⟩
  intro t ht hc u
  rw [venue, (eq t ht hc).1, (eq t ht hc).2, Cues.point_eq,
    Matrix.mulVec_add, Matrix.mulVec_mulVec]

wvariable Layout.Sound MemoryGeometry.Roster.Sound Census

lemma berth_mic (i b) :
    Berth l (cues.rx i) (rides_hop mic_side b) i := by
  apply to_berth hl (by cases b; exact .inl rfl; exact .inr rfl) (caps.domain_rx i)
  apply Layout.Sound.mic
  cases b <;> exact site_represents _ (represents_reprSeq i)

lemma berth_sign (j b) :
    Berth l (cues.tx j) (rides_hop sign_side b) (seat j) := by
  apply to_berth hl (by cases b; exact .inl rfl; exact .inr rfl) (caps.domain_tx j)
  apply Layout.Sound.sign
  cases b <;> exact site_represents _ (represents_seat (represents_reprSeq j))
end

open ClampProbe

wvariable Docking PaletteLaw SignedShots

/-- Level condition for any sign, with variation read from the positive display clock. -/
lemma signed_level (s) {a : Shot space} {l} (hl : Display (plusRef.frame a) l)
    {t : Hyper ℝ} (ht : t.col ∈ times) {b} (ha : t ∈ (hop b).active) :
    SightingLevel (sky (signedFrame s a) b) t (l.clock t.col) := by
  have hc : t ∈ Hyper.colRange times := ⟨Leg.active_mod ha, ht⟩
  obtain ⟨_, h, _⟩ := hl.ticket
  rw [sky_agrees (signed_agrees s (flat true) a), hl.clock hc]
  cases b
  · exact (h.sail ha ht).1
  · exact (h.issue ha ht).1

end

/-! ## Constants and preliminaries for ignition -/

wvariable Width

/-- Diffusion in aperture units. -/
def gamma := cpowN (-2 * Expo.visc) * (rSide)⁻¹ ^ 2

omit [Width] in
lemma gamma_bound [FarApart] : ‖gamma‖ ≤ SensingAperture.V (-1.999) := by
  unfold gamma
  trop []

section
omit [Params] [Width]

/-- Integrate a bound with constant multipliers. -/
private lemma pace_ii (A B C : AsymptoticMatrix3) (g u v : MCad AsymptoticVector3) {s t : Hyper ℝ}
    (hs : s.Moderate) (ht : t.Moderate) {M : ℝ}
    (h : ∀ r ∈ uIoo s t, ‖A *ᵥ g r - (B *ᵥ u r - C *ᵥ v r)‖ ≤ M) :
    ‖A *ᵥ MCad.ii s.col t.col g -
      (B *ᵥ MCad.ii s.col t.col u - C *ᵥ MCad.ii s.col t.col v)‖ ≤
      ‖t.col - s.col‖ * M := by
  have k (D : AsymptoticMatrix3) : ILinear (fun x => D *ᵥ x) :=
    ILinear.clm D.mulVecLin.toContinuousLinearMap
  obtain ⟨a, ha, hi⟩ := MCad.exists_map_ii (k A) g
  obtain ⟨b, hb, hj⟩ := MCad.exists_map_ii (k B) u
  obtain ⟨c, hc, hk⟩ := MCad.exists_map_ii (k C) v
  rw [← hi, ← hj, ← hk, ← map_sub, ← map_sub]
  exact MCad.norm_ii_le_of_hyper hs ht fun r hr => by
    rw [MCad.sub_apply, MCad.sub_apply, ha, hb, hc]
    exact h r hr
end

section
omit [Width]

lemma mount_inv (F : AsymptoticMatrix3) :
    (globalMat * F)⁻¹ = F⁻¹ * localMat := by
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv local_global]

lemma frame_calc (F : AsymptoticMatrix3) (v : AsymptoticVector3) (hf : IsUnit F.det) :
    F *ᵥ (globalMat * F)⁻¹ *ᵥ v = localMat *ᵥ v := by
  rw [mount_inv, ← Matrix.mulVec_mulVec, mulVec_inv _ hf]

lemma rotate_side (v : AsymptoticVector3) :
    localMat *ᵥ (rSide • v) = axes *ᵥ v := by
  rw [localMat, Matrix.smul_mulVec, Matrix.mulVec_smul,
    inv_smul_smul₀ (cpowN_pos _).ne']

private lemma noise_calc (F : AsymptoticMatrix3) :
    let A := (globalMat * F)⁻¹
    cpowN (-2 * Expo.visc) • (A * Aᵀ) = gamma • (F⁻¹ * F⁻¹ᵀ) := by
  dsimp only
  rw [mount_inv, Matrix.transpose_mul, mul_assoc, ← mul_assoc localMat,
    localMat, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, axes_ortho',
    smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm,
    gamma, pow_two, mul_smul, mul_smul]
end

structure Aperture (g : Leg) (t : Hyper ℝ) : Prop where
  full : t ∈ g.full
  times : t.col ∈ SensingAperture.times

variable {g : Leg} {s t v : Hyper ℝ}

omit [Width] in
lemma Aperture.inside (hs : Aperture g s) (ht : Aperture g t) (hv : v ∈ uIoo s t) :
    v ∈ g.active ∧ v.col ∈ SensingAperture.times ∧ ‖v.col - s.col‖ ≤ ‖t.col - s.col‖ :=
  have hi := (Leg.full_mod hs.full).col_mem_uIcc (Leg.full_mod ht.full) (uIoo_subset_uIcc_self hv)
  ⟨Ioo_subset_Ico_self (uIoo_subset_Ioo hs.full ht.full hv), times_sub hs.times ht.times hi,
    norm_le_norm_of_abs_le_abs (abs_sub_left_of_mem_uIcc hi)⟩

omit [Width] in
private lemma lip_dial {U : SensingAperture.Dial} (h : U.Ok) (v : Hyper ℝ) {x y}
    (hx : x ∈ room) (hy : y ∈ room) :
    ‖U x v - U y v‖ ≤ old / wi 0.0085 * ‖x - y‖ := by
  have r : SensingAperture.Roomy room (wi 0.0085) := ⟨Real.exp_pos _, by
    simp only [room, mem_ofPred]; intros; trop⟩
  exact Skin.lip ⟨h.reg_eval v, h.jet_eval v⟩ r hx hy

wvariable Layout.Sound Activation.Screens Docking
variable {l : Lease} {f : Film} {z u : AsymptoticVector3}

lemma point_room (hl : Display f l) (hz : z ∈ SensingAperture.a.domain)
    {w} (hw : w ∈ times) (hu : u ∈ ChronologicalExpansion.buffer) :
    out (cues.point l z w u) ∈ room := by
  have k := hl.offsets hw z hz
  rw [← sub_add_cancel (out _) (out (l.X w z)), out_sub]
  change ‖_ + out _‖ ≤ _
  have k' : ‖out (l.X w z)‖ ≤ wi 0.0085 := k
  trop [k', caps.point_dist hl.valid hz hw hu, caps.upper, norm_axes.le]

section Freeze
variable (hl : Display f l) (hz : z ∈ SensingAperture.a.domain)
  (hu : u ∈ ChronologicalExpansion.buffer)
  (hs : Aperture g s) (ht : Aperture g t)
include hl hz hu hs ht

/-- Freezing a single drift component: undo the frame before integrating. -/
private lemma ice (d w : MCad AsymptoticVector3) {U : SensingAperture.Dial} (hU : U.Ok)
    (hd : ‖d‖ ≤ SensingAperture.V 1)
    (h : ∀ v ∈ g.active, v.col ∈ times →
      cues.frame l z v.col *ᵥ d v =
      axes *ᵥ U (out (cues.point l z v.col u)) v - localMat *ᵥ w v) :
    ‖cues.frame l z s.col *ᵥ MCad.ii s.col t.col d -
      (axes *ᵥ MCad.ii s.col t.col (U (out (cues.point l z s.col u))) -
        localMat *ᵥ MCad.ii s.col t.col w)‖ ≤ SensingAperture.V 10 * ‖t.col - s.col‖ ^ 2 := by
  rw [pow_two, mul_left_comm]
  apply pace_ii _ _ _ _ _ _ (Leg.full_mod hs.full) (Leg.full_mod ht.full)
  intro v hv
  obtain ⟨a, b, c⟩ := hs.inside ht hv
  have r := lip_dial hU v (point_room hl hz b hu) (point_room hl hz hs.times hu)
  rw [out_sub, norm_axesT_mulVec] at r
  rw [← sub_add_sub_cancel _ (cues.frame l z v.col *ᵥ d v),
    ← Matrix.sub_mulVec, h v a b, sub_sub_sub_cancel_right, ← Matrix.mulVec_sub,
    ← neg_sub (cues.frame l z v.col)]
  trop [r, c, norm_axes.le, caps.point_lip hl.valid hz hs.times b hu, caps.upper,
    caps.frame_lip hl.valid hz hs.times b, (d.norm_apply_le v).trans hd]

omit hu ht in
/-- Return from the frozen comparison to moving-frame increments.
The shared target is the integrated aperture velocity (less booking motion). -/
private lemma thaw (D target δ : AsymptoticVector3) (M : ℝ) (hM : 0 ≤ M)
    (h : ‖cues.frame l z s.col *ᵥ D - target‖ ≤ SensingAperture.V 10 * M)
    (e : ‖δ - (l.jac z s.col)⁻¹ *ᵥ target‖ ≤ Q 100 * M) :
    ‖D - cues.lin⁻¹ *ᵥ δ‖ ≤ SensingAperture.V 100 * M := by
  let F := cues.frame l z s.col
  have r : D - cues.lin⁻¹ *ᵥ δ =
      F⁻¹ *ᵥ (F *ᵥ D - target) -
      cues.lin⁻¹ *ᵥ (δ - (l.jac z s.col)⁻¹ *ᵥ target) := by
    rw [Matrix.mulVec_sub, inv_mulVec _ (caps.unit_frame hl.valid hz hs.times),
      Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    unfold F Cues.frame
    rw [Matrix.mul_inv_rev, sub_sub_sub_cancel_right]
  rw [r]
  unfold F
  trop [hM, h, e, caps.frame_inv_bound hl.valid hz hs.times, caps.lin_inv_bound, caps.lower]
end Freeze

wvariable PacketTravel.Direct Reservation
variable {k : Crew}

/-- Heater motor's frame, fees and instantaneous coefficients during the aperture.
In `air` the first two clauses are drift (booking subtracted only for values);
the last is diffusion, base and variation. -/
structure Flying (f : Film) (l : Lease) (U : Altimeter) (z : AsymptoticVector3)
    (r : rides g k) (j : Ultra (Idx k)) (m : Dot CascadeTransport.Motor) : Prop where
  display : Display f l
  field : U.Ok
  ticket : U.Booked Docking.chart l.clock l
  berth : Berth l z r j
  bound : ‖m‖ ≤ SensingAperture.V 1
  air {u : AsymptoticVector3} : u ∈ tight → ∀ v ∈ g.active, v.col ∈ times →
    let F := cues.frame l z v.col
    let y := out (cues.point l z v.col u)
    F *ᵥ gust m.1.1 u v = axes *ᵥ U.velocity y v - localMat *ᵥ pace r j v u ∧
    F *ᵥ gust m.2.1 u v = axes *ᵥ U.variation y v ∧
    (CascadeTransport.matrix m.1 v, CascadeTransport.matrix m.2 v) = noise cues l gamma z v.col

namespace Flying
variable {U} {r : rides g k} {j m} (h : Flying f l U z r j m)
  (hs : Aperture g s) (ht : Aperture g t)
include h hs ht

lemma covar :
    dm gauge ((flue m).covar s.col t.col - (t.col - s.col) • noise cues l gamma z s.col)
      ≤ SensingAperture.V 100 * ‖t.col - s.col‖ ^ 2 := by
  let y := noise cues l gamma z s.col
  rw [flue_covar, pow_two, ← mul_assoc]
  change dm gauge (_ - (_ • y.1, _ • y.2)) ≤ _
  rw [Prod.mk_sub_mk, ← MCad.ii_const, ← MCad.ii_const, ← map_sub, ← map_sub]
  refine dm_ii_le (Leg.full_mod hs.full) (Leg.full_mod ht.full) gauge_pos ?_
    left_mem_uIcc right_mem_uIcc
  intro v hv
  obtain ⟨a, b, c⟩ := hs.inside ht hv
  rw [MCad.sub_apply, MCad.sub_apply, MCad.const_apply, MCad.const_apply,
    ← Prod.mk_sub_mk, (h.air zero_mem_tight v a b).2.2]
  apply (dm_gauge_le _).trans
  exact (caps.noise_lip h.display.valid gamma_bound h.berth.domain hs.times b).trans (by trop [c])

wvariable DirectOk Secure Census MemoryGeometry.Roster.Sound

/-- Drift estimate: ice with booking pace/FTC for value, no booking correction
for variation. Compare the displayed drift with that same frozen target, then thaw. -/
lemma drift_price : Price gauge ((flue m).drift s.col t.col - drift cues l z s.col t.col)
    (SensingAperture.V 100 * ‖t.col - s.col‖ ^ 2) := by
  intro u hu
  have hz := h.berth.domain
  have hu' := tight_subset_buffer hu
  obtain ⟨w, hw, hi⟩ := pace_history r j u
  have bd : ‖gust m.1.1 u‖ ≤ SensingAperture.V 1 :=
    (gust_le ..).trans (le_of_max_le_left (le_of_max_le_left h.bound))
  have vd : ‖gust m.2.1 u‖ ≤ SensingAperture.V 1 :=
    (gust_le ..).trans (le_of_max_le_left (le_of_max_le_right h.bound))
  have b := ice h.display hz hu' hs ht _ w h.field.1 bd
    (fun v a k => by rw [hw v a]; exact (h.air hu v a k).1)
  rw [hi s hs.full t ht.full,
    h.berth.venue_eq hs.full hs.times, h.berth.venue_eq ht.full ht.times,
    ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, local_global, Matrix.one_mulVec] at b
  have v := ice h.display hz hu' hs ht _ 0 h.field.2 vd
    (fun v a k => by
      rw [MCad.zero_apply, Matrix.mulVec_zero, sub_zero]
      exact (h.air hu v a k).2.1)
  rw [map_zero, Matrix.mulVec_zero, sub_zero] at v
  have e := h.ticket.drift _ hz _ hs.times _ ht.times _ (caps.label_patch hu')
  dsimp only [frozen, SensingAperture.wind, Pi.sub_apply] at e
  rw [← Matrix.mulVec_sub, ← Matrix.mulVec_sub, U.velocity.sub, U.variation.sub] at e
  rw [Pi.sub_apply, flue_drift, drift]
  apply (dm_gauge_le _).trans
  rw [Prod.mk_sub_mk]
  exact max_le
    (thaw h.display hz hs _ _ _ _ (sq_nonneg _) b (le_of_max_le_left e))
    (thaw h.display hz hs _ _ _ _ (sq_nonneg _) v (le_of_max_le_right e))
end Flying

wvariable TorqueLaw

/-- Translate from the actual crew motor to aperture coefficients
via the local wind formula and the level condition (for power variation). -/
lemma flight_of {U} (hl : Display f l) (hU : Altimeter.Ok U)
    (hb : U.Booked Docking.chart l.clock l)
    {r : rides g k} {j} (hy : Berth l z r j)
    {x : Dot (CascadeTransport.Air g).X} (hg : Gate g x.val) (hs : Sunny (.late g) x)
    (hv : ∀ v ∈ g.active, v.col ∈ times → ∀ p ∈ room,
      localWind x v (ofSide p) = rSide • (U.velocity p v, U.variation p v))
    (hf : ∀ v ∈ g.active, v.col ∈ times → SightingLevel x v (l.clock v.col)) :
    Flying f l U z r j (motor r x j) where
  display := hl
  field := hU
  ticket := hb
  berth := hy
  bound := max_le (((TorqueLaw.torque g).bound hg _).trans (by trop []))
    (((TorqueLaw.torque g).sharp hg hs _).trans (by trop []))
  air {u} hu v a b := by
    intro F y
    have ha := Ico_subset_Icc_self a
    have w := hv v a b y (point_room hl hy.domain b (tight_subset_buffer hu))
    have ep : venue r j v u = ofSide y := (hy.venue_eq ha b u).trans (ofSide_out _).symm
    have e := hf v a b
    have d : u ∈ CascadeTransport.deck :=
      mem_closedBall_zero_iff.mpr (hu.trans (by trop []))
    have at_v : face (motor r x j) v u = _ :=
      (TorqueLaw.torque g).face hg hs a e.level r j d
    let A := mount r j v
    let G := cpowN (-2 * Expo.visc) • (A⁻¹ * A⁻¹ᵀ)
    change ((_, _), (_, _)) = ((A⁻¹ *ᵥ
      ((localWind x v (venue r j v u)).1 - pace r j v u), G),
      (A⁻¹ *ᵥ (localWind x v (venue r j v u)).2, _ • G)) at at_v
    rw [ep, w, Prod.smul_fst, Prod.smul_snd, e.rate] at at_v
    simp only [Prod.mk.injEq] at at_v
    obtain ⟨⟨k₁, k₂⟩, k₃, k₄⟩ := at_v
    have mnt : A = globalMat * F := hy.mount_eq ha b
    have uF : IsUnit F.det := caps.unit_frame hl.valid hy.domain b
    rw [k₁, k₂, k₃, k₄]
    unfold G
    rw [mnt, frame_calc F _ uF, frame_calc F _ uF, Matrix.mulVec_sub, rotate_side, rotate_side,
      noise_calc]
    exact ⟨rfl, rfl, rfl⟩

open ClampProbe
wvariable PaletteLaw SignedShots SignedPlay

lemma fly {a : Shot space} (hl : Display (plusRef.frame a) l)
    {b} {r : rides (hop b) k} {j} (hy : Berth l z r j) :
    ∃ U, Flying (plusRef.frame a) l U z r j (motor r (sky (plusRef.frame a) b) j) := by
  obtain ⟨U, h, hb⟩ := hl.ticket
  refine ⟨U, flight_of hl h.ok hb hy ?_ (SignedPlay.sunny (flat true) a b) ?_
    (fun v c d => signed_level (flat true) hl d c)⟩
  · rw [← winds_rx]
    exact ((SignedPlay.packed (flat true) a).air b).gate
  · cases b
    · exact fun _ x y => (h.sail x y).2
    · exact fun _ x y => (h.issue x y).2

wvariable DirectOk Secure Census MemoryGeometry.Roster.Sound

lemma ignition {a : Shot space} (hl : Display (plusRef.frame a) l)
    (r : k.Side) (y : Dot (Spool k).X) (j)
    (hw : ∀ b, winds y b = sky (plusRef.frame a) b)
    (hy : ∀ b, Berth l z (rides_hop r b) j) :
    Ignition cues l gamma z (fuels r y j) := by
  intro s t h b hs ht
  obtain ⟨_, hF⟩ := fly hl (hy b)
  rw [← hop_leg, ← image_full] at hs ht
  obtain ⟨s, hs, rfl⟩ := hs
  obtain ⟨t, ht, rfl⟩ := ht
  rw [fuels, hw]
  exact ⟨caps.drift_gas hl.valid (hy b).domain h.1 h.2.1,
    hF.drift_price ⟨hs, h.1⟩ ⟨ht, h.2.1⟩, hF.covar ⟨hs, h.1⟩ ⟨ht, h.2.1⟩⟩

wvariable Exhibitor

/-- Through both hops, mic and sign motors track the displayed drift and noise. -/
lemma tracking (a : Shot space) (l) (hl : Display (plusRef.frame a) l) :
    Tracking cues l gamma (twins a true) where
  gamma := gamma_bound
  rx i := ignition hl mic_side _ i (winds_rx _) (berth_mic hl i)
  tx j := ignition hl sign_side _ (seat j) (winds_tx _) (berth_sign hl j)

end StableCascade.Deletion

end

end OAI.MathematicalPhysics.NavierStokes
