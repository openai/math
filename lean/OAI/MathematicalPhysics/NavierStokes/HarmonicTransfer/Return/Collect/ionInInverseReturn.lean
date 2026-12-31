module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.MeasuringInverseReturn
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Late.VacuumEstimatesForMotion
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Warp
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis AsymptoticField.AnalyticDisc AsymptoticField.Flow
open AsymptoticField.SeparatedParameters
open scoped AsymptoticField.StandardScale NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Return.Collect

open AsymptoticField Slot Guard Set Metric
open Bore.DryFlow
open ChamberSolution (seam)
open TwoRegionControl (plane plane_smul)
open scoped FastPack

namespace Axial

/-! ## Axial shift
Through the construction (including our axial shift) the time variable is the receiving time. -/

section Times
variable [Scale]

-- Emission up to issue; final stretch from switch to issue.
abbrev emit := Icc Late.beginEmit 0
abbrev ramp := Icc Bore.launch (-1 : 𝓡)
abbrev toIssue := Icc (-1 : 𝓡) 0

/-- Length of the charge ramp. -/
abbrev gap := (J ^ 10)⁻¹

lemma gap_pos : 0 < gap := inv_pos.mpr (pow_pos (cpowN_pos _) _)

variable {s : 𝓡}

lemma pre_large (hs : s ≤ Late.beginEmit) : 1 ≤ ‖s‖ := by
  have h := AsymptoticField.norm_mono zero_le_one (le_neg.mpr (hs.trans Late.begin_le))
  rwa [norm_one, norm_neg] at h

lemma present (hs : s ∈ emit) : s ∈ Late.now :=
  ⟨hs.1, hs.2.trans last_pos.le⟩

end Times

section Weight
variable [Scale]

abbrev span (s : 𝓡) := |s - -1| + gap

/-- Positive clock price, a spike at the end of the charge ramp. -/
def weight (s : 𝓡) := (span s)⁻¹

lemma span_pos (s) : 0 < span s := add_pos_of_nonneg_of_pos (abs_nonneg _) gap_pos

lemma weight_ni : NearlyInternal weight :=
  ((NearlyInternalOn.id.sub (.const _)).abs.add (.const _)).inv fun _ _ => (span_pos _).ne'

lemma toll (a b) : ‖intervalIntegral a b weight‖ ≤ 1 := by
  apply norm_intervalIntegral_le_of_center (weight_ni.mono (subset_univ _)) (-1)
  intro s _
  have h : ‖s - -1‖ ≤ ‖span s‖ :=
    norm_le_of_abs_le (le_add_of_nonneg_right gap_pos.le)
  rw [weight, norm_inv, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ h (norm_nonneg _)

/-- Costs invert. -/
lemma worth (s) : 1 ≤ ‖weight s‖ * ‖span s‖ := by
  rw [weight, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (span_pos s).ne')]

variable {s : 𝓡}

lemma worth_ramp (hs : s ∈ ramp) : ‖J‖ ^ 10 ≤ ‖weight s‖ := by
  have h := AsymptoticField.norm_mono (sub_nonneg.mpr hs.2) (sub_le_comm.mpr hs.1 : -1 - s ≤ gap)
  rw [norm_sub_rev] at h
  trop [h, worth s]

end Weight

section Shift
variable [Scale] {s : 𝓡}

variable [Bore.DryFlow]

/-- Speed and shift, in aperture coordinates referenced to lab origin.
We take out the axial drift. From the end of the charge ramp,
the motion is synchronized with that of the receiving center. -/
def speed (s : 𝓡) := drift s - emissionTimescale * U

def shift (s : 𝓡) := intervalIntegral 0 s speed

variable [Params] [Cap.Modulation] [Cap.Ornament] [Bore.DryLaw]

lemma speed_pre (hs : s ≤ Late.beginEmit) : speed s = 0 :=
  sub_eq_zero.mpr (Bore.DryLaw.sheltered.slide_before (by
    rw [mul_comm]; exact (le_div_iff₀ emissionTimescale_pos).mp hs))

lemma speed_end (hs : -1 ≤ s) : speed s = -(emissionTimescale * U) := by
  rw [speed, Bore.DryLaw.sheltered.slide_zero hs, zero_sub]

lemma shift_end (hs : s ∈ toIssue) : shift s = -(s * (emissionTimescale * U)) := by
  have e : EqOn speed (fun _ => -(emissionTimescale * U)) (uIcc 0 s) := by
    rw [uIcc_of_ge hs.2]
    exact fun _ h => speed_end (hs.1.trans h.1)
  rw [shift, intervalIntegral_congr e, intervalIntegral_const, sub_zero, smul_eq_mul, mul_neg]

lemma speed_ni : NearlyInternal speed := Bore.DryLaw.sheltered.slide_ni.sub (.const _)

lemma shift_ni : NearlyInternal shift := ni_intervalIntegral_right speed_ni _

lemma shift_size [FarApart] (hs : s ≤ 0) : ‖shift s‖ ≤ ‖Bd‖ := by
  apply norm_intervalIntegral_le_of_center (speed_ni.mono (subset_univ _)) 0
  rw [uIcc_of_ge hs]
  intro t ht
  rw [sub_zero]
  rcases le_total t Late.beginEmit with h | h
  · rw [speed_pre h, norm_zero, mul_zero]; exact norm_nonneg _
  rw [speed]
  trop [Late.now_norm (present ⟨h, ht.2⟩), Bore.DryLaw.sheltered.slide_size t]

end Shift

/-! ## Collecting leg
The criterion for fast collection in the speed-changed frame, and the
path solver. -/

section Solver

variable [Scale] [Params]

/-- Receiving time through either of the endpoints. -/
abbrev hours (k : Trip) := Icc (psi seam) (psi (stop k))

section Geometry
variable {k : Trip} {s t : 𝓡}

lemma hours_mem (ht : t ∈ times k) : psi t ∈ hours k :=
  ⟨psi_mono ht.1, psi_mono ht.2⟩

omit [Params] in
lemma finish (k) : psi (stop k) ∈ toIssue := by
  have h : (-1 : 𝓡) ≤ 0 := neg_nonpos.mpr zero_le_one
  cases k
  · rw [stop, psi_one]; exact ⟨h, le_rfl⟩
  rw [stop, switchTime, psi_phi]; exact ⟨le_rfl, h⟩

lemma nonpos (hs : s ∈ hours k) : s ≤ 0 := hs.2.trans (finish k).2

lemma times_mem (hs : s ∈ hours k) : phi s ∈ Icc seam 1 :=
  ⟨psi_le.mp hs.1, (phi_mono (nonpos hs)).trans_eq phi_zero⟩

lemma budget [FarApart] (hs : s ∈ hours k) : ‖s‖ ≤ scalePowerNorm 1.05 := by
  have h := AsymptoticField.norm_mono (neg_nonneg.mpr (nonpos hs)) (neg_le_neg hs.1)
  rw [norm_neg, norm_neg, psi, seam, sub_right_comm, sub_self, zero_sub] at h
  trop [h]

variable [FarApart] {x : AsymptoticVector3}

lemma patch_thick (k) : Thick width (patch k) := by
  cases k
  · exact Thick.closedBall le_rfl
  exact thickness (by trop []) (by trop [])

lemma box (hx : x ∈ patch k) : x ∈ patch .pocket := by
  cases k
  · have b := mem_closedBall_zero_iff.mp hx
    exact ⟨by trop [b], (TwoRegionControl.norm_plane_le x).trans (by trop [b])⟩
  exact hx

omit [Params] [FarApart] in
lemma plane_axial (x : AsymptoticVector3) (c : 𝓡) :
    plane (x + c • asymptoticUnitVec 2) = plane x := by
  rw [← sub_neg_eq_add, ← neg_smul, TwoRegionControl.plane_sub, plane_smul,
    asymptoticUnitVec, TwoRegionControl.plane_normal, smul_zero,
    sub_zero]

end Geometry

/-- Residual velocity budget. -/
abbrev ε := Bore.je (-0.6)

/-- Velocity jet width. -/
abbrev cap : Set AsymptoticVector3 := closedBall 0 width

lemma zero_cap : 0 ∈ cap := mem_closedBall_self (Real.exp_pos _).le

/-- Unstrained leg, backward for the whole collection:
a small logarithmic budget suffices. -/
def leg (k : Trip) : Leg where
  a := psi seam
  b := psi (stop k)
  D _ := 1
  L := patch k
  r := width
  m := weight
  M := ε
  δ := 1

lemma push (k s t x) : (leg k).push s t x = x := by
  funext i
  fin_cases i <;> simp [leg, Leg.push]

lemma lin (k s x) : (leg k).lin s x = 0 := by
  simp [Leg.lin, leg]

lemma valid [FarApart] (k : Trip) : (leg k).Valid where
  le := psi_mono k.collects
  reg := RegularOn.const _
  pos _ := zero_lt_one
  anti _ _ _ := le_rfl
  thick := patch_thick k
  push_mem _ _ _ hx := by rw [push]; exact hx
  r_pos := Real.exp_pos _
  ni := weight_ni.mono (subset_univ _)
  nonneg _ _ := (inv_pos.mpr (span_pos _)).le
  integral := toll ..
  M_nonneg := (Real.exp_pos _).le
  small := show ε * 1 < width by trop []

abbrev ratio := emissionTimescale / vStar

lemma conversion : Nscl ^ 2 * rStar * ratio = 1 := by
  rw [mul_assoc, mul_comm rStar, ratio, Late.div_rate,
    mul_inv_cancel₀ (pow_ne_zero _ Nscl_pos.ne')]

variable [Bore.DryFlow] {k : Trip} {s : 𝓡} {x : AsymptoticVector3} {v : Wind}

/-- Position in aperture lengths, lab origin. -/
def spot (s : 𝓡) (x : AsymptoticVector3) := x + shift s • asymptoticUnitVec 2

/-- Position (slot). -/
def place (s : 𝓡) (x : AsymptoticVector3) := rStar • spot s x

lemma place_plane (s x) : plane (place s x) = rStar • plane x := by
  rw [place, spot, plane_smul, plane_axial]

/-- Velocity relative to our integrating frame, in aperture lengths per receiving time. -/
def pull (v : Wind) (s : 𝓡) (x : AsymptoticVector3) :=
  ratio • v (phi s) (place s x) - speed s • asymptoticUnitVec 2

/-- Reading is close to our drift, in a spatial jet norm. -/
def Rapid (v : Wind) : Prop :=
  ∀ k, ∀ s ∈ hours k, ∀ x ∈ patch k, JetBound cap (pull v s) x (ε * ‖weight s‖)

/-- Both collections, from the reserved patches, using the same axial shift. -/
abbrev vessel : Barge where
  fast := Rapid
  solve k v t x := place (psi t) ((leg k).solve (pull v) (psi t) x)

attribute [local instance] vessel

variable [FarApart] [Cap.Modulation] [Cap.Ornament] [Bore.DryLaw]

omit [FarApart] in
lemma place_end (hs : s ∈ toIssue) (x) :
    place s x = Late.put s x := by
  rw [place, spot, shift_end hs, Late.put_here, Late.here, neg_smul, ← sub_eq_add_neg,
    ← mul_assoc, mul_comm _ U]

lemma spot_size (hs : s ≤ 0) (hx : x ∈ patch k) : ‖spot s x‖ ≤ ‖Bd‖ := by
  rw [spot]
  trop [shift_size hs, (box hx).1, norm_asymptoticUnitVec (2 : Fin 3)]

lemma anchored (hs : s ≤ 0) (hx : x ∈ patch k) : place s x ∈ zone := by
  constructor
  · rw [place]
    trop [spot_size hs hx]
  rw [place_plane]
  trop [(box hx).2]

lemma robust (h : Rapid v) {w : Wind}
    (j : ∀ t ∈ Icc seam 1, ∀ y ∈ zone,
      JetBound (closedBall 0 (‖rStar‖ * width)) (w t - v t) y (scalePowerNorm (-0.2))) :
    Rapid w := by
  intro k s hs x hx
  have b := j _ (times_mem hs) _ (anchored (nonpos hs) hx)
  have m : PositiveOrderJetBound cap (place s) x (closedBall 0 (‖rStar‖ * width)) := by
    refine ((PositiveOrderJetBound.refl x zero_cap).add_const _).const_smul _ ?_
    intro y hy
    rw [mem_closedBall_zero_iff, norm_smul]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (norm_nonneg _)
  rw [show pull w s = (fun y => ratio • (w (phi s) - v (phi s)) (place s y)) + pull v s by
    funext y; rw [pull, Pi.add_apply, Pi.sub_apply, pull, smul_sub, ← add_sub_assoc,
      sub_add_cancel]]
  have low : ‖ratio‖ * scalePowerNorm (-0.2) ≤ ε * ‖weight s‖ := by trop [budget hs, worth s]
  exact (((JetBound.const ratio).smul (b.comp m)).mono low).add_same (h k s hs x hx)

omit [FarApart] in
lemma place_ni : NearlyInternal (Function.uncurry place) :=
  (NearlyInternalOn.const _).smul (NearlyInternalOn.id.snd.add
    ((shift_ni.comp (.fst .id) (mapsTo_univ ..)).smul (.const _)))

lemma force (k) (h : Accept v) : (leg k).Force (pull v) where
  ni := by
    have m : NearlyInternal (fun p : 𝓡 × AsymptoticVector3 => (phi p.1, place p.1 p.2)) :=
      (regular_phi.ni.comp (.fst .id) (mapsTo_univ ..)).prod place_ni
    refine ((NearlyInternalOn.const _).smul (h.ni.comp (m.mono (subset_univ _)) ?_)).sub
      ((speed_ni.comp (.fst .id) (mapsTo_univ ..)).smul (.const _))
    exact fun p hp => ⟨times_mem hp.1, anchored (nonpos hp.1) hp.2⟩
  reg s hs :=
    ((RegularOn.const _).smul ((h.reg _ (times_mem hs)).comp
      ((RegularOn.const _).smul (.add .id (.const _)))
      (fun _ => anchored (nonpos hs)))).sub (.const _)
  jet := h.fast k

omit [FarApart] in
lemma travel {y : 𝓡 → AsymptoticVector3} (h : CTraj ((leg k).lin + pull v) y (hours k)) :
    CTraj v (fun t => place (psi t) (y (psi t))) (times k) where
  ni := place_ni.comp (regular_psi.ni.mono (subset_univ _)
    |>.prod (h.ni.comp (regular_psi.ni.mono (subset_univ _)) (fun _ => hours_mem))) (mapsTo_univ ..)
  deriv t ht := by
    have f := h.deriv _ (hours_mem ht)
    rw [Pi.add_apply, Pi.add_apply, lin, zero_add, pull] at f
    have d := f.add ((hasDerivAt_intervalIntegral speed_ni 0 (psi t)).smul_const
      (asymptoticUnitVec 2)).hasDerivWithinAt
    rw [sub_add_cancel, phi_psi] at d
    have g := (d.const_smul rStar).scomp t (hasDerivAt_psi t).hasDerivWithinAt
      (show MapsTo psi (times k) (hours k) from fun _ => hours_mem)
    rw [← mul_smul, ← mul_smul, conversion, one_smul] at g
    exact g

lemma law : Law where
  nearby h j := robust h j
  solution k {v} h := by
    have g := (valid k).solution (force k h)
    refine {
      endpoint := ?_
      ni := ?_
      reg := fun _ ht =>
        (RegularOn.const _).smul ((g.reg _ (hours_mem ht)).add (.const _))
      traj := fun _ hx => travel (g.traj _ hx)
      zone := fun _ ht _ hx => anchored (nonpos (hours_mem ht)) (g.mem _ (hours_mem ht) hx)
      close := ?_
    }
    · intro x hx
      change place _ ((leg k).solve (pull v) (leg k).b x) = _
      rw [g.endpoint x hx, place_end (finish k), Late.put, phi_psi]
    · have f : NearlyInternalOn (fun p => psi p.1) (times k ×ˢ patch k) :=
        regular_psi.ni.comp (.fst .id) (mapsTo_univ ..)
      exact place_ni.comp (f.prod (g.ni.comp (f.prod (.snd .id))
        (fun p hp => ⟨hours_mem hp.1, hp.2⟩))) (mapsTo_univ ..)
    · intro x hx
      have b := g.close _ (hours_mem (left_mem_Icc.mpr k.collects)) x hx
      rw [push, show (leg k).δ = 1 from rfl, mul_one] at b
      change ‖plane (place _ _) - _‖ ≤ _
      rw [place_plane, ← smul_sub, ← TwoRegionControl.plane_sub, norm_smul]
      exact mul_le_mul_of_nonneg_left ((TwoRegionControl.norm_plane_le _).trans b) (norm_nonneg _)
  disc k {v x} h d dx hx near t ht := by
    refine (Disc.const _).smul (((valid k).disc (fun z hz => force k (h z hz))
      ?_ dx hx near _ (hours_mem ht)).add (.const _))
    exact fun _ hs _ hy => ((Disc.const _).smul
      (d _ (times_mem hs) _ (anchored (nonpos hs) hy))).sub (.const _)

end Solver

/-! ## Checking the velocity criterion
The combined archive velocity, as estimated in Late. -/

variable [Scale]

variable [Params] [FarApart] {x : AsymptoticVector3} {k : Trip} {s : 𝓡}

/-! ## Geometry and cap -/

structure Aboard (x : AsymptoticVector3) : Prop where
  size : ‖x‖ ≤ Real.exp 0.16
  plane_size : ‖plane x‖ ≤ rim

omit [FarApart] in
lemma aboard (hx : x ∈ zone) : Aboard (rStar⁻¹ • x) := by
  constructor
  · trop [hx.1]
  rw [plane_smul]
  trop [hx.2]

lemma from_patch (hx : x ∈ patch k) : Aboard x :=
  ⟨(box hx).1.trans (by trop []), (box hx).2⟩

lemma Aboard.tiny (hx : Aboard x) : area x < 1 / 8 := by
  rw [show area x = area (plane x) by simp [area, plane]]
  apply col_lt (by norm_num)
  rw [norm_area_eq]
  trop [hx.plane_size, norm_asymptoticVector3_max (plane x)]

lemma Aboard.bore (hx : Aboard x) : x ∈ Bore.bore :=
  ⟨.inl (area_nonneg x), .inl (hx.tiny.le.trans (by norm_num))⟩

lemma Aboard.heart (hx : Aboard x) : x ∈ Late.heart := by
  refine ⟨hx.tiny.trans ?_, hx.size.trans (by trop [])⟩
  rw [lt_sub_comm, show (1 : 𝓡) / 2 - 1 / 8 = 3 / 8 by norm_num]
  exact col_lt (by norm_num) (by trop)

abbrev unit : Set AsymptoticVector3 := {x | ‖x‖ ≤ 1}

omit [FarApart] in
lemma Aboard.axial (hx : Aboard x) {a : 𝓡} (ha : ‖a‖ ≤ Real.exp 0.16) :
    Aboard (x + a • asymptoticUnitVec 2) :=
  ⟨by trop [ha, hx.size, norm_asymptoticUnitVec (2 : Fin 3)], by rw [plane_axial]; exact hx.plane_size⟩

lemma cap_unit : cap ⊆ unit :=
  fun _ h => (mem_closedBall_zero_iff.mp h).trans (by trop [])

lemma Aboard.wide (hx : Aboard x) : cap ⊆ Late.width x :=
  fun _ h => .inr ⟨cap_unit h, hx.tiny.le.trans (by norm_num)⟩

/-- High order vanishing of cap profiles gives small jets at the issuing width. -/
lemma gain : width ^ Ex.cap * ‖Cap.outer‖ ≤ ε := by tfast

lemma flat {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : AsymptoticVector3 → Y} {A} (r : RegularOn f Bore.bore)
    (j : ∀ y ∈ Bore.bore, JetBound unit f y A) (a : A ≤ ‖Cap.outer‖)
    (z : ∀ vs : List AsymptoticVector3, vs.length < Ex.cap → cds univ vs f 0 = 0)
    (hx : x ∈ patch .issue) : JetBound cap f x ε := by
  have sub : cap ⊆ Bore.bore := fun _ h => (from_patch (k := .issue) h).bore
  refine (r.mono sub).tune_ball (Real.exp_pos _) (R := 1) (by trop) Ex.cap
    (fun _ h => ((j _ (sub h)).mono a).mono_set (fun _ => mem_closedBall_zero_iff.mp)) ?_
    (by rw [div_one]; exact gain) x hx
  intro vs h _
  rw [z _ h, norm_zero]; exact (Real.exp_pos _).le

lemma cap_quiet [Cap.Modulation] (c : Cap.Crown Ex.cap) (s) (hx : x ∈ patch .issue) :
    JetBound cap (fun y => Bore.cap c (s, y)) x ε := by
  have a := flat c.reg_steady c.jet_steady le_rfl
    (fun vs h => c.zero_steady vs (by omega)) hx
  have b := flat c.reg_rotary c.jet_rotary (by tfast) c.zero_rotary hx
  let w := wave (-Cap.ν * s)
  have e : JetBound cap (fun y (i : Fin 3) => 2 * cre (w * c.rotary y i)) x ε := by
    refine JetBound.pi (Real.exp_pos _).le fun i =>
      ((JetBound.const 2).mul ((JetBound.const w).mul (b.apply i)).cre).mono ?_
    unfold w
    rw [norm_wave]
    trop []
  unfold Bore.cap Cap.Crown.velocity
  refine (((JetBound.const (Cap.Modulation.f s)).smul a).add
    ((JetBound.const (csqrt (Cap.Modulation.f s))).smul e)).mono ?_
  rw [norm_csqrt (Cap.Modulation.pos _).le]
  trop [(Cap.Modulation.jet s).norm]

lemma emit_budget (hs : s ∈ emit) : ε ≤ ε * ‖weight s‖ := by
  trop [Late.now_norm (present hs), worth s]

variable [Bore.DryFlow] {v : Wind}

/-! ## Through the overlap -/

/-- Position in receiving frame. -/
def atPort (s : 𝓡) (x : AsymptoticVector3) := spot s x +
    (U * (s * emissionTimescale)) • asymptoticUnitVec 2

omit [FarApart] in
lemma in_port (s x) : Late.put s (atPort s x) = place s x := by
  rw [Late.put_here, Late.here, atPort, add_sub_cancel_right]; rfl

variable [Cap.Modulation] [Cap.Ornament] [Bore.DryLaw]

lemma aboard_spot (hs : s ≤ 0) (hx : Aboard x) : Aboard (spot s x) :=
  hx.axial ((shift_size hs).trans (by trop []))

lemma aboard_port (hs : s ∈ emit) (hx : Aboard x) : Aboard (atPort s x) :=
  (aboard_spot hs.2 hx).axial (by trop [Late.now_norm (present hs)])

lemma long_port (hs : s ∈ emit) (hx : x ∈ patch k) : (s, atPort s x) ∈ Bore.long := by
  have a := aboard_port hs (from_patch hx)
  refine ⟨⟨Late.now_slow (present hs), a.bore⟩, a.tiny, (norm_le_pi_norm _ _).trans ?_⟩
  change ‖atPort s x‖ ≤ _
  rw [atPort]
  trop [Late.now_norm (present hs), spot_size hs.2 hx, norm_asymptoticUnitVec (2 : Fin 3)]

lemma toIssue_quiet (h : s ∈ emit) (late : -1 ≤ s) (hx : x ∈ patch .issue) :
    JetBound cap (fun y => dry (s, y)) (atPort s x) ε := by
  have a := from_patch hx
  have hs : s ∈ toIssue := ⟨late, h.2⟩
  rw [atPort, spot, shift_end hs, ← mul_assoc, mul_comm U, neg_smul, ← sub_eq_add_neg,
    sub_add_cancel]
  have m : (s, x) ∈ Bore.hub :=
    ⟨⟨Late.now_slow (present h), a.bore⟩, a.tiny, (norm_le_pi_norm x 2).trans (cap_unit hx)⟩
  have j := (Bore.DryLaw.sheltered.calm m late hs).mono_set cap_unit
  have b := j.add (cap_quiet Cap.Ornament.crown s hx)
  simp only [sub_add_cancel] at b
  exact b.mono (max_le (by tfast) le_rfl)

/-- The payment in our frame for the dry model. -/
lemma emit_dry (c : s ∈ emit) (hs : s ∈ hours k) (hx : x ∈ patch k) :
    JetBound cap (fun y => dry (s, y) - drift s • asymptoticUnitVec 2)
      (atPort s x) (ε * ‖weight s‖) := by
  have budget := emit_budget c
  rcases le_or_gt s (-1) with l | l
  · have p := long_port c hx
    rcases le_total s Bore.launch with b | b
    · exact ((Bore.DryLaw.sheltered.early p b).mono_set cap_unit).mono (le_trans (by tfast) budget)
    · exact ((Bore.DryLaw.sheltered.ramp p l).mono_set cap_unit).mono
        (by trop [worth_ramp ⟨b, l⟩])
  · cases k with
    | issue =>
      simp only [Bore.DryLaw.sheltered.slide_zero l.le, zero_smul, sub_zero]
      exact (toIssue_quiet c l.le hx).mono budget
    | pocket =>
      have e := hs.2
      rw [stop, switchTime, psi_phi] at e
      exact False.elim (l.not_ge e)

/-- Collection condition, applied in particular to the combined field. -/
lemma rapid (q : Late.Clear v dry) : Rapid v := by
  intro k s hs x hx
  have m : PositiveOrderJetBound cap (spot s) x cap :=
    (PositiveOrderJetBound.refl x zero_cap).add_const _
  rcases le_total s Late.beginEmit with h | h
  · -- Our speed is zero; pay directly in lab frame.
    have a := aboard_spot (nonpos hs) (from_patch hx)
    have o : s * emissionTimescale ∈ Late.old := by
      refine ⟨?_, (le_div_iff₀ emissionTimescale_pos).mp h⟩
      rw [term_eq_psi]
      exact mul_le_mul_of_nonneg_right hs.1 emissionTimescale_pos.le
    have j := (JetBound.const emissionTimescale).smul (((q.pre o a.heart).mono_set a.wide).comp m)
    simp only [Late.localLab, Late.slot_mul, ← mul_smul, ← div_eq_mul_inv] at j
    unfold pull
    simp only [speed_pre h, zero_smul, sub_zero]
    exact j.mono (by trop [worth s, pre_large h])
  -- During emission, use dry comparison.
  have c : s ∈ emit := ⟨h, nonpos hs⟩
  have a := aboard_port c (from_patch hx)
  have cost : Real.exp (-9) ≤ ε * ‖weight s‖ := le_trans (by tfast) (emit_budget c)
  have b := (q.emission (present c) a.heart).mono_set a.wide
  have n : PositiveOrderJetBound cap (atPort s) x cap := m.add_const _
  have j := ((b.mono cost).add_same (emit_dry c hs hx)).comp n
  simp only [sub_add_sub_cancel, Late.boost_wind, Late.payload, in_port, ← mul_smul] at j
  unfold pull speed
  simpa only [sub_smul, sub_sub_eq_add_sub] using j

end Axial

/-- Collecting trajectories. Analyticity, stability, and applicability
to the combined velocity of the archive. -/
public theorem barge :
    WStep (FarApart Slot.Stress Late.Speeds Bore.DryLaw)
      (Barge Law : Gather) := by
  filter_upwards
  intros
  let := Axial.vessel
  refine ⟨Axial.vessel, Axial.law, ⟨?_, ?_, ?_⟩⟩
  · exact fun hp => Axial.rapid (Late.Speeds.clear hp)
  · exact fun hs hx => Late.Speeds.rig (in_second hs) (Axial.aboard hx).heart
  · exact fun hp hs hx hσ => Late.Speeds.zero hp (in_second hs) hσ (Axial.aboard hx).heart

end HarmonicTransfer.Return.Collect

end

end OAI.MathematicalPhysics.NavierStokes
