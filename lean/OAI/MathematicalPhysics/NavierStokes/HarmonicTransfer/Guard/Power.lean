module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Motor
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CaptureActive
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Lens
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Trajectory.Stability


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.AsymptoticField.Trajectory
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Guard

open Analysis.AsymptoticField Set
open scoped FastCol

open Bore
open Transfer (Event regular)

/-! ## Pricing by updraft -/

section
variable [Scale]

/-! ### Spending log budget against a rising height -/

variable [pm : Params] [FarApart]

abbrev B := logCost 168
abbrev pad := cpowN (pm.S 167)

def Climbs (q : CTrail) (t : 𝓡) : Prop :=
  q.y t ≠ 0 ∧ ‖q.x t‖ ≤ B ∧
  0 < ‖q.x.d t 2 + pad‖ ∧ ‖q.charge t‖ ≤ ‖pad‖ * ‖q.x.d t 2 + pad‖

variable {q : CTrail} {I : Set 𝓡}

theorem bill (x : q.x.Reg I) (y : q.y.Reg I) (h : q.h.Reg I)
    (climbs : ∀ t ∈ I, Climbs q t)
    (hi : I.OrdConnected) (sub : I ⊆ driveTime) :
    q.Bill I (logCost 166) := by
  have ne := fun t ht => (climbs t ht).1
  have d t (ht : t ∈ I) := CTrail.deriv_amount (p := q)
    (y.deriv t ht) (h.deriv t ht) (ne t ht)
  let L : AsymptoticVector3 →L[𝓡] 𝓡 := .proj 2
  let z (t) := q.x t 2 + t * pad
  have dz t (ht : t ∈ I) : HasDerivWithinAt z (q.x.d t 2 + pad) I t := by
    have dz := (L.hasFDerivAt.comp_hasDerivWithinAt t (x.deriv t ht)).add
      ((hasDerivWithinAt_id t I).mul_const pad)
    rw [one_mul] at dz
    exact dz
  have size t (ht : t ∈ I) : ‖z t‖ ≤ ‖pad‖ := by
    have ht' := slow_norm (slow_life (driveLife (sub ht)))
    dsimp [z]
    trop [ht', (climbs t ht).2.1, norm_le_pi_norm (q.x t) 2]
  have nz : NearlyInternalOn z I := (x.ni.apply 2).add (NearlyInternalOn.id.mul (.const pad))
  intro s hs t ht
  exact ((CTrail.ni_amount y.ni h.ni ne).compare_rate hi nz d dz
    (fun r hr => (climbs r hr).2.2) hs ht).trans (by trop [size s hs, size t ht])

variable {g v : Wind} {S : Set (𝓡 × AsymptoticVector3)} {t : 𝓡}

open Push Filter

omit [FarApart] in
theorem carry (G : Tether g v S B) (ht : (t, q.x t) ∈ S)
    {p : ℝ} (hp : q.Along {t} p v) :
    (q.map g).x.d t = dirDerivWithin univ (q.x.d t - v t (q.x t)) (g t) (q.x t) ∧
    (q.map g).y t ≠ 0 ∧ ‖(q.map g).charge t‖ ≤ cost B p 0 := by
  have r := G.regular (I := {t}) (x := q.x) (by rintro _ rfl; exact ht)
  refine ⟨G.map_d (x := q.x) ht, ?_⟩
  have along : (q.map g).Along {t} (cost B p 0) 0 := by
    apply hp.map r
    · rintro _ rfl
      exact G.jacobian ht
    · rintro _ rfl
      exact G.error ht
  have n := along.ne t rfl
  refine ⟨n, CTrail.charge_le n ?_⟩
  have h := along.err t rfl
  rw [clin_eq_dirDerivWithin] at h
  rw [show (0 : Wind) t = fun _ => 0 from rfl, dirDerivWithin_const, sub_zero] at h
  exact h

def fare (k : AsymptoticVector3) := max B (logCost 171 * max 1 ‖k 2‖)

theorem rises {d k z : AsymptoticVector3}
    (hk : 0 ≤ k 2) (hd : ‖d - k‖ ≤ B) (cost : ‖d‖ ≤ fare k)
    (hz : ‖z 2 - d 2‖ ≤ (logCost 170)⁻¹ * ‖d‖) :
    ‖z 2 + pad‖ = max ‖k 2‖ ‖pad‖ := by
  have e : ‖d 2 - k 2‖ ≤ B := (norm_le_pi_norm (d - k) 2).trans hd
  have u := norm_add_of_nonneg hk (show 0 ≤ pad by tfast)
  have r : z 2 + pad - (k 2 + pad) = (z 2 - d 2) + (d 2 - k 2) := by
    rw [add_sub_add_right_eq_sub, sub_add_sub_cancel]
  unfold fare at cost
  trop [e, cost, hz, u, congrArg norm r]

wvariable Cap.Modulation Cap.Ornament Repertoire

theorem climbing (G : Tether g v S B)
    (ht : (t, q.x t) ∈ S) (hp : q.Along {t} slack motor)
    (gap : VGap regular v B t (q.x t))
    (room : ‖g t (q.x t)‖ ≤ B)
    (axial : ∀ h, ‖dirDerivWithin univ h (g t) (q.x t) 2 - h 2‖ ≤ (logCost 170)⁻¹ * ‖h‖)
    (hs : t ∈ driveTime) (hx : q.x t ∈ home) :
    Climbs (q.map g) t := by
  obtain ⟨pos, j⟩ := kickUp hs hx
  let k := kick t (q.x t)
  have fee : B ≤ fare k := le_max_left ..
  have b : slack ≤ B := by tfast
  have dist : VGap motor regular (fare k) t (q.x t) := by
    have e : motor t - regular t = kick t := add_sub_cancel_left ..
    exact VGap.of_jetNorm_sub (e.symm ▸ j)
      ((Repertoire.reg t).regAt univ_mem).diff zero_lt_one
      (le_max_right _ _) (by rw [div_one]; exact le_max_right _ _)
  have h : q.Along {t} (fare k) v :=
    (hp.weaken (b.trans fee)).vgap (by rintro _ rfl; exact dist.trans (gap.weaken fee))
  obtain ⟨z, n, c⟩ := carry G ht h
  have d : ‖q.x.d t - v t (q.x t) - k‖ ≤ B := by
    rw [sub_right_comm]
    refine um_trans ?_ gap.1
    rw [sub_sub, add_comm]
    exact (hp.track.err t rfl).trans b
  have rise := rises pos d (h.track.err t rfl)
    (z := (q.map g).x.d t) (by rw [z]; exact axial _)
  change ‖_‖ = max ‖k 2‖ ‖pad‖ at rise
  refine ⟨n, room, by rw [rise]; trop [], c.trans ?_⟩
  rw [rise]
  unfold cost fare
  trop []

/-- Inner pricing, averaged equation. -/
theorem updraft {I : Set 𝓡} {r : ℝ} : Glide regular I r →
    LogZone motor (driveTime ∩ I) (fun _ x => r ≤ ‖x‖ ∧ ‖x‖ ≤ nest) slack (logCost 166) := by
  rintro ⟨g, v, G, e⟩ a b - sub q hp place
  have loc t ht : (t, q.x t) ∈ glideDomain I r :=
    ⟨(sub ht).2, (place t ht).1, (place t ht).2.trans nest_lt.le⟩
  have rr := G.regular (x := q.x) loc
  have climb t (ht : t ∈ Icc a b) : Climbs (q.map g) t := by
    obtain ⟨gap, room, ax⟩ := e _ _ (loc t ht)
    exact climbing G (loc t ht) (hp.mono (singleton_subset_iff.mpr ht)) gap room ax
      (sub ht).1 (mem_closedBall_zero_iff.mpr (place t ht).2)
  have x := hp.track.toReg
  exact (bill (q := q.map g) (x.map rr) (x.push rr hp.y_reg)
    hp.h_reg climb ordConnected_Icc (fun _ ht => (sub ht).1)).of_gauge (by tfast) rfl

end

/-! ## Joining to transit

* Staying outer, for example on paths through the room, we have the
variation estimate of `Transit`.
* For paths between two inner points we use `Transit.confines` and
the averaging lens. These two estimates splice (`piecewise`).
-/

theorem key : Push.cost 1 slack slack = slack ∧ dust ≤ slack := by
  constructor <;> tfast

section
wvariable Cap.Modulation Cap.Ornament Event

/-! ### Looking through the lens -/

namespace Loupe

variable (l : Loupe)
variable {I : Set 𝓡} {x : CCurve AsymptoticVector3}
variable (sub : I ⊆ driveTime) (hx : ∀ t ∈ I, ‖x t‖ ≤ nest)
include sub hx

theorem regular : Push.Regular l.g I x :=
  let ⟨_, o, r, p⟩ := l.reg
  ⟨_, o, r, fun t ht => p t (sub ht) _ (hx t ht)⟩

theorem js : ∀ t ∈ I, Push.Jacobian l.g t (x t) 1 :=
  fun t ht => l.jac t (sub ht) _ (hx t ht)

theorem es : ∀ t ∈ I, Push.Error l.g crank motor t (x t) slack :=
  fun t ht => l.error t (sub ht) _ (hx t ht)

variable [DryFlow] [Ignition]

theorem gap : ∀ t ∈ I, VGap column crank slack t (x t) :=
  fun t ht => Ignition.start t (sub ht) _ (hx t ht)

theorem tracks (h : x.Tracks I dust column) : (x.map l.g).Tracks I slack motor :=
  (((h.weaken key.2).vgap (gap sub hx)).map (l.regular sub hx) (l.js sub hx)
    (l.es sub hx)).weaken key.1.le

theorem calm [i : I.OrdConnected] (h : x.Tracks I dust column) {b : ℝ}
    (c : (x.map l.g).Calm I slack motor b) : x.Calm I dust column b :=
  ((((h.weaken key.2).vgap (gap sub hx)).calm_of_map i (l.regular sub hx)
    (l.js sub hx) (l.es sub hx) (c.weaken key.1.le le_rfl)).vgap
    (fun t ht => (gap sub hx t ht).symm)).weaken key.2 (by rw [one_pow, one_mul])

omit hx in
theorem along {q : CTrail} (h : q.Along I dust column)
    (hq : ∀ t ∈ I, ‖q.x t‖ ≤ nest) : (q.map l.g).Along I slack motor :=
  (((h.weaken key.2).vgap (gap sub hq)).map (l.regular sub hq) (l.js sub hq)
    (l.es sub hq)).weaken key.1.le

end Loupe

end

/-! ### Changing to aperture coordinates for transit -/

open DryFlow

section
variable [Scale] [Params] {x : Bike} {s t : 𝓡}

/-- Rear-view in aperture units. -/
def pipe (x : Bike) : Bike where
  val t := Rc⁻¹ • x t
  d t := Rc⁻¹ • x.d t

variable [DryFlow]

theorem passage [FarApart] {I : Set 𝓡} (reg : x.Reg I) (sub : I ⊆ life)
    (ok : ∀ t ∈ I, x t ∈ arena)
    (err : ∀ t ∈ I, ‖rb powerM‖ ≤ ‖pipe x t‖ → ‖x.d t - column t (x t)‖ ≤ dust) :
    Passage powerM dry (pipe x) I where
  inside t ht := arena_region (sub ht) (ok t ht)
  late _ ht := (sub ht).1
  smooth := ⟨(NearlyInternalOn.const _).smul reg.ni, (NearlyInternalOn.const _).smul reg.ni_d,
    fun t ht => (reg.deriv t ht).const_smul Rc⁻¹⟩
  err t ht h := by
    have e : dry (t, pipe x t) = Rc⁻¹ • column t (x t) :=
      (inv_smul_smul₀ Slot.Rc_pos.ne' _).symm
    rw [e, pipe, ← smul_sub]
    trop [err t ht h]

variable [Cap.Modulation] [Cap.Ornament] [DryLaw]

theorem lin (r : (t, pipe x t) ∈ region) (h : AsymptoticVector3) :
    clin column x t h = clin (Function.curry dry) (pipe x) t h := by
  rw [clin_eq_dirDerivWithin, clin_eq_dirDerivWithin]
  have f : RegularAt (Function.curry dry t) (pipe x t) :=
    (DryLaw.sheltered.reg.regAt (op_region.mem_nhds r)).comp ((RegularAt.const t).prod .id)
  have c := (HasRegularDerivAlongAt.const Rc⁻¹).smul (HasRegularDerivAlongAt.id (x := x t) (v := h))
  have d := ((HasRegularDerivAlongAt.const Rc).smul (c.after _ f)).eqn
  rw [zero_smul, zero_add, zero_smul, zero_add, dirDerivWithin_smul_dir,
    smul_inv_smul₀ Slot.Rc_pos.ne'] at d
  exact d

theorem calm_outer (p : Passage powerM dry (pipe x) (Icc s t))
    (h : ∀ r ∈ Icc s t, ‖rb powerM‖ ≤ ‖pipe x r‖) :
    x.Calm (Icc s t) dust column growth := by
  intro a ha b hb y l
  refine DryLaw.sheltered.post p h a ha b hb y ⟨l.toReg, fun r hr => ?_⟩
  rw [← lin (p.inside r (ordConnected_Icc.uIcc_subset ha hb hr))]
  exact l.err r hr

open Keel

theorem card [FarApart] [Keel] [Film] [Plaza] : BoreCard where
  room {a b x} _ sub track ok rim clearance width := by
    have cmp (t) (ht : t ∈ Icc a b) (e : ‖rb powerM‖ ≤ ‖pipe x t‖) :
        VGap v column dust t (x t) := by
      refine Plaza.bare (sub ht) (ok t ht) (.inr ?_)
      change _ ≤ ‖Rc⁻¹ • x t‖ at e
      have w : ‖dRad‖ ≤ nest := by rw [nest, radius_eq]; tfast
      trop [e, w]
    have p := passage track.toReg sub ok (fun t ht e => by
      rw [track.zero ht]
      exact (cmp t ht e).1)
    have norm : ‖rb powerM‖ < ‖rf‖ := by rw [radius_eq]; tfast
    have room := DryLaw.sheltered.room p ⟨norm, by tfast, clearance, width, rim⟩
    have far := fun t ht => (norm.trans (room t ht).away).le
    exact ⟨((calm_outer p far).vgap
      (fun t ht => (cmp t ht (far t ht)).symm)).weaken (by tfast) le_rfl, room⟩

end

public theorem boreCard_step :
    WStep (FarApart Plaza DryLaw) (: BoreCard) := by
  filter_upwards
  intros
  exact card

/-! ### Splicing -/

section
variable [Scale]

/-- Bill on paths staying outer, and on paths joining any two
inner points, means bill on the whole path. By the ultrametric
suffices to join any point to a single inner point; get there
in two hops by passing through the first crossing. -/
theorem piecewise {I : Set 𝓡} {q : CTrail} {B : ℝ}
    {f : 𝓡 → 𝓡} {r : 𝓡}
    (i : I.OrdConnected) (h : NearlyInternalOn f I)
    (outer : ∀ a b, Icc a b ⊆ I →
      (∀ t ∈ Icc a b, r ≤ f t) → q.Bill (Icc a b) B)
    (inner : ∀ a b, a ≤ b → Icc a b ⊆ I →
      f a ≤ r → f b ≤ r → q.Bill (Icc a b) B) :
    q.Bill I B := by
  have direct {a b} (ha : a ∈ I) (hb : b ∈ I) (pa : f a ≤ r) (pb : f b ≤ r) :
      q.Bill (uIcc a b) B := by
    rcases le_total a b with le | le
    · rw [uIcc_of_le le]
      exact inner _ _ le (i.out ha hb) pa pb
    · rw [uIcc_comm, uIcc_of_le le]
      exact inner _ _ le (i.out hb ha) pb pa
  intro a ha b hb
  by_cases m : ∀ t ∈ I, r ≤ f t
  · have sub := i.uIcc_subset ha hb
    exact outer _ _ sub (fun t ht => m t (sub ht)) a left_mem_uIcc b right_mem_uIcc
  push Not at m
  obtain ⟨c, hc, l⟩ := m
  have via t (ht : t ∈ I) : q.Bill (uIcc t c) B := by
    rcases le_total (f t) r with p | p
    · exact direct ht hc p l.le
    obtain ⟨s, hs, e, before⟩ := (h.mono (i.uIcc_subset ht hc)).neg.hit
      (neg_le_neg p) (neg_le_neg l.le)
    have hs' := i.uIcc_subset ht hc hs
    have pre : q.Bill (uIcc t s) B :=
      outer _ _ (i.uIcc_subset ht hs') (fun u hu => neg_le_neg_iff.mp (before u hu))
    exact pre.append (direct hs' hc (neg_injective e).le l.le)
  exact um_trans (via b hb c right_mem_uIcc b left_mem_uIcc)
    (via a ha a left_mem_uIcc c right_mem_uIcc)

wvariable FarApart Cap.Modulation Cap.Ornament Event

theorem through (l : Loupe) {s : 𝓡} (hs : s ∈ driveTime)
    {r : ℝ} (hr : r = 0 ∨ 1 ≤ r) {x : AsymptoticVector3} (hx : r ≤ ‖x‖) (m : ‖x‖ ≤ nest) :
    r ≤ ‖l.g s x‖ ∧ ‖l.g s x‖ ≤ nest := by
  have k := l.near s hs x m
  refine ⟨?_, by trop [m, k, nest_gt]⟩
  rcases hr with rfl | ge
  · exact norm_nonneg _
  trop [hx, ge, k]

wvariable Repertoire Ignition DryLaw

theorem price {I : Set 𝓡} {r} : Glide regular I r → (r = 0 ∨ 1 ≤ r) →
    LogZone column (driveTime ∩ I) (fun _ x => x ∈ arena ∧ r ≤ ‖x‖) dust (logCost 166) := by
  intro glide hr s t _ sub q h place
  have p {a b} (j : Icc a b ⊆ Icc s t) :=
    passage (h.mono j).track.toReg
      (fun _ hz => driveLife (sub (j hz)).1)
      (fun z hz => (place z (j hz)).1)
      (fun z hz _ => h.track.err z (j hz))
  refine piecewise (r := rb powerM) ordConnected_Icc
    (ni_cmag.after (p Subset.rfl).smooth.ni) ?_ ?_
  · intro a b j rim
    have far z hz := (norm_mono (cpowN_pos _).le (rim z hz)).trans_eq (norm_cmag _)
    exact ((h.mono j).bill (calm_outer (p j) far)).weaken (by tfast)
  · intro a b le j ha hb
    obtain ⟨l⟩ := Ignition.loupe
    have c := DryLaw.sheltered.confines (p j) (norm_mono_cmag ha) (norm_mono_cmag hb)
    have m z (hz : z ∈ Icc a b) : ‖q.x z‖ ≤ nest := by
      have v : ‖Rc⁻¹ • q.x z‖ ≤ _ := c z hz
      trop [v]
    have d := fun z hz => (sub (j (a := z) hz)).1
    have bill := updraft glide le (j.trans sub)
      (l.along d (h.mono j) m)
      (fun z hz => through l (d z hz) hr (place z (j hz)).2 (m z hz))
    exact bill.of_gauge (by tfast) rfl

end

/-! ## Entering capture for column paths -/

open MovingLoop

section
variable [p : Params] [FarApart]

/-! ### Fence just outside the capture range

Close enough to keep the unmodulated cap's strength moderate, so
the small modulation error is well within the capture tolerance.
-/

theorem tolerance_le [Score] [Ready] : je (-0.001) ≤ Capture.error powerM := by
  apply Real.exp_le_exp.mpr
  apply le_trans _ (mul_le_mul_of_nonpos_left Capture.cap_sub.le
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left (add_le_add_left Ready.bound_real _) (by norm_num)) (by tfast))
  tfast

variable [Scale]

abbrev fence := cpowN (Ex.Rc + Capture.tailExp)

theorem fenceNest : ‖fence‖ ≤ nest := by rw [nest, radius_eq]; tfast

theorem weak {x : AsymptoticVector3} (hx : ‖x‖ ≤ ‖fence‖) : strength x ≤ je 0.002 := by
  have w : ‖Rc⁻¹ • x‖ ≤ Real.exp Capture.tailExp := by trop [hx]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) w powerM)
    (show 0 ≤ ‖Rc‖ * ‖Cap.base‖ by positivity)).trans (by tfast)

variable [Score] [Ready]

theorem margin : ‖crossing powerM‖ < ‖fence‖ := by
  rw [norm_cpowN, norm_cpowN]
  exact Real.exp_lt_exp.mpr Capture.cap_margin

theorem goodStart [Session] {x y : AsymptoticVector3}
    (cone : Cone x 101) (near : ‖y - x‖ ≤ je (-0.5)) :
    Capture.Start powerM y := by
  have w : Cone y 100 :=
    Cone.shift cone (near.trans (by tfast)) (by decide) (by decide)
  constructor
  · apply (pow_le_pow_left₀ (norm_nonneg _) w.1 _).trans
    apply (pow_le_pow_right₀ (by tfast) (Nat.add_le_add_right Ready.bound 2)).trans
    exact le_trans (by tfast) (Real.exp_le_exp.mpr Capture.cap_half)
  · simpa only [Nat.cast_ofNat] using w.2

/-! ### Comparison and capture -/

open Cap.Ornament Cap.Modulation

wvariable Repertoire Cap.Ornament Tempo Capture.Match Cap.Modulation

theorem align {s} (hs : s ∈ accelTime) {x : AsymptoticVector3} (hx : ‖x‖ ≤ ‖fence‖) :
    VGap motor (Capture.model crown.shape) (Capture.error powerM) s x := by
  have h := accelDrive hs
  have m := mem_closedBall_zero_iff.mpr (hx.trans fenceNest)
  have r := (motorReg h).regAt (homeOpen.mem_nhds m)
  let fac := beat s * (1 - weaken powerM * play s)
  have e : Capture.model crown.shape s - motor s =
      fun y => (fac - f s) • fan y := by
    funext y
    rw [Pi.sub_apply, Capture.model, ← Repertoire.coda s hs, mul_smul, motor,
      Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub, kick_eq, sub_smul]
    rfl
  have j := (JetBound.const (fac - f s)).smul (fanJet h m)
  have cost : ‖fac - f s‖ * (logCost 171 * max 1 (strength x)) ≤ je (-0.001) := by
    have a : ‖f s - fac‖ ≤ je (-0.005) := Capture.Match.near s
    rw [norm_sub_rev]
    trop [a, weak hx]
  exact (VGap.of_jetNorm_sub (e.symm ▸ j) r.diff zero_lt_one (cost.trans tolerance_le)
    ((div_one _).trans_le (cost.trans tolerance_le))).symm

wvariable Session Playback Capture.Active DryFlow Ignition

theorem within_fence
    {x : Bike} (hx : x.Tracks accelTime dust column)
    (cone : Cone (x ChargingGeometry.entry) 101)
    {t} (ht : t ∈ accelTime)
    (fenced : ∀ s ∈ Icc ChargingGeometry.entry t, ‖x s‖ ≤ ‖fence‖) :
    (∀ s ∈ Icc ChargingGeometry.entry t, ‖x s‖ < ‖fence‖) ∧
      x.Calm (Icc ChargingGeometry.entry t) dust column (large 270) := by
  have sub : Icc ChargingGeometry.entry t ⊆ accelTime := Icc_subset_Icc le_rfl ht.2
  have d := sub.trans accelDrive
  have m := fun s hs => (fenced s hs).trans fenceNest
  obtain ⟨l⟩ := Ignition.loupe
  let y := x.map l.g
  have near s hs : ‖y s - x s‖ ≤ je (-0.5) := l.near s (d hs) _ (m s hs)
  have gap := fun s hs => align (sub hs)
    (show ‖y s‖ ≤ ‖fence‖ by trop [near s hs, fenced s hs])
  have w : slack ≤ Capture.error powerM := le_trans (by tfast) tolerance_le
  have le := left_mem_Icc.mpr ht.1
  have len : ‖t - ChargingGeometry.entry‖ ≤ 1 := by
    trop [slow_norm (slow_life (accelLife ht)), slow_norm (slow_life (accelLife (sub le)))]
  obtain ⟨bound, calm⟩ := Capture.Active.capture crown.shape Capture.cap_high Capture.cap_sub
    Capture.cap_major ht.1 len y (goodStart cone (near _ le))
    (((l.tracks d m (hx.mono sub)).weaken w).vgap gap)
  constructor
  · intro s hs
    have b := Arch.norm_le (bound s hs)
    rw [norm_cmag] at b
    have c := b.trans_lt margin
    trop [c, near s hs]
  · exact l.calm d m (hx.mono sub)
      ((calm.vgap (fun s hs => (gap s hs).symm)).weaken w (by tfast))

wvariable DryLaw TargetCone

theorem closed : ColumnLaw where
  log := price
  capture x hx cone := by
    rw [TargetCone.eq] at cone
    have fenced : ∀ t ∈ accelTime, ‖x t‖ ≤ ‖fence‖ := by
      have h := hx.ni
      rw [accelTime, ← uIcc_of_le accelDates] at h ⊢
      intro t ht
      refine (h.bootstrap (cone.1.trans (by tfast)) ?_ t ht).le
      rw [uIcc_of_le accelDates]
      intro s hs
      rw [uIcc_of_le hs.1]
      exact fun ok => (within_fence hx cone hs ok).1 s (right_mem_Icc.mpr hs.1)
    exact ⟨fun t ht => (fenced t ht).trans (by tfast),
      (within_fence hx cone (right_mem_Icc.mpr accelDates) fenced).2⟩

end

public theorem column_step :
    WStep (FarApart Repertoire Ignition DryLaw TargetCone Capture.Active
        Tempo Playback Capture.Match Ready) (: ColumnLaw) := by
  filter_upwards
  intros
  exact closed

end HarmonicTransfer.Guard

end

end OAI.MathematicalPhysics.NavierStokes
