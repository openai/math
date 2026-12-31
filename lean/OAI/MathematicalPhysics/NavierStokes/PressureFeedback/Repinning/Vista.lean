module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Probe
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Glass
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.TransfersOfClockEstimates
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior

import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam

/-! # From motion to aperture fees

* Cavity derivative commutator
* Exposure (shuttered, cropping and plot estimates)
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField PressureFeedback Ports Set
open scoped FastCol

variable [Scale]

open MovingDomain Filter Metric
open scoped Topology Matrix Matrix.Norms.Elementwise

local notation "ST" => 𝓡 × AsymptoticVector3

/-! ## Cavity signal

Apply the steady-probe estimates through the aperture clock, after
restricting to times of cavity clearance. Commutation with a reader
then gives the reservoir-priced derivative commutator for the port,
without temporal price information about the instantaneous source read
with its differentiated label density.
-/

section

variable [p : Params]

open scoped Fast
open VJet Slot

variable {c : MovingDomain.Clock} {S K : Set ST} {Y m n : ST → AsymptoticVector3}
    {r : ST → AsymptoticMatrix3} {G B : ℝ}

theorem steady_receiveAt [FarApart] (hg : Return.fee 270 ≤ G) (x) :
    Steady (receiveAt · x) (-boost) G where
  reg := (((RegularOn.const _).sub RegularOn.id).smul (.const _)).add (.const _)
  slope t := by
    have h := ((hasDerivAt_id' t).const_sub 1).smul_const boost
    rw [neg_smul, one_smul] at h
    exact (h.add_const _).deriv
  speed := le_trans (by rw [norm_neg, norm_boost, Slot.axial, vStar_eq]; tfast) hg

/-! ### Restrict to times of clearance

Also restrict the geometry and pricing. This matters since the expensive
briskness condition is only required on those times.
-/

variable {I : Set 𝓡}
local notation "R" => Prod.fst ⁻¹' I

section
omit [Params]

theorem Source.restrict (hm : Source S K m) : Source (S ∩ R) (K ∩ R) m :=
  ⟨hm.reg.mono inter_subset_left, fun _ hp h => ⟨hm.inside hp.1 h, hp.2⟩⟩

theorem screen_sub : (screen (c.restrict I) (S ∩ R)).Sub (screen c S) :=
  ⟨inter_subset_left, fun _ => subset_rfl⟩

theorem Reservoir.restrict (w : Reservoir c S K Y m n r B) :
    Reservoir (c.restrict I) (S ∩ R) (K ∩ R) Y m n r B where
  reg := w.reg.mono inter_subset_left
  inside _ hp h := ⟨w.inside hp.1 h, hp.2⟩
  eqn := w.eqn.mono inter_subset_left
  low := w.low.restrict screen_sub
  flux := w.flux.restrict screen_sub

theorem Reserve.restrict (w : Reserve c S K Y m n r B) :
    Reserve (c.restrict I) (S ∩ R) (K ∩ R) Y m n r B :=
  ⟨w.toReservoir.restrict, w.dot_low.restrict screen_sub, w.dot_flux.restrict screen_sub⟩

end

theorem knock_restrict : EqOn (knock S Y m) (knock (S ∩ R) Y m) I := by
  intro t ht
  have e : MovingDomain.fibre (S ∩ R) t = MovingDomain.fibre S t :=
    Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, ht⟩⟩
  have b : MovingDomain.freeze (MovingDomain.denPush2 (S ∩ R) Y m) t =
    MovingDomain.freeze (MovingDomain.denPush2 S Y m) t :=
    congrArg (fun D => MovingDomain.denPush D (MovingDomain.freeze Y t) (MovingDomain.freeze m t)) e
  rw [knock, knock, beam, beam, b]

theorem Spot.restrict (h : Spot c S K Y G) (sub : I ⊆ c.dom) (ok : (c.restrict I).OK) :
    Spot (c.restrict I) (S ∩ R) (K ∩ R) Y G := by
  have i : MovingDomain.Inlage I (S ∩ R) (K ∩ R) := by
    rw [show R = (I ×ˢ (univ : Set AsymptoticVector3)) from Set.ext fun _ =>
      ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩]
    exact h.inlage.restrict ok.openRep sub
  exact {
    travel := h.travel.mono i.op inter_subset_left
    inlage := i
    clock := ok
    dom := sub.trans h.dom
    same := fun hp g => ⟨h.same hp.1 g, ok.mem hp.2 g⟩
    geo := h.geo
    width := fun _ ht => h.width _ (sub ht)
    labels := fun _ hp => h.labels _ hp.1
    speed := h.speed.restrict screen_sub }

variable [FarApart] [HarmFrame] [HarmColShift]

/-! ### Cavity pricing, through the aperture -/

def collapse (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (t) := receiveScale (VJet.Reader.ball.apply highPort (f t))

theorem comm {f g : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hc : c.OK) (nf : NearlyInternalOn (Function.uncurry f) (c.dom ×ˢ VJet.cball))
    (ng : NearlyInternalOn (Function.uncurry g) (c.dom ×ˢ VJet.cball))
    (hf : ∀ x ∈ VJet.cball, MovingDomain.LineExtensionBound c (fun t => f t x) B)
    (h : ∀ x ∈ VJet.cball, MovingDomain.PathExtensionBound c
      (deriv (fun t => f t x) - fun t => g t x) B) :
    MovingDomain.PathExtensionBound c (deriv (collapse f) - collapse g) B := by
  have r := Reader.apply_deriv VJet.Reader.ball highPort hc nf hf
  let a t x := deriv (fun z => f z x) t
  refine (Hist.clm_one (Reader.pathExtensionBound_apply VJet.Reader.ball
    (f := a - g) highPort hc (r.1.sub ng) h)
    hc norm_receiveScale).congr hc fun t ht => ?_
  have p := ((Reader.lineExtensionBound_apply VJet.Reader.ball highPort nf hf).diff
    hc.sheet ht).hasDerivAt
  rw [r.2 t ht] at p
  have e : deriv (collapse f) t = collapse a t :=
    (receiveScale.hasFDerivAt.comp_hasDerivAt _ p).deriv
  beta_reduce
  rw [Pi.sub_apply, e, Pi.sub_apply, VJet.Reader.ball.apply_sub, map_sub]
  · rfl
  · exact r.1.comp ((NearlyInternalOn.const t).prod NearlyInternalOn.id) fun _ hx => ⟨ht, hx⟩
  · exact ng.comp ((NearlyInternalOn.const t).prod NearlyInternalOn.id) fun _ hx => ⟨ht, hx⟩

variable [NearlyInternal.ColKernelTheory] (h : Spot c S K Y G)
include h

omit [FarApart] [HarmFrame] [HarmColShift] in
theorem knock_ni (hw : MovingDomain.Lading c.dom S m) :
    NearlyInternalOn (fun p => beam .leray S Y m p.1 (receiveAt p.1 p.2)) (c.dom ×ˢ VJet.cball) :=
  (reg_beam hw h.travel .leray).ni.comp
    (f := fun p : ST => (p.1, receiveAt p.1 p.2)) (by unfold receiveAt Slot.center; fun_prop)
    fun _ hp => ⟨hp.1, trivial⟩

theorem knock_full (sep : Hollow S Y c.dom) (hm : Source S K m)
    (w : Reservoir c S K Y m n r B) :
    MovingDomain.LineExtensionBound c (knock S Y m) (tariff G * B) ∧
    (Reserve c S K Y m n r B →
      MovingDomain.PathExtensionBound c (knock S Y m) (tariff G * B) ∧
      (Brisk c S Y G →
        MovingDomain.PathExtensionBound c
          (deriv (knock S Y m) - knock S Y (MovingDomain.dot m)) (tariff G * B))) := by
  have ni := knock_ni h (hm.lading h.inlage)
  have away x (hx : x ∈ VJet.cball) t (ht : t ∈ c.dom) : Separated S Y t (receiveAt t x) pad := by
    intro y hy
    have u := sep _ hy ht
    rw [receive_clear hx u]
    exact le_trans (by tfast) u
  choose g loan hist eq using fun x => h.probe hm w (steady_receiveAt h.geo x) .leray
  have e x hx : EqOn _ _ c.dom := fun t ht => eq x t ht (away x hx t ht)
  have weak x hx := (loan x).congr (e x hx)
  refine ⟨lineExtensionBound_receive (u := id) ni weak, fun hr =>
    ⟨pathExtensionBound_receive (u := id) h.clock ni (fun x hx => (hist x hr).congr h.clock (e x hx)),
      fun hb => ?_⟩⟩
  let f m t := beam .leray S Y m t ∘ receiveAt t
  exact comm (f := f m) (g := f (MovingDomain.dot m)) h.clock ni
    (knock_ni h ((hm.lading h.inlage).cd _)) weak fun x hx =>
    h.comm_probe hm hr hb (steady_receiveAt h.geo x) (away x hx) .leray

theorem Spot.cavity (sub : I ⊆ c.dom) (ok : (c.restrict I).OK) (sep : Hollow S Y I) :
    CavityRates c S K Y G I := by
  have s := h.restrict sub ok
  have g : Hollow (S ∩ R) Y I := fun _ hp => sep _ hp.1
  exact {
    weak := fun hm w => (knock_full s g hm.restrict w.restrict).1.congr knock_restrict
    history := fun hm w =>
      ((knock_full s g hm.restrict w.restrict.toReservoir).2 w.restrict).1.congr ok knock_restrict
    comm := fun hm w hb =>
      (((knock_full s g hm.restrict w.restrict.toReservoir).2 w.restrict).2 hb).congr ok fun _ ht =>
        congrArg₂ (· - ·)
          (knock_restrict.eventuallyEq_of_mem (ok.openRep.isOpen.mem_nhds ht)).deriv_eq
          (knock_restrict ht) }

end

/-! ## Motion to emission

Shuttered estimates from the general reservoir-priced probes.
The temporal histories assemble on fixed aperture labels.
Spatial windows use harmonic interior estimates on the full
separated buffers. This yields the exposure API.
-/

/-! ### Temporal jets at a distant point -/

theorem jet_gather {U : Set 𝓡} {S : Set ST} {f : ST → 𝓡} {R B : ℝ}
    (hf : MovingDomain.Lading U S f) (hR : 0 ≤ R) (hl : ∀ q ∈ S, ‖q.2‖ ≤ R)
    (hb : 0 ≤ B) {t} (ht : t ∈ U)
    {P} (hj : ∀ y, (t, y) ∈ S → JetBound P (fun s => f (s, y)) t B) :
    JetBound P (gather S f) t (R ^ 3 * B) := by
  refine ⟨(reg_gather hf).regAt (hf.op_base.isOpen.mem_nhds ht), fun vs hv => ?_⟩
  rw [cds_gather hf ht]
  refine norm_spaceIntegral_le (gather_space (hf.cds _) ht).1 hR ?_ ?_
  · exact fun y hy => indicator_of_notMem (fun h => hy.not_ge (hl (t, y) h)) _
  · intro y
    unfold MovingDomain.freeze
    by_cases hy : (t, y) ∈ S
    · rw [indicator_of_mem hy, ← (hf.reg.regAt (hf.isOpen.mem_nhds hy)).cds_left]
      exact (hj y hy).bound _ hv
    · rwa [indicator_of_notMem hy, norm_zero]

/-- At a distant observation point, integrate fixed-label temporal jets. -/
public theorem beam_far [NearlyInternal.ColKernelTheory]
    (L : Lens) {U S K Y} (hi : MovingDomain.Inlage U S K)
    (hy : MovingDomain.Travel S Y) {R} (hR : 0 ≤ R) (hl : ∀ q ∈ S, ‖q.2‖ ≤ R)
    {r} (hyj : Batch S r Y 1) {m} (hm : Source S K m)
    {B} (hb : 0 ≤ B) (hmj : Batch S r m B)
    {x : AsymptoticVector3} (hx : 1 < ‖x‖) :
    RegularOn (fun t => beam L S Y m t x) U ∧
      ∀ t ∈ U, JetBound (closedBall 0 r) (fun s => beam L S Y m s x) t (R ^ 3 * B) := by
  have h := hm.lading hi
  refine ⟨(reg_beam h hy L).comp (f := fun t => (t, x)) (by fun_prop) (fun _ ht => ⟨ht, trivial⟩),
    fun t ht => ?_⟩
  have hn {p} (hp : p ∈ S) : ‖x - Y p‖ = ‖x‖ :=
    um_sub_eq_left ((hyj.jet hp).norm.trans_lt hx)
  have he {p} (hp : p ∈ S) : 1 ≤ ‖x - Y p‖ := (hn hp).symm ▸ hx.le
  have hn' : 0 ≤ R ^ 3 * B := by positivity
  let b (i j) := weigh S (L.kernel i j ∘ sightline (fun _ => x) Y) m j
  refine JetBound.pi hn' fun i => (JetBound.sum (s := Finset.univ) (F := b i) hn' ?_).congr ?_
  · intro j _
    have g := L.polished i j
    have f := g.reg.comp ((RegularOn.const x).sub hy.reg)
      (fun _ hp => norm_pos_iff.mp (one_pos.trans_le (he hp)))
    refine jet_gather (lading_test h f j) hR hl hb ht fun y hy => ?_
    have hm := (hmj.jet hy).apply j
    have hk := g.jet one_pos le_rfl (he hy)
    rw [hn hy, inv_one, one_pow] at hk
    have hw := (JetBound.const x).sub (hyj.jet hy)
    rw [max_eq_left hx.le] at hw
    have hc := hk.comp (f := fun s => x - Y (s, y))
      (hw.map.mono fun _ hv => mem_closedBall_zero_iff.mpr hv)
    exact (hc.mul hm).mono (le_of_eq (one_mul B))
  · exact eventually_of_mem (h.op_base.isOpen.mem_nhds ht) fun _ hs =>
      beam_kernel h hy (fun _ hp => he hp) one_pos hs L i

/-! ### Diagnosis through negative-price probes -/

variable [p : Params]
open TwoRegionControl
open scoped Fast

section
open VJet Slot

variable {S K : Set ST} {Y m n : ST → AsymptoticVector3}
    {r : ST → AsymptoticMatrix3} {A G B : ℝ}

section
omit [Params]

theorem flux_zero : flux Y 0 = 0 :=
  funext fun _ => Matrix.zero_mul _

theorem drain_zero : drain 0 = 0 :=
  funext fun _ => funext fun _ => cdiv_const univ 0 _

theorem direct {c} (l : MovingDomain.LineExtensionBound (screen c S) m B)
    (dl : MovingDomain.LineExtensionBound (screen c S) (MovingDomain.dot m) B) :
    Reserve c S K Y m m 0 B where
  reg := .const 0
  inside := .zero
  eqn := by rw [drain_zero, add_zero]; exact fun _ _ => rfl
  low := l
  flux := by rw [flux_zero]; exact (LineExtensionBound.zero _).mono l.nonneg
  dot_low := dl
  dot_flux := by
    rw [flux_zero]
    exact .of_zero l.nonneg fun _ _ => dirDerivWithin_const 0 _

end

variable [FarApart] [NearlyInternal.ColKernelTheory]
variable {d : Dial} {U : Set 𝓡} {χ : 𝓡 → 𝓡}

section
variable (L : Lens) (pay : Shutter d U χ A)
    (h : Spot (d.clock.restrict U) S K Y G)
    (hm : Source S K m)
    (hw : Reserve (d.clock.restrict U) S K Y m n r B)

include h hm hw

theorem bound {t x} (ht : t ∈ U) (sep : Separated S Y t x pad) :
    ‖beam L S Y m t x‖ ≤ tariff G * B := by
  obtain ⟨_, g, _, e⟩ := h.probe hm hw.toReservoir (Steady.const h.pos.le x) L
  rw [e t ht sep]
  exact g.bound ht

include pay

theorem window {t D a} (ht : t ∈ hours) (ha : pad ≤ a)
    (sep : ∀ x ∈ D, Separated S Y t x a) :
    Window (expose L S Y m χ t) D a (A * (tariff G * B)) := by
  have n : 0 ≤ tariff G * B := mul_nonneg (pow_nonneg h.pos.le _) hw.low.nonneg
  by_cases z : χ t = 0
  · rw [expose, z, zero_smul]
    exact Window.zero _ _ (mul_nonneg pay.hist.nonneg n)
  have u := pay.active t ht z
  have hp : 0 < pad := inv_pos.mpr (Real.exp_pos _)
  let f := beam L S Y m t
  have l := hm.lading h.inlage
  have rf : Regular f := regular_beam_slice l h.travel L u
  refine ⟨(RegularOn.const _).smul (rf.mono (subset_univ _)), fun x _ => ?_, fun x hx => ?_⟩
  · exact (cdiv_smul_post f (χ t) x).trans
      (smul_eq_zero_of_right _ (congrFun (cdiv_beam l h.travel L u) x))
  · have away y (hy : y ∈ ball x a) : Separated S Y t y pad := by
      intro w hw
      refine ha.trans (not_lt.mp fun k => (sep x hx w hw).not_gt ?_)
      exact um_trans_lt (um_symm_lt ((dist_eq_norm _ _).symm.trans_lt hy)) k
    apply JetBound.smul ((JetBound.const (χ t)).mono (pay.hist.val.bound ht))
    exact NearlyInternal.cjet_harmonic_vector (hp.trans_le ha) (rf.mono (subset_univ _))
      (fun y hy => clap_beam l h.travel L u (away y hy) hp)
      (fun y hy => bound L h hm hw u (away y hy))

variable [HarmFrame] [HarmColShift] [Return.Baseline]

theorem invoice (hd : d.OK)
    (safe : ∀ q ∈ S, Safe q.1 (Y q)) :
    Exposed d (expose L S Y m χ) (tariff G * A * B) := by
  have sep {t x} (hx : x ∈ watch t) : Separated S Y t x pad :=
    fun _ hy => ((safe _ hy).clear hx).le
  have joints : Joint (expose L S Y m χ) := by
    let T := {q : ST | q.1 ∈ U ∧ q.2 ∈ watch q.1}
    have ne := reg_beam (hm.lading h.inlage) h.travel L
    exact Asymptotic.NIOn.cloak
      (pay.hist.val.ni.comp NearlyInternalOn.id.fst (fun _ hp => hp.1)) (T := T)
      (fun _ hp nz => ⟨pay.active _ hp.1 nz, hp.2⟩)
      (ne.ni.mono fun _ hp => ⟨hp.1, trivial⟩)
      (fun _ hp => bound L h hm hw hp.1 (sep hp.2))

  have probe {X v} (hx : Steady X v G) :
      ∃ g, MovingDomain.PathExtensionBound d.clock g (A * (tariff G * B)) ∧
        ∀ t ∈ hours, X t ∈ watch t → expose L S Y m χ t (X t) = g t := by
    obtain ⟨_, _, r, e⟩ := h.probe hm hw.toReservoir hx L
    refine ⟨_, Hist.cloak (hf := pay.hist) hd.clock h.clock h.dom pay.active
      (r hw), fun t ht hw => ?_⟩
    rw [expose, Pi.smul_apply]
    by_cases z : χ t = 0
    · rw [z, zero_smul, zero_smul]
    · rw [e _ (pay.active _ ht z) (sep hw)]

  rw [mul_comm _ A, mul_assoc]
  apply joints.exposed hd
  · exact fun t ht hs => smul_eq_zero_of_left (pay.mute t ht hs) _
  · intro x hx
    obtain ⟨_, r, e⟩ := probe (Steady.const h.pos.le (sendAt x))
    exact r.congr hd.clock fun t ht => e t ht (watch_send hx)
  · intro x hx
    obtain ⟨_, r, e⟩ := probe (steady_receiveAt h.geo x)
    exact (hd.phi_pathExtensionBound r).congr hd.clock fun _ ht => e _ (phi_hours ht)
      (watch_receive (mem_image_of_mem _ ht) hx)
  · intro t ht
    apply window L pay h hm hw (swTime_hours ht) (by tfast)
    rintro _ ⟨_, hx, rfl⟩ y hy
    exact (side_clear hx (safe _ hy).here).ge
  · intro t ht
    exact window L pay h hm hw (parentTimes_hours ht) le_rfl fun _ hx =>
      sep (watch_parent ht hx)

end

theorem rates [HarmFrame] [HarmColShift] [Return.Baseline] (hd : d.OK)
    (h : Spot (d.clock.restrict U) S K Y G)
    (safe : ∀ q ∈ S, Safe q.1 (Y q))
    (L : Lens) (pay : Shutter d U χ A) :
    ExposureRates (d.clock.restrict U) S K Y G d L χ A where
  reserve := fun hm hr => invoice L pay h hm hr hd safe
  direct := fun hm l dl => invoice L pay h hm (direct l dl) hd safe

end

/-! ### Cropping -/

section
open Return

theorem Exposed.mono [Baseline] {d : Dial} {b : Wind} {A B}
    (h : Exposed d b A) (hle : A ≤ B) : Exposed d b B where
  visible := h.visible
  cash := h.cash.mono hle

section

variable {S : Set (𝓡 × AsymptoticVector3)}
  {f : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {r M : ℝ} {c : MovingDomain.Clock}
omit [Params]

theorem dot_batch (h : Batch S r f M)
    (op : IsOpen S) (reg : RegularOn f S) (hr : 0 < r) :
    Batch S r (MovingDomain.dot f) (M / r) where
  stable := h.stable
  jet {t x} hp := by
    have j := (h.jet hp).dirDerivWithin_ball hr 1
    rw [norm_one, one_mul] at j
    have os : IsOpen {t | (t, x) ∈ S} :=
      op.preimage (continuous_id.prodMk continuous_const)
    exact j.congr ((os.eventually_mem hp).mono fun _ ht =>
      ((reg.regAt (op.mem_nhds ht)).dirDerivWithin_left _).symm)

theorem batch_lineExtensionBound (h : Batch S r f M)
    (op : IsOpen S) (reg : RegularOn f S) (hm : 0 ≤ M)
    (hc : c.OK) (time : ∀ p ∈ S, p.1 ∈ c.dom) (span : ∀ t ∈ c.dom, c.span t < r) :
    MovingDomain.LineExtensionBound (screen c S) f M := by
  apply Loan.of_screen hc time hm reg.ni
  intro t x hp w hw
  have ht : t ∈ c.dom := time _ hp
  have os : IsOpen {t | (t, x) ∈ S} :=
    op.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨a, ha, he⟩ := MovingDomain.exists_dilator ((hc.norm_le ht hw).trans_lt (span _ ht))
  have stay (z) (hz : z ∈ MovingDomain.slit) :=
    h.stable hp (le_trans (hc.same_slit ht hw hz) (span _ ht).le)
  exact MovingDomain.fare_of_cjet (reg.comp (RegularOn.id.prod (RegularOn.const x)) (fun _ => id))
    os stay (fun z hz => h.jet (stay z hz)) ha
    (mem_closedBall_zero_iff.mpr ((norm_smul ..).trans_le he.le))

end

variable [FarApart]

theorem width {d : Dial} (hd : d.OK) {t} (ht : t ∈ hours) :
    d.span t * fee 300 ^ 2 ≤ 1 := by
  apply (mul_le_mul_of_nonneg_right (hd.span_le t) (sq_nonneg _)).trans
  rw [div_mul_eq_mul_div, div_le_one hd.beacon_norm_pos, mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) (reach_le_one ht)).trans
    ((show _ ≤ fee 301 by tfast).trans hd.beacon.le)

theorem short {d : Dial} (hd : d.OK)
    {U S K} (sub : U ⊆ hours) (ok : (d.clock.restrict U).OK)
    (i : MovingDomain.Inlage U S K) {M} (hm : 0 ≤ M)
    {f} (reg : RegularOn f S) (h : Batched S f M) :
    MovingDomain.LineExtensionBound (screen (d.clock.restrict U) S) f (fee 300 * M) ∧
    MovingDomain.LineExtensionBound (screen (d.clock.restrict U) S)
      (MovingDomain.dot f) (fee 300 * M) := by
  have span (t) (ht : t ∈ (d.clock.restrict U).dom) :
      (d.clock.restrict U).span t < (fee 300)⁻¹ := by
    rw [fee, ← Real.exp_neg]
    exact hd.span_small (sub ht)
  have dot := dot_batch h i.op.isOpen reg (inv_pos.mpr (Real.exp_pos _))
  rw [div_eq_inv_mul, inv_inv] at dot
  exact ⟨(batch_lineExtensionBound h i.op.isOpen reg hm ok (fun _ hp => i.time hp) span).mono
      (le_mul_of_one_le_left hm (by tfast)),
    batch_lineExtensionBound dot i.op.isOpen (reg.cds_univ i.op.isOpen [(1, 0)])
      (mul_nonneg (Real.exp_pos _).le hm) ok (fun _ hp => i.time hp) span⟩

end

/-! ### Plot estimate -/

omit p in
theorem near_norm {x y : AsymptoticVector3} (h : y ∈ ball x ‖x‖) : ‖x‖ ≤ ‖y‖ := by
  rw [mem_ball, dist_eq_norm] at h
  exact (um_eq_of_near h).ge

variable [FarApart] [Return.Baseline]

open TwoRegionControl Slot

theorem watch_far_or_late {t y} (h : Safe t y) {x} (hx : x ∈ watch t) :
    1 < ‖x - y‖ ∨ tBack ≤ t := by
  rcases hx with ⟨_, hx, rfl⟩ | ⟨⟨_, ht, rfl⟩, _⟩ | ⟨_, _, hx, rfl⟩ | ⟨ht, _⟩
  · rw [send_clear hx h.here]
    exact .inl radius_far
  · right
    exact (watch.back_lt.trans ((show (0.31 : 𝓡) < 0.99 by norm_num).trans
      (ExposureLaw.later (ExposureLaw.phi (mem_image_of_mem _ ht))))).le
  · rw [side_clear hx h.here]
    exact .inl Assembly.norm_rSide
  · exact .inr ht.1

theorem kernel_plot {t} {Y : 𝓡 → AsymptoticVector3} (hd : Disc Y) (hs : ∀ z, ‖z‖ < 1 → Safe t (Y z))
    (hsmall : ∀ z, ‖z‖ < 1 → tBack ≤ t → ‖Y z - Y 0‖ ≤ pad)
    {x} (hx : x ∈ watch t) {k} (hk : Polished k) :
    Disc (fun z => k (x - Y z)) := by
  have hp : 0 < pad := by tfast
  have hp' : pad ≤ 1 := by tfast
  have hy := hs 0 (by simp)
  have hr := hy.clear hx
  refine ((Disc.const x).sub hd).compose_cjet (A := pad⁻¹ ^ 3) (hp.trans hr) ?_
    (hk.reg.mono fun _ hy => norm_pos_iff.mp ((hp.trans hr).trans_le (near_norm hy))) ?_
  · intro z hz
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    rcases watch_far_or_late hy hx with h | h
    · exact (um_sub (hs z hz).here hy.here).trans h.le
    · exact (hsmall z hz h).trans hr.le
  · intro y hy
    exact (hk.jet hp hp' (hr.le.trans (near_norm hy))).mono_set
      fun _ hv => mem_closedBall_zero_iff.mpr (le_trans hv (near_norm hy))

/-! ### Conclusion -/

open Return

theorem exposures [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmColShift] :
    Exposures where
  cavity h := h.cavity
  rates hd _ _ _ _ _ h safe L _ _ pay := rates hd h safe L pay
  crop := by
    intro d hd U S K Y sub ok i tr labels safe y m B src hb hm χ A pay L
    have v := short hd sub ok i zero_le_one tr.reg y
    rw [mul_one] at v
    have spot : Spot (d.clock.restrict U) S K Y (fee 300) := {
      travel := tr
      inlage := i
      clock := ok
      dom := sub
      same := by
        intro t s x hx hs
        apply y.stable hx
        rw [fee, ← Real.exp_neg]
        exact le_trans hs (hd.span_small (sub (i.time hx))).le
      geo := by tfast
      width := fun _ ht => width hd (sub ht)
      labels := labels
      speed := v.2 }
    have s := short hd sub ok i hb src.reg hm
    refine ((rates hd spot safe L pay).direct src s.1 s.2).mono ?_
    rw [← mul_assoc, mul_right_comm _ A]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by tfast) pay.hist.nonneg) hb
  peered {U S K} hi {Y m} hy hm hs hyd hmd hsmall L χ := by
    have h z hz := (hm z hz).lading hi
    have hp : 0 < pad := by tfast
    refine ⟨fun z hz => .of_regular fun t _ => (RegularOn.const (χ t)).smul ?_, ?_⟩
    · by_cases ht : t ∈ U
      · exact regular_beam_slice (h z hz) (hy z hz) L ht
      · rw [beam_off (hy z hz) hi ht]; exact RegularOn.const _
    intro t _ x hx
    refine (Disc.const (χ t)).smul ?_
    by_cases ht : t ∈ U
    swap
    · exact (Disc.const 0).congr fun z hz => congrFun (beam_off (hy z hz) hi ht).symm x
    have sep (z) (hz : ‖z‖ < 1) : Separated S (Y z) t x pad :=
      fun y hy => ((hs z hz _ hy).clear hx).le
    let f i j z := backSlice S (Y z) (m z) (L.kernel i j) j t x
    refine Disc.pi fun i => (Disc.sum (s := Finset.univ)
      (f := fun j z => spaceIntegral (f i j z)) ?_).congr
      (fun z hz => (beam_kernel (h z hz) (hy z hz) (sep z hz) hp ht L i).symm)
    intro j _
    have hk := L.polished i j
    refine Disc.spaceIntegral ?_
      (fun z hz => backSlice_space (h z hz) (hy z hz) (sep z hz) hp hk.reg j)
    intro y
    unfold f backSlice
    by_cases hy : y ∈ MovingDomain.fibre S t
    · simp only [indicator_of_mem hy]
      exact (kernel_plot (hyd _ hy) (fun z hz => hs z hz _ hy)
        (fun z hz => hsmall z hz _ hy) hx hk).mul
        ((hmd _ hy).apply j)
    · simp only [indicator_of_notMem hy]
      exact Disc.const _

omit [Scale] p [FarApart] [Baseline] in
public theorem issue [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmColShift] :
    WStep (FarApart Baseline) (: Exposures) := by
  filter_upwards
  intros
  exact exposures

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
