module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.PortObservationStage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.Station
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Fare
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens.Purse
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Film


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PortObservation
open Analysis.AsymptoticField Set Filter Mesh Calendar PhysicalCascade RegularStages StableCascade
open scoped FastCol FastVector FastVJet
open PoseLine

set_option autoImplicit false

section
variable [Scale] [p : Params]
variable [Calendar] [SlotSession] [Width] [PoseLine] [Camera] [FrameRegistration.Score]
variable [Arrival] [Departure] [Midpoint] [Lighthouse] [Post]

def rawAngles (b : FrameRegistration.Raw.Bundle) (t : ℝ) :=
  let n := FrameRegistration.Raw.note b
  let f := n.1.2
  let m := n.2.1
  ((f.1 t, f.2.1 t, f.2.2.1 t), m.1 t, m.2.1 t)

/-- Extracts of the pose used in message formulas. -/
structure Image (s : Test) (a : ℕ) (j : RepresentativeSequence ℕ) (q : Negative) : Prop where
  angles : Represents (fun i => rawAngles (bundle (s i)) (time i a (j i))) q.1.1
  place : Represents
    (fun i => (FrameRegistration.Raw.note (bundle (s i))).2.2.1 (time i a (j i))) q.1.2
  regular : Represents (fun i => FrameRegistration.Raw.current
    (bundle (s i)) (time i a (j i))) q.2.1.1
  portJ : Represents (fun i => FrameRegistration.Raw.portJ (bundle (s i)) (time i a (j i))) q.2.1.2

/-- Data for comparing knot read samples. `q` is the model negative;
`other` the rest of the model velocity, in slot frame. -/
structure Flash (s : Test) (a : ℕ) (j : RepresentativeSequence ℕ) (τ : RepresentativeSequence ℝ)
    (q : Negative) (other : PacketField) (ε : ℝ) : Prop extends Image s a j q where
  through : Ev i, τ i ∈ slice i a (j i)
  peek : Ev i, PeekAt (s i) a (j i)
  geared : Ev i, ∃ x, FrameRegistration.Raw.Geared i x (bundle (s i))
  aimed : Aimed q
  main : Approximates (VS.of PacketField) ε
    (fun i => Lighthouse.proxy (s i) (τ i)) q.2.2
  side : Approximates (VS.of PacketField) ε
    (fun i => sideFax (s i) (τ i)) other

end

/-!
## Raw samples through both apertures

Compare to modeled velocities with the actual
quotient proxies inserted. Use only Peeks on their measurement apertures.
The proxy discrepancy passes through at rate one.
-/

section
variable [Scale] [p : Params]

theorem represents_rq : Represents (acr 1170) rq := by
  have h : rq = cpowN (Ex.Rc - p.S 1170) := by
    rw [sub_eq_add_neg, cpowN_add, cpowN_neg, ← div_eq_mul_inv]
  exact h.symm ▸ represents_cpowN _

namespace Sensor

def measure : Sensor → ℕ → (R3 → R3) → PhysicalCascade.Aperture
  | .ball => inward
  | .shell => outward

def sampled (i : ℕ) : Sensor → Set R3
  | .ball => {x | ‖x‖ ≤ acr 1170 i}
  | .shell => {x | acr 1170 i ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * acr 1170 i}

theorem sampled_domain (s : Sensor) {y y₀} (hy : y ∈ s.domain) (h : VRep y₀ y) :
    Ev i, acr 1170 i • y₀ i ∈ s.sampled i := by
  cases s
  · filter_upwards [h.clen.lt Represents.one (VJet.Reader.clen_ball hy)] with i hi
    change ‖_‖ ≤ _
    rw [norm_smul_of_nonneg (scalePower_pos ..).le]
    exact mul_le_of_le_one_right (scalePower_pos ..).le hi.le
  · obtain ⟨hl, hu⟩ := VJet.Reader.clen_shell hy
    filter_upwards [Represents.one.lt h.clen hl, h.clen.lt (Represents.ofNat 2) hu] with i hi hj
    change _ ≤ ‖_‖ ∧ ‖_‖ ≤ _
    rw [norm_smul_of_nonneg (scalePower_pos ..).le, mul_comm 2]
    exact ⟨le_mul_of_one_le_right (scalePower_pos ..).le hi.le,
      mul_le_mul_of_nonneg_left hj.le (scalePower_pos ..).le⟩

variable [HarmFrame] [HarmColShift]

/-- Compare raw samples in physical aperture units. -/
theorem expose (s : Sensor) {v : AsymptoticVector3 → AsymptoticVector3}
    {w : RepresentativeSequence (R3 → R3)}
    (ni : NearlyInternalOn v s.field)
    (hc : Ev i, Continuous (w i))
    (h : ∀ {x} {X}, s.gain • x ∈ s.field → (Ev i, X i ∈ s.sampled i) → VRep X x →
      VRep (fun i => w i (X i)) (s.gain • v (s.gain • x))) :
    Represents (fun i => s.measure i (w i)) (s.scan v) := by
  have mid := s.represents_apply (p.K 1070) (w := fun i y => w i (acr 1170 i • y))
    (v := s.gain • (v ∘ s.sample))
    (hc.mono fun i hi => (hi.comp (continuous_const_smul (acr 1170 i))).continuousOn)
    (fun _ _ hx hr => h (s.sample_maps hx) (s.sampled_domain hx hr) (hr.smul represents_rq))
  have eq : s.scan v = s.zoom (s.apply (p.K 1070) (s.gain • (v ∘ s.sample))) := by
    rw [scan_eq, s.apply_smul _ (s.ni_sample ni), map_smul]
    rfl
  rw [eq]
  have r := (represents_cpowN Ex.Rc).div represents_rq rq_pos.ne'
  cases s
  · exact VJet.represents_cscale r mid
  · exact VJet.represents_cscaleOut r mid (div_ne_zero (cpowN_pos _).ne' rq_pos.ne')

end Sensor

theorem packet_lip (b c : PacketField) (x) :
    ‖SolX.evalLift b x - SolX.evalLift c x‖ ≤ ‖b - c‖ := by
  have h := packet_bound (b - c) x
  exact (congrArg (‖·‖) (map_sub (SolX.evalMap (by decide) x) b c)).symm.trans_le h

def swapBody (q : Negative) (b : PacketField) : Negative := (q.1, q.2.1, b)

/-- Pay for the proxy errors inside the sensor aperture. -/
theorem Sensor.pay [HarmFrame] [HarmColShift] [HarmCol] [Reads] [FarApart]
    (s : Sensor) {q : Negative} (ha : Aligned q.1)
    {b ε} (hb : ‖b - q.2.2‖ ≤ ε)
    {u u' : AsymptoticVector3 → AsymptoticVector3}
      (hu : NearlyInternalOn u s.field) (hu' : NearlyInternalOn u' s.field)
    (he : ∀ x, ‖u' x - u x‖ ≤ ε) {w : RepresentativeSequence PhysicalCascade.Aperture}
    (hw : NearlyInternalOn (s.ray (swapBody q b) + u') s.field →
      Represents w (s.scan (s.ray (swapBody q b) + u'))) :
    Approximates (VS.of PortJet) ε w (s.pick (shot q) + s.scan u) := by
  rw [s.read_shot, ← s.window.add (s.ni_ray ha) hu]
  have ni := (s.ni_ray (q := swapBody q b) ha).add hu'
  refine ⟨_, hw ni, s.window.sub_le ni ((s.ni_ray ha).add hu) ?_⟩
  intro x _
  rw [add_sub_add_comm]
  apply (IsUltrametricDist.norm_add_le_max ..).trans (max_le _ (he x))
  rw [ray, ray, swapBody, s.light_sub ha]
  exact (packet_lip ..).trans hb

theorem chilled {x y : RepresentativeSequence R3} {v} (hy : VRep y v)
    (h : Ev i, ‖x i - y i‖ ≤ chilly 0.004 i) : VRep x v :=
  VRep.iff_represents.mpr (hy.rep.congr_rapid (rapid_of_chilly (by norm_num) h))

section

omit [Scale] [Params]

theorem still_pull {F G : Frame} (h : F.still = G.still) (v) :
    F.symm.pull v = G.symm.pull v := by
  rw [← F.symm.pull_still, ← G.symm.pull_still, Frame.still_symm, Frame.still_symm, h]

theorem undo_space (F : Frame) (x) :
    F.symm.space x = F.l⁻¹ • transp F.R (x - F.c) := by
  simp [Frame.space, sub_eq_neg_add, smul_add]

theorem undo_pull (F : Frame) (v) (x) :
    F.symm.pull v x = F.l⁻¹ • F.R (v (F.symm.space x)) := by simp [Frame.pull]

end

omit [Params] in
theorem represents_l {x : RepresentativeSequence ℝ} {r : 𝓡} (h : Represents x r) (hr : ‖r - 1‖ < 1) :
    Represents (fun i => max (x i) (1 / 4)) r := by
  have d := h.sub Represents.one
  have e := (d.add d).eventually_lt (r := 0) (by trop [hr])
  refine h.congr (e.mono fun i hi => (max_eq_left ?_).symm)
  rw [scalePower_zero, Pi.one_apply, Real.norm_eq_abs, abs_lt] at hi
  linarith only [hi.1]

omit [Params] in
theorem represents_n : Represents Age.R.n Nscl := represents_cpowN _

namespace Flash
open scoped Matrix
open StableCascade.FrameRegistration.Raw (portJ current)

variable [Calendar] [SlotSession] [Width] [PoseLine] [Camera] [FrameRegistration.Score]
variable [Arrival] [Departure] [Midpoint] [Lighthouse] [Post]
variable {s : Test} {a : ℕ} {j : RepresentativeSequence ℕ}
  {τ : RepresentativeSequence ℝ} {q : Negative} {o : PacketField} {ε : ℝ}

-- Shorthand for a trial Flash and its raw frames.
abbrev t (_ : Flash s a j τ q o ε) i := time i a (j i)
abbrev B (_ : Flash s a j τ q o ε) i := bundle (s i)
abbrev d (_ : Flash s a j τ q o ε) i := snap (s i) a (j i)
abbrev proxy (_ : Flash s a j τ q o ε) i := Lighthouse.proxy (s i) (τ i)

variable (h : Flash s a j τ q o ε)

abbrev F i := FrameRegistration.Raw.F (h.B i) (h.t i)
abbrev C i := FrameRegistration.Raw.C i (h.B i) (h.t i)
abbrev reg i := FrameRegistration.Raw.atLarge i (current (h.B i) (h.t i))
abbrev incoming i := (instant (s i) a (j i)).vel ((h.d i).reg i + (h.d i).body)
abbrev J i := portJ (h.B i) (h.t i)
abbrev spark i := (h.C i).symm.pull (PhysicalCascade.singular i (h.J i))

/-- Emission in current coordinates. -/
def emit (i : ℕ) (x : R3) :=
  let r := (rawAngles (h.B i) (h.t i)).2.1
  r • h.proxy i (r⁻¹ • (x - FrameRegistration.Raw.z (h.B i) (h.t i)))

include h

theorem place_C : VRep (fun i => (h.C i).c) q.1.2 := h.place

theorem rot : MRep (fun i => (h.F i).R) (FrameRegistration.cay q.1.1.1.1) :=
  FrameRegistration.represents_rot h.angles.1.1

variable [FarApart]

theorem ell : Represents (fun i => (h.F i).l) q.1.1.1.2.1 :=
  represents_l h.angles.1.2.1 ((norm_fst_le _).trans_lt ((norm_snd_le _).trans_lt
    ((norm_fst_le _).trans_lt h.aimed.aligned.facing)))

theorem ell_inv : Represents (fun i => (h.F i).l⁻¹) q.1.1.1.2.1⁻¹ :=
  h.ell.inv (norm_pos_iff.mp (zero_lt_one.trans_eq h.aimed.aligned.ell.symm))

variable {b : PacketField} {X : RepresentativeSequence R3} {x : AsymptoticVector3}

theorem emission_represents (hb : Represents h.proxy b) (hx : VRep X x) :
    VRep (fun i => h.emit i (X i)) (emission q.1.1.2 b x) := by
  have hm : Represents (fun i => (rawAngles (h.B i) (h.t i)).2.1) q.1.1.2.1 := h.angles.2.1
  have hz : VRep (fun i => FrameRegistration.Raw.z (h.B i) (h.t i)) q.1.1.2.2 := h.angles.2.2
  have ne := norm_pos_iff.mp (zero_lt_one.trans_eq h.aimed.aligned.mag.symm)
  exact (SolX.evalLift_represents (by decide) hb ((hx.sub hz).smul (hm.inv ne))).smul hm

section Inward

theorem pull_body (ha : 0 < a) (hb : Represents h.proxy b)
    (hs : Ev i, ‖X i‖ ≤ acr 1170 i)
    (hy : VRep (fun i => (h.C i).space (X i)) x) :
    VRep (fun i => (h.F i).pull (h.d i).body ((h.C i).space (X i))) (emission q.1.1.2 b x) := by
  let Δ := fun i => (h.d i).body - (h.F i).symm.pull (h.emit i)
  let y := fun i => (h.C i).space (X i)
  have hz : VRep (fun i => Δ i ((h.F i).space (y i))) 0 := by
    refine chilled VRep.zero ?_
    filter_upwards [h.peek, h.through, hs] with i hp ht hs
    dsimp only [y]
    rw [sub_zero, ← Frame.space_comp]
    exact hp.inner ht ha hs
  have hz' : VRep (fun i => (h.F i).pull (Δ i) (y i)) 0 := by
    have k := (h.rot.transp.apply hz).smul h.ell
    rw [Matrix.mulVec_zero, smul_zero] at k
    exact k
  dsimp only [Δ] at hz'
  simp only [Frame.pull_sub, Frame.pull_pull_symm, Pi.sub_apply] at hz'
  have hv := hz'.add (h.emission_represents hb hy)
  rw [zero_add] at hv
  exact hv.congr (.of_forall fun _ => sub_add_cancel ..)

omit [FarApart] in
theorem incoming_eq (ha : 0 < a) :
    Ev i, ∀ x, h.incoming i x =
      (Age.R.n i)⁻¹ • ((h.F i).pull (h.d i).body ((h.C i).space x) +
        h.reg i ((h.C i).space x) + PhysicalCascade.boost i) := by
  filter_upwards [h.through, h.geared] with i ht hg x
  obtain ⟨_, hg⟩ := hg
  have ct : h.t i ∈ FrameRegistration.Raw.cavity i := ⟨one_le_time ha .., time_lt_last ..⟩
  have r : (h.F i).vel ((h.d i).reg i) = h.reg i := by
    rw [Spot.reg, snap_regular _ _ (slice_positive ht)]
    exact (hg.current_eq ⟨le_trans (by norm_num) ct.1, ct.2⟩).symm
  have one : transp (h.C i).R = 1 := transp_one
  rw [incoming, instant, FrameRegistration.Raw.arm,
    Frame.vel_comp, Frame.vel_add, r, Frame.vel, hg.issued ct,
    one, Pi.add_apply, sub_neg_eq_add, add_comm (h.reg i _)]
  rfl

variable [HarmTheory] [HarmFrame] [HarmCol] [HarmColShift] [Reads]

theorem inward (ha : 0 < a) :
    Approximates (VS.of PortJet) ε
      (fun i => inwardSample (s i) a (j i)) ((shot q).1 + bonus) := by
  obtain ⟨b, hb, hb'⟩ := h.main
  refine Sensor.pay .ball h.aimed.aligned hb' (NearlyInternalOn.const Slot.boost)
    (NearlyInternalOn.const Slot.boost)
    (fun _ => by rw [sub_self, norm_zero]; exact (norm_nonneg _).trans hb') ?_
  intro ni
  refine Sensor.expose .ball (w := h.incoming) ni ?_ ?_
  · filter_upwards [h.peek] with i hi
    have hv : Continuous ((h.d i).reg i + (h.d i).body) :=
      (continuous_iff_continuousAt.mpr fun _ =>
        (Lens.regular_pot _).contDiffAt.continuousAt (n := 0)).add hi.cont
    unfold incoming Frame.vel Frame.space
    fun_prop
  · intro x X _ hs hx
    have n := represents_n.inv (cpowN_pos _).ne'
    let y := q.1.2 + Nscl⁻¹ • x
    have hy : VRep (fun i => (h.C i).space (X i)) y := h.place_C.add (hx.smul n)
    have yr : VRep (fun i => h.reg i ((h.C i).space (X i))) (Slot.regField q.2.1.1 y) :=
      VJet.represents_ceval h.regular (hy.smul ((represents_cpowN _).inv (cpowN_pos _).ne'))
    have hv := (((h.pull_body ha hb hs hy).add yr).add Home.boost).smul n
    exact hv.congr ((h.incoming_eq ha).mono fun _ hi => (hi _).symm)

end Inward

section Outward

omit [FarApart] in
/-- Bring singular port through the instantaneous frame (its boost
doesn't participate); this works even before child issue. -/
theorem sing_eq : Ev i, (h.d i).sing i a = (h.F i).symm.pull (h.spark i) := by
  filter_upwards [h.through, h.geared] with i ht hg
  have hj := slice_positive ht
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨_, hg⟩ := hg
    have jt : time i 0 (j i) < 1 :=
      (time_step.mpr hj).trans_le ((time_le_start ..).trans (IV.Age.Clock.start_one _).le)
    rw [spark, J, Spot.sing, arriving, ite_eq_left rfl, hg.portJ_eq (time_life ..), ite_eq_left jt]
    have hz := Lens.singular_sub i 0 0
    rw [sub_self, sub_self] at hz
    rw [hz, Frame.pull_zero, Frame.pull_zero]
  · rw [spark, J, Spot.sing, arriving, ite_eq_right ha.ne', snap_portJ _ _ hj, ← Frame.pull_comp,
      ← Frame.symm_comp]
    exact still_pull (snap_still _ (.inl ha)) _

theorem panel (hx : VRep X x) :
    VRep (fun i => (h.F i).symm.space (X i)) (Sensor.panel .shell q.1 x) := by
  have hc : VRep (fun i => (h.F i).c) q.1.1.1.2.2 := h.angles.1.2.2
  simp_rw [undo_space]
  exact (h.rot.transp.apply (hx.sub hc)).smul h.ell_inv

variable [HarmCol] [HarmFrame]

/-- Sample position in child coordinates is sharp-large; we're clear
of the port filling at the raw aperture points. -/
theorem spark_rep (hy : VRep X (Sensor.panel .shell q.1 x)) (hx : x ∈ shell) :
    VRep (fun i => h.spark i (X i))
      (PortObservation.singular q.1.2 q.2.1.2 (Sensor.panel .shell q.1 x)) := by
  let z := Nscl • (Sensor.panel .shell q.1 x - q.1.2)
  let Z := fun i => (h.C i).symm.space (X i)
  have hz : VRep Z z := by
    refine ((hy.sub h.place_C).smul represents_n).congr (.of_forall fun i => ?_)
    simp [Z, C, undo_space, FrameRegistration.Raw.C]
  have hz' : VRep (fun i => (rc i)⁻¹ • Z i) (Sensor.offset q.1 x) := by
    rw [Sensor.offset, div_eq_inv_mul, mul_smul]
    exact hz.smul ((represents_cpowN _).inv (cpowN_pos _).ne')
  have ha := h.aimed.aligned
  have far : ‖rq‖ < ‖clen z‖ := by
    rw [norm_clen, norm_smul, Sensor.panel_dist ha hx]; trop []
  have lower : rq < clen z := col_lt (clen_nonneg _) far
  have v : VRep (fun i => (h.J i).outer ((rc i)⁻¹ • Z i)) _ :=
    VJet.represents_couter h.portJ hz' (Sensor.offset_ne ha hx)
  refine (v.smul represents_n).congr ?_
  filter_upwards [represents_rq.lt hz.clen lower] with i hi
  rw [spark, undo_pull, Lens.singular_outer _ hi.le]
  simp [Z, C, FrameRegistration.Raw.C]

/-- The exterior ray represents proxy plus singular. -/
theorem ray_represents (hb : Represents h.proxy b) (hy : VRep X x) (hx : x ∈ shell) :
    VRep (fun i => proxyMain (s i) (h.t i) (τ i) (X i) + (h.d i).sing i a (X i))
      (Sensor.ray .shell (swapBody q b) x) := by
  have pan := h.panel hy
  have v := (h.emission_represents hb pan).add (h.spark_rep pan hx)
  refine ((h.rot.apply v).smul h.ell_inv).congr ?_
  filter_upwards [h.sing_eq] with i hi
  change _ = (h.F i).symm.pull (h.emit i) _ + _
  symm
  rw [hi, ← Pi.add_apply, ← Frame.pull_add, undo_pull]
  rfl

theorem outward [HarmColShift] [Reads] :
    Approximates (VS.of PortJet) ε
      (fun i => outwardSample (s i) a (j i)) ((shot q).2 + exterior o) := by
  obtain ⟨b, hb, hb'⟩ := h.main
  obtain ⟨c, hc, hc'⟩ := h.side
  refine Sensor.pay .shell h.aimed.aligned hb' (ni_packet o) (ni_packet c)
    (fun _ => (packet_lip ..).trans hc') ?_
  intro ni
  refine Sensor.expose .shell (w := fun i => (h.d i).body + (h.d i).sing i a) ni ?_ ?_
  · filter_upwards [h.peek] with i hi
    refine hi.cont.add ?_
    unfold Spot.sing arriving
    split
    · exact continuous_const
    unfold Frame.pull Frame.space
    have hs := (Lens.singular_smooth i (h.d i).J).continuous
    fun_prop
  · intro x X hx hs hy
    simp only [Sensor.gain, one_smul] at hx ⊢
    refine chilled ((h.ray_represents hb hy hx).add (SolX.evalLift_represents (by decide) hc hy)) ?_
    filter_upwards [h.peek, h.through, hs] with i hp ht hs
    rw [add_right_comm (proxyMain ..), Pi.add_apply, add_sub_add_right_eq_sub]
    exact hp.outer ht hs.1 hs.2

end Outward

end Flash

end

end StableCascade.PortObservation

/-! ## Application on knots -/

namespace StableCascade.PortObservation
namespace LabTest

open Analysis.AsymptoticField PhysicalCascade Mesh RegularStages Calendar
open scoped FastCol

set_option autoImplicit false

variable [Scale] [p : Params]
variable [Calendar] [SlotSession] [Swept]

structure Sample (s : Test) (a : ℕ) (j : RepresentativeSequence ℕ)
    (t : RepresentativeSequence ℝ) : Prop where
  trial : Ev i, Trial (s i)
  age : a ≤ maxAge
  through : Ev i, t i ∈ slice i a (j i)

variable {s : Test} {a : ℕ} {j : RepresentativeSequence ℕ} {t : RepresentativeSequence ℝ}

theorem child_tick (h : Telegraph.Check s a j t) : Sample s a j t :=
  ⟨h.trial, h.age.le, h.through⟩

theorem parent (h : Telegraph.Check s a j t) :
    Sample s (a + 1) j (fun i => Age.R.dn i (t i)) :=
  ⟨h.trial, h.age, h.through.mono fun _ => dn_slice.mpr⟩

lemma Sample.life (h : Sample s a j t) : Hyper.mk t ∈ Age.life :=
  (Age.mem_life t).mpr (h.through.mono fun i hi =>
    (Age.R.good i).window_lifespan _ (slice_window hi))

variable [Width] [Activation.Screens] [Bench] [ControllerOperation.Saddle]
section Pose

-- For the full pose bundle
set_option synthInstance.maxSize 1000

variable [PoseLine]

open PoseLine (bundle)

/-- The entire pose at any through-slice time represented by
the display-time pose parameters. -/
def Captured (s : Test) (a : ℕ) (j : RepresentativeSequence ℕ)
    (t : RepresentativeSequence ℝ) : Prop :=
  Represents (fun i => FrameRegistration.Raw.look (bundle (s i)) (time i a (j i)))
    (FrameRegistration.look (model s).film.pose.val (Hyper.mk t))

section
variable [Intake] [Helm.Pinpoint] [FrameRegistration.Score] [PoseLine.Charged] [PoseLine.Fare]

theorem capture (h : Sample s a j t) : Captured s a j t := by
  apply (FrameRegistration.reads.rep (PoseLine.Fare.bundle s) t).congr_rapid
  apply rapid_of_chilly (by norm_num : (0 : ℝ) < 0.2)
  filter_upwards [PoseLine.Charged.good, h.through] with i g hi
  have e := g.osc (s i) h.age (slice_left (slice_positive hi)) hi
  exact e.look.trans (min_le_left ..)

end

abbrev frameAt (s : Test) (t : RepresentativeSequence ℝ) : Negative :=
  focus (model s).film.beamIn.val (Hyper.mk t)

/-- Through-slice pose, rate and warp extracts. -/
structure Fields (s : Test) (a : ℕ) (j : RepresentativeSequence ℕ)
    (t : RepresentativeSequence ℝ) : Prop where
  image : Image s a j (frameAt s t)
  d : Represents (fun i => sendD (s i) a (j i)) ((model s).film.slotting.r.l.val (Hyper.mk t))
  w : Represents (fun i => sendW (s i) a (j i)) ((model s).film.slotting.r.r.val (Hyper.mk t))

omit [Swept] in
theorem fields (h : Captured s a j t) : Fields s a j t := by
  unfold Captured at h
  have gear := h.fst
  have slot := gear.fst.fst
  have feed := gear.fst.snd
  have note := gear.snd.fst
  have f := note.fst.snd
  have m := note.snd.fst
  refine ⟨⟨?_, note.snd.snd.fst, note.fst.fst, feed.snd.snd.snd.fst⟩, ?_, ?_⟩
  · exact (f.fst.prod (f.snd.fst.prod f.snd.snd.fst)).prod
      (m.fst.prod m.snd.fst)
  · simp only [sendD, FrameRegistration.Raw.α, add_sub_cancel_left]
    exact slot.snd.fst
  · exact slot.snd.snd

end Pose

section Score

open FrameRegistration.Score

variable [FrameRegistration.Score] [Intake]

/-- The base-score terms subtracted in the outward and inward reads;
inward, also the incoming warp times slope. All at child time. -/
structure Base (s : Test) (a : ℕ) (j : RepresentativeSequence ℕ)
    (t : RepresentativeSequence ℝ) : Prop where
  outward : Represents (fun i => rawJ i (time i a (j i))) (J (Hyper.mk t))
  inward : Represents (fun i => rawH i (time i a (j i))) (H (Hyper.mk t))
  slope :
    Represents (fun i => Intake.w (s i) (time i a (j i)) • rawH' i (time i a (j i)))
      (childWarp (model s).film.beamIn.val (Hyper.mk t) • H' (Hyper.mk t))

variable [Intake.Fare] [Intake.Charged]
variable [Helm.Pinpoint] [PoseLine] [PoseLine.Charged]

theorem base (h : Telegraph.Check s a j t) : Base s a j t := by
  have hrep {z : FrameRegistration.Fields}
      (osc : Ev i, ‖reprSeq z i (time i a (j i)) - reprSeq z i (t i)‖ ≤ chilly 0.2 i) :
      Represents (fun i => reprSeq z i (time i a (j i))) (z (Hyper.mk t)) :=
    (Rep.atMk (represents_reprSeq z) t).congr_rapid (rapid_of_chilly (by norm_num) osc)
  have osc := PoseLine.Charged.good.mp (h.through.mono fun _ hi g =>
    g.tuned.osc h.age.le (slice_left (slice_positive hi)) hi)
  refine ⟨hrep (osc.mono fun _ h => h.2.2), hrep (osc.mono fun _ h => h.1), ?_⟩
  apply Represents.smul _ (hrep (osc.mono fun _ h => h.2.1))
  exact (Rep.atMk (Intake.Fare.w s) t).congr (h.through.mono fun i hi =>
    (Intake.Charged.heldW (s i)).held a (Nat.le_of_lt_succ h.age) _ (t i) hi)

end Score

/-- What we need from a model play. -/
structure Bill [FrameRegistration.Score] (s : Test) : Prop where
  side : (model s).film.minus.val + (model s).film.wet0.r.val +
      (model s).film.wet1.r.val + (model s).film.wet2.r.val =
      (model s).film.other.val
  read : Readout (model s).film.beamIn (model s).film.beam

section
wvariable Vouched ControllerOperation.Rider Op.Law

omit [Swept] [Calendar] in
theorem bill (s : Test) : Bill s := by
  have h := (ControllerOperation.Rider.response (Vouched.small s)).valid
  exact ⟨(congrArg Dot.val h.other.2 :), Op.Law.read h.beam⟩
end

open CapsuleExposure

abbrev target : ℝ := (Budget.fee 952.5)⁻¹

omit [Calendar] [SlotSession] [Swept] [Width] [Activation.Screens] [Bench] [ControllerOperation.Saddle] in
theorem sample {x : ∀ i, RawFax i} {y : Fax.X} {t : RepresentativeSequence ℝ}
    (h : Approximates Fax target x y) :
    Approximates (VS.of PacketField) target (fun i => x i (t i))
      (SmTime.trace y (Hyper.mk t)) := by
  obtain ⟨_, hx, hy⟩ := h
  apply Approximates.atCad _ rfl
  refine ⟨_, SmTime.trace_represents hx, ?_⟩
  rwa [← map_sub, SmTime.norm_trace]

/-- Proxy bills needed for the sample estimates. -/
structure Print [Arrival] [Departure] [Midpoint] [Lighthouse] [Post]
    (s : Test) : Prop where
  main : Approximates Fax target (fun i => Lighthouse.proxy (s i)) (model s).film.main.val
  side : Approximates Fax target (fun i => sideFax (s i)) (model s).film.other.val

section
wvariable Arrival.Fare Departure.Fare Midpoint.Fare
  Lighthouse.Fare Post.Fare Tight FrameRegistration.Score
open Budget

omit [Calendar] in
theorem prints [Separated p] (b : Bill s) (h : Ev i, Trial (s i)) : Print s := by
  have pay930 (d) : pay d s * fee 930 ≤ target := by
    trop [Tight.upper d s h]
  have pay944 : pay .minus s * fee 944 ≤ target := by
    trop [Tight.upper .minus s h]
  refine ⟨(Lighthouse.Fare.proxy s).mono (pay930 _), ?_⟩
  rw [← b.side]
  exact ((((Departure.Fare.proxy s).mono pay944).add
    ((Arrival.Fare.proxy s).mono (pay930 _))).add
      ((Midpoint.Fare.proxy s).mono (pay930 _))).add ((Post.Fare.proxy s).mono (pay930 _))

end

abbrev otherAt (s : Test) (t : RepresentativeSequence ℝ) : PacketField :=
  sideTape (model s).film.beamIn.val (Hyper.mk t)

section
wvariable Peek PoseLine.Charged

theorem flashing (b : Bill s) (pr : Print s) (h : Sample s a j t)
    (g : Fields s a j t) :
    Flash s a j t (frameAt s t) (otherAt s t) target where
  through := h.through
  peek := by
    filter_upwards [Peek.good, h.trial, h.through] with i hi hr ht
    exact hi hr h.age (slice_positive ht)
  geared := PoseLine.Charged.good.mono fun _ hi => ⟨_, hi.geared _⟩
  aimed := focus_aimed b.read.ready h.life
  toImage := g.image
  main := sample pr.main
  side := sample pr.side

end

section

wvariable Peek PoseLine.Charged PoseLine.Fare
  HarmonicTransfer.FarApart Reads Intake.Fare Intake.Charged
variable [HarmFrame] [HarmCol] [HarmColShift]

theorem upward (h : Telegraph.Check s a j t) (b : Bill s) (pr : Print s) :
    Approximates (VS.of PortJet) target (fun i => sendJ (s i) a (j i))
      ((model s).film.beam.val.2 (Hyper.mk t)) := by
  rw [b.read.j (child_tick h).life]
  exact (Flash.outward
    (flashing b pr (child_tick h) (fields (capture (child_tick h))))).sub
      (Approximates.of_represents (base h).outward (inv_nonneg.mpr (Real.exp_pos _).le))

theorem downward [HarmTheory]
    (h : Telegraph.Check s a j t) (b : Bill s) (pr : Print s) :
    Approximates (VS.of PortJet) target (fun i => sendK (s i) a (j i))
      ((model s).film.beam.val.1 (Hyper.mk t)) := by
  rw [b.read.k (child_tick h).life, Age.dn_mk]
  have hz : 0 ≤ target := inv_nonneg.mpr (Real.exp_pos _).le
  have f := flashing b pr (parent h) (fields (capture (parent h)))
  exact ((Flash.inward f (Nat.succ_pos a)).sub
    (Approximates.of_represents (base h).inward hz)).sub
      (Approximates.of_represents (base h).slope hz)

end

end LabTest

open Analysis.AsymptoticField Mesh LabTest

public theorem through [HarmTheory] [HarmFrame] [HarmCol] [HarmColShift] :
    WStep (Rolled Vouched ControllerOperation.Rider Op.Law Intake.Fare Intake.Charged
      PoseLine.Charged PoseLine.Fare Peek HarmonicTransfer.FarApart Reads
      Arrival.Fare Departure.Fare Midpoint.Fare Lighthouse.Fare Post.Fare Tight)
      (: Telegraph.Fare) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  cases Rolled.eq
  let := station
  have hz : 0 ≤ target := inv_nonneg.mpr (Real.exp_pos _).le
  exact {
    k h := downward h (bill _) (prints (bill _) h.trial)
    j h := upward h (bill _) (prints (bill _) h.trial)
    d h := Approximates.of_represents (fields (capture (child_tick h))).d hz
    w h := Approximates.of_represents (fields (capture (child_tick h))).w hz
  }

end StableCascade.PortObservation

end

end OAI.MathematicalPhysics.NavierStokes
