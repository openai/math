module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.PulseScene
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.WKB.Recursion
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Calibrator
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import Mathlib.Tactic.ScopedNS
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.WKB

open scoped Names

open_stabilization_methods

/-!
# WKB waves

Mk2 and Xh3. We conclude the proof
of the WKB stage.

## Short-range sheets

We solve in each plane chart, and bring the solution back through the
change of frame. First we analyze the amplitudes: applying the
WKB recursion, the gains comparing to the flat model, and continuity
through the integration parameters. Then we sum thanks to geometry
of the phase: we have the carrier property for the angular summation
estimates, and can interpolate from flat.

* `Placed`: assuming the full clocks, we're at a member (site
  in one kit) of the lot.
* `Home`: inside the short-range patch used for superpositions.
* `Sheet.draft`: WKB solution in plane chart.
* `Sheet.beam`: amplitude of our short solution.
* `Sheet.amplitudes`: pointwise WKB result on `Home`.
* `Sheet.audible`: continuity result there.
* `carrier`: short phase is a carrier.
* `short` and associated lemmas: the wave before cutoff.
* `halo` and `ring`: near-stationary contribution, as a radial
  oscillatory integral of regular amplitude. `short_split` bounds
  the difference.
* `short_recoil`: comparison to flat.

## Far waves

Restrict the short wave by a cutoff (`lampShade`), and build the
correction on long sector charts via the WKB recursion again, now
with the negative commutator as target. This time there's a single
phase function, only radial frequency summation.

* `Distant`: we're in `farHalf`.
* `Fan.source`: negative commutator using the halo envelope.
* `Fan.solve`: precision and estimates, radial amplitude level.
* `far`: radial frequency superposition.

## Gluing

* `Weld.torch`: global wave.
* `Weld.good`: residual proof.
* `Weld.level`: all requirements met.
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse SmoothBranching.Rig.Pulse.WKB

open SmoothBranching.Ultra Filter Topology SmoothBranching.EAlg Matrix SmoothBranching.Render
open scoped ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "Y" => V 3
local notation "Z" => V 4
local notation "H" => Ten ℝ
local notation "C" => Ten ℂ

open SmoothBranching.Cyl SmoothBranching.Rig.Zoom Bench

/-! ## Short-range sheets -/

section
variable [Zoom] [Depth] [Bench]

def channel [UIdx] := bandpass T

def datum (a : Lot) (t : Seat) := WKB.shade (music a t)

namespace Sheet

-- Redundantly normalized to keep all bearings strictly inside domain.

def toward (j : WKB.Mode) := dir j.2

section

variable [UIdx] (a : Lot) (t : Seat)

def medium : Media WKB.Mode where
  S := sheetCo toward a t
  front j := sheet (dir (toward j))
  freq j := j.1/r
  send := sheetSend toward a t

def seed : Amp WKB.Mode :=
  fun j y => join
    (sheetStart toward a t (fun i => WKB.realPart (datum a t i)) j y,
     sheetStart toward a t (fun i => imPart (datum a t i)) j y)

def start := (medium a t).step 0 (seed a t)

/-- Apply one homogeneous step then the inhomogeneous recursion. -/
def draft (n : ℕ) := append (start a t) ((medium a t).solve n (start a t).gap)

/-- Transport amplitude to main patch. -/
def warp (f : Amp WKB.Mode) (j : WKB.Mode) (z : Z) :=
  mix (action (sheetRot toward a t j z)) (f j (sheetPath toward a t j z))

/-- Our short phase. -/
def u (n : Y) (z : Z) :=
  Profile.U (dir (dir n)) (into (useKit a t) (lift0 t) (dir n) z)

def θ (j : WKB.Mode) (z : Z) := j.1/r * u a t j.2 z

def beam (n : ℕ) := warp a t (draft a t n).field

def gap (n : ℕ) := warp a t (draft a t n).gap

end
end Sheet

/-! ## Geometric hypotheses -/

-- Package one seat and sweep property to keep calls cheap.

structure Placed (a : Hy Lot) (t : Hy Seat) : Prop where
  sweep : Sweep a
  mem : Ev (t ∈ seats a)

abbrev Home (z : Hy Z) := Ev (rad z < η)

-- Throughout the internal WKB estimates we assume the full clock regime.

set_option linter.unusedSectionVars false

variable [Early] [Slow] [Brief]

variable {a : Hy Lot} {t : Hy Seat} {z : Hy Z}

lemma Home.center (hz : Home z) (a : Hy Lot) (t : Hy Seat) :
    Ev (z ∈ center (useKit a t) (lift0 t)) := by
  filter_upwards [Ω_ball,hz,η_margin,δ_pos] with _ h hz g p
  exact ⟨h _ _ _ (by linarith only [hz,g,p]),by linarith only [hz,g,p]⟩

lemma Home.patch (hz : Home z) (a : Hy Lot) (t : Hy Seat) :
    Ev (z ∈ patchSet a t) :=
  (hz.center a t).mono fun g => g.1

lemma R_facts (z : Hy Z) : Ev (0 ≤ rad z ∧ rad z ≤ R r z ∧ R r z ≤ |r| + rad z) :=
  .of_forall ⟨rad_nonneg _,rad_le_R .., R_le ..⟩

lemma Home.tiny (hz : Home z) : R r z ≺[mac] 1 := by
  unfold Home at hz
  tempoR [hz, η_tick,R_facts z]

lemma Home.small (hz : Home z) : R r z ≲[subp] 1 := by
  ugrow [hz.tiny,mac_subp]

lemma Home.tail_size (hz : Home z) : tail r z ≐[subp] 1 := by
  have g : Ev (R r z ≤ 1) := by ugrow [hz.tiny]
  have h : Ev (1 ≤ tail r z ∧ tail r z ≤ Real.exp (1 / √2)) :=
    g.mono fun h => ⟨one_le_tail ..,Real.exp_le_exp.mpr (by gcongr)⟩
  ugrow [h]

lemma recoil_tick {x : Hy ℝ} (hp : Ev (0 < x)) (hx : x ≲[subp] 1) :
    Ev (0 < recoil x) ∧ x^2 ≲[subp] recoil x ∧ recoil x ≲[subp] x := by
  unfold recoil
  cases weak <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ugrow [hp,hx]

lemma channel_ok : Radial subp channel :=
  radial T_tick.1 T_tick.2.2.1

abbrev ChannelMode (j : Hy WKB.Mode) := Ev (j ∈ (both channel).band)

variable {j : Hy WKB.Mode}

lemma ChannelMode.radial (hj : ChannelMode j) : j.1 ≐[subp] 1 ∧ Ev (0 < j.1) :=
  channel_ok.freq (mem_both.mp hj).1

lemma ChannelMode.ring (hj : ChannelMode j) : rad j.2 ≐ 1 :=
  mem_ring (mem_both.mp hj).2

lemma ChannelMode.bounded (hj : ChannelMode j) : ‖j‖ ≲[subp] 1 :=
  (both_ok channel_ok).bounded hj

lemma ChannelMode.good (hj : ChannelMode j) : Ev (0 < j.1 ∧ j.2 ≠ 0) :=
  hj.radial.2.and ((mem_both.mp hj).2.mono fun g => ring_ne g)

lemma Placed.datum_size (ha : Placed a t) (hj : ChannelMode j) :
    AllJetAt subp 1 (datum a t) j :=
  shade_jet (ha.sweep.seat_spectrum ha.mem).pulse_band.jet hj.radial.1.1 hj.ring

lemma Placed.datum_arrives (ha : Placed a t) (hj : ChannelMode j) :
    Arrives (seats a) (datum a) t j :=
  ((Arrives.constant 2).mul Arrives.id.fst).smul
    ((Arrives.fixed (fun n => (jet_ray hj.radial.1.1 hj.ring n).cd)).andThen
      (ha.sweep.music_arrives ha.mem (WKB.ray j)))

lemma Placed.flat_formula (ha : Placed a t) :
    Ev (∀ (q : Z → Z) x, Profile.wave (music a t) (r⁻¹ • q x) =
      Profile.re (glow channel r (stripe q) (fun p => datum a t p.1) x)) := by
  have h := ha.sweep.seat_spectrum ha.mem
  filter_upwards [T_tick.1,h.good,h.band_T] with _ t g b
  exact wave_eq g t b r

lemma unit_member {v : Y} (hv : rad v = 1) : v ∈ bearings := by
  change rad v ∈ Set.Ioo _ _
  rw [hv]; constructor <;> norm_num

namespace Sheet
open scoped SmoothBranching.Rig.Pulse.WKB.PlotJet

lemma key_phase (n : Y) (y : Z) : Profile.U (dir (dir n)) y = planar y n := by
  unfold Profile.U planar
  nth_rw 1 [← tx_sp y]
  rw [tx_dot]
  simp [dir_dir,sub_eq_add_neg]

lemma nook_small (hz : Ev (z ∈ nook)) : R r z ≲[subp] 1 := by
  change Ev (rad z < 48*δ) at hz
  tempoR [hz,δ_tick,R_facts z]

lemma bearing_jet (hj : ChannelMode j) : AllJetAt subp 1 toward j :=
  jet_dir (AllJetAt.id hj.bounded).snd (ann_bounds hj.ring).1 (subp.of_bound hj.ring.2)

lemma phase_cell (hj : ChannelMode j) :
    Cell subp (R r z) (R r z) (fun k => Profile.U (dir (toward k))) j z := by
  simp only [Cell,toward,key_phase,planar]
  have d : Cell subp (R r z) 1 (fun k _ => dir k.2) j z :=
    Cell.first (bearing_jet hj) _
  plotjet [hj.bounded,d,reach r z]

section
variable [SceneTheory] (ha : Placed a t) (hj : ChannelMode j)
include ha hj

lemma sheets : Sheets a t toward j :=
  ha.sweep.scene_sheets ha.mem (bearing_jet hj)
    (hj.good.mono fun g => unit_member (rad_dir g.2))

lemma holds :
    Holds subp r (medium a t) j (fun _ => 1) (fun z => R r z) (fun z => Ev (z ∈ nook)) := by
  have hs := (sheets ha hj)
  refine ⟨r_pos,by tempoR [],?_,?_,?_,fun hz => (hs.short hz).sturdy,
    fun hz => (hs.short hz).ride,?_,?_,?_⟩
  · dsimp only [medium]
    ugrow [hj.radial]
  · dsimp only [medium]
    pjet [hj.bounded]
  · intro z hz
    exact ⟨positive_R r_pos _,by ugrow [sizes r_pos z],nook_small hz⟩
  · intro z hz
    simp only [Pulse.Joint,Media.phase,medium,sheet,toward,key_phase,planar]
    have d : Pulse.Joint subp 1 (fun k _ => dir k.2) j z := Joint.first (bearing_jet hj) _
    plotjet [hj.bounded,d,reach r z,nook_small hz]
  · intro z hz
    simp only [Pulse.Joint,Media.axis,medium,sheet,toward,dir_dir]
    exact Joint.first (bearing_jet hj) _
  · intro A q hq z hz
    simp only [one_pow,div_one] at *
    exact (hs.short hz).send hq

lemma connects :
    Connects (seats a) (medium a) t j (fun z => Ev (z ∈ nook)) := by
  have hs := sheets ha hj
  have h := holds ha hj
  refine ⟨ha.mem, Arrives.fixed (v := fun j : WKB.Mode => j.1/r) (fun n => (h.jet n).cd),h.freq_ne,
    fun hz => (hs.short hz).co,?_,?_,fun hz => h.ride hz,fun hq _ hz => (hs.short hz).send_both hq⟩
  · exact fun hz => Arrives.fixed (v := fun p : WKB.Mode × Z => Profile.U (dir (toward p.1)) p.2)
      (fun n => (h.phase hz n).cd)
  · exact fun hz => Arrives.fixed (v := fun p : WKB.Mode × Z => dir (toward p.1))
      (fun n => (h.axis hz n).cd)

variable [Calibrated]

lemma live (n : ℕ) (hz : Ev (z ∈ nook)) :
    Live (seats a) (fun u => draft a u n) t j z := by
  have h := connects ha hj
  have s (z : Hy Z) (hz : Ev (z ∈ nook)) : Live (seats a) (start a) t j z := by
    have d := ha.datum_arrives hj
    have g := (sheets ha hj).short hz
    have seed_b : Both (seats a) (seed a) t j z :=
      ((g.start_both (d.map WKB.realPart)).prodMk (g.start_both (d.map imPart))).map join
    exact h.step hz (q := fun _ => 0) Arrives.zero seed_b
  exact (s z hz).append (h.solve hz n (q := fun u => (start a u).gap) (fun y hy => (s y hy).2))

end

lemma split_const (S : Co) (s : Z → ℝ) (f : Fabric) (a : H) (z : Z) :
    TOp S s f z = TOp S s (fun y => f y - a) z + TOp S s (fun _ => a) z := by
  simp [TOp,pd,mulVec_sub,fderiv_sub_const,add_assoc]

section
variable [SceneTheory] [Calibrated] (ha : Placed a t) (hj : ChannelMode j)
  (hz : Ev (z ∈ nook)) {A : Hy ℝ}
include ha hj hz

lemma start_core {d : Hy (WKB.Mode → H)} (hd : AllJetAt subp A d j)
    (ht : Ev (∀ᶠ i in 𝓝 j, TT (dir (toward i)) (d i))) :
    Cell subp (R r z) (A * recoil (R r z))
      (fun i y => sheetStart toward a t d i y - d i) j z ∧
    Cell subp (R r z) (A * recoil (R r z) / R r z)
      (fun i => TOp ((medium a t).S i) ((medium a t).phase i) (sheetStart toward a t d i)) j z := by
  have s := (sheets ha hj).short hz
  have e : Cell subp (R r z) (A * recoil (R r z))
      (fun i y => sheetStart toward a t d i y - d i) j z :=
    (s.start hd).2.1.congr (ht.mono fun g => (continuousAt_fst.eventually g).mono
      fun _ h => by rw [h.tt_eq])
  have p := positive_R r_pos z
  have q := (s.sturdy.shrink p (nook_small hz)).rates.top (phase_cell hj) e
  refine ⟨e,Cell.congr ((q.mono (by ugrow [p])).add (s.static hd))
    (.of_forall (.of_forall (fun y => split_const _ _ _ _ _)))⟩

omit ha hj hz in
lemma pack_cell {v : Hy (Amp WKB.Mode)} {l : Hy ℝ}
    (h : Cell subp l A (fun i y => WKB.realPart (v i y)) j z)
    (g : Cell subp l A (fun i y => imPart (v i y)) j z) :
    Cell subp l A v j z := by
  have e : Cell subp l A (fun i y => join (WKB.realPart (v i y),imPart (v i y))) j z := by
    pjet [h,g]
  exact e.congr (.of_forall (.of_forall fun _ => by
    apply ri_ext
    · rw [real_join]
    · rw [im_join]))

lemma seed_facts (hd : AllJetAt subp A (datum a t) j) :
    Pulse.Joint subp A (seed a t) j z ∧
    Cell subp (R r z) (A * recoil (R r z))
      (fun i y => seed a t i y - datum a t i) j z ∧
    Cell subp (R r z) (A * recoil (R r z) / R r z)
      (fun i => motion ((medium a t).S i) ((medium a t).phase i) (seed a t i)) j z ∧
    Ev ((medium a t).Receives j z 0 (seed a t)) := by
  have tt : Ev (∀ᶠ i in 𝓝 j,
      TT (dir (toward i)) (WKB.realPart (datum a t i)) ∧
      TT (dir (toward i)) (imPart (datum a t i))) := by
    filter_upwards [hj.good,(ha.sweep.seat_spectrum ha.mem).good] with _ hj g
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hj.1),
      continuousAt_snd.eventually (eventually_ne_nhds hj.2)] with i l n
    rw [toward,dir_dir]
    exact shade_TT g i.1 i.2 l n
  have rj := hd.map WKB.realPart
  have ij := hd.map imPart
  obtain ⟨vr,wr⟩ := start_core ha hj hz rj (tt.mono fun g => g.mono fun _ h => h.1)
  obtain ⟨vi,wi⟩ := start_core ha hj hz ij (tt.mono fun g => g.mono fun _ h => h.2)
  have s := (sheets ha hj).short hz
  obtain ⟨xr,_,er⟩ := s.start rj
  obtain ⟨xi,_,ei⟩ := s.start ij
  refine ⟨?_,pack_cell ?_ ?_,?_,?_⟩
  · unfold seed
    pjet [xr,xi]
  · simp only [seed,map_sub,real_join]; exact vr
  · simp only [seed,map_sub,im_join]; exact vi
  · simp only [Cell,seed,motion,real_join,im_join]
    pjet [wr,wi]
  · filter_upwards [er,ei,(holds ha hj).freq_ne] with _ er ei l
    refine Media.receives_pair l _ _ er.1 ei.1 ?_ ?_
    · simp; exact er.2
    · simp; exact ei.2

variable [Gravity.API]

lemma start_est (hd : AllJetAt subp A (datum a t) j) :
    Pulse.Joint subp A (start a t).field j z ∧
    Pulse.Joint subp A (start a t).gap j z ∧
    Ev ((medium a t).Accurate j z 0 (start a t)) ∧
    Cell subp (R r z) (A * recoil (R r z))
      (fun i y => (start a t).field i y - datum a t i) j z := by
  have h := holds ha hj
  obtain ⟨v,d,m,e⟩ := seed_facts ha hj hz hd
  have step := h.step hz (A := A) AllJetAt.zero (v.mono (by ugrow [])) e
  refine ⟨step.1.mono (by ugrow []),step.2.1.mono (by ugrow []),step.2.2,?_⟩
  have c := h.scale hz
  have w := h.cell_side hz c.2.2 m (q := fun _ _ => 0) AllJetAt.zero
  refine (d.add (w.mono (by ugrow [c]))).congr ?_
  exact .of_forall (.of_forall fun _ => add_sub_right_comm _ _ _)

lemma packet (hd : AllJetAt subp A (datum a t) j) (n : ℕ) :
    Pulse.Joint subp A (draft a t n).field j z ∧
    Pulse.Joint subp (A * r^n) (draft a t n).gap j z ∧
    Ev ((medium a t).Accurate j z 0 (draft a t n)) ∧
    Cell subp (R r z) (A * recoil (R r z))
      (fun i y => (draft a t n).field i y - datum a t i) j z := by
  have h := holds ha hj
  obtain ⟨f,_,e,d⟩ := start_est ha hj hz hd
  obtain ⟨v,w,g,i⟩ := h.solve n (A := A)
    (fun _ hy => (start_est ha hj hy hd).2.1.mono (by ugrow [])) hz
  refine ⟨f.add (v.mono (by ugrow [h.small])),g.mono (by ugrow []),h.append_accurate hz f v e i,?_⟩
  have c := h.scale hz
  refine (d.add (w.mono (by ugrow [c,recoil_tick c.1 c.2.2]))).congr ?_
  exact .of_forall (.of_forall fun _ => add_sub_right_comm _ _ _)

end

/-! ## Transport to the patch -/

lemma action_gain {l A : Hy ℝ} (hA : A ≲[subp] 1)
    {M : Hy (WKB.Mode → Z → Mat 4 4)}
    (h : Cell subp l A (fun i y => M i y - 1) j z) :
    Cell subp l A (fun i y => action (M i y) - 1) j z := by
  have g : Cell subp l 1 M j z := by
    have g : Cell subp l 1 (fun i y => M i y - 1 + 1) j z := by pjet [h,hA]
    simpa only [sub_add_cancel] using g
  unfold Cell at *
  rw [← action_one]
  refine (h.comp_sub (B := 1) g (.const (.const _)) (fun N hN => ?_)).mono (by ugrow [])
  refine (jet_action (AllJetAt.id ?_)).mono (by ugrow [])
  have e : Ev (‖N‖ ≤ ‖M j (z + l • (0 : Z))‖ + ‖(1 : Mat 4 4)‖) := by
    filter_upwards [hN] with _ h
    rw [← mem_closedBall_zero_iff]
    refine (convex_closedBall _ _).segment_subset ?_ ?_ h
    · rw [mem_closedBall_zero_iff]; exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [mem_closedBall_zero_iff]; exact le_add_of_nonneg_left (norm_nonneg _)
  ugrow [e,g.val]

section
variable [SceneTheory] (ha : Placed a t) (hj : ChannelMode j) (hz : Home z)
include ha hj hz

lemma bridge : SheetBridge a t toward j z :=
  (sheets ha hj).bridge (hz.center _ _)

lemma relative :
    R r (sheetPath toward a t j z) ≐[subp] R r z := by
  have hn := (ha.sweep.seat_prism ha.mem).through
    (n := toward j) (hj.good.mono fun g => unit_member (rad_dir g.2))
    (hz.center a t)
  let y : Hy Z := sheetPath toward a t j z
  have e : Ev (rad (y-z) ≤ rad z / 100) := hn.near
  have q : Ev (rad y ≤ 2*rad z ∧ rad z ≤ 2*rad y) := by
    filter_upwards [e] with _ h
    have g := rad_sub_le y (y-z)
    rw [sub_sub_cancel] at g
    have i := rad_sub_le z (z-y)
    rw [sub_sub_cancel,rad_sub_comm] at i
    constructor <;> linarith only [g,h,i]
  change R r y ≐[subp] R r z
  ugrow [sizes r_pos y,sizes r_pos z,q,R_facts y,R_facts z]

lemma path_cell :
    Cell subp (R r z) (R r z) (sheetPath toward a t) j z := by
  have id : Cell subp (R r z) (R r z) (fun _ y => y) j z :=
    Cell.second (reg_id subp r_pos z) _
  simpa only [sub_add_cancel] using
    (((bridge ha hj hz).path.mono (by ugrow [hz.small])).add id)

lemma path_map {A : Hy ℝ} {f : Hy (Amp WKB.Mode)}
    (hf : Cell subp (R r (sheetPath toward a t j z)) A f j (sheetPath toward a t j z)) :
    Cell subp (R r z) A (fun i y => f i (sheetPath toward a t i y)) j z := by
  refine hf.probe (u := fun p : WKB.Mode × Z => p.1)
    (v := fun p => sheetPath toward a t p.1 (z + R r z • p.2))
    (positive_R r_pos _) (.of_forall rfl) (.of_forall (by simp)) (jet_center_fst _ _ _) ?_
  pjet [path_cell ha hj hz,reach r (sheetPath toward a t j z),relative ha hj hz]

lemma warp_diff {f : Hy (Amp WKB.Mode)} {A : Hy ℝ}
    (hf : Cell subp (R r z) A (fun i y => f i (sheetPath toward a t i y)) j z) :
    Cell subp (R r z) (A * recoil (R r z))
      (fun i y => warp a t f i y - f i (sheetPath toward a t i y)) j z := by
  simp only [warp]
  have e (M : Mat 10 10) (v : C) : mix M v - v = mix (M-1) v := by rw [sub_mix,mix_one]
  simp only [e]
  unfold mix
  have ht := recoil_tick (positive_R r_pos z) hz.small
  have d := action_gain (M := sheetRot toward a t)
    (ht.2.2.trans hz.small) (bridge ha hj hz).rot
  pjet [d,hf]

lemma warp_size {f : Hy (Amp WKB.Mode)} {A : Hy ℝ}
    (hf : Cell subp (R r z) A (fun i y => f i (sheetPath toward a t i y)) j z) :
    Cell subp (R r z) A (warp a t f) j z := by
  have r := recoil_tick (positive_R r_pos z) hz.small
  simpa only [sub_add_cancel] using
    (((warp_diff ha hj hz hf).mono (by ugrow [r,hz.small])).add hf)

lemma warp_arrives {f : Hy (Seat → Amp WKB.Mode)}
    (hf : Both (seats a) f t j (sheetPath toward a t j z)) :
    Both (seats a) (fun u => warp a u (f u)) t j z := by
  have b := bridge ha hj hz
  exact arrives_mix b.rot_both.action_map
    (Both.probe (y := (j,z)) hf Arrives.id.fst b.path_both)

lemma phase_arrives :
    Both (seats a) (θ a) t j z := by
  have b := bridge ha hj hz
  have h := connects ha hj
  have p := Both.probe (f := fun u => (medium a u).phase)
    (t := t) (K := seats a)
    (u := fun _ (p : WKB.Mode × Z) => p.1)
    (v := fun u (p : WKB.Mode × Z) => sheetPath toward a u p.1 p.2)
    (y := (j,z)) (h.phase b.mem) Arrives.id.fst b.path_both
  have v := (Both.first h.freq z).mul p
  exact v

omit ha hj hz in
lemma project_warp [UIdx] (a : Lot) (t : Seat) (f : Amp WKB.Mode) (j : WKB.Mode) (z : Z) :
    project (θ a t j z) (warp a t f j z) =
      action (sheetRot toward a t j z) *ᵥ (medium a t).emit f j (sheetPath toward a t j z) := by
  rw [warp,project_mix]; rfl

variable [Calibrated]

lemma warp_live (n : ℕ) :
    Both (seats a) (fun v => beam a v n) t j z ∧ Both (seats a) (fun v => gap a v n) t j z := by
  have h := live ha hj n (bridge ha hj hz).mem
  exact ⟨warp_arrives ha hj hz h.1,warp_arrives ha hj hz h.2⟩

omit hj in
lemma audible (n : ℕ) :
    Audible (seats a) (both channel) (θ a) (fun v => beam a v n) t z ∧
    Audible (seats a) (both channel) (θ a) (fun v => gap a v n) t z :=
  ⟨⟨fun _ hj => phase_arrives ha hj hz,fun _ hj => (warp_live ha hj hz n).1⟩,
   ⟨fun _ hj => phase_arrives ha hj hz,fun _ hj => (warp_live ha hj hz n).2⟩⟩

structure Amplitudes (a : Hy Lot) (t : Hy Seat) (j : Hy WKB.Mode) (z : Hy Z) (n : ℕ)
    (A : Hy ℝ) : Prop where
  main : Cell subp (R r z) A (beam a t n) j z
  near : Cell subp (R r z) (A * recoil (R r z))
    (fun i y => beam a t n i y - datum a t i) j z
  remainder : Cell subp (R r z) (A * r^n) (gap a t n) j z
  lin : Ev (Lin (cloth a t) (fun y => project (θ a t j y) (beam a t n j y)) z =
    -project (θ a t j z) (gap a t n j z))

variable [Gravity.API] [CovarianceAPI]

lemma amplitudes (n : ℕ) {A : Hy ℝ} (hd : AllJetAt subp A (datum a t) j) :
    Amplitudes a t j z n A := by
  have b := bridge ha hj hz
  have c := nook_small b.mem
  have m := holds ha hj
  obtain ⟨f,g,e,d⟩ := packet ha hj b.mem hd n
  have f₁ := path_map ha hj hz (f.cell c)
  have g₁ := path_map ha hj hz (g.cell c)
  have d₁ := path_map ha hj hz d
  refine ⟨warp_size ha hj hz f₁,?_,warp_size ha hj hz g₁,?_⟩
  · have w := warp_diff ha hj hz f₁
    refine (w.add (d₁.mono ?_)).congr (.of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm))
    have h := relative ha hj hz
    unfold recoil; cases weak <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ugrow [h]
  · filter_upwards [b.warp,e,(f.fix 2).cd,m.ride b.mem] with _ w e cf h
    have cd := Media.emit_cd (m := medium a t) (p := j)
      (v := (draft a t n).field) h.good.phase cf
    unfold Media.Accurate at e
    unfold beam gap
    rw [project_warp]
    refine (w.lin (.of_forall (fun y => project_warp a t _ j y)) h.sound cd).trans ?_
    rw [show sheetCo toward a t j = (medium a t).S j from rfl,e]
    simp [Media.emit,mulVec_neg]

end

end Sheet

end

section
open SmoothBranching.Extensions
open Sheet

/-! ## Angular stationarity -/

lemma station_transfer {u : Y × Z → ℝ} {g : Z → ℝ} {n : Y} {p : Y → Z}
    (hu : DifferentiableAt ℝ u (n,p n)) (hg : DifferentiableAt ℝ g (p n))
    (hp : DifferentiableAt ℝ p n)
    (he : fderiv ℝ (fun z => u (n,z)) (p n) = fderiv ℝ g (p n))
    (hval : (fun y => u (y,p y)) =ᶠ[𝓝 n] g ∘ p) :
    fderiv ℝ (fun y => u (y,p n)) n = 0 := by
  let L := fderiv ℝ u (n,p n)
  let d := fderiv ℝ p n
  have h₁ := hu.hasFDerivAt.comp n ((hasFDerivAt_id n).prodMk hp.hasFDerivAt)
  have h₂ := hu.hasFDerivAt.comp (p n) ((hasFDerivAt_const n _).prodMk (hasFDerivAt_id _))
  have h₃ := hu.hasFDerivAt.comp (f := fun y => (y,p n)) n ((hasFDerivAt_id n).prodMk (hasFDerivAt_const (p n) _))
  have e := (hg.hasFDerivAt.comp n hp.hasFDerivAt).unique
    (h₁.congr_of_eventuallyEq hval.symm)
  rw [← he] at e
  rw [show (fun z => u (n,z)) = u ∘ (fun z => (n,z)) from rfl,h₂.fderiv] at e
  change fderiv ℝ (u ∘ (fun y => (y,p n))) n = _
  rw [h₃.fderiv]
  ext v
  change L (v,0) = 0
  have e : L (0,d v) = L (v,d v) := DFunLike.congr_fun e v
  rw [show (v,0) = (v,d v) - (0,d v) by simp,map_sub,← e,sub_self]

-- Full clock regime throughout the internal estimates.

set_option linter.unusedSectionVars false
variable [Zoom] [Depth] [Bench]

def incident [UIdx] (a : Lot) (t : Seat) (h : Half) (z : Z) (n : Y) : Prop :=
  u a t n z = s h z ∧
  fderiv ℝ (u a t n) z = fderiv ℝ (s h) z ∧
  DifferentiableAt ℝ (fun p => u a t p.1 p.2) (n,z)

lemma warmer [UIdx] {z : Z} (hz : rad z < η) :
    ∀ᶠ y in 𝓝 z, rad y < η :=
  continuous_rad.continuousAt.eventually (gt_mem_nhds hz)

lemma station_of_incident [UIdx] {a : Lot} {t : Seat} {z : Z} {h : Half} {n : Y}
    (ha : ∀ z n, rad z < η → OnCone h r z → n ≠ 0 → dir n = bearing h z → incident a t h z n)
    (hz : rad z < η) (hc : OnCone h r z) (hn : n ≠ 0) (he : dir n = bearing h z) :
    u a t n z = s h z ∧ fderiv ℝ (fun v => u a t v z) n = 0 := by
  let p (v : Y) := put h (s h z) (ρ z) (dir v)
  have hp : DifferentiableAt ℝ p n :=
    (differentiableAt_const _).tx ((differentiableAt_dir hn).const_smul (h.sign * ρ z))
  have pe : p n = z := by unfold p; rw [he,put_s]
  obtain ⟨e,d,g⟩ := ha z n hz hc hn he
  refine ⟨e,?_⟩
  have hs := (smooth_s (n := 1) h hc.pos).differentiableAt one_ne_zero
  rw [← pe] at d g hs ⊢
  apply station_transfer g hs hp d
  have tnd : Tendsto p (𝓝 n) (𝓝 z) := pe ▸ hp.continuousAt
  filter_upwards [eventually_ne_nhds hn,tnd.eventually (warmer hz),
    tnd.eventually hc.eventually] with v hv h₁ h₂
  exact (ha _ _ h₁ h₂ hv (bearing_put hc.pos (rad_dir hv)).symm).1

variable [Early] [Slow] [Brief]

variable {a : Hy Lot} {t : Hy Seat} {z : Hy Z} {h : Hy Half} {n : Hy Y}

lemma Placed.incident (ha : Placed a t) (hz : Home z) (hc : Ev (OnCone h r z))
    (hn : Ev (n ≠ (0:Y))) (he : Ev (dir n = bearing h z)) :
    Ev (incident a t h z n) := by
  have hb : Ev (dir n ∈ bearings) := hn.mono fun h => unit_member (rad_dir h)
  have hj := ha.sweep.seat_into ha.mem (x := (dir n,z)) (hb.and (hz.center a t))
  have ht := (ha.sweep.seat_prism ha.mem).through hb (hz.center _ _)
  filter_upwards [hc,hn,he,hj.cd 1,ht.station] with _ hc hn he hj ht
  replace hj := hj.differentiableAt (by decide)
  have hw : dir (dir n) = bearing h z := by rw [dir_dir,he]
  obtain ⟨e,d⟩ := ht h hc hw
  refine ⟨by rw [u,e,key_phase,(planar_station hn he).1],?_,?_⟩
  · let L := dotProductB (tx 1 (-dir (dir n)))
    let f := into (useKit a t) (lift0 t)
    have hf : DifferentiableAt ℝ (f (dir n)) z :=
      hj.comp z ((differentiableAt_const (dir n)).prodMk differentiableAt_id)
    change fderiv ℝ (L ∘ f (dir n)) z = _
    rw [fderiv_comp z L.differentiableAt hf,L.fderiv]
    ext v
    change tx 1 (-dir (dir n)) ⬝ᵥ fderiv ℝ (into _ _ _) z v = _
    rw [← jacmat_mulVec,← transpose_mulVec_dot,d,fderiv_s h hc.pos,hw]
  · have fst : DifferentiableAt ℝ Prod.fst (n,z) := differentiableAt_fst
    have nd := (differentiableAt_dir hn).comp (f := Prod.fst) (n,z) fst
    simp only [u,dir_dir,Profile.U]
    have h₁ := hj.comp (f := fun p : Y × Z => (dir p.1,p.2)) (n,z)
      (nd.prodMk differentiableAt_snd)
    exact ((differentiableAt_const 1).tx nd.neg).dotProduct h₁

/-! ## Carrier -/

lemma cubic (ha : Placed a t) (hz : Home z) (hn : rad n ≐ 1) :
    Cell mac (R r z) (R r z^3) (fun v y => u a t v y - planar y v) n z := by
  have d := jet_dir (AllJetAt.id (mac.of_bound (ann_bounds hn).2))
    (ann_bounds hn).1 (mac.of_bound hn.2)
  have d₁ : Cell mac (R r z) 1 (fun v _ => dir v) n z := Cell.first d _
  have hb : Ev (dir n ∈ bearings) :=
    (ann_bounds hn).1.mono fun p => unit_member (rad_dir (rad_pos_iff.mp p))
  have ht := (ha.sweep.seat_prism ha.mem).through hb (hz.center _ _)
  have c : Cell mac (R r z) (R r z^3)
      (fun v y => into (useKit a t) (lift0 t) (dir v) y - y) n z :=
    (d₁.prodMk (jet_snd_zero _ _)).comp_left ht.err
  simp only [u, ← key_phase, Profile.U, dir_dir, ← dotProduct_sub]
  pjet [c,d₁]

-- Probes for superposition estimates: center and R size.

structure Aperture (z : Hy Z) (q : Hy (Z → Z)) : Prop where
  center : Ev (q 0 = z)
  size : AllJetAt subp (R r z) q 0

variable {q : Hy (Z → Z)}

lemma Aperture.cell {P F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : Aperture z q)
    {A : Hy ℝ} {j : Hy P} {f : Hy (P → Z → F)} (hf : Cell subp (R r z) A f j z) :
    AllJetAt subp A (fun p => f p.1 (q p.2)) (j,0) :=
  hf.probe (x := (j,0)) (u := Prod.fst) (v := fun p => q p.2)
    (positive_R r_pos _) (.of_forall rfl) hq.center (jet_center_fst _ _ _)
    (AllJetAt.sub (Joint.second hq.size j) (by pjet [reach r z]))

section
variable (ha : Placed a t) (hz : Home z) (hq : Aperture z q)
include ha hz hq

lemma err (hn : rad n ≐ 1) :
    AllJetAt subp (R r z * recoil (R r z))
      (fun p => u a t p.1 (q p.2) - planar (q p.2) p.1) (n,0) := by
  refine hq.cell (f := fun v y => u a t v y - planar y v)
    (((cubic ha hz hn).mono_budget mac_subp).mono ?_)
  ugrow [recoil_tick (positive_R r_pos z) hz.small]

lemma carrier :
    Carrier subp r z q 0 (fun p => u a t p.1 (q p.2)) := by
  have h := planar_carrier r_pos (by ugrow []) hq.center hq.size
  refine ⟨r_pos,h.bounded,hq.center,hq.size,?_,?_,?_⟩
  · intro n hn
    simpa only [sub_add_cancel] using
      (((err ha hz hq hn).mono (by
        ugrow [recoil_tick (positive_R r_pos z) hz.small,hz.small])).add (h.jet n hn))
  · refine ⟨mac,R r z^3,by ugrow [hz.tiny,positive_R r_pos z],fun n hn => ?_⟩
    refine ((cubic ha hz hn).probe (u := fun v => v) (v := fun _ => z)
      (positive_R r_pos z) (.of_forall rfl) (.of_forall rfl) (jet_center _ _)
      (by simp only [sub_self]; exact .zero)).congr (hq.center.mono fun e => by dsimp; rw [e])
  · intro h hc A _ hp
    have hi : Ev (∀ z n, rad z < η → OnCone h r z → n ≠ 0 → dir n = bearing h z →
        incident a t h z n) := by
      exact ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hz => ev_imp.mpr fun hc =>
        ev_imp.mpr fun hn => ev_imp.mpr (ha.incident hz hc hn)
    filter_upwards [hi,hc,hz,(hq.size 0).cd,hp,hq.center] with _ hi hc hz c hp e
    have ht : Tendsto q (𝓝 0) (𝓝 z) := e ▸ c.continuousAt
    filter_upwards [ht.eventually (warmer hz), ht.eventually hc.eventually] with y hy g
    exact station_of_incident hi hy g
      (rad_pos_iff.mp (by rw [rad_smul,g.unit]; positivity))
      (by rw [dir_smul hp,dir_eq g.unit])

end

/-! ## Wave and cap -/

section
variable [UIdx] (a : Lot) (t : Seat) (k : ℕ)

def short := weave (both channel) (θ a t) (beam a t k)

def shortError := weave (both channel) (θ a t) (gap a t k)

/-- Radial envelope of the contribution near the cone bearing. -/
def halo (h : Half) (l : ℝ) (z : Z) :=
  envelope id h r (fun p => u a t p.1 p.2) (fun p => beam a t k p.1 p.2) (l,z)

def pitch (h : Half) (l : ℝ) (z : Z) := l/r * s h z

def ring (h : Half) := weave channel (pitch h) (halo a t k h)
end

abbrev Pale (a : Hy Lot) (t : Hy Seat) (w : Hy Y) :=
  Ev (w ∉ ((useKit a t).beam t.2).sector (δ/100))

lemma Pale.clear {w : Hy Y} (hp : Pale a t w) : Clear ((useKit a t).beam t.2).area w := by
  refine ⟨δ/200,by tempoB [δ_tick],?_⟩
  filter_upwards [δ_pos,hp] with _ d hp
  have p : 0 < δ / 200 := by positivity
  refine ⟨p,fun v hv _ => le_of_not_gt fun h => hp
    (Beam.sector_of_near (Beam.area_subset_sector _ p hv) (by linarith only [h]))⟩

lemma narrow (z : Hy Z) : Looks subp r 1 z (lens r 1 z).go 0 :=
  looks_lens r_pos (by ugrow []) _

lemma aperture (hp : Looks subp r 1 z q 0) : Aperture z q :=
  ⟨hp.center,hp.full r_pos⟩

lemma wide (z : Hy Z) : Aperture z (disk (R r z) z).go :=
  ⟨.of_forall (disk ..).center,plot_disk r_pos _ _⟩

abbrev OnChannel (l : Hy ℝ) := Ev (l ∈ channel.band)

section
variable [SceneTheory] [Calibrated] [Gravity.API] [CovarianceAPI]

lemma Placed.sound (ha : Placed a t) (hz : Ev (z ∈ patchSet a t)) : Ev (Sound (cloth a t) z) :=
  ((ha.sweep.scene_patch ha.mem hz).sturdy (0:Hy ℝ)).sound

variable (ha : Placed a t) (hz : Home z) (k : ℕ)
include ha hz

lemma amplitude {j : Hy WKB.Mode} (hj : ChannelMode j) : Amplitudes a t j z k 1 :=
  amplitudes ha hj hz k (ha.datum_size hj)

lemma short_arrives : Arrives (seats a) (fun v => short a v k) t z :=
  (audible ha hz k).1.arrives (both_ok channel_ok)

lemma short_lin : Ev (Lin (cloth a t) (short a t k) z = -shortError a t k z) := by
  have m : Ev (∀ j ∈ (both channel).band,
      Lin (cloth a t) (fun y => project (θ a t j y) (beam a t k j y)) z =
      -project (θ a t j z) (gap a t k j z)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hj => (amplitude ha hz k hj).lin
  have ok := both_ok channel_ok
  obtain ⟨a₁,a₂⟩ := audible ha hz k
  filter_upwards [a₁.unites ok 2,a₂.unites ok 0,ok.valid,m,ha.sound (hz.patch a t)]
    with _ u v w m s
  exact ((u.lin s).congr w m).unique v.value.neg

lemma level (hq : Aperture z q) :
    Level subp channel 1 (fun p => beam a t k p.1 (q p.2)) 0 :=
  fun _ hj => hq.cell (amplitude ha hz k hj).main

lemma missing (hq : Aperture z q) {w : Hy Y} (hp : Pale a t w) :
    Missing subp channel w (fun p => beam a t k p.1 (q p.2)) 0 :=
  fun _ hj hd => hq.cell (amplitudes ha hj hz k
    (shade_quiet (ha.sweep.seat_support ha.mem) hp.clear (ChannelMode.good hj) hd)).main

lemma short_size (m : ℕ) : Thin subp r (ε z * (r/d r z)^m) (short a t k) z := by
  have p := narrow z
  have q := aperture p
  exact (((glow_decay (carrier ha hz q) channel_ok (level ha hz k q) p m).map WKB.realPart).mono
    (by unfold ε; ugrow []))

lemma short_error : Thin subp r (r^k) (shortError a t k) z := by
  have p := narrow z
  have q := aperture p
  have g : Level subp channel (1*r^k) (fun x => gap a t k x.1 ((lens r 1 z).go x.2)) 0 :=
    fun _ hj => q.cell (amplitude ha hz k hj).remainder
  exact ((glow_decay (carrier ha hz q) channel_ok g p 0).map WKB.realPart).mono
    (by ugrow [sizes r_pos z])

lemma short_quiet (hc : Ev (OnCone h r z)) (hp : Pale a t (bearing h z)) (m : ℕ) :
    Pulse.Reg subp r ((ε z)^m) (short a t k) z := by
  have q := wide z
  exact ((leak_cone (carrier ha hz q) channel_ok (level ha hz k q) hc
    (missing ha hz k q hp) m).map WKB.realPart).mono (by unfold ε; ugrow [])

variable (hc : Ev (OnCone h r z))
include hc

lemma short_split (m : ℕ) : Pulse.Reg subp r ((ε z)^m) (short a t k - ring a t k h) z := by
  have q := wide z
  have g := (glow_split (carrier ha hz q) channel_ok (level ha hz k q) hc m).map WKB.realPart
  simp only [map_sub,one_mul] at g
  exact g

lemma halo_size {l : Hy ℝ} (hl : OnChannel l) :
    Cell subp (R r z) (ε z) (halo a t k h) l z :=
  (envelope_jet (carrier ha hz (wide z)) channel_ok (level ha hz k (wide z)) hc hl).mono
    (by unfold ε; ugrow [])

lemma halo_quiet (hp : Pale a t (bearing h z)) (m : ℕ) {l : Hy ℝ} (hl : OnChannel l) :
    Cell subp (R r z) ((ε z)^m) (halo a t k h) l z := by
  have q := wide z
  exact (envelope_quiet (carrier ha hz q) channel_ok (level ha hz k q) hc
    (missing ha hz k q hp) m hl).mono (by unfold ε; ugrow [])

omit ha hz in
lemma pitch_both (a : Hy Lot) (t : Hy Seat) (l : Hy ℝ) :
    Both (seats a) (fun _ => pitch h) t l z := by
  apply Arrives.fixed
  intro n
  exact hc.mono fun hc => (contDiffAt_fst.div_const _).mul
    ((smooth_s h hc.pos).comp (f := Prod.snd) (l,z) contDiffAt_snd)

lemma halo_both {l : Hy ℝ} (hl : OnChannel l) : Both (seats a) (fun v => halo a v k h) t l z := by
  simp only [Both,halo,envelope,mul_sub,trim,offset,id_eq]
  let integrand : Hy (Seat → Y → ℝ × Z → C) :=
    fun v n p => spiral (p.1 / r * u a v n p.2 - p.1 / r * s h p.2)
      (hood (dir n - bearing h p.2) • beam a v k (p.1,n) p.2)
  change Arrives (seats a) (fun v y => synth angular fun n => integrand v n y) t (l,z)
  refine arrives_synth (angular_ok subp) (f := integrand) ?_
  intro n hn
  have hj : ChannelMode (l,n) := mem_both.mpr ⟨hl,hn⟩
  have aud := (audible ha hz k).1
  have i := Arrives.id (K := seats a) (t := t) (x := (n,l,z))
  have move := (i.snd.fst.prodMk i.fst).prodMk i.snd.snd
  have hd : Arrives (seats a) (fun _ p => hood (dir p.1 - bearing h p.2.2)) t (n,l,z) := by
    apply Arrives.fixed
    intro m
    filter_upwards [hn,hc] with _ hn hc
    exact (hood_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffAt _
      (((contDiffAt_dir (ring_ne hn)).comp (f := Prod.fst) (n,l,z) contDiffAt_fst).sub
        ((smooth_bearing h hc.pos).comp (f := fun p => p.2.2) (n,l,z) contDiffAt_snd.snd))
  exact arrives_spiral
    ((move.andThen (aud.phase _ hj)).sub (i.snd.andThen (pitch_both hc a t l)))
    (hd.smul (move.andThen (aud.amplitude _ hj)))

lemma halo_audible :
    Audible (seats a) channel (fun _ => pitch h) (fun v => halo a v k h) t z :=
  ⟨fun l _ => pitch_both hc a t l, fun _ => halo_both ha hz k hc⟩

end

/-! ## Interpolating from the flat model -/

lemma endpoints {F : Hy (ℝ × Z → C)} {A L : Hy ℝ}
    (hp : Ev (0 < L)) (hs : L ≲[subp] 1)
    (hf : ∀ t : Hy ℝ, t ≲ L → AllJetAt subp A F (t,0)) :
    AllJetAt subp (A*L) (fun y => F (L,y) - F (0,y)) 0 := by
  refine AllJetAt.comp_sub (h := F) (f := fun y => (L,y)) (g := fun y => (0,y))
    ?_ (by pjet [hs]) (by pjet []) ?_
  · simp only [Prod.mk_sub_mk,sub_zero,sub_self]
    exact (AllJetAt.const (by ugrow [])).prodMk .zero
  · intro p h
    have e : Ev (|p.1| ≤ L ∧ (p.1,(0:Z)) = p) := by
      filter_upwards [h,hp] with _ h l
      obtain ⟨x,y,xp,yp,d,eq⟩ := h
      rw [← eq]
      have ht : x*L ≤ L := mul_le_of_le_one_left l.le (by linarith only [yp,d])
      simp [abs_of_nonneg,mul_nonneg,xp,l.le,ht]
    exact (hf p.1 (by ugrow [(ev_and.mp e).1])).congr_point ((ev_and.mp e).2)

lemma glow_cross (hp : Looks subp r 1 z q 0) {L : Hy ℝ}
    (hs : Ev (0 < L)) (hl : L ≲[subp] 1)
    {U : Hy (Y × Z → ℝ)} (hu : Carrier subp r z q 0 U)
    (he : ∀ n : Hy Y, rad n ≐ 1 →
      AllJetAt subp (R r z * L) (fun p => U p - stripe q p) (n,0))
    {B D : Hy (WKB.Mode × Z → C)}
    (hd : Level subp channel 1 D 0)
    (hb : Level subp channel (1*L) (fun p => B p - D p) 0) :
    AllJetAt subp (ε z * L)
      (fun y => glow channel r U B y - glow channel r (stripe q) D y) 0 := by
  let F : Hy (ℝ × Z → C) :=
    glow channel r (WKB.bridge L (stripe q) U) (WKB.bridge L D B)
  refine (endpoints (F := F) hs hl (fun t ht => ?_)).congr ?_
  · have small : t ≲[subp] 1 := by ugrow [hl,ht]
    have hq : Looks subp r 1 z (fun p => q p.2) (t,0) :=
      hp.compose (.of_forall rfl) (jet_snd_zero _ _)
    have hB : Level subp channel 1 (WKB.bridge L D B) (t,0) :=
      fun j hj => bridge_jet hu.bounded (ChannelMode.bounded hj) small (hd j hj) (hb j hj)
    exact (glow_decay (hu.bridge_carrier hl ht he) channel_ok hB hq 0).mono
      (by unfold ε; ugrow [])
  · exact hs.mono fun h => .of_forall fun y => by
      simp only [F,glow,chirp,WKB.bridge,div_self h.ne',zero_div,one_smul,zero_smul,add_zero,
        add_sub_cancel]

lemma short_recoil [SceneTheory] [Calibrated] [Gravity.API] [CovarianceAPI]
    (ha : Placed a t) (hz : Home z) (k : ℕ) :
    Thin subp r (ε z * recoil (R r z))
      (short a t k - blow r⁻¹ (Profile.wave (music a t))) z := by
  have p := narrow z
  have q := aperture p
  have h := recoil_tick (positive_R r_pos z) hz.small
  have hd : Level subp channel 1 (fun y : WKB.Mode × Z => datum a t y.1) 0 :=
    fun _ hj => Joint.first (ha.datum_size hj) _
  have hb : Level subp channel (1*recoil (R r z)) (fun y =>
      beam a t k y.1 ((lens r 1 z).go y.2) - datum a t y.1) 0 :=
    fun _ hj => q.cell (amplitude ha hz k hj).near
  have g := glow_cross p h.1 (h.2.2.trans hz.small) (carrier ha hz q)
    (fun _ => err ha hz q) hd (B := fun y => beam a t k y.1 ((lens r 1 z).go y.2)) hb
  refine (g.map WKB.realPart).congr ?_
  exact ha.flat_formula.mono fun e => .of_forall fun y => by
    simp only [Pi.sub_apply,blow,map_sub,e]
    rfl

end

/-! ## Far waves -/

/-! ## A simple cutoff function -/

def skirt : ContDiffBump (0:ℝ) := ⟨1,5/4,by norm_num,by norm_num⟩

def chute (x : ℝ) : ℝ := skirt x

lemma chute_one {x : ℝ} (h : |x| ≤ 1) : chute x = 1 :=
  skirt.one_of_mem_closedBall (by simpa [skirt] using h)

lemma chute_zero {x : ℝ} (h : 5/4 ≤ |x|) : chute x = 0 :=
  skirt.zero_of_le_dist (by simpa [skirt] using h)

lemma chute_jet (b : Budget) (x : Hy ℝ) : AllJetAt b 1 chute x := by
  by_cases h : Ev (x ∈ Metric.closedBall (0:ℝ) (5/4))
  · exact .of_compact (isCompact_closedBall ..) (fun _ _ => skirt.contDiff.contDiffAt) h
  refine AllJetAt.zero.congr ?_
  filter_upwards [ev_not.mpr h] with _ h
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
  exact chute_zero (le_of_not_ge fun g => hy (by simpa using g))

variable [Zoom] [Depth] [Bench]

def lampShade [UIdx] (z : Z) := chute ((rad z)^2/(η/4)^2)

-- The full clock and WKB dependencies are assumed in internal estimates below.

set_option linter.unusedSectionVars false

lemma shade_one [UIdx] {z : Z} (h : rad z < η/4) :
    lampShade =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h)] with y hy
  have p := (rad_nonneg _).trans_lt hy
  apply chute_one
  rw [abs_of_nonneg (by positivity), div_le_one (pow_pos p _)]
  exact pow_le_pow_left₀ (rad_nonneg _) hy.le _

variable [Early] [Slow] [Brief]

variable {a : Hy Lot} {t : Hy Seat} {h : Hy Half} {z : Hy Z}

lemma shade_off (hz : ¬ Home z) : Ev (lampShade =ᶠ[𝓝 z] fun _ => 0) := by
  filter_upwards [η_tick.1,ev_not.mpr hz] with _ p h
  have hl : η/2 < rad z := by linarith only [p,h]
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hl)] with y hy
  apply chute_zero
  rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
  have g : 0 ≤ η/2 := by positivity
  nlinarith only [sq_nonneg η,pow_le_pow_left₀ g hy.le 2]

lemma lampShade_jet (z : Hy Z) : AllJetAt subp 1 lampShade z := by
  by_cases hz : Home z
  · have g : AllJetAt subp 1 (fun y => (rad y)^2/(η/4)^2) z := by
      simp only [rad_sq]
      pjet [hz.small,reach r z,η_tick]
    exact g.comp_left (chute_jet _ _)
  exact AllJetAt.zero.congr (shade_off hz)

abbrev Distant (a : Hy Lot) (t : Hy Seat) (h : Hy Half) (z : Hy Z) :=
  Ev (z ∈ farHalf a t h)

lemma station_tick : Ev (0 < stationRadius) ∧ stationRadius ≐[subp] 1 := by
  unfold stationRadius
  ugrow [η_tick]

namespace Fan

section
variable [UIdx] (a : Lot) (t : Seat) (k : ℕ) (h : Half)

def medium : Media ℝ where
  S _ := cloth a t
  front _ := fan h
  freq l := l/r
  send := fanSend a t h

def source := (medium a t h).chop lampShade (halo a t k h)

/-- k steps of the recursion, with the source also depending on k
through the number of steps in the short construction. -/
def draft := (medium a t h).solve k (source a t k h)

end
end Fan

section
variable [UIdx] (a : Lot) (t : Seat) (k : ℕ) (h : Half)

def far := weave channel (pitch h) (Fan.draft a t k h).field
def farError := weave channel (pitch h) (Fan.draft a t k h).gap
end

variable [SceneTheory] [Calibrated] [Gravity.API] [CovarianceAPI]

lemma Placed.fans (ha : Placed a t) (hz : Distant a t h z) : FansFar a t h z :=
  ha.sweep.scene_far ha.mem hz

namespace Fan

abbrev Back (a : Hy Lot) (t : Hy Seat) (h : Hy Half) (z y : Hy Z) :=
  Distant a t h y ∧ Ev (bearing h y = bearing h z ∧ ρ y ≤ ρ z)

lemma here (hz : Distant a t h z) : Back a t h z z :=
  ⟨hz,.of_forall ⟨rfl,le_rfl⟩⟩

variable (ha : Placed a t) {l : Hy ℝ}
include ha

lemma back {y v : Hy Z} (hy : Back a t h z y) (hv : Ev (v ∈ farPath h y)) :
    Back a t h z v := by
  rw [Back,Distant,← ev_and]
  filter_upwards [(ha.fans hy.1).path,hv,hy.2] with _ path hv hy
  obtain ⟨m,e,s,_⟩ := path _ hv
  exact ⟨m,e.trans hy.1,s.trans hy.2⟩

lemma holds (hl : OnChannel l) :
    Holds subp r (medium a t h) l (fun y => tail r y) (fun _ => 1) (Back a t h z) := by
  refine ⟨r_pos,by tempoR [],?_,?_,fun _ => by tempoR [],?_,
    fun hy => (ha.fans hy.1).ride (ha.fans hy.1).cone,?_,?_,?_⟩
  · dsimp only [medium]; ugrow [channel_ok.freq hl]
  · dsimp only [medium]; pjet [channel_ok.bounded hl]
  · intro y hy
    have f := ha.fans hy.1
    exact (f.sturdy l).shrink (.of_forall one_pos) f.scale.2
  · intro y hy
    have f := ha.fans hy.1
    exact Joint.second ((roundAt_one.mp ((reg_s _ r_pos f.cone).shrink
      (positive_R r_pos y) f.scale.2)).mono f.scale.1) l
  · intro y hy
    have f := ha.fans hy.1
    exact Joint.second (roundAt_one.mp ((reg_bearing _ r_pos f.cone).shrink
      (positive_R r_pos y) f.scale.2)) l
  · intro A q hq y hy
    obtain ⟨g,e⟩ := (ha.fans hy.1).send (fun _ hv => hq _ (back ha hy hv))
    exact ⟨g,Cell.unit.mpr (g.mono (by ugrow [])),e⟩

lemma connects (hl : OnChannel l) :
    Connects (seats a) (fun u => medium a u h) t l (Back a t h z) := by
  have f := holds (h := h) (z := z) ha hl
  exact ⟨ha.mem, Arrives.fixed (v := fun l => l/r) (fun n => (f.jet n).cd), f.freq_ne,
    fun hy => Both.second (ha.fans hy.1).arrives l,
    fun hy => Arrives.fixed (v := fun p : ℝ × Z => s h p.2) (fun n => (f.phase hy n).cd),
    fun hy => Arrives.fixed (v := fun p : ℝ × Z => bearing h p.2) (fun n => (f.axis hy n).cd),
    fun hy => f.ride hy, fun hq _ hy =>
      (ha.fans hy.1).send_both (fun _ hv => hq _ (back ha hy hv))⟩

variable (hz : Distant a t h z) (k : ℕ)
include hz

lemma source_both (hl : OnChannel l) :
    Both (seats a) (fun v => source a v k h) t l z := by
  by_cases s : Home z
  · have g := halo_both ha s k (ha.fans hz).cone hl
    exact (connects ha hl).chop (here hz) (χ := fun _ => lampShade)
      (Arrives.fixed (fun n => (lampShade_jet z n).cd)) g
  · refine Arrives.zero.congr ha.mem ((shade_off s).mono fun g => ?_)
    filter_upwards [tendsto_snd.eventually (continuousAt_snd.eventually
      (Static.eventually (χ := lampShade) ⟨0,g⟩))] with y hy
    exact ((medium ..).chop_static hy _ _).symm

lemma audible :
    Audible (seats a) channel (fun _ => pitch h) (fun v => (draft a v k h).field) t z ∧
    Audible (seats a) channel (fun _ => pitch h) (fun v => (draft a v k h).gap) t z := by
  have g (l : Hy ℝ) (hl : OnChannel l) : Live (seats a) (fun v => draft a v k h) t l z :=
    (connects ha hl).solve (here hz) k (q := fun v => source a v k h)
      (fun _ hy => source_both ha hy.1 k hl)
  have p := pitch_both (ha.fans hz).cone a t
  exact ⟨⟨fun l _ => p l,fun l hl => (g l hl).1⟩,⟨fun l _ => p l,fun l hl => (g l hl).2⟩⟩

def Lit (a : Hy Lot) (t : Hy Seat) (h : Hy Half) (z : Hy Z) (k : ℕ) (A : Hy ℝ) :=
  ∀ y : Hy Z, Back a t h z y → Home y → ¬Ev (Static lampShade y) →
    ∀ l : Hy ℝ, OnChannel l →
      Cell subp (R r y) (A*ε y) (halo a t k h) l y

lemma day : Lit a t h z k 1 :=
  fun _ hy s _ _ hl => (halo_size ha s k (ha.fans hy.1).cone hl).mono (by ugrow [])

lemma dusk (hp : Pale a t (bearing h z)) (m : ℕ) : Lit a t h z k (r^m) := by
  intro y hy s _ l hl
  have p : Pale a t (bearing h y) := by
    filter_upwards [hp,hy.2] with _ g e using e.1.symm ▸ g
  have f := ha.fans hy.1
  have g : ε y ≲[subp] r := by unfold ε; ugrow [f.scale]
  exact (halo_quiet ha s k f.cone p (m+1) hl).mono (by simp only [pow_succ]; ugrow [g.pow m])

lemma dark (hb : Ev (ρ z ≤ 2*stationRadius)) : Lit a t h z k 0 := by
  intro y hy _ h₀
  exfalso
  apply h₀
  filter_upwards [hy.2,hb,(ha.fans hy.1).cone,η_tick.1] with _ hy hb hc p
  refine ⟨1,shade_one ?_⟩
  unfold stationRadius at hb
  linarith only [p,hb,hy.2,hc.radial,rad_le_R r y]

variable {A : Hy ℝ}

/-- Far solve estimates under envelope bounds backwards along the cone. -/
lemma solve (hs : Lit a t h z k A) (hl : OnChannel l) :
    Pulse.Joint subp (A*r / tail r z) (draft a t k h).field l z ∧
    Pulse.Joint subp (A*r^k / tail r z ^3) (draft a t k h).gap l z ∧
    Ev ((medium a t h).Accurate l z (source a t k h) (draft a t k h)) := by
  have f := holds (h := h) (z := z) ha hl
  have q (y : Hy Z) (hy : Back a t h z y) :
      Pulse.Joint subp (A / tail r y ^3) (source a t k h) l y := by
    by_cases c : Ev (Static lampShade y)
    · refine AllJetAt.zero.congr (c.mono fun c =>
        (continuousAt_snd.eventually c.eventually).mono fun _ g => (medium ..).chop_static g _ _)
    have s : Home y := by
      by_contra n
      exact c ((shade_off n).mono fun g => ⟨0,g⟩)
    have sc := (ha.fans hy.1).scale
    have j := Cell.unit.mp ((hs y hy s c l hl).shrink (positive_R r_pos y) sc.2)
    exact f.chop hy (lampShade_jet _) (j.mono (by unfold ε; ugrow [sc,s.tail_size]))
  obtain ⟨w,_,g⟩ := f.solve k q (here hz)
  exact ⟨w,g⟩

lemma source_match :
    Ev (Match channel (fun l => (medium a t h).emit (source a t k h) l z)
      (-TOp (cloth a t) lampShade (ring a t k h) z)) := by
  by_cases s : Home z
  · have f := ha.fans hz
    have e : Ev (∀ l ∈ channel.band, (medium a t h).emit (source a t k h) l z =
        -TOp (cloth a t) lampShade ((medium a t h).emit (halo a t k h) l) z) := by
      refine ev_forall.mpr fun l => ev_imp.mpr fun hl => ?_
      have ride := f.ride f.cone
      filter_upwards [ride,(lampShade_jet z 2).cd,
        (Both.fix (halo_both ha s k f.cone hl)).cd 2] with _ ride c d
      exact (medium ..).chop_spec ride.sound ride.good.phase c d
    filter_upwards [(halo_audible ha s k f.cone).unites channel_ok.toOk 2,e]
      with _ u e
    exact (u.top _ _).neg.congr u.nice.1 (fun _ hl => (e _ hl).symm)
  · filter_upwards [shade_off s,channel_ok.valid] with _ e ok
    have c : Static lampShade z := ⟨0,e⟩
    rw [c.top,neg_zero]
    exact Match.zero.congr ok fun l _ => by rw [Media.emit,source,Media.chop_static _ c,map_zero]

end Fan

section
open Fan

variable (ha : Placed a t) (hz : Distant a t h z) (k : ℕ)
include ha hz

lemma far_arrives : Arrives (seats a) (fun v => far a v k h) t z :=
  (audible ha hz k).1.arrives channel_ok.toOk

lemma far_lin : Ev (Lin (cloth a t) (far a t k h) z =
    -TOp (cloth a t) lampShade (ring a t k h) z - farError a t k h z) := by
  have e : Ev (∀ l ∈ channel.band, (medium a t h).Accurate l z
      (source a t k h) (draft a t k h)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hl => (solve ha hz k (day ha hz k) hl).2.2
  have ok := channel_ok.toOk
  obtain ⟨f,g⟩ := audible ha hz k
  have s := ha.sound (hz.mono fun h => h.1)
  filter_upwards [f.unites ok 2,g.unites ok 0,s,source_match ha hz k,e]
    with _ u v s q e
  exact (u.lin s).unique ((q.sub v.value).congr u.nice.1 (fun l hl => (e l hl).symm))

lemma decay_far {f : Hy (Amp ℝ)} {A : Hy ℝ}
    (hf : ∀ l : Hy ℝ, OnChannel l → Pulse.Joint subp A f l z) (m : ℕ) :
    Thin subp r (A * (r/d r z)^m) (weave channel (pitch h) f) z :=
  have g := ha.fans hz
  (train_cone (a := fun p => f p.1 ((lens r 1 z).go p.2)) channel_ok r_pos
    (by ugrow []) g.cone (narrow z) (fun l hl =>
      (aperture (narrow z)).cell ((hf l hl).cell g.scale.1)) m).map WKB.realPart

lemma decay_lit {A : Hy ℝ} (g : Lit a t h z k A) (m : ℕ) :
    Thin subp r (A*r / tail r z * (r/d r z)^m) (far a t k h) z :=
  decay_far ha hz (fun _ hl => (solve ha hz k g hl).1) m

lemma far_size (m : ℕ) :
    Thin subp r (ε z / tail r z * (r/d r z)^m) (far a t k h) z :=
  (decay_lit ha hz k (day ha hz k) m).mono (by unfold ε; ugrow [(ha.fans hz).scale])

lemma far_error :
    Thin subp r (r^k / tail r z ^3) (farError a t k h) z :=
  (decay_far ha hz (fun _ hl => (solve ha hz k (day ha hz k) hl).2.1) 0).mono (by ugrow [])

lemma far_quiet (hp : Pale a t (bearing h z)) (m : ℕ) :
    Thin subp r ((ε z)^m / tail r z) (far a t k h) z := by
  have g : r ≲[subp] ε z := by unfold ε; ugrow [(ha.fans hz).scale]
  exact (decay_lit ha hz k (dusk ha hz k hp m) 0).mono (by tempoR [g.pow m])

lemma far_anchor (hb : Ev (ρ z ≤ 2*stationRadius)) :
    Thin subp r 0 (far a t k h) z :=
  (decay_lit ha hz k (dark ha hz k hb) 0).mono (by ugrow [])

end

/-! ## Cutting to patch

The long corrections are only needed a little inside their regions.
-/

namespace Weld

section
variable [UIdx]

/-- Sector cutoff; constant near the vertex and the axis. -/
def wing (h : Half) (z : Z) :=
  (1 - chute (ρ z / (stationRadius * 11/10))) *
    chute (s h z / (stationRadius/300))

def bud (a : Lot) (t : Seat) (k : ℕ) := lampShade • short a t k

def plume (a : Lot) (t : Seat) (k : ℕ) (h : Half) := wing h • far a t k h

def torch (a : Lot) (t : Seat) (k : ℕ) :=
  bud a t k + (plume a t k .past + plume a t k .future)

-- Two open regions strictly inside the plateau of one cutoff or the other.

def Heart : Set Z :=
  {z | rad z < η / 4 ∧ ρ z < 2*stationRadius}

def High (h : Half) : Set Z :=
  {z | 3/2*stationRadius < ρ z ∧ |s h z| < stationRadius/300}

lemma wing_inner {z : Z} {h : Half} (p : 0 < stationRadius) (g : z ∈ High h) : wing h z = 1 := by
  obtain ⟨g,w⟩ := g
  have f : 0 < stationRadius * 11/10 := by positivity
  unfold wing
  rw [chute_zero, chute_one,sub_zero,mul_one]
  · rw [abs_div,abs_of_pos (by positivity : 0 < stationRadius/300),div_le_one (by positivity)]
    exact w.le
  · rw [abs_div,abs_of_pos f,abs_of_nonneg (ρ_nonneg z), le_div_iff₀ f]
    linarith only [g,p]

lemma wing_outer {z : Z} {h : Half} (p : 0 < stationRadius)
    (g : ¬(stationRadius ≤ ρ z ∧ |s h z| ≤ stationRadius/100)) :
    wing h =ᶠ[𝓝 z] fun _ => 0 := by
  unfold wing
  rcases not_and_or.mp g with e | e
  · filter_upwards [continuous_ρ.continuousAt.eventually (gt_mem_nhds (not_le.mp e))]
      with y hy
    rw [chute_one,sub_self,zero_mul]
    have f : 0 < stationRadius * 11/10 := by positivity
    rw [abs_div,abs_of_pos f,abs_of_nonneg (ρ_nonneg y),div_le_one f]
    linarith only [hy,p]
  · filter_upwards [(continuous_s h).abs.continuousAt.eventually (lt_mem_nhds (not_le.mp e))]
      with y hy
    apply mul_eq_zero_of_right
    apply chute_zero
    have f : 0 < stationRadius/300 := by positivity
    rw [abs_div,abs_of_pos f,le_div_iff₀ f]
    linarith only [hy,p]

lemma heart_open : IsOpen Heart :=
  (isOpen_lt continuous_rad continuous_const).inter (isOpen_lt continuous_ρ continuous_const)

lemma high_open (h : Half) : IsOpen (High h) :=
  (isOpen_lt continuous_const continuous_ρ).inter
    (isOpen_lt (continuous_s h).abs continuous_const)

end

abbrev Here (a : Hy Lot) (t : Hy Seat) (z : Hy Z) := Ev (z ∈ patchSet a t)

lemma wing_off (hz : Here a t z) (hh : ¬ Distant a t h z) :
    Ev (wing h =ᶠ[𝓝 z] fun _ => 0) := by
  filter_upwards [station_tick.1,hz,ev_not.mpr hh] with _ p g n
  exact wing_outer p (fun i => n ⟨g,i⟩)

lemma wing_size (ha : Placed a t) (hh : Distant a t h z) : Thin subp r 1 (wing h) z := by
  have g := ha.fans hh
  have v : Thin subp r 1 (fun y => ρ y / (stationRadius * 11/10)) z := by
    unfold Thin ThinAt Seen
    pjet [(narrow z).radius r_pos g.cone,g.scale,station_tick]
  have w : Thin subp r 1 (fun y => s h y / (stationRadius/300)) z := by
    unfold Thin ThinAt Seen
    pjet [(narrow z).normal g.cone,g.scale,station_tick,sizes r_pos z]
  unfold Thin ThinAt Seen wing
  pjet [(v.comp_left (chute_jet _ _)).jet,(w.comp_left (chute_jet _ _)).jet]

lemma shade_size (g : Home z) : Pulse.Reg subp r 1 lampShade z :=
  (roundAt_one.mpr (lampShade_jet z)).shrink (.of_forall one_pos) g.small

/-! Distributing the basic estimates over pieces -/

structure Shine (a : Hy Lot) (t : Hy Seat) (z : Hy Z) (f : Hy (Seat → Fabric)) : Prop where
  arrives : Arrives (seats a) f t z
  wave (m : ℕ) : Thin subp r (ε z / tail r z * (r/d r z)^m) (f t) z
  quiet {h : Hy Half} : Ev (OnCone h r z) → Pale a t (bearing h z) →
    ∀ m : ℕ, Thin subp r ((ε z)^m / tail r z) (f t) z

lemma Shine.add {f g : Hy (Seat → Fabric)} (hf : Shine a t z f) (hg : Shine a t z g) :
    Shine a t z (fun u => f u + g u) :=
  ⟨hf.arrives.add hg.arrives, fun m => (hf.wave m).add (hg.wave m),
   fun c p m => (hf.quiet c p m).add (hg.quiet c p m)⟩

lemma Shine.off (ha : Placed a t) {s : Hy (Z → ℝ)} (hs : Ev (s =ᶠ[𝓝 z] fun _ => 0))
    (f : Hy (Seat → Fabric)) : Shine a t z (fun u => s • f u) := by
  have g : Ev (s • f t =ᶠ[𝓝 z] fun _ => 0) :=
    hs.mono fun e => e.mono fun _ g => by rw [Pi.smul_apply',g,zero_smul]
  refine ⟨Arrives.zero.congr ha.mem ?_,fun _ => Seen.zero.congr g,
    fun _ _ _ => Seen.zero.congr g⟩
  exact hs.mono fun e => (tendsto_snd.eventually e).mono fun _ g => by simp [g]

lemma Shine.smul {f : Hy (Seat → Fabric)} {s : Hy (Z → ℝ)}
    (hf : Shine a t z f) (hs : Thin subp r 1 s z) :
    Shine a t z (fun u => s • f u) :=
  ⟨(Arrives.fixed (hs.cd r_pos)).smul hf.arrives,
   fun m => (hs.smul (hf.wave m)).mono (by ugrow []),
   fun c p m => (hs.smul (hf.quiet c p m)).mono (by ugrow [])⟩

lemma bud_shine (ha : Placed a t) (k : ℕ) : Shine a t z (fun u => bud a u k) := by
  by_cases g : Home z
  · refine Shine.smul (f := fun u => short a u k) ⟨short_arrives ha g k,
      fun m => (short_size ha g k m).mono (by ugrow [g.tail_size]),
      fun c p m => ((short_quiet ha g k c p m).thin r_pos).mono (by ugrow [g.tail_size])⟩
      ((shade_size g).thin r_pos)
  exact Shine.off ha (shade_off g) (fun u => short a u k)

lemma plume_shine (ha : Placed a t) (hz : Here a t z) (k : ℕ) (h : Hy Half) :
    Shine a t z (fun u => plume a u k h) := by
  by_cases g : Distant a t h z
  · refine Shine.smul (f := fun u => far a u k h)
      ⟨far_arrives ha g k, far_size ha g k, ?_⟩ (wing_size ha g)
    intro v c p
    apply far_quiet ha g k
    filter_upwards [c,(ha.fans g).cone,p] with _ c d p
    rwa [d.unique c]
  exact Shine.off ha (wing_off hz g) (fun u => far a u k h)

lemma shine (ha : Placed a t) (hz : Here a t z) (k : ℕ) : Shine a t z (fun u => torch a u k) :=
  (bud_shine ha k).add ((plume_shine ha hz k .past).add (plume_shine ha hz k .future))

/-! ## The two interior regions

We can retreat from pointwise equations and use them as germs.
-/

lemma retreat {E : Type} {f g : Hy (Z → E)} {s : Hy (Set Z)}
    (ho : Ev (IsOpen s))
    (he : ∀ y : Hy Z, Here a t y → Ev (y ∈ s) → Ev (f y = g y))
    (hz : Here a t z) (hs : Ev (z ∈ s)) : Ev (f =ᶠ[𝓝 z] g) := by
  have h : Ev (∀ y ∈ patchSet a t, y ∈ s → f y = g y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun p => ev_imp.mpr (he y p)
  filter_upwards [ho,h,hz,hs,Ω_open] with _ ho h hz hs o
  filter_upwards [(o _ _).mem_nhds hz,ho.mem_nhds hs] with y p q using h y p q

lemma heart_home (hc : Ev (z ∈ Heart)) : Home z := by
  filter_upwards [hc,η_tick.1] with _ hc p
  linarith only [hc.1,p]

lemma heart_zero (ha : Placed a t) (hz : Here a t z) (hc : Ev (z ∈ Heart))
    (k : ℕ) (h : Hy Half) : Ev (plume a t k h z = 0) := by
  by_cases g : Distant a t h z
  · have v : ‖far a t k h z‖ ≲[subp] 0 := (far_anchor ha g k (hc.mono fun c => c.2.le)).val
    have e : Ev (‖far a t k h z‖ = 0) := by ugrow [v]
    filter_upwards [e] with _ he
    simp [plume,norm_eq_zero.mp he]
  exact (wing_off hz g).mono fun e => by simp [plume,e.self_of_nhds]

lemma heart_glow (ha : Placed a t) (hz : Here a t z) (hc : Ev (z ∈ Heart)) (k : ℕ) :
    Ev (torch a t k =ᶠ[𝓝 z] short a t k) := by
  refine retreat (.of_forall heart_open) (fun y hy g => ?_) hz hc
  filter_upwards [heart_zero ha hy g k .past,heart_zero ha hy g k .future,g] with _ p f g
  simp [torch,p,f,bud,(shade_one g.1).self_of_nhds]

lemma high_distant (hz : Here a t z) (hc : Ev (z ∈ High h)) : Distant a t h z := by
  filter_upwards [hz,hc,station_tick.1] with _ hz hc p
  exact ⟨hz,by linarith only [hc.1,p],by linarith only [hc.2,p]⟩

lemma high_glow (ha : Placed a t) (hz : Here a t z) (hc : Ev (z ∈ High h)) (k : ℕ) :
    Ev (torch a t k =ᶠ[𝓝 z] bud a t k + far a t k h) := by
  refine retreat (.of_forall (high_open _)) (fun y hy g => ?_) hz hc
  have n : ¬ Distant a t h.op y := by
    intro p
    have c := (ha.fans (high_distant hy g)).cone
    apply ev_not.mp _ c
    filter_upwards [(ha.fans p).cone] with _ d
    intro c
    exact (show ∀ v : Half, v ≠ v.op by intro v; cases v <;> decide) _ (c.unique d)
  filter_upwards [g,wing_off hy n,station_tick.1] with _ g e p
  have i : plume a t k h y = far a t k h y := by simp [plume,wing_inner p g]
  have j : plume a t k h.op y = 0 := by simp [plume,e.self_of_nhds]
  simp only [torch,Pi.add_apply]
  rcases (show ∀ v : Half, v = .past ∨ v = .future by intro v; cases v <;> simp) h with d|d
  · rw [← d,i,show Half.future = h.op by rw [d]; rfl, j,add_zero]
  · rw [← d,i,show Half.past = h.op by rw [d]; rfl, j,zero_add]

/-! ## Residual

Heart: the short wave controls everything exactly.

High: the commutators cancel to all orders on overlap.

Elsewhere: absent, or wide with everything negligible.
-/

abbrev Residual (a : Hy Lot) (t : Hy Seat) (z : Hy Z) (k : ℕ) :=
  Thin subp r (r^k / tail r z ^ 3) (Lin (cloth a t) (torch a t k)) z

lemma heart_good (ha : Placed a t) (hz : Here a t z) (k : ℕ) (hc : Ev (z ∈ Heart)) :
    Residual a t z k := by
  have g := heart_home hc
  refine (((short_error ha g k).neg).mono (by ugrow [g.tail_size])).congr
    (retreat (.of_forall heart_open) (fun y hy c => ?_) hz hc)
  filter_upwards [heart_glow ha hy c k,short_lin ha (heart_home c) k] with _ e d
  exact (lin_congr .rfl e).trans d

lemma top_sub (S : Co) (s : Z → ℝ) {f g : Fabric} {x : Z}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    TOp S s (f - g) x = TOp S s f x - TOp S s g x := by
  simp only [TOp, pd_sub (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)),
    mulVec_sub,Finset.sum_sub_distrib,Pi.sub_apply]
  abel

lemma overlap_lin (ha : Placed a t) (hz : Here a t z) (k : ℕ) (c : Ev (z ∈ High h)) :
    Ev (Lin (cloth a t) (torch a t k) z =
      TOp (cloth a t) lampShade (short a t k - ring a t k h) z -
      lampShade z • shortError a t k z - farError a t k h z) := by
  have g := high_distant hz c
  have near : Ev (Lin (cloth a t) (bud a t k) z =
      TOp (cloth a t) lampShade (short a t k - ring a t k h) z +
      TOp (cloth a t) lampShade (ring a t k h) z - lampShade z • shortError a t k z) := by
    by_cases s : Home z
    · filter_upwards [ha.sound hz,short_lin ha s k,(short_arrives ha s k).cd 2,
        (lampShade_jet z 2).cd,((halo_audible ha s k (ha.fans g).cone).arrives channel_ok.toOk).cd 2]
        with _ d l w b v
      change ContDiffAt ℝ 2 (ring a t k h) z at v
      rw [bud,lin_product d b w,l,smul_neg,top_sub _ _ w v,sub_add_cancel,sub_eq_add_neg]
    · filter_upwards [shade_off s] with _ e
      have st : Static lampShade z := ⟨0,e⟩
      have o : bud a t k =ᶠ[𝓝 z] 0 := e.mono fun _ g => by simp [bud,g]
      rw [lin_congr .rfl o,lin_zero,st.top,st.top,e.self_of_nhds]
      simp
  filter_upwards [near,ha.sound hz,high_glow ha hz c k,(bud_shine (z := z) ha k).arrives.cd 2,
    (far_arrives ha g k).cd 2, far_lin ha g k] with _ n d e b f l
  rw [lin_congr .rfl e,lin_add d b f,n,l]
  abel

lemma overlap_loss (ha : Placed a t) (g : Distant a t h z) (k : ℕ) :
    Thin subp r (r^k / tail r z ^ 3)
      (fun y => TOp (cloth a t) lampShade (short a t k - ring a t k h) y -
        lampShade y • shortError a t k y) z := by
  by_cases s : Home z
  · have f := ha.fans g
    have c := shade_size s
    have v := short_split ha s k f.cone k
    have e : ε z ≲[subp] r := by unfold ε; ugrow [f.scale]
    have b := ((f.sturdy (0:Hy ℝ)).rates.top (Cell.second c _) (Cell.second v _)).fix
    exact Seen.sub ((Reg.thin b r_pos).mono (by ugrow [e.pow k,s.tail_size,f.scale]))
      (((c.thin r_pos).smul (short_error ha s k)).mono (by ugrow [s.tail_size]))
  · refine Seen.zero.congr ((shade_off s).mono fun e => e.eventually_nhds.mono fun y ey => ?_)
    have st : Static lampShade y := ⟨0,ey⟩
    simp [st.top,ey.self_of_nhds]

lemma high_good (ha : Placed a t) (hz : Here a t z) (k : ℕ) (c : Ev (z ∈ High h)) :
    Residual a t z k :=
  have g := high_distant hz c
  ((overlap_loss ha g k).sub (far_error ha g k)).congr
    (retreat (.of_forall (high_open _)) (fun _ hy => overlap_lin ha hy k) hz c)

lemma belt_cases (z : Hy Z) : Ev (z ∈ Heart) ∨
    (∃ h : Hy Half, Ev (z ∈ High h)) ∨ 1 ≲[subp] d r z := by
  by_cases hc : Ev (z ∈ Heart)
  · exact .inl hc
  right
  rcases cone_cases r z with ⟨h,g⟩|off
  · by_cases p : Ev (|s h z| < stationRadius / 300)
    · left; use h
      filter_upwards [ev_not.mpr hc,η_tick.1,g,p] with _ n v g p
      refine ⟨lt_of_not_ge fun low => n ?_,p⟩
      unfold stationRadius at low
      exact ⟨by linarith only [low,v,g.radial,rad_le_R r z],
        by unfold stationRadius; linarith only [low,v]⟩
    · right
      have e : Ev (stationRadius / 300 ≤ 3*d r z) := by
        filter_upwards [g,ev_not.mpr p,r_pos] with _ g n rp
        exact le_trans (not_lt.mp n) (g.thin rp)
      ugrow [e,station_tick]
  · right
    have e : Ev (stationRadius ≤ 136*d r z) := by
      filter_upwards [ev_not.mpr hc,η_tick.1,off_sizes r_pos off] with _ n v off
      refine le_of_not_gt fun low => n ?_
      unfold stationRadius at low
      exact ⟨by linarith only [low,v,off,rad_le_R r z],
        by unfold stationRadius; linarith only [low,v,off,rad_le_R r z,ρ_le_rad z]⟩
    ugrow [e,station_tick]

lemma broad (ha : Placed a t) (hz : Here a t z) (k : ℕ) (w : 1 ≲[subp] d r z) :
    Residual a t z k := by
  by_cases v : R r z ≲[subp] 1
  · have f := ha.sweep.scene_patch ha.mem hz
    have u := ((shine ha hz k).wave k).reg r_pos (v.trans w)
    have g := ((f.sturdy (0:Hy ℝ)).rates.lin (Cell.second u _)).fix
    have e : r / d r z ≲[subp] r := by ugrow [w]
    exact (Reg.thin g r_pos).mono (by unfold ε; ugrow [e.pow k,w,sizes r_pos z])
  · have n : ¬Home z := fun s => v s.small
    have g (h : Hy Half) := wing_off hz (h := h) (fun g => v (ha.fans g).scale.1)
    have e : Ev (torch a t k =ᶠ[𝓝 z] 0) := by
      filter_upwards [shade_off n,g .past,g .future] with _ u p f
      filter_upwards [u,p,f] with y u p f
      simp [torch,bud,plume,u,p,f]
    refine Seen.zero.congr (e.mono fun e => e.eventually_nhds.mono fun y ey => ?_)
    exact (lin_congr .rfl ey).trans (by rw [lin_zero]; rfl)

lemma good (ha : Placed a t) (hz : Here a t z) (k : ℕ) : Residual a t z k := by
  rcases belt_cases z with c|⟨h,g⟩|w
  · exact heart_good ha hz k c
  · exact high_good ha hz k g
  · exact broad ha hz k w

lemma level (ha : Sweep a) (k : ℕ) : WKBLevel a (fun t => torch a t k) k := by
  refine ⟨fun _ ht _ hz => (shine ⟨ha,ht⟩ hz k).arrives,?_⟩
  intro t z ht hz
  have p : Placed a t := ⟨ha,ht⟩
  have s := shine p hz k
  refine ⟨s.wave k,fun g => s.quiet (ev_and.mp g).1 (ev_and.mp g).2 k,?_,good p hz k⟩
  intro c
  have h : Ev (z ∈ Heart) := by
    filter_upwards [c,η_tick.1] with _ c v
    exact ⟨by linarith only [c,v], by unfold stationRadius; linarith only [c,v,ρ_le_rad z]⟩
  exact (short_recoil p (heart_home h) k).congr
    ((heart_glow p hz h k).mono fun e => e.sub .rfl)

end Weld

omit [Zoom] [Depth] [Bench] [Early] [Slow] [Brief] in
public lemma wkbTheory : WKBTheory where
  wkb _ _ ha k := ⟨_,Weld.level ha k⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Pulse.WKB.wkbTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.WKB
