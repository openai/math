module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Match.TrialUpdateAndContraction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Bind
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Exhale
import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColRead
import OAI.Analysis.AsymptoticField.Param
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SeeleyExtensionForShortSlab
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis AsymptoticField.AnalyticDisc
open AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative Harmonic.SolidHarmonic
open PotentialTheory.BiotSavart
open scoped AsymptoticField.Hyperfinite AsymptoticField.StandardScale
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.JoinedLayer
open AsymptoticField Slot ChamberSolution Set Match
open scoped FastCol FastVJet FastControl FastPack

@[expose] public section
variable [Scale] [Params] [Capacity] [Stress] [Router] [FoldingLayer.Tale] [Annals]

/-- Exterior singular-port reading on the right. -/
def hearRight (q : Both) (s : 𝓡) :=
  exhale degree ((suffixLayer q).combined s)

/-- Exterior singular-port reading on the proxy domain. -/
def hearLeft (q : Both) (s : 𝓡) :=
  exhale degree (fun x => q.1.proxy (s, x))

variable [Program.Script]

/-- The readings are exact on both sides — conditionally across the
proxy splice, given exact overlap with the proxy reading. -/
structure Receipt (q : Both) (r : Readouts degree) : Prop where
  matched : q.2.Matches r
  regular : ∀ s ∈ Icc 0 last,
    inhale degree (phi s) ((suffixLayer q).combined (phi s)) +
      down (phi s) (q.2.slow.ret (phi s)) =
    Program.port q.1 s + r.regular s
  right : EqOn r.outgoing (hearRight q) suffixTime
  left : EqOn (hearLeft q) (hearRight q) (early ∩ suffixTime) →
    EqOn r.outgoing (hearLeft q) early

/-- The inner matching worked at every control. -/
class Testimony [Inner] : Prop where
  matched : ∀ c ∈ controlBox, ∃ r, Receipt (Inner.pair c) r
end

namespace Gauge

/-!
## Splicing histories across the cut

A variant needed for using a proxy as an exterior field in Paper II A17.
We have two field histories (here, their projections on one multipole
reading). They may **not** agree across the cut; neither has a wide
collar. Nevertheless, we want to splice them into one, regular
and with good derivative rate. Furthermore, this operation
must be analytic as trial parameters vary, and in case of agreement,
must keep actual values everywhere.

Trick: before splicing, smoothly continue the right history
a little toward the left. Use a reproducing kernel on a shifted
interval shorter than the original derivative length. Thus a
short extrapolation can be realized by a nearly internal integral.
At each time it depends analytically on the trial parameters.
This avoids even having to splice across a single point —
any two inputs agreeing on some tiny overlap glue first, so that
reproduction applies even on the *left* in this case.
-/

section

/-! ### A piece of an early reading -/

variable [Scale]

abbrev sharp := scalePowerNorm (-0.83)

abbrev Vec [Capacity] := Col (VJet degree)

abbrev jumps := {v : 𝓡 | ‖v‖ ≤ HyperfiniteJoining.sight}

theorem emit_sub : steps emitRate ⊆ jumps := by
  intro v hv
  exact le_trans (show ‖v‖ ≤ emitRate⁻¹ from hv) (by trop [])

section
variable [Capacity]

/-- Regular and uniformly jet-small in some directions. Like a Match pulse,
with a fixed direction set. -/
structure Tape (f : 𝓡 → Vec) (I P : Set 𝓡) : Prop where
  reg : RegularOn f I
  jet : ∀ s ∈ I, JetBound P f s sharp

namespace Tape
variable {I P : Set 𝓡} {f g : 𝓡 → Vec}

theorem sub {J Q} (h : Tape f I P) (k : J ⊆ I) (m : Q ⊆ P) : Tape f J Q :=
  ⟨h.reg.mono k, fun _ hs => (h.jet _ (k hs)).mono_set m⟩

theorem congr (h : Tape f I P) (o : OpenRep I) (e : EqOn g f I) : Tape g I P :=
  ⟨h.reg.congr e, fun _ hs => (h.jet _ hs).congr ((o.isOpen.eventually_mem hs).mono e)⟩

theorem union {J} (h : Tape f I P) (k : Tape f J P) (i : OpenRep I) (j : OpenRep J) :
    Tape f (I ∪ J) P :=
  ⟨h.reg.union k.reg i j, fun s hs => hs.elim (h.jet s) (k.jet s)⟩

theorem fade (h : Tape f I P) (k : Tape g I P) {a : 𝓡 → 𝓡}
    (r : Regular a) (n : ∀ s, JetBound P a s 1) :
    Tape (fun s => f s + a s • (g s - f s)) I P where
  reg := h.reg.add ((r.mono (subset_univ I)).smul (k.reg.sub h.reg))
  jet s hs :=
    ((h.jet s hs).add ((n s).smul ((k.jet s hs).sub (h.jet s hs)))).mono (by simp)

end Tape

/-- The properties we want of a piece of an early reading. -/
structure Song [Params] (f : Both → 𝓡 → Vec) (I P : Set 𝓡) : Prop where
  tape : ∀ q ∈ bothSet, Tape (f q) I P
  rig : ∀ s ∈ I, RigOn (fun q => f q s) bothSet

end

/-! ### Extrapolation domain

Near the seam, look forward to a sampling interval inside the fold
stage, at distances between hop and 2 hop. Also going forward by
less, we stay in the fold stage if already there, and always stay
in the union of the proxy and fold domains.
-/

variable [Params]

namespace Splice

abbrev hop := cpowN (-0.26)
abbrev band := Metric.ball Slot.flip ‖hop‖

section
variable [FarApart] {s w : 𝓡}

theorem top (hs : s ∈ band) (hw : w ∈ Icc (0 : 𝓡) 2) :
    s + w • hop ≤ ChargingGeometry.entry := by
  have k : ‖s - Slot.flip‖ < ‖hop‖ := by rw [← dist_eq_norm]; exact hs
  refine (sub_le_sub_iff_right Slot.flip).mp ?_
  rw [add_sub_right_comm, show ChargingGeometry.entry -
    Slot.flip = foldDuration from sub_sub_cancel ..]
  exact (col_lt (cpowN_pos _).le (by trop [k, AsymptoticField.norm_mono hw.1 hw.2])).le

omit [FarApart] in
theorem bottom (hs : s ∈ band) : Slot.flip ≤ s + hop := by
  have k : ‖s - Slot.flip‖ < ‖hop‖ := by rw [← dist_eq_norm]; exact hs
  rw [norm_sub_rev] at k
  exact sub_le_iff_le_add'.mp (col_lt (cpowN_pos _).le k).le

theorem sample (hs : s ∈ band) (hw : w ∈ uIcc 1 2) :
    s + w • hop ∈ foldStage := by
  rw [uIcc_of_le (by norm_num)] at hw
  exact HyperfiniteJoining.Icc_subset_stage
    ⟨(bottom hs).trans (add_le_add le_rfl (le_mul_of_one_le_left (cpowN_pos _).le hw.1)),
     top hs ⟨zero_le_one.trans hw.1, hw.2⟩⟩

theorem path_right (hs : s ∈ band) (hf : s ∈ foldStage) (hw : w ∈ Icc 0 2) :
    s + w • hop ∈ foldStage := by
  have h : Slot.flip ≤ ChargingGeometry.entry := sub_le_self _ (cpowN_pos _).le
  rw [foldStage, stage_eq h]
  exact ⟨upper_after _ (le_add_of_nonneg_right (mul_nonneg hw.1 (cpowN_pos _).le))
    (stage_after hf), Or.inl (top hs hw)⟩

theorem path_union (hs : s ∈ band) (hw : w ∈ Icc 0 2) :
    s + w • hop ∈ early ∪ foldStage :=
  (le_total _ Slot.flip).imp Or.inl (fun h => HyperfiniteJoining.Icc_subset_stage ⟨h, top hs hw⟩)

end

/-! ### The extension -/

end Splice
open Splice

section
variable [Capacity]

/-- Extrapolating the fold history to the band. -/
def extend (g : 𝓡 → Vec) (s : 𝓡) := intervalIntegral 1 2 fun w => Seeley.Kernel.k w • g (s + w • hop)

abbrev offsets := {v : 𝓡 | ‖v‖ ≤ ‖hop‖}

omit [Params] in
theorem extrapolate {f : 𝓡 → Vec} {I s}
    (h : Tape f I jumps) (o : OpenRep I)
    (path : ∀ w ∈ Icc (0 : 𝓡) 2, s + w • hop ∈ I) : extend f s = f s := by
  exact Seeley.Kernel.reproduce o.isOpen h.reg path h.jet
    (show ‖hop‖ < HyperfiniteJoining.sight by trop [])

variable [FarApart]

theorem extend_tape {g : 𝓡 → Vec} (k : Tape g foldStage jumps) :
    Tape (extend g) band (steps emitRate) := by
  let F s w := Seeley.Kernel.k w • g (s + w • hop)
  have n : NearlyInternalOn (Function.uncurry F) (band ×ˢ uIcc 1 2) :=
    (Seeley.Kernel.ni.comp NearlyInternalOn.id.snd (fun _ h => h.2)).smul
      (k.reg.ni.comp (NearlyInternalOn.id.fst.add (NearlyInternalOn.id.snd.smul (.const _)))
        (fun _ h => sample h.1 h.2))
  have l w (hw : w ∈ uIcc 1 2) : RegularOn (fun s => F s w) band :=
    (RegularOn.const _).smul (k.reg.comp (RegularOn.id.add (.const _)) (fun _ h => sample h hw))
  have e w (hw : w ∈ uIcc 1 2) s (hs : s ∈ band) : JetBound offsets (fun y => F y w) s sharp := by
    have sub : offsets ⊆ jumps :=
      fun v hv => le_trans (show ‖v‖ ≤ ‖hop‖ from hv)
        (show ‖hop‖ ≤ HyperfiniteJoining.sight by trop [])
    have z : 0 ∈ jumps := norm_zero.trans_le (Real.exp_pos _).le
    exact ((JetBound.const _).smul ((k.jet _ (sample hs hw)).comp
      (f := fun y => y + w • hop) ((PositiveOrderJetBound.id z sub).add_const _))).mono
      (mul_le_of_le_one_left (Real.exp_pos _).le (Seeley.Kernel.bound w))
  have b : offsets ∈ nhds 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : 𝓡) (show 0 < ‖hop‖ by trop [])] with x hx
    exact (mem_ball_zero_iff.mp hx).le
  obtain ⟨r, j, _⟩ := regularOn_intervalIntegral_cjet (f := F) n l b (.ball _ _) e
  rw [show ‖(2 : 𝓡) - 1‖ = 1 by norm_num, one_mul] at j
  exact ⟨r, fun _ hs => (j _ hs).mono_set (fun v hv =>
    le_trans (show ‖v‖ ≤ emitRate⁻¹ from hv) (show emitRate⁻¹ ≤ ‖hop‖ by trop []))⟩

theorem extend_song {g} (k : Song g foldStage jumps) :
    Song (fun q => extend (g q)) band (steps emitRate) where
  tape _ h := extend_tape (k.tape _ h)
  rig _ hs := by
    intro q d hq
    refine Disc.ci (fun w hw => (Disc.const _).smul (k.rig _ (sample hs hw) d hq)) ?_
    intro z hz
    exact Seeley.Kernel.ni.smul ((k.tape _ (hq z hz)).reg.ni.comp
      ((NearlyInternalOn.const _).add (NearlyInternalOn.id.smul (.const _)))
        (fun _ hw => sample hs hw))

end

/-! ### Blending into the proxy history -/

namespace Splice

abbrev width := cpowN (-0.27)
abbrev beginTime := (Slot.flip - width) - width

/-- Transition finishes before the overlap; takes place in the band,
because width is smaller than hop. -/
def weight := cramp beginTime width

abbrev silent := Iio beginTime

theorem weight_zero {s} (hs : s ∈ silent) : weight s = 0 :=
  cramp.left (cpowN_pos _) (mem_Iio.mp hs).le

theorem silent_early : silent ⊆ early := by
  intro s hs
  have p : 0 ≤ width := (cpowN_pos _).le
  exact Or.inl ((mem_Iio.mp hs).le.trans ((sub_le_self _ p).trans (sub_le_self _ p)))

variable [FarApart]

theorem cases_early {s} (hs : s ∈ early) : s ∈ silent ∨ s ∈ band := by
  rcases lt_or_ge s beginTime with h | h
  · exact .inl h
  right
  change dist s Slot.flip < _
  rw [dist_eq_norm]
  rcases hs with hs | hs
  · rw [norm_sub_rev]
    rw [beginTime, sub_sub] at h
    exact (AsymptoticField.norm_mono (sub_nonneg.mpr hs) (sub_le_comm.mp h)).trans_lt (by trop [])
  trop [hs]

theorem initial {s : 𝓡} (hs : s ≤ 0) : s ∈ silent := by
  refine hs.trans_lt (sub_pos.mpr ?_)
  rw [Slot.flip, sub_sub, lt_sub_iff_add_lt]
  exact col_lt (by norm_num [ChargingGeometry.entry]) (by trop [])

theorem full {s} (hs : s ∈ early ∩ foldStage) :
    weight s = 1 ∧ s ∈ band := by
  have m : ‖s - Slot.flip‖ < Slot.tiny :=
    Fringe.close hs.1 (after_fringe.mp (stage_after hs.2)) (Real.exp_pos _)
  refine ⟨cramp.right (cpowN_pos _) ?_, Metric.mem_ball.mpr (by rw [dist_eq_norm]; trop [m])⟩
  rw [norm_sub_rev] at m
  rw [beginTime, sub_add_cancel, sub_le_comm]
  exact (col_lt (cpowN_pos _).le (by trop [m])).le

end Splice

variable [Capacity]

/-- Splice for one trial. -/
def splice (f g : 𝓡 → Vec) (s : 𝓡) := f s + weight s • (extend g s - f s)

theorem silent_splice (f g) : EqOn (splice f g) f silent :=
  fun _ h => by rw [splice, weight_zero h, zero_smul, add_zero]

variable [FarApart]

theorem song_splice {f g} (h : Song f early jumps) (k : Song g foldStage jumps) :
    Song (fun q => splice (f q) (g q)) early (steps emitRate) where
  tape q hq := by
    have m := h.tape q hq
    have a := (m.sub silent_early emit_sub).congr (.Iio _) (silent_splice _ (g q))
    have b := (m.sub (inter_subset_left (t := band)) emit_sub).fade
      ((extend_song k).tape q hq |>.sub inter_subset_right Subset.rfl)
      (cramp.reg beginTime width) (fun _ => cramp.jetNorm (by trop []))
    refine (a.union b (.Iio _) (open_early.inter (.ball _ _))).sub ?_ Subset.rfl
    intro s hs
    exact (cases_early hs).imp_right (fun l => ⟨hs, l⟩)
  rig s hs := by
    have m := h.rig s hs
    rcases cases_early hs with l | l
    · exact m.congr (fun _ _ => (silent_splice _ _ l).symm)
    exact m.add ((RigOn.const _).smul (((extend_song k).rig s l).sub m))

theorem splice_initial (f g) {s} (hs : s ≤ 0) : splice f g s = f s :=
  silent_splice _ _ (initial hs)

variable {f g : 𝓡 → Vec}

theorem splice_right (k : Tape g foldStage jumps) :
    EqOn (splice f g) g (early ∩ foldStage) := by
  intro s hs
  obtain ⟨e, m⟩ := full hs
  rw [splice, e, one_smul, add_sub_cancel]
  exact extrapolate k open_fold (fun _ => path_right m hs.2)

/-- If the histories in fact agreed on their overlap, the spliced one
is exact on all of early, even on the transition interval. -/
theorem splice_left (h : Tape f early jumps) (k : Tape g foldStage jumps)
    (e : EqOn f g (early ∩ foldStage)) : EqOn (splice f g) f early := by
  classical
  let j := early.piecewise f g
  have l : EqOn j f early := piecewise_eqOn _ _ _
  have r : EqOn j g foldStage := by
    intro t ht
    by_cases m : t ∈ early
    · exact (l m).trans (e ⟨m, ht⟩)
    exact piecewise_eq_of_notMem _ _ _ m
  have d := (h.congr open_early l).union (k.congr open_fold r) open_early open_fold
  intro s hs
  rcases cases_early hs with m | m
  · exact silent_splice _ _ m
  have a : extend g s = extend j s :=
    intervalIntegral_congr (fun w hw => congrArg (Seeley.Kernel.k w • ·) (r (sample m hw)).symm)
  rw [splice, a, extrapolate d (open_early.union open_fold) (fun _ => path_union m),
    l hs, sub_self, smul_zero, add_zero]

end

open ThroughLayer

/-!
## Changes for impulse

Regular and singular readings almost present themselves: at each
stress see what turning on the impulse channel did to the readings.
Then mix these changes (including first variation) as in Origins.
-/

section

open Impulse

variable [Scale] [Params] [Capacity]

/-- A family of readouts from the solver, indexed by prompt,
stress parameter and time. -/
abbrev Voices := Prompt → 𝓡 → 𝓡 → Vec

variable [Stress]

theorem change_ok [FarApart] {f : Voices} {t A} (h : Change.Sharp f t A)
    {p : Prompt} (hp : p.OK) : ChangeOK (play f p) t A := by
  have jets (s) (hs : s ∈ collar) := h.clear.plays_jet hp hs (fun σ hm => h.jet p hp σ hm s hs)
  refine {
    reg := h.clear.plays hp
    early := ?_
    norm := fun hs => (jets _ hs).norm
    jet := ⟨A, fun s hs _ => jets s hs⟩
    der := ?_ }
  · intro s ht
    exact (mix_congr (fun σ _ => h.early p σ s ht)).trans (mix_const 0)
  · intro s hs
    have d (g : 𝓡 → Vec) : cds univ [1] g s = deriv g s :=
      (dirDerivWithin_one ..).trans (congrFun derivWithin_univ s)
    rw [← d]
    exact h.clear.cds_bound hp hs [1] (fun σ hm => by rw [d]; exact h.der p hp σ hm s hs)

end

/-!
## The three mixed readings

Here "regular" and "singular" are the impulse **changes** that will be
fed back, and "echo" is the singular reading with impulse **off** —
on the archive part; to accommodate all earlier times as well we will
complete it using fold and proxy readings.
-/

section
open Impulse Readout

variable [Scale] [par : Params] [Capacity] [Annals]

abbrev idle : Voices := fun p => exhaleRaw p.idle

variable [Stress] [Router]

def regular (q : Both) := play Change.F q.prompt
def singular (q : Both) := play Change.G q.prompt
def echo (q : Both) := play idle q.prompt

variable [RouterLaw]

theorem echo_reg [SharpLaw] {q} (h : q ∈ bothSet) : RegularOn (echo q) hours :=
  SharpLaw.clear.plays (Both.prompt_ok h)

omit [Annals] in
theorem plays_rig {f : Voices} {I s} (h : Clear f I) (hs : s ∈ I) :
    RigOn (fun q => play f q.prompt s) bothSet :=
  (h.plays_rig hs).comp Both.prompt_rig (fun _ => Both.prompt_ok)

theorem regular_rig [ChangeLaw] {s} (hs : s ∈ collar) :
    RigOn (fun q => regular q s) bothSet :=
  plays_rig ChangeLaw.regular.clear hs

theorem singular_rig [ChangeLaw] {s} (hs : s ∈ collar) :
    RigOn (fun q => singular q s) bothSet :=
  plays_rig ChangeLaw.singular.clear hs

theorem echo_rig [SharpLaw] {s} (hs : s ∈ hours) :
    RigOn (fun q => echo q s) bothSet :=
  plays_rig SharpLaw.clear hs

variable [FarApart] {q : Both}

theorem regular_ok [ChangeLaw] (h : q ∈ bothSet) :
    ChangeOK (regular q) onset (scalePowerNorm (-2.3)) :=
  change_ok ChangeLaw.regular (Both.prompt_ok h)

theorem singular_ok [ChangeLaw] (h : q ∈ bothSet) :
    ChangeOK (singular q) kick (scalePowerNorm (-1.7)) :=
  change_ok ChangeLaw.singular (Both.prompt_ok h)

variable [SharpLaw] {s : 𝓡}

abbrev generous := Real.exp (par.B 266)

theorem echo_jet (h : q ∈ bothSet) (hs : s ∈ hours) :
    JetBound (steps (heardRate s)) (echo q) s generous :=
  SharpLaw.clear.plays_jet (Both.prompt_ok h) hs (SharpLaw.jet _ (Both.prompt_ok h) _ hs)

theorem echo_delta (h : q ∈ bothSet) (hs : s ∈ hours) :
    ‖echo q s - idle q.prompt 0 s‖ ≤ scalePowerNorm (-1.83) :=
  (SharpLaw.clear.plays_var (Both.prompt_ok h) hs
    (fun _ hσ => (SharpLaw.jet _ (Both.prompt_ok h) _ hs _ hσ).norm)).trans
    (by trop [Stress.bound])

theorem echo_norm (h : q ∈ bothSet) (hs : s ∈ hours) :
    ‖echo q s‖ ≤ sharp :=
  um_pass ((echo_delta h hs).trans (by trop [])) (SharpLaw.base _ (Both.prompt_ok h) _ hs)

theorem echo_change (h : q ∈ bothSet) (hs : s ∈ hours) (ho : onset ∈ hours) (ht : onset ≤ s) :
    ‖echo q s - echo q onset‖ ≤ scalePowerNorm (-1.83) :=
  um_trans (echo_delta h hs)
    (um_trans' (SharpLaw.change _ (Both.prompt_ok h) _ hs ht) (echo_delta h ho))

end

/-!
## Exact readings

Compatibility with the physical fields, for the archive readings that
incorporate solving the change through final impulse. For regular-port
matching, also combine here with the idle programming condition.
-/

section
variable [Scale] [Params] [Capacity] [Stress] [HarmFrame]

theorem mix_apply (J : VJet.Reader) (C : Col (VJet degree) →L[𝓡] Col (VJet degree))
    {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : RegularOn (Function.uncurry f) (disk ×ˢ univ)) :
    mix (fun σ => C (J.apply degree (f σ))) =
      C (J.apply degree (fun x => mix (fun σ => f σ x))) := by
  have o := open_disk.isOpen
  have n := o.mem_nhds zero_mem_disk
  have m : J.Family f disk := ⟨o, h.mono fun _ hp => ⟨hp.1, trivial⟩⟩
  let v x := cds univ [1] (fun σ => f σ x) 0
  have hz : NearlyInternalOn (f 0) J.domain := m.ni_cds zero_mem_disk []
  have hv : NearlyInternalOn v J.domain := m.ni_cds zero_mem_disk [1]
  have hw : NearlyInternalOn (tau • v) J.domain := (NearlyInternalOn.const tau).smul hv
  rw [mix, ((m.reg_apply degree).regAt n).cdr.dirDerivWithin_clm, ← cds_singleton,
    m.cds_apply degree zero_mem_disk, ← map_smul, ← map_add,
    ← J.apply_smul _ hv, ← J.apply_add degree hz hw]
  rfl

/-- Mixing commutes with singular reading. -/
theorem mix_exhale {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : RegularOn (Function.uncurry f) (disk ×ˢ univ)) :
    mix (fun σ => exhale degree (f σ)) = exhale degree (fun x => mix (fun σ => f σ x)) := by
  have r : RegularOn (Function.uncurry (fun σ x => f σ (readRad • x))) (disk ×ˢ univ) :=
    h.comp (RegularOn.id.fst.prod
      ((RegularOn.const readRad).smul RegularOn.id.snd)) fun _ hp => ⟨hp.1, trivial⟩
  exact mix_apply .shell (VJet.cscaleOut (1 / readRad)) r

omit [Capacity] [HarmFrame] in
theorem mix_affine {f : 𝓡 → AsymptoticVector3} (h : RegularAt f 0) (a : 𝓡) (b : AsymptoticVector3) :
    mix (fun σ => a • (f σ + b)) = a • (mix f + b) := by
  rw [mix_scale (h.add (.const b)), mix_plus h (.const b), mix_const]

/-- Mixing commutes with regular reading. -/
theorem mix_inhale {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : RegularOn (Function.uncurry f) (disk ×ˢ univ)) (t) :
    mix (fun σ => inhale degree t (f σ)) =
      inhale degree t (fun x => mix (fun σ => f σ x)) := by
  let X x := lab (term t) ((1 / 8 : 𝓡) • x)
  let g σ x := Nscl⁻¹ • (f σ (X x) + boost)
  have p : RegularOn (fun z => (z.1, X z.2)) (disk ×ˢ univ) :=
    RegularOn.id.fst.prod ((RegularOn.const _).add
      ((RegularOn.const _).smul ((RegularOn.const _).smul RegularOn.id.snd)))
  have r : RegularOn (Function.uncurry g) (disk ×ˢ univ) :=
    (RegularOn.const _).smul ((h.comp p (fun _ hp => ⟨hp.1, trivial⟩)).add (.const boost))
  have e x : mix (fun σ => g σ x) = Nscl⁻¹ • (mix (fun σ => f σ (X x)) + boost) :=
    mix_affine ((h.holdRight (mem_univ (X x))).regAt
      (open_disk.isOpen.mem_nhds zero_mem_disk)) _ _
  have a := mix_apply .ball (VJet.cscale (1 / (1 / 8))) r
  rw [funext e] at a
  exact a

end

section
open Impulse

theorem combination [Scale] [Params] [Stress] (L : Vortex) (s : 𝓡) :
    L.combined s = fun x => mix (fun σ => L.b (s, σ) x) := rfl

-- Abstract away from the layer before slicing (less defeq/unfolding).
theorem sliced [Scale] [Params] (f : (𝓡 × 𝓡) → AsymptoticVector3 → AsymptoticVector3)
    (h : RegularOn (Function.uncurry f) (base hours ×ˢ univ)) {s} (hs : s ∈ hours) :
    RegularOn (Function.uncurry (fun σ => f (s, σ))) (disk ×ˢ univ) :=
  h.comp (((RegularOn.const s).prod RegularOn.id.fst).prod RegularOn.id.snd)
    (fun _ h => ⟨⟨hs, h.1⟩, trivial⟩)

variable [NearlyInternal.ColKernelTheory]
wvariable AnnalsLaw

theorem winds {p : Prompt} (hp : p.OK) {s} (hs : s ∈ hours) :
    RegularOn (Function.uncurry (fun σ => (Annals.layer p).b (s, σ))) (disk ×ˢ univ) :=
  sliced _ (AnnalsLaw.historic hp).toEvolving.reg_b hs

variable [HarmFrame]
wvariable RouterLaw SuffixLaw ChangeLaw
variable {q : Both} {s : 𝓡}

/-- On archive times the outgoing singular reading supplied by the layer
itself, as a sum: echo + change. -/
theorem echo_eq [SharpLaw] (h : q ∈ bothSet) (hs : s ∈ hours) :
    echo q s + singular q s = hearRight q s := by
  have hp := Both.prompt_ok h
  have m := mix_plus (SharpLaw.clear.slice hp hs)
    (ChangeLaw.singular.clear.slice hp hs.2)
  rw [hearRight, ((SuffixLaw.joint _ h).right.agrees hs).combined, combination]
  have e := mix_exhale (winds hp hs)
  refine m.symm.trans ((mix_congr ?_).trans e)
  intro σ hσ
  dsimp only
  rw [ChangeLaw.agreeG _ hp _ hσ _ hs]
  exact add_sub_cancel _ _

wvariable IdleLaw

/-- Exact reconciliation on the regular channel: layer reading together
with down-transfer (of the slow port) is program + change. -/
theorem regular_eq (h : q ∈ bothSet) (hs : s ∈ Icc 0 last) :
    inhale degree (phi s) ((suffixLayer q).combined (phi s)) +
      down (phi s) (q.2.slow.ret (phi s)) =
    Program.port q.1 s + regular q s := by
  let P := Program.port q.1 s - down (phi s) (q.2.slow.ret (phi s))
  have hp := Both.prompt_ok h
  have k := phi_archive hs
  rw [((SuffixLaw.joint _ h).right.agrees k).combined, add_comm (Program.port _ _),
    ← eq_sub_iff_add_eq, add_sub_assoc]
  have m := mix_plus (ChangeLaw.regular.clear.slice hp (le_mem_collar hs.2))
    (RegularAt.const P)
  rw [mix_const] at m
  rw [combination]
  refine (mix_inhale (winds hp k) (phi s)).symm.trans ((mix_congr ?_).trans m)
  intro σ hσ
  dsimp only
  rw [ChangeLaw.agreeF _ hp _ hσ _ k, eq_sub_iff_add_eq.mpr (IdleLaw.agree h _ hs _ hσ)]
  exact (sub_add_cancel _ _).symm

end

/-!
## Assembling trial readings

Combine the exterior reading before the cut with that of the
after-cut layer, including solving the change through final impulse.
Read around the cut with the smooth splice.
This gives the final mixed readouts of the two-way port matching
process (Paper II A17). Keeping also their exact interpretation as
readings of the layer (conditional on proxy accuracy where relevant).
-/

/-! ### Early readings, on the two sides -/

section

wvariable Capacity

theorem proxy {q : Both} (h : q ∈ bothSet) : q.1.proxy.Good := h.1.1.2

theorem left_initial [HarmFrame] {q : Both} (h : q ∈ bothSet) {s} (hs : s ≤ 0) :
    hearLeft q s = 0 := by
  have e : (fun x => q.1.proxy (s, x)) = fun _ => 0 := funext ((proxy h).initial s hs)
  rw [hearLeft, e, exhale_zero]

wvariable FarApart Capacity.PortLaw
variable [HarmFrame] [HarmColShift]

theorem song {b : Both → 𝓡 → AsymptoticVector3 → AsymptoticVector3} {I} (o : OpenRep I)
    (r : ∀ q ∈ bothSet, RegularOn (Function.uncurry (b q)) (I ×ˢ readShell))
    (j : ∀ q ∈ bothSet, ∀ s ∈ I, ∀ x ∈ readShell,
      JetBound (proxyDirections x) (Function.uncurry (b q)) (s, x) (scalePowerNorm (-0.84)))
    (d : ∀ s ∈ I, ∀ x ∈ readShell, RigOn (fun q => b q s x) bothSet) :
    Song (fun q s => exhale degree (b q s)) I jumps where
  tape q h := by
    have fee : Real.exp 1 * scalePowerNorm (-0.84) ≤ sharp := by trop []
    refine ⟨exhale_reg _ o.isOpen (r _ h), fun s hs =>
      (exhale_cjet Slot.degree_le o.isOpen (r _ h) hs (fun x hx => ?_)).mono fee⟩
    exact (j _ h _ hs _ hx).left (fun _ hv =>
      ⟨mem_closedBall_zero_iff.mpr hv, Metric.mem_closedBall_self (norm_nonneg _)⟩)
  rig s hs := by
    intro q k hq
    refine exhale_disc _ ?_ (fun x hx => d s hs x hx k hq)
    exact fun z hz => (r _ (hq z hz)).ni.comp
      ((NearlyInternalOn.const s).prod .id) fun _ hx => ⟨hs, hx⟩

theorem left_song : Song hearLeft early jumps := by
  refine song (b := fun q s x => q.1.proxy (s, x)) open_early ?_ ?_ ?_
  · exact fun _ h => (proxy h).reg.mono fun _ k => ⟨k.1, one_lt_of_readShell k.2⟩
  · intro q h s hs x hx
    change JetBound _ (⇑q.1.proxy) _ _
    exact ((proxy h).jet (s, x) ⟨hs, one_lt_of_readShell hx⟩).mono (by trop [])
  · exact fun s _ x _ q k _ =>
      k.fst.fst.snd.map (BoundedContinuousFunction.evalCLM 𝓡 (s, x))

variable [NearlyInternal.ColKernelTheory]
wvariable RouterLaw SuffixLaw FoldingLayer.TaleLaw

theorem right_song : Song hearRight foldStage jumps := by
  refine song (b := fun q => (suffixLayer q).combined) open_fold ?_ ?_ ?_
  · exact fun _ h => (SuffixLaw.joint _ h).ribbon.reg_combined.mono fun _ k => ⟨Or.inl k.1, trivial⟩
  · intro q h s hs x hx
    exact (SuffixLaw.joint _ h).left.exterior
      (FoldingLayer.TaleLaw.ambient (Both.prompt_ok h)).toHarvest le_rfl (by trop [Stress.bound])
        hs (one_lt_of_readShell hx)
  · intro s hs x hx q d hq
    have m := FoldingLayer.TaleLaw.glow (Both.prompt_rig d hq) (fun z hz => Both.prompt_ok (hq z hz))
    exact glow_disc (fun z hz => (SuffixLaw.joint _ (hq z hz)).left) m hs (one_lt_of_readShell hx)

end

/-! ### Putting it together -/

section
variable [Scale] [Params] [Tick] {s : 𝓡}

theorem overlap (h : s ∈ early) (k : s ∈ suffixTime) : s ∈ foldStage := by
  rw [suffix_eq] at k
  rw [foldStage, stage_eq Tick.fold.le]
  exact ⟨k.1, before_mono Tick.fold.le h⟩

theorem past {s : 𝓡} (hs : s ≤ 0) : s ∈ early :=
  Or.inl (hs.trans ((((Tick.turn.trans Tick.back).trans Tick.rt).trans Tick.tip).le))

theorem aimed (h : s ∈ foldStage) : s < onset :=
  Tick.arch.left (stage_before h)

theorem on_time (h : onset ≤ s) (k : s ∈ collar) : s ∈ hours :=
  ⟨Or.inl (Tick.arch.le.trans h), k⟩

end

section

variable [Scale] [Params] [Capacity] [Stress] [FoldingLayer.Tale] [Router] [Annals]

/-- Collect the necessary facts so far to assemble the singular reading. -/
class Inputs : Prop where
  left : Song hearLeft early jumps
  right : Song hearRight foldStage jumps
  initial : ∀ q ∈ bothSet, ∀ s ≤ 0, hearLeft q s = 0
  exactEcho : ∀ q ∈ bothSet, ∀ s ∈ hours, echo q s + singular q s = hearRight q s

open Classical in
/-- The no-impulse singular readout on the collar. Up to the cut we
use the splice; after, read from the suffix layer with impulse change
subtracted out. After onset we allow the late rate (`rhoS`); the slow
prediction will continue the piece through onset, where the
`emitRate` bound holds. -/
def emission (q : Both) : 𝓡 → Vec :=
  early.piecewise (splice (hearLeft q) (hearRight q)) (hearRight q - singular q)

variable {q : Both}

theorem on_early : EqOn (emission q) (splice (hearLeft q) (hearRight q)) early := by
  classical
  exact piecewise_eqOn _ _ _

variable [Inputs] [FarApart]

theorem song_early : Song emission early (steps emitRate) := by
  have m := song_splice Inputs.left Inputs.right
  exact ⟨fun _ h => (m.tape _ h).congr open_early on_early,
    fun _ hs => (m.rig _ hs).congr (fun _ _ => (on_early hs).symm)⟩

variable [Tick] [RouterLaw] [ChangeLaw]

theorem right_eq (h : q ∈ bothSet) {s} (hs : s ∈ suffixTime) :
    emission q s + singular q s = hearRight q s := by
  by_cases k : s ∈ early
  · have a := overlap k hs
    rw [on_early k, splice_right (Inputs.right.tape _ h) ⟨k, a⟩,
      (singular_ok h).early ((aimed a).le.trans onset_lt_kick.le), add_zero]
  classical
  rw [emission, piecewise_eq_of_notMem _ _ _ k, Pi.sub_apply, sub_add_cancel]

theorem on_fold (h : q ∈ bothSet) : EqOn (emission q) (hearRight q) foldStage := by
  intro s hs
  have a := right_eq h (Or.inl hs)
  rwa [(singular_ok h).early ((aimed hs).le.trans onset_lt_kick.le), add_zero] at a

theorem song_fold : Song emission foldStage (steps emitRate) where
  tape _ h := (((Inputs.right.tape _ h).sub Subset.rfl emit_sub).congr
    open_fold (on_fold h))
  rig _ hs := (Inputs.right.rig _ hs).congr (fun _ h => (on_fold h hs).symm)

theorem on_archive (h : q ∈ bothSet) : EqOn (emission q) (echo q) hours :=
  fun _ hs => add_right_cancel ((right_eq h (Or.inr hs)).trans (Inputs.exactEcho _ h _ hs).symm)

theorem left_eq (h : q ∈ bothSet) (e : EqOn (hearLeft q) (hearRight q) (early ∩ suffixTime))
    {s} (hs : s ∈ early) : emission q s + singular q s = hearLeft q s := by
  rw [on_early hs, (singular_ok h).early ((early_lt_onset hs).le.trans onset_lt_kick.le), add_zero]
  exact splice_left (Inputs.left.tape _ h) (Inputs.right.tape _ h)
    (fun _ k => e ⟨k.1, Or.inl k.2⟩) hs

variable [SharpLaw]

/-- Emission qualifies for Match: combined jet bounds, and also
the sharp estimates — value throughout, change from onset on. -/
theorem emits (h : q ∈ bothSet) : Emits (emission q) := by
  have a := song_early.tape _ h
  have b := song_fold.tape _ h
  have c := on_archive h
  have j s (hs : s ∈ hours) :
      JetBound (steps (Readout.heardRate s)) (emission q) s generous :=
    (echo_jet h hs).congr ((open_hours.isOpen.eventually_mem hs).mono c)
  refine ⟨?_, ?_, ?_, ?_, ⟨generous, ?_⟩, ⟨generous, ?_⟩⟩
  · exact (a.reg.union
      (b.reg.union ((echo_reg h).congr c) open_fold open_hours)
      open_early open_suffix).mono (fun _ => early_or_suffix)
  · intro s hs
    rw [on_early (past hs), splice_initial _ _ hs, Inputs.initial _ h _ hs]
  · intro s hs
    refine le_trans (b := sharp) ?_ (by trop [])
    rcases early_or_suffix hs with m | (m | m)
    · exact (a.jet _ m).norm
    · exact (b.jet _ m).norm
    rw [c m]
    exact echo_norm h m
  · intro s hs l
    have m := on_time l hs
    have o := on_time le_rfl (le_mem_collar onset_lt_last.le)
    rw [c m, c o]
    exact (echo_change h m o l).trans (by trop [])
  · intro s hs
    have small : sharp ≤ generous := by trop []
    rcases early_or_suffix (le_mem_collar (hs.trans onset_lt_last.le)) with m | (m | m)
    · exact (a.jet _ m).mono small
    · exact (b.jet _ m).mono small
    simpa only [Readout.heardRate, ite_eq_left hs] using j s m
  · intro s hs l
    simpa only [Readout.heardRate, ite_eq_right l.not_ge] using j s (on_time l.le hs)

/-- Our reading recipe. -/
abbrev ask (q : Both) : Readouts degree := ⟨emission q, regular q, singular q⟩

theorem law : Oracle controlBox ask := by
  refine ⟨?_, ?_, fun _ => regular_rig, fun _ => singular_rig⟩
  · intro c hc y hy
    have h : (c, y) ∈ bothSet := ⟨hc, hy⟩
    exact ⟨emits h, regular_ok h, singular_ok h⟩
  intro s hs
  rcases early_or_suffix hs with m | (m | m)
  · exact song_early.rig _ m
  · exact song_fold.rig _ m
  exact (echo_rig m).congr (fun _ h => (on_archive h m).symm)

end

end Gauge

public theorem Steps.gauge [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmColShift] :
    WStep (FarApart Capacity.PortLaw Tick RouterLaw SuffixLaw IdleLaw ChangeLaw
          SharpLaw FoldingLayer.TaleLaw ChamberSolution.AnnalsLaw)
        (Inner InnerLaw : Testimony) := by
  filter_upwards
  intros
  have : Gauge.Inputs :=
    ⟨Gauge.left_song, Gauge.right_song, fun _ h _ => Gauge.left_initial h,
     fun _ h _ => Gauge.echo_eq h⟩
  -- Solve using the oracle on the whole control box. Keep these port
  -- solutions through Inner for further control feedback.
  obtain ⟨f, hf⟩ := Match.exists_solution Gauge.law
  let i : Inner := ⟨f⟩
  have valid : MapsTo Inner.pair controlBox bothSet :=
    fun _ h => ⟨h, (hf.spec _ h).ok⟩
  refine ⟨i, ⟨valid, RigOn.id.prodMk hf.rig⟩, ⟨fun c hc => ?_⟩⟩
  have h := valid hc
  exact ⟨_, hf.spec _ hc, fun _ => Gauge.regular_eq h,
    fun _ => Gauge.right_eq h, fun e _ => Gauge.left_eq h e⟩

end HarmonicTransfer.JoinedLayer

end

end OAI.MathematicalPhysics.NavierStokes
