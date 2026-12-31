module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.SignalCasting
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Pane
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.BillsOnJetOnlyBoxes
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Accounts

/-!
# Passing the two terminal tensors back through all previous apertures

One branch at one label, including if inert. Start in slot 14
with either half. Applying the instantaneous pass slot by slot
gives the two kernels announced to the root. The passage endpoint
is onset for the actor (+), finish for the sensor (−).

On the late suffix we can equivalently calculate using only that
suffix, on either half. All late-suffix widths and tests are thus
available via short-path synchronization.

The second half proves the short-film probe identity.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier.Loom

open Analysis.AsymptoticField Set
open scoped FastCol
open KernelSynthesis LocalProgram PressureLaw Sharp Cadence
open BufferedCylinder (Day Hall)
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastMatrix

variable [Scale]

section
open Stroke Matrix
variable {s s' : Stroke} {a b t : 𝓡} {S S' : Sharp.Path} {D : Set 𝓡}

private lemma feed_zero (z : ∀ u ∈ uIcc a t, S u = 0) :
    s.feed a S t = 0 :=
  intervalIntegral_eq_zero_of_uIcc fun u hu => by simp [column, z u hu]

private lemma pass_silent (z : ∀ u ∈ uIcc a t, S u = 0) :
    s.pass a S t = 0 := by
  simp [pass, via, instant, feed_zero z, z t right_mem_uIcc, DifferentialLayer.odot]

private lemma pass_shift (g : s.Good D) (d : NearlyInternalOn S D)
    (ha : a ∈ D) (hb : b ∈ D) (ht : t ∈ D)
    (z : ∀ u ∈ uIcc a b, S u = 0) :
    s.pass a S t = s.pass b S t := by
  have e : s.feed a S b + s.feed b S t = s.feed a S t :=
    (g.column_ni d).intervalIntegral_adjacent g.ord ha hb ht
  rw [pass, via, instant, ← e, feed_zero z, zero_add]; rfl

lemma good_restrict (g : s.Good D) (sub : Icc a b ⊆ D) (lt : a < b) :
    s.Good (Icc a b) :=
  ⟨col_uniqueDiffOn_Icc lt, ordConnected_Icc,
    g.reg.mono sub, fun _ h => g.det _ (sub h),
    g.nreg.mono sub, fun _ h => g.tan _ (sub h)⟩

open scoped Rules

/-- Crude fee for a pass through a flash. -/
private lemma pass_bound (g : s.Good D) (d : NearlyInternalOn S D)
    (ha : a ∈ D) (ht : t ∈ D) (len : ‖t - a‖ ≤ 1)
    {C B : ℝ} (c : 1 ≤ C) (b : 0 ≤ B)
    (frames : ∀ u ∈ uIcc a t, ‖s.F u‖ ≤ C)
    {v} (nv : s.n t = s.L t *ᵥ v)
    (force : ‖v‖ ≤ C) (k : ‖s.k‖ ≤ C)
    (stress : ∀ u ∈ uIcc a t, ‖S u‖ ≤ B) :
    ‖s.pass a S t‖ ≤ C ^ 15 * B := by
  have sub := g.ord.uIcc_subset ha ht
  have p : ‖s.feed a S t‖ ≤ ‖t - a‖ * (C ^ 4 * B) := by
    refine norm_intervalIntegral_le ((g.column_ni d).mono sub) fun u hu => ?_
    unfold column Stroke.K
    trop [unimod (g.det _ (sub hu)), frames _ hu, stress _ hu, k, c, b]
  have h := frames _ right_mem_uIcc
  have l := norm_L (g.det _ ht)
  rw [pass, via, instant, N, nv, DifferentialLayer.odot]
  trop [p, h, l, force, stress _ right_mem_uIcc, c, len, b]

end

section
open Stroke
variable {s : Stroke} {m : Sharp.Path} {D : Set 𝓡} {a b t : 𝓡}

private lemma dl_zero (z : ∀ u ∈ uIcc a t, m u = 0) : s.dl a m t = 0 :=
  intervalIntegral_eq_zero_of_uIcc fun u hu => by simp [dn, z u hu]

private lemma carry_zero (z : ∀ u ∈ uIcc a t, m u = 0) : s.carry a m t = 0 := by
  simp [carry, dl_zero z, z t right_mem_uIcc]

private lemma carry_shift (g : s.Good D) (d : NearlyInternalOn m D)
    (ha : a ∈ D) (hb : b ∈ D) (ht : t ∈ D)
    (z : ∀ u ∈ uIcc a b, m u = 0) :
    s.carry a m t = s.carry b m t := by
  have e : s.dl a m b + s.dl b m t = s.dl a m t :=
    (g.dn_ni d).intervalIntegral_adjacent g.ord ha hb ht
  rw [carry, ← e, dl_zero z, zero_add]; rfl

end

/-! ## Two-end pass -/

-- Work under common stage hypotheses.

variable [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [FinalInsertion.InsertionBounds] [Screen]
variable [Switch] [Kit] [Releases]

namespace Passage

open Quote (stress)
open scoped Estimates

public abbrev edge (h : Bool) := if h then onset else finish
abbrev trim (h : Bool) := if h then afterAt else finish

variable (h : Bool) (i : Port) (j : CueNo) (x : AsymptoticVector3)

/-- Use an opaque bundle: avoid reducing the recursive pass in the kernel. -/
opaque messages : { p : I → Sharp.Path //
    p (Fin.last 14) = stress h i j x ∧
      ∀ k : Slot, p k.castSucc = (Long.clip i j x k.castSucc).pass (edge h) (p k.succ) } :=
  ⟨Fin.reverseInduction (stress h i j x) (fun k => (Long.clip i j x k.castSucc).pass (edge h)),
    Fin.reverseInduction_last .., fun _ => Fin.reverseInduction_castSucc ..⟩

/-- Through stress passing up the tree, for either hearing side. -/
public def stream := (messages h i j x).val

omit [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude] [Screen] in
public lemma end_slot : stream h i j x (Fin.last 14) = stress h i j x :=
  (messages h i j x).property.1

omit [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude] [Screen] in
public lemma step (k : Slot) : stream h i j x k.castSucc =
    (Long.clip i j x k.castSucc).pass (edge h) (stream h i j x k.succ) :=
  (messages h i j x).property.2 k

variable [Lights]
variable [GridOK] [BufferedCylinder.Dates]

section

omit [Switch] [Kit] [Releases]

private lemma init : onset ≤ finish := Lights.turn.trans gate_lt.le

public lemma playing_span : uIcc onset finish = playing := uIcc_of_le init

public lemma edge_mem : edge h ∈ playing := by
  cases h
  · exact right_mem_Icc.mpr init
  · exact left_mem_Icc.mpr init

end

omit [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
    [FinalInsertion.InsertionBounds] [Screen] [Switch] [Kit] [Releases] [Lights] in
lemma trim_mem : trim h ∈ hearing := by
  cases h
  · exact hear_finish
  · exact hear_after

end Passage

variable [Lights] [Commissioned]
variable [HarmonicTransfer.FarApart] [GridOK] [BufferedCylinder.Dates]
variable [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice]
variable [Audience]
variable [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting]
variable [FinalInsertion.Haul.Shipper]
variable [Cell.BatteryTheory] [Cell.FamilyTheory]
variable [Cell.VelocityTheory]
variable [FinalInsertion.Opened] [FinalInsertion.Location]

namespace Passage
open Quote (stress)
open scoped Estimates

variable (h : Bool) (i : Port) (j : CueNo) (x : AsymptoticVector3)

omit [Cell.BatteryTheory] [Cell.VelocityTheory] in
public lemma store (k) : Archive i (fun j x => stream h i j x k) := by
  induction k using Fin.reverseInduction with
  | last =>
    simp only [end_slot]
    exact Quote.store h i
  | cast k d =>
    simp only [step]
    exact Long.pass i k (Lights.watch (edge_mem h)) d

variable {i x} (hx : x ∈ U i)

include hx

omit [Cell.BatteryTheory] [Cell.VelocityTheory] in
public lemma ni (k) : NearlyInternalOn (stream h i j x k) stage :=
  ((store h i k).slice j).ni.comp (NearlyInternalOn.id.prod (.const _)) fun _ ht => ⟨ht, hx⟩

omit [Cell.BatteryTheory] [Cell.VelocityTheory] in
public lemma hear_ni (k) : NearlyInternalOn (stream h i j x k) hearing :=
  (ni h j hx k).mono fun _ ht => (hear_late ht).1

omit hx [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
  [Screen] [Switch] [Kit] [Releases] [Lights] [Commissioned] [FarApart] [GridOK]
  [BufferedCylinder.Dates] [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] [Audience]
  [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker]
  [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location] in
private lemma inward {τ t u} (ht : t ∈ playing) (hu : u ∈ uIcc (edge h) t)
    (m : listens τ h u) : listens τ h t := by
  cases h
  · exact lt_of_le_of_lt ((uIcc_of_ge ht.2).subset hu).1 m
  · exact lt_of_lt_of_le m ((uIcc_of_le ht.1).subset hu).2

omit hx [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice]
  [Audience] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting]
  [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory] [Cell.FamilyTheory] [Cell.VelocityTheory]
  [FinalInsertion.Opened] [FinalInsertion.Location] [Commissioned] [FarApart] in
public lemma halves (k) : ∀ t ∈ playing, stream h i j x k t ≠ 0 →
    listens (aim i j x).time h t := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [end_slot]
    exact fun _ _ => Quote.halves h j
  | cast k d =>
    rw [step]
    intro t ht ne
    by_contra z
    exact ne (pass_silent fun u hu =>
      by_contra fun e => z (inward h ht hu
        (d u (ordConnected_Icc.uIcc_subset (edge_mem h) ht hu) e)))

omit [FinalInsertion.StationLaw] [Audience] [FinalInsertion.Room] [FinalInsertion.Stage]
  [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast]
  [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory] [Cell.FamilyTheory]
  [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location] [Commissioned] in
private lemma ante (k) : ∀ t ∈ uIcc onset afterAt, stream true i j x k t = 0 := by
  intro t ht
  obtain ⟨l, r⟩ := (uIcc_of_le Lights.turn).subset ht
  have b : afterAt ≤ (aim i j x).time :=
    (focus_pre (schedule j hx)).trans (sub_le_self _ (mul_nonneg (by norm_num) (sp_pos _).le))
  by_contra n
  exact (r.trans b).not_gt (halves true j k t ⟨l, r.trans gate_lt.le⟩ n)

omit [Cell.BatteryTheory] [Cell.VelocityTheory] in
/-- Equivalently pass using only hearing times. -/
private lemma cut (k : Slot) :
    EqOn (stream h i j x k.castSucc)
      ((Long.clip i j x k.castSucc).pass (trim h) (stream h i j x k.succ)) hearing := by
  rw [step]
  cases h
  · have e : edge false = trim false := Eq.refl finish -- explicit to keep kernel comparison cheap
    rw [e]
    exact fun _ _ => rfl
  · exact fun _ ht => pass_shift (Long.good j hx _) (ni true j hx _)
      onset_mem (hear_late hear_after).1 (hear_late ht).1 (ante j hx _)

omit [Cell.BatteryTheory] [Cell.VelocityTheory] in
/-- Or using the short film in the same calculation. -/
lemma short (k : Slot) :
    EqOn (stream h i j x k.castSucc)
      ((Short.clip i j x k.castSucc).pass (trim h) (stream h i j x k.succ)) hearing := by
  have p : Stroke.Match hearing (Long.clip i j x k.castSucc) (Short.clip i j x k.castSucc) :=
    ⟨Short.sync_F j hx _, Eq.refl ((run i j x).k (e i) k.castSucc),
      fun _ ht => (Short.sync j hx).stroke k.castSucc (hear_shared i ht)⟩
  exact (cut h j hx k).trans (p.pass ordConnected_Icc (trim_mem h) _)

omit [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Collars] [Notice] [Audience]
  [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker]
  [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [Cell.BatteryTheory] [Cell.FamilyTheory]
  [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location] in
private lemma normal (k) {t} (ht : t ∈ stage) :
    ((Long.clip i j x k).F t *ᵥ d i) ⬝ᵥ (Long.clip i j x k).N t = 0 := by
  let q := run i j x
  change (q.film (e i) onset (rootPath x) k.castSucc t *ᵥ axis (e i)) ⬝ᵥ
    (q.stroke _ _ _ _).N t = _
  rw [q.impulse_eq (e := e i) (ready i).unit ((Long.good j hx k).det _ ht),
    q.film_axis, dotProduct_smul, map_smul crossProduct, LinearMap.smul_apply, dotProduct_smul,
    dot_self_cross, smul_zero, smul_zero]

omit [Cell.BatteryTheory] in
private lemma planar (k) : ∀ t ∈ hearing,
    let v := stream h i j x k t
    vᵀ = v ∧ v *ᵥ ((Long.clip i j x k).F t *ᵥ d i) = 0 := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [end_slot]
    have e : d i = (GramTriple.mount (e i) α₂).d := (mount_axis _ _).symm
    rw [e]
    exact fun _ ht => Quote.plane h j hx ht
  | cast k ih =>
    intro t ht
    rw [cut h j hx k ht]
    have wk : (Long.clip i j x k.castSucc).k ⬝ᵥ d i = 0 := Address.k_d ..
    refine (good_restrict (Long.good j hx _) (fun _ m => (hear_late m).1) gate_lt).pass_symm_plane
      (trim_mem h) wk (hear_ni h j hx _) (fun u hu => (ih u hu).1) ?_ ht
      (normal j hx _ (hear_late ht).1)
    intro u hu
    rw [Stroke.child_tangent _ _ _ wk, ← Stroke.child_tangent _ onset _ wk, ← Long.more]
    exact (ih u hu).2

omit [Cell.BatteryTheory] in
public lemma plane {t} (ht : t ∈ hearing) :
    stream h i j x 0 t *ᵥ ((scene i).N x t *ᵥ d i) = 0 := by
  rw [← Short.zero i j, ← Short.sync_F j hx _ ht]
  exact (planar h j hx 0 t ht).2

/-! ## Spatial discs -/

open Plot

omit hx [Cell.BatteryTheory] [Cell.VelocityTheory] in
public lemma disc (l : Line) (k) : ∀ t ∈ hearing, Disc fun z => stream h l.i l.j (y l z) k t := by
  induction k using Fin.reverseInduction with
  | last =>
    simp only [end_slot]
    exact fun _ ht => Quote.disc h l.j l.mem l.width ht
  | cast k ih =>
    intro t ht
    have sub := ordConnected_Icc.uIcc_subset (trim_mem h) ht
    refine (((fan l).arc k).pass (Short.suffix_play (trim_mem h)) (Short.suffix_play ht)
      (fun z hz => (hear_ni h l.j (stays l hz.le) k.succ).mono sub)
      (fun t ht => ih t (sub ht))).congr fun z hz => ?_
    exact (short h l.j (stays l hz.le) k ht).symm

/-! ## Price on two intervals -/

open scoped Rules

omit hx [Switch] [Kit] [Releases] [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates]
  [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location] in
lemma length {t a} (ht : t ∈ stage) (ha : a ∈ stage) : ‖t - a‖ ≤ 1 := by
  rw [← sub_sub_sub_cancel_right t a (scene 0).c.a]
  trop [(ready 0).long t ht, (ready 0).long a ha]

omit [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Collars] [FinalInsertion.StationLaw]
  [Notice] [Audience] [FinalInsertion.Room] [FinalInsertion.Stage]
  [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast]
  [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory] [Cell.FamilyTheory]
  [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location] in
private lemma force (k : Slot) :
    ‖(run i j x).g k.castSucc‖ ≤ cap 801 ∧
    ‖(Long.clip i j x k.castSucc).k‖ ≤ cap 801 := by
  have o := Long.ordinary j hx
  constructor
  · rw [Address.g_cast, ← Address.dose_cast]
    trop [o.dose k.castSucc]
  · change ‖(run i j x).k (e i) k.castSucc‖ ≤ _
    rw [Address.k_cast, norm_mk3, norm_unit (e := e i) (ready i).unit]
    exact max_le (by tfast) ((o.slope k).trans (by tfast))

omit [Cell.BatteryTheory] [Cell.VelocityTheory] in
/-- One crude estimate, usable on either interval with its frame bill
and terminal price. -/
private lemma fee {D : Set 𝓡} {a} (sub : D ⊆ stage) (o : D.OrdConnected) (ha : a ∈ D)
    (fold : ∀ k : Slot, EqOn (stream h i j x k.castSucc)
      ((Long.clip i j x k.castSucc).pass a (stream h i j x k.succ)) D)
    {C B : ℝ} (c : cap 801 ≤ C) (b : 0 ≤ B)
    (cost : ∀ k, ∀ t ∈ D, ‖(Long.clip i j x k).F t‖ ≤ C)
    (last : ∀ t ∈ D, ‖stress h i j x t‖ ≤ B)
    (k) : ∀ t ∈ D, ‖stream h i j x k t‖ ≤ (C ^ 15) ^ (14 - k.val) * B := by
  have c' : 1 ≤ C := le_trans (by tfast) c
  induction k using Fin.reverseInduction with
  | last => rw [end_slot]; simpa
  | cast k d =>
    intro t ht
    have n : 14 - k.castSucc.val = (14 - k.succ.val) + 1 := by simp; omega
    rw [fold k ht, n, pow_succ', mul_assoc]
    have v := o.uIcc_subset ha ht
    have f := force j hx k
    exact pass_bound (Long.good j hx _) (ni h j hx _)
      (sub ha) (sub ht) (length (sub ht) (sub ha)) c' (by positivity)
      (fun _ hu => cost _ _ (v hu)) (v := (run i j x).g k.castSucc) rfl
      (f.1.trans c) (f.2.trans c) (fun _ hu => d _ (v hu))

omit [Cell.BatteryTheory] [Cell.VelocityTheory] in
public lemma early {t} (ht : t ∈ playing) : ‖stream false i j x 0 t‖ ≤ cap 812.4 := by
  refine (fee false j hx Lights.watch ordConnected_Icc (edge_mem false)
    (fun _ u _ => congrFun (step ..) u) (C := cap 811.5) (by tfast) (Real.exp_pos _).le
    (fun k u hu =>
      (Long.trace j hx).cost k.castSucc u (Lights.watch hu))
    (fun _ ht => Quote.price false j hx (Lights.watch ht)) 0 t ht).trans ?_
  rw [Fin.val_zero, Nat.sub_zero]
  tfast

omit [Cell.VelocityTheory] in
public lemma price {t} (ht : t ∈ hearing) : ‖stream h i j x 0 t‖ ≤ cap 801.9 := by
  refine (fee h j hx (fun _ m => (hear_late m).1) ordConnected_Icc (trim_mem h)
    (cut h j hx) le_rfl (Real.exp_pos _).le ?_
    (fun _ ht => Quote.discount h j hx ht) 0 t ht).trans ?_
  · intro k u hu
    rw [Short.sync_F j hx k hu]
    exact (Short.cost j hx k u (Short.suffix_play hu)).trans (by tfast)
  · rw [Fin.val_zero, Nat.sub_zero]
    tfast

end Passage

/-!
## Through the short-player tape with a probe

For a silent-early root test we carry tests on the whole short
film. Its pre-final state and test are those on the oracle wire,
by lens/tilt choreography of the strokes. Yet on the suffix those
tests are adjoint to passage there, thanks to silence in the
sensor calculation.

We obtain exact agreement on both sides between the programmed
(pre-lens oracle) hearing against the script and pairing against
the stream.
-/

open Passage Releases Canvas

variable [Terminal] [Terminal.Listening]
variable [Canvas] [Framed]

private structure Bench where
  i : Port
  j : CueNo
  x : AsymptoticVector3
  here : x ∈ U i
  h : Bool
  m : Sharp.Path
  probe : Probe (chart i) afterAt m

omit [Switch] [Kit] [Releases] [Commissioned] [FinalInsertion.StationLaw] [Notice] [Audience]
    [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
    [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting]
    [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory] [Cell.FamilyTheory]
    [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location] [Terminal]
    [Terminal.Listening] in
private lemma tape_before (i) : (chart i).launch < afterAt :=
  (Framed.launch i).trans_lt (suffix_launch i (hear_shared i hear_after))

omit [Switch] [Kit] [Releases] [Commissioned] [FinalInsertion.StationLaw] [Notice] [Audience]
    [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
    [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting]
    [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory] [Cell.FamilyTheory]
    [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location] [Terminal]
    [Terminal.Listening] in
public lemma hear_tape (i) : hearing ⊆ (chart i).tape :=
  Icc_subset_Icc_left (tape_before i).le

variable [Album] [Planned] [Terminal.Law]

namespace Bench
variable (b : Bench)

abbrev c := chart b.i
abbrev tape := b.c.tape
abbrev clip := Short.clip b.i b.j b.x
abbrev a := b.c.launch
abbrev endpt := b.c.tip b.h

omit [Releases] [Lights] [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates]
  [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Album] [Planned] [Terminal.Law] in
lemma inside : b.x ∈ b.c.U := (Framed.region b.i).symm.subset b.here
omit [Releases] [Lights] [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates]
  [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Album] [Planned] [Terminal.Law] in
lemma launch_eq : b.a = Short.launch := Framed.launch b.i
section

omit [Releases] [Commissioned] [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory] [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location] [Terminal] [Terminal.Listening] [Album] [Planned] [Terminal.Law]

lemma lt : b.a < finish := (tape_before b.i).trans gate_lt
lemma start : b.a ∈ b.tape := left_mem_Icc.mpr b.lt.le
lemma suffix_tape : hearing ⊆ b.tape := hear_tape b.i

end
omit [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Releases] [Lights]
  [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Collars]
  [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Framed] [Album] [Planned] [Terminal.Law] in
lemma ord : b.tape.OrdConnected := ordConnected_Icc

omit [Releases] [Commissioned] [FinalInsertion.StationLaw] [Notice] [Audience]
  [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker]
  [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper]
  [Cell.BatteryTheory] [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened]
  [FinalInsertion.Location] [Terminal] [Terminal.Listening] [Album] [Planned] [Terminal.Law] in
lemma endpoint : b.endpt ∈ b.tape := by
  unfold endpt Chart.tip
  split
  · exact b.suffix_tape hear_finish
  · exact b.start

omit [Commissioned] [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Album] [Planned] [Terminal.Law] in
lemma good (k) : (b.clip k).Good b.tape := by
  refine good_restrict (Short.good _ b.here _) ?_ b.lt
  exact (ready b.i).ok.ord'.out
    (show b.a ∈ Short.screenTime from b.launch_eq.symm ▸ Short.starts)
    (Short.suffix_play hear_finish)

/-- Forward carry through the slots. -/
def play : I → Sharp.Path := Fin.induction b.m fun k => (b.clip k.castSucc).carry b.endpt

omit [Lights] [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates]
  [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Framed] [Album] [Planned] [Terminal.Law] in
lemma zero : b.play 0 = b.m := rfl

omit [Lights] [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates]
  [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Framed] [Album] [Planned] [Terminal.Law] in
lemma next (k : Slot) :
    b.play k.succ = (b.clip k.castSucc).carry b.endpt (b.play k.castSucc) := rfl

attribute [irreducible] play

section

omit [Commissioned] [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory] [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location] [Terminal] [Terminal.Listening] [Album] [Planned] [Terminal.Law]

lemma play_ni (k) : NearlyInternalOn (b.play k) b.tape := by
  induction k using Fin.induction with
  | zero => rw [zero]; exact b.probe.ni
  | succ k ih => rw [next]; exact (b.good _).carry_ni b.endpoint ih

lemma trace (k) {t} (ht : t ∈ b.tape) : (b.play k t).trace = 0 := by
  induction k using Fin.induction with
  | zero => rw [zero]; exact b.probe.trace _ ht
  | succ k ih => rw [next, (b.good _).trace_carry b.endpoint (b.play_ni _) ht, ih]

lemma silent (end_eq : b.endpt = b.a) (k) :
    ∀ t ∈ uIcc b.a afterAt, b.play k t = 0 := by
  induction k using Fin.induction with
  | zero =>
    rw [zero, uIcc_of_le (show b.a ≤ afterAt from (tape_before b.i).le)]
    exact b.probe.silent
  | succ k ih =>
    rw [next, end_eq]
    exact fun t ht => carry_zero fun u hu =>
      ih u (ordConnected_uIcc.uIcc_subset left_mem_uIcc ht hu)

end

/-! ## Adjoint pairing on the suffix -/

abbrev other := if b.h then finish else afterAt

omit [Commissioned] [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Album] [Planned] [Terminal.Law] in
lemma restricted (k : Slot) :
    EqOn (b.play k.succ) ((b.clip k.castSucc).carry b.other (b.play k.castSucc)) hearing := by
  rw [next]
  unfold endpt Chart.tip other
  split
  · exact fun _ _ => rfl
  · rename_i e
    exact fun _ ht => carry_shift (b.good _) (b.play_ni _)
      b.start (b.suffix_tape hear_after) (b.suffix_tape ht) (b.silent (ite_eq_right e) _)

open Stroke

omit [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
  [FinalInsertion.InsertionBounds] [Screen] [Switch] [Kit] [Releases] [Lights] [Commissioned]
  [FarApart] [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] [Audience]
  [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker]
  [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Canvas] [Framed] [Album] [Planned] [Terminal.Law] in
private lemma pair_congr {M M' S S' : Sharp.Path} (m : EqOn M M' hearing)
    (s : EqOn S S' hearing) :
    pair afterAt finish M S = pair afterAt finish M' S' := by
  apply intervalIntegral_congr
  rw [uIcc_of_le gate_lt.le]
  exact fun t ht => by simp only [m ht, s ht]

abbrev stream := Passage.stream b.h b.i b.j b.x

omit [Cell.BatteryTheory] [Cell.VelocityTheory] [Terminal]
  [Terminal.Listening] [Album] [Planned] [Terminal.Law] in
lemma constant (k) : pair afterAt finish b.m (b.stream 0) =
    pair afterAt finish (b.play k) (b.stream k) := by
  induction k using Fin.induction with
  | zero => rw [zero]
  | succ k ih =>
    refine ih.trans ?_
    refine (pair_congr (fun _ _ => rfl) (short b.h b.j b.here k)).trans ?_
    refine Eq.trans ?_ (pair_congr (b.restricted k).symm (fun _ _ => rfl))
    have g := good_restrict (b.good k.castSucc) b.suffix_tape gate_lt
    have m := (b.play_ni k.castSucc).mono b.suffix_tape
    have s := hear_ni b.h b.j b.here k.succ
    unfold trim other
    split
    · exact g.pair_pass hear_after hear_finish m s
    · exact g.pair_pass' hear_after hear_finish m s

abbrev lastTest (t) := (tipTri b.i b.j b.x t).dshape (b.play 14 t)

omit [Cell.BatteryTheory] [Album] [Planned] [Terminal.Law] in
lemma suffix_read :
    pair afterAt finish b.m (b.stream 0) =
      Terminal.hear (aim b.i b.j b.x) afterAt finish (tip b.i b.j b.x) b.h b.lastTest := by
  refine (b.constant (Fin.last 14)).trans ?_
  rw [stream, end_slot]
  exact Quote.pairing _ _ b.here (b.play _)
    fun _ ht => b.trace _ (b.suffix_tape ht)

/-! ## Track the shape and its tangent -/

open PlaneKinematics (Shear Shape Flag)

abbrev pivot (k) (R : GramTriple) (t) := R.push ((b.clip k).F t)

/-- Script invariant: both messages are represented by one slot frame. -/
structure Tracks (k : I) (R : GramTriple) (f v : Test) : Prop where
  valid : R.Valid
  shape : EqOn (fun t => (b.pivot k R t).shape) f b.tape
  test : EqOn (fun t => (b.pivot k R t).dshape (b.play k t)) v b.tape

abbrev q := run b.i b.j b.x

def Direct (k : Slot) (R : GramTriple) (u : 𝓡) :=
  Axis R (b.q.k (e b.i) k.castSucc) (b.q.g k.castSucc) ∧
    amp R (b.q.k (e b.i) k.castSucc) (b.q.g k.castSucc) = u

namespace Tracks
variable {b} {f v : Test} {R : GramTriple}

omit [Commissioned] [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Album] [Planned] [Terminal.Law] in
lemma rotate {k} (p : b.Tracks k R f v) {F : Flag} (d : F.det = 1) :
    b.Tracks k (R.rotate F) (fun t => F.rotate (f t)) (fun t => F.drotate (f t) (v t)) where
  valid := p.valid.rotate d
  shape := fun _ ht => (p.valid.rotate_push_shape _ ((b.good k).det _ ht)).trans
    (congrArg _ (p.shape ht))
  test := fun _ ht => (p.valid.rotate_push_dshape _ ((b.good k).det _ ht)
    (b.trace k ht)).trans (congrArg₂ _ (p.shape ht) (p.test ht))

variable {k : Slot}

omit [Commissioned] [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Album] [Planned] [Terminal.Law] in
lemma move (p : b.Tracks k.castSucc R f v) {u} (s : b.Direct k R u) :
    b.Tracks k.succ R (Shape.hor u b.a f) (Shape.hor u b.endpt v) := by
  have step : (b.clip k.succ).F = (b.clip k.castSucc).child b.a := by
    rw [launch_eq]; exact Short.more ..
  have g := b.good k.castSucc
  have n : (b.clip k.castSucc).Flash b.tape (b.q.g k.castSucc) := fun _ _ => rfl
  have ax : Axis R (b.clip k.castSucc).k (b.q.g k.castSucc) := s.1
  have dose : amp R (b.clip k.castSucc).k (b.q.g k.castSucc) = u := s.2
  refine ⟨p.valid, ?_, ?_⟩ <;> intro t ht <;> dsimp only [pivot]
  · rw [step, ax.child_shape g n b.start ht, dose]
    exact Shape.hor_agrees b.ord b.start p.shape _ ht
  · rw [step, next, ax.child_dshape g n b.start b.endpoint (b.play_ni _) ht, dose]
    exact Shape.hor_agrees b.ord b.endpoint p.test _ ht

omit [Commissioned] [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Album] [Planned] [Terminal.Law] in
lemma shear (p : b.Tracks k.castSucc R f v)
    (w : Shear) (d : w.flag.det = 1) (s : b.Direct k (R.rotate w.flag) w.amp) :
    b.Tracks k.succ R (w.actFrom b.a f) (w.dactFrom b.a b.endpt f v) := by
  have r := ((p.rotate d).move s).rotate (w.flag.inv_det.trans d)
  rw [R.rotate_inv d] at r
  exact r

end Tracks

/-! ## Applying the choreography -/

abbrev base := GramTriple.mount (e b.i) α
abbrev script := (book b.i).script b.j
abbrev g := b.c.shape b.x
abbrev dg := b.c.dshape b.x b.m

omit [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.StationLaw]
  [Notice] [Audience] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper]
  [Cell.BatteryTheory] [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened]
  [FinalInsertion.Location] [Terminal] [Terminal.Listening] [Album] [Planned] [Terminal.Law] in
lemma entry : b.Tracks 0 b.base b.g b.dg := by
  have env t (ht : t ∈ b.tape) : b.pivot 0 b.base t = b.c.axes (t, b.x) := by
    rw [pivot, clip, Short.zero]
    exact (Framed.axes b.i _ b.inside _ ht).symm
  refine ⟨mount _ _, fun _ ht => congrArg _ (env _ ht), ?_⟩
  rw [zero]
  exact fun t ht => congrArg (fun r : GramTriple => r.dshape (b.m t)) (env _ ht)

omit [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Album] [Planned] [Terminal.Law] in
lemma script_slots (k : Fin 13) :
    b.Tracks (k.castLE (by decide)) b.base
      (Shear.playFrom b.script.word b.a b.g k)
      (Shear.dplayFrom b.script.word b.a b.endpt b.g b.dg k) := by
  induction k using Fin.induction with
  | zero => exact b.entry
  | succ k ih =>
    rw [Shear.playFrom_succ, Shear.dplayFrom_succ]
    have s := Commissioned.axes b.i b.j b.x k
    refine Tracks.shear (k := k.castLE (by decide)) ih _ s.1 ?_
    rw [Direct, Address.k_cast, Address.g_cast]
    exact s.2

open scoped Estimates

abbrev date := (book b.i).date b.j
abbrev w := settings b.i b.date b.x
abbrev pre := b.script.shape b.c b.x
abbrev dpre := b.script.test b.c b.x b.h b.m

omit [Encore] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Lights]
  [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Collars]
  [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Framed] [Album] [Planned] [Terminal.Law] in
lemma placed (r : Part) :
    b.q.1 r.index = (stamp b.i b.j).full (brushIn b.i b.j) b.x r :=
  shots_full ..

omit [Releases] [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates]
  [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Framed] [Album] [Planned] [Terminal.Law] in
lemma unit : e b.i ⬝ᵥ e b.i = 1 := (ready b.i).unit

omit [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Collars]
  [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Terminal] [Terminal.Listening] [Framed] [Album] [Planned] [Terminal.Law] in
lemma lens : b.Direct Part.lens.index b.base b.w.L := by
  rw [Direct, Address.k_cast, Address.g_cast, placed]
  have n := Sight.base.ne_zero
  exact ⟨lens_axis b.unit n _, lens_amp _ n _⟩

omit [Commissioned] [GridOK] [BufferedCylinder.Dates] [FinalInsertion.StationLaw]
  [Notice] [Audience] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting]
  [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory] [Cell.FamilyTheory] [Cell.VelocityTheory]
  [FinalInsertion.Opened] [FinalInsertion.Location] [Terminal.Listening] [Terminal.Law] in
lemma kick : b.Direct Part.kick.index (b.base.rotate b.w.kickFlag) b.w.C := by
  have u := ((Planned.issued b.i).price.tab b.date).jet_norm b.inside
  have n : 1 - α * b.w.b ≠ 0 := pitch_ne .base (u.trans (by tfast))
  have e : ((stamp b.i b.j).lens.kick b.x).slope = tangentSlope α b.w.b :=
    Planned.slope _ _ _ b.inside
  rw [Direct, Address.k_cast, Address.g_cast, placed, Stamp.full, e]
  exact ⟨kick_axis b.unit n _, kick_amp b.unit n _⟩

abbrev frame := GramTriple.mount (e b.i) α₂
abbrev output := b.w.test b.endpt b.pre b.dpre

section

omit [FinalInsertion.StationLaw] [Notice] [Audience] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory] [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location] [Terminal.Listening] [Terminal.Law]

lemma reel : b.Tracks 14 b.frame (b.w.shape b.pre) b.output := by
  have pre : b.Tracks Part.lens.index.castSucc b.base b.pre b.dpre :=
    b.script_slots (Fin.last 12)
  have turn : b.w.kickFlag.det = 1 := kicker_det _
  have through := Tracks.move (k := Part.kick.index)
    ((pre.move b.lens).rotate turn) b.kick
  have f : (b.base.rotate b.w.kickFlag).rotate b.w.finalFlag = b.frame :=
    return_tilt ..
  rw [← f]
  exact through.rotate (F := b.w.finalFlag) (incline_det ..)

/-! ## Splice -/

lemma test : EqOn b.lastTest b.output hearing := by
  intro t ht
  refine Eq.trans ?_ (b.reel.test (b.suffix_tape ht))
  exact congrArg (fun f => (b.frame.push f).dshape (b.play 14 t))
    (Short.sync_F b.j b.here 14 ht)

lemma state : EqOn (tip b.i b.j b.x) (b.w.state b.pre) hearing := by
  refine (Short.sync_tip b.j b.here).trans ?_
  intro t ht
  have tape := b.suffix_tape ht
  let g t := (b.pivot 14 b.frame t).shape
  change (g t, Shape.clock g Short.launch t) =
    (b.w.shape b.pre t, Shape.clock _ b.a t)
  rw [← launch_eq b]
  exact Prod.ext (b.reel.shape tape) (Shape.clock_agrees b.ord b.start b.reel.shape tape)

end

omit [Cell.BatteryTheory] in
lemma reading : pair afterAt finish b.m (b.stream 0) =
    (book b.i).read b.c b.x (oracle b.i) b.j b.h b.m := by
  rw [suffix_read]
  exact Terminal.Law.congr (tardy b.j b.here) b.state fun _ ht => b.test ht.1

end Bench

omit [Cell.BatteryTheory] in
/-- Pairing the stream recovers the scripted oracle response. -/
public lemma stream_read {i x m} (h j) (hx : x ∈ U i)
    (probe : Probe (chart i) afterAt m) :
    Stroke.pair afterAt finish m (stream h i j x 0) =
      (book i).read (chart i) x (oracle i) j h m :=
  Bench.reading ⟨i, j, x, hx, h, m, probe⟩

end PressureFeedback.ShearAmplifier.Loom

end

end OAI.MathematicalPhysics.NavierStokes
