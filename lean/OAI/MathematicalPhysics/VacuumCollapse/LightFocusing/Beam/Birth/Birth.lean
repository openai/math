module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Profiles
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Sweep
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDisk
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionPower

/-!
# Vacuum data birth

Combine the local constraint construction and polarization analysis:

1. The geometric solver supplies the guard.
2. Draw a single global noise field, with its local tapes.
3. Use it to make coherent TT perturbations. The mean demand cancels,
   and a full-rank weld rig is available near any patch with fuel.
4. Solve the constraints exactly.
5. Read the launch from the local corrected perturbations, using
   the same tapes. The noise launch property ensures readiness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Reduction SmoothBranching.CEFE.Wave Pack SmoothBranching.DeckStat SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Constraint SmoothBranching.DeckStat.Rh SmoothBranching.DeckStat.Rh.Signals Doublet
variable {Y : Mfd 3} [Pack Y]

/-!
## Blur transport

Follows from the ability to play a display through any real machine of
order zero; delivery along a fixed coordinate change is one such machine.
-/

namespace Sweep

variable [DeliveryAPI] {I : Type} [Fintype I]

lemma machine_deliver (i j : Disk Y) :
    Machine 0 (deliver (I := I) i j) where
  bd := (deliver_ord i j).bd
  real := .of_forall fun _ hu => by rw [deliver_real, hu]

variable [Harmony] [TorBoxAPI]

lemma action_deliver {y : Rh.Stage (I → ℝ)} (h : Smooth y) (i j : Disk Y) :
    Ev (action (deliver i j) y = y ∘ move i j) := by
  filter_upwards [h.play_reel, h.vquick.fits 2] with _ e g
  ext x k
  change (vsynth (deliver i j (reel y)) x k).re = y _ k
  rw [vsynth_deliver i j g]
  exact congrFun (congrFun e _) k

variable [WickTheory] [MaskTheory]

lemma blur_move [Freq] [Later] {S : Session} {y : Shot ℝ}
    (h : Blur S y) (i j : Disk Y) : Blur S (fun t => y t ∘ move i j) := by
  refine (Veil.send h (machine_deliver i j)).congr ?_
  exact h.smooth.mono fun _ k => action_deliver (k.map mono) i j

end Sweep

/-!
## The local constraint cancellation

Work with a single disk film. Silence and marking guarantee
that the singular principal constraint output, lowered by one order,
is a mist; that is, the output itself is spray.
The remaining demand has mean given by baseline plus spark pulse.
This cancels exactly in the disk. Thus the entire demand in a test
cutoff is spray.
-/

section
variable [Freq] [Later] [AirAPI] [TorBoxAPI] [Harmony] {S : Session}
variable {I J : Type} [Fintype I] [Fintype J]
  {F : Film (air S) I J} {P : Mill} {a : Rh.Stage Stack} {A : Amp J Stack}
  {y : Shot Stack}

lemma cancel [QTAPI] [WickTheory] [MaskTheory] {i : Disk Y}
    (m : Marked F) (h : F.Stave y a A) (ha : P.Anchor a)
    (s : Ev (∀ p, F.w p ≠ 0 → Silent p.η (A p)))
    (e : Ev (∀ x ∈ disk i 0.52, F.pulse (P.spark a A) x + P.demand a x = 0))
    {χ} (g : Sweep.Test i χ) :
    F.Spray (fun t => χ • P.demand (y t)) := by
  have b : Rh.Macro (P.demand a) 1 := (L_macro h.bulk).add (h.macro_lower ha)
  have w := (h.excess ha).add (.fixed b)
  have mc := macro_fixed g.per g.cd
  have hs : F.Spray (fun t => L (y t - a)) := m.mist (h.fluct.quiet s)
  have sh := hs.face (h.fluct.smooth.mono fun _ hs => L_sm hs)
    (mc.map (ContinuousLinearMap.lsmul ℝ ℝ))
  refine ((((w.smul mc).change_base (a' := 0) ?_).center).add sh).congr ?_
  · filter_upwards [e, w.bulk.smooth.per] with _ e hp
    funext x
    by_cases hx : χ x = 0
    · rw [hx, zero_smul]; rfl
    obtain ⟨k, hk⟩ := g.supp (subset_tsupport _ hx)
    rw [← hp x k, Pi.add_apply, e _ hk, smul_zero]
    rfl
  · apply always
    intro t _
    funext x
    simp only [Pi.add_apply, ContinuousLinearMap.lsmul_apply]
    rw [← smul_add]
    congr 1
    simp only [Pi.sub_apply]
    abel

end

/-!
## Constraint response

Use gains chosen from the wall of null dust sources themselves,
normalized to degree zero by frequency squared. The resulting
responses give the positive Gram matrix wherever the local fuel
is live on a disk.
-/

def diskMask (i : Disk Y) : V 3 → ℝ := boxMask i i

namespace Backdrop
variable (d : Backdrop Y)

def probeGain (L : Debit) (z : PS 3) :=
  -L (Plane.src (d.h z.1) z.2) / rad z.2 ^ 2 / 2

lemma probeGain_ok (L) : Gain (d.probeGain L) where
  cd {z} hz := by
    have h : ContDiffAt ℝ ∞ (fun z => Plane.src (d.h z.1) z.2) z :=
      (cd_src (d.h_pos _) hz).comp (f := fun z => (d.h z.1, z.2)) z
        ((d.h_cd.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
    exact (((h.continuousLinearMap_comp L).neg.div (contDiff_sq_rad.comp contDiff_snd).contDiffAt
      (pow_ne_zero _ (rad_pos_iff.mpr hz).ne')).div_const _)
  per η x k := by simp only [probeGain, d.h_per x k]
  hom {r} hr x η := by
    simp only [probeGain, rad_smul, abs_of_pos hr, src_smul _ _ hr, map_smul,
      smul_eq_mul, mul_pow]
    rw [← mul_neg, mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')]

def reducedGas (x η : V 3) := d.f.gas (x, η) * (rad η ^ 2)⁻¹

def maskPower (i : Disk Y) (x : V 3) := (diskMask i x * d.g x)^2

def response (i : Disk Y) (x : V 3) : Gram :=
  d.maskPower i x • gram (d.h x) (d.reducedGas x)

lemma reducedGas_band (x) : Rh.Band (d.reducedGas x) :=
  (d.good.band_at x).smul (g := fun η => (rad η ^ 2)⁻¹) (by
    intro η he
    exact ((continuous_rad.pow 2).continuousAt).inv₀
      (pow_ne_zero _ (rad_pos_iff.mpr he).ne'))

lemma maskPower_one {i : Disk Y} {x η} (hx : x ∈ orbit i 0.52)
    (hg : d.f.gas (x, η) ≠ 0) : d.maskPower i x = 1 := by
  rw [maskPower, diskMask, boxMask_one hx,
    d.guard.one (orbit_mono (by norm_num) hx) hg, one_mul, one_pow]

lemma response_pos {i : Disk Y} {x η} (hx : x ∈ orbit i 0.52)
    (hg : 0 < d.f.gas (x, η)) : 0 < (d.response i x).test := by
  rw [response, d.maskPower_one hx hg.ne', one_smul, test_pos]
  refine Gram.rank (gram_inj (d.h_pos x) (d.reducedGas_band x) ?_ (η := η) ?_)
  · exact fun _ => mul_nonneg (d.good.nn _) (inv_nonneg.mpr (sq_nonneg _))
  · obtain ⟨_, _, hb, b⟩ := (d.good.band_at x).hard
    exact mul_pos hg (inv_pos.mpr (pow_pos (hb.trans_le (b η hg.ne').1) _))

lemma probeGain_valued (L x) :
    Valued (d.h x) (fun η => d.f.gas (x, η) * (2 * d.probeGain L (x, η)))
      (-(gram (d.h x) (d.reducedGas x) L)) := by
  have g := (Valued.gram (d.h_pos x) (d.reducedGas_band x) L).mul (-1)
  rw [neg_one_smul] at g
  convert g using 1
  ext
  simp only [probeGain, reducedGas]
  ring

lemma patch {i : Disk Y} {D} (h : Sweep.Hoop d.f i D)
    (hp : TPer (d.response i)) (hc : Continuous (d.response i)) :
    ∃ a U, 0 < a ∧ Column.Patch D U ∧ ∀ x ∈ U, 2 * a ≤ (d.response i x).test := by
  obtain ⟨x, _, hx, η, e⟩ := h.live
  have p := d.response_pos (h.inside (interior_subset hx)) e
  let a := (d.response i x).test / 3
  let U := {y | 2 * a < (d.response i y).test}
  have hu : IsOpen U := isOpen_lt continuous_const (cd_test.continuous.comp hc)
  refine ⟨a, U, by unfold a; positivity, ⟨?_, ?_⟩, fun y hy => le_of_lt hy⟩
  · intro y k
    simp only [U, Set.mem_ofPred_eq, hp y k]
  · rw [interior_inter, hu.interior_eq]
    exact ⟨x, hx, by change 2 * a < (d.response i x).test; unfold a; linarith only [p]⟩

/-! ### Background demand -/

def baseCode : Constraint.Pair := encode d.f.base

lemma ok : Sweep.FieldOK d.f.base := ⟨d.good.valid, d.good.cd⟩

variable [Change.API]

lemma anchor [Freq] [Later] [TorBoxAPI] [Harmony] : Cof.mill.Anchor d.baseCode :=
  (Sweep.enc_space d.good).anchor

lemma erase {i : Disk Y} {x} (hx : x ∈ disk i 0.52) :
    d.maskPower i x • dose (d.h x) (fun η => d.f.gas (x, η)) =
      Cof.mill.demand d.baseCode x := by
  have e : Res 0 d.f.base x = dose (d.h x) (fun η => d.f.gas (x, η)) :=
    d.balance hx
  rw [baseCode, d.ok.demand_encode, e]
  by_cases h : ∀ η, d.f.gas (x, η) = 0
  · simp [dose, h]
  · have ho : x ∈ orbit i 0.52 := ⟨0, by simpa⟩
    push Not at h
    obtain ⟨_, h⟩ := h
    rw [d.maskPower_one ho h, one_smul]

end Backdrop

/-!
## The local films

For each disk we have a tape from the noise construction,
with known spectrum. Give it a marked film. Each polarization mode is
duplicated into two labels so we can insert a canceling
pair of weights active at all high frequencies.
-/

abbrev Tag := ModeIx × Bool

abbrev Amplitudes (E : Type) := Bool → PS 3 → Pol → E

def score {E : Type} (f : Amplitudes E) : Spot Tag → E :=
  fun p => f p.label.1.1 (p.x, p.η) (unitV p.label.1.2)

namespace Backdrop

variable (d : Backdrop Y)

def mark (n : ℝ) (i : Disk Y) (p : Spot Tag) : ℝ :=
  let e := if 2 ≤ eucl (n • p.η) then (1:ℝ) else 0
  if p.label.2 then -e else diskMask i p.x ^ 2 * ink d.a p.label.1.1 (p.x, p.η) + e

lemma beam {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n i x η) (u : Amplitudes E) :
    Film.beam (d.mark n i) (score u) x η =
      diskMask i x ^ 2 • ∑ k : ModeIx, ink d.a k.1 (x, η) • u k.1 (x, η) (unitV k.2) := by
  unfold Film.beam score
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mark, add_smul, smul_smul]

def coded (G : PS 3 → ℝ) : Amplitudes Stack :=
  fun σ z v => key (d.h z.1) (d.adm G σ z v)

lemma coded_note (G σ z v) :
    d.coded G σ z v =
      (d.g z.1 * G (face σ z)) • (note σ v).coded (d.h z.1) z.2 := by
  rw [coded, adm, key_smul]
  rfl

lemma coded_gain (G σ z v) :
    d.coded G σ z v = G (face σ z) • d.coded 1 σ z v := by
  rw [d.coded_note, d.coded_note, Pi.one_apply, mul_one, smul_smul, mul_comm]

def signal (G : PS 3 → ℝ) : Spot Tag → Stack := score (d.coded G)

variable [Change.API]

/-- Scaled principal quadratic constraint spark. -/
def spark (r : PS 3 → ℝ) : Amplitudes Rh.Bill :=
  fun σ z v => r (face σ z) • flash (d.h z.1) z.2 (d.coded 1 σ z v)

-- Dummy desk in the SB quadrature lemma; only its (zero) long field is used.

def blank : Rh.Desk := ⟨0, 0, 0, 0, 0, 0⟩

lemma beam_spark [Plane.API] (n i x η r) :
    Film.beam (d.mark n i) (score (d.spark r)) x η =
      Rh.window blank x (d.h x)
        (fun ξ => d.maskPower i x * (d.f.gas (x, ξ) * r (x, ξ))) η := by
  rw [d.beam, Rh.window, Fintype.sum_prod_type, Fintype.sum_prod_type, ← bool_sum_not,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Equiv.sum_comp polIndex, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [unitV_polIndex, spark, d.ink_eq, d.coded_note, Pi.one_apply, mul_one, flash_smul,
    face, note, Bool.not_not, smul_smul]
  refine congrArg (· • ticket blank x (d.h x) η m k) ?_
  simp only [Rh.seat, maskPower]
  ring

end Backdrop

section

variable [Freq] {S : Session}
local notation "N" => Freq.N

/-! ### Draw -/

/-- A NoiseAPI draw, choosing the tapes for disk masks. -/
structure Experiment (d : Backdrop Y) (S : Session) where
  u : Stock NoiseIx
  casted : Casted S (bundle d.a) (pigment d.a) u
  tape : Disk Y → Tape NoiseIx
  good (i) : Sound S (tape i)
  spec (i) : Ev (∀ z, (tape i).q z = diskMask i z.1 ^ 2 • (pigment d.a) z)
  localize (i) : Veil S (sendFixed (inbox (bundle d.a) i) (play u) - play (tape i).run)

lemma draw [Later] [NoiseAPI] (d : Backdrop Y) (S : Session) : Nonempty (Experiment d S) := by
  obtain ⟨u, h⟩ := NoiseAPI.noise S (paintable d.a)
  choose t g e v using fun i => h.tape i (boxMask_mask i) (fun _ h => boxMask_off h)
  exact ⟨⟨u, h, t, g, e, v⟩⟩

namespace Experiment

variable {d : Backdrop Y} (B : Experiment d S)

section
variable [Later] [AirAPI] [TorBoxAPI]

def film (i : Disk Y) : Film (air S) NoiseIx Tag where
  tape := B.tape i
  good := B.good i
  w := d.mark N i
  v := score (atom d.a)
  far := by
    filter_upwards [Doublet.far d.a] with _ h p hp
    have a : 2 ≤ eucl (N • p.η) := by
      by_contra hn
      have e := not_ne_iff.mp (mt (h p.label.1.1 (p.x, p.η)) hn)
      simp [Backdrop.mark, hn, e] at hp
    exact ⟨fun eq => by norm_num [eq, eucl] at a, a⟩
  spec := by
    filter_upwards [B.spec i, factorization d.a] with _ hs he x η
    rw [hs]
    ext s t
    rw [Matrix.smul_apply, he, fan_beam, smul_comm _ cell]
    exact congrArg (cell • ·) (d.beam N i x η
      (fun σ z v => entry s t (atom d.a σ z v))).symm
  const_macro _ := macro_fixed (fun _ _ => rfl) contDiff_const

lemma marked (i) : Marked (B.film i) := by
  intro z hz
  have hp : Ev (0 < brk z.2) := .of_forall (brk_pos _)
  have h : Ev (3 < brk z.2) := by fgrow [hz, hp]
  filter_upwards [h, Freq.huge.pos] with _ h hn a b e
  have hu : 2 ≤ eucl z.2 := by linarith only [h, brk_le_one_add_eucl z.2]
  have m := smul_inv_smul₀ hn.ne' z.2
  have hp : N⁻¹ • z.2 ≠ 0 := fun eq => by
    rw [eq, smul_zero] at m
    norm_num [← m, eucl] at hu
  exact line_ext d.a (z := (z.1, N⁻¹ • z.2)) hp fun σ j =>
    e ⟨z.1, N⁻¹ • z.2, (σ, j), true⟩ (by simp [film, Backdrop.mark, m, hu]) (Prod.ext rfl m)

lemma screen : Screen S (bundle d.a) (pigment d.a) B.u B.film where
  toCasted := B.casted
  markers := B.marked
  localize := B.localize

lemma emits [PrimitivesAPI] {L H : Type} [Fintype L] [Fintype H] {s : Braid Reduction.I L H}
    (h : s.Tame) (e : s.Matches d.a d.D) :
    Emits (bundle d.a) (pigment d.a) B.film (fun _ => score (d.adm 1)) s
      (d.a.bundle Reduction.State) (qsum (d.a.q N) 0) d.launchSymbol :=
  ⟨d.launch_wave, d.launch_synced, d.launch_power,
    fun i => (B.film i).far.mono fun g p hp =>
      d.launch_response h e p.label.1.1 (z := (p.x, p.η)) (g p hp).1 (unitV p.label.1.2)⟩

end

/-!
## Raw data

Send the noise fields through the wave symbols and deliver between
disks, giving locally modeled, coherent raw ADM data. We also build
local versions with arbitrary gain; no coherence requirement there,
so no synchronization of the gain is needed.
-/

abbrev RawOps := Bool → FOp 3 NoiseIx PolIx

def pair (s : RawOps) : Shot Stack := fun t [_] x =>
  d.f.base x + (d.crop x (sendFixed (s false) (play B.u) t x),
    d.crop x (sendFixed (s true) (play B.u) t x))

lemma pair_symm (s : RawOps) (t) [UIdx] : IsSymm (B.pair s t) := by
  intro x
  exact ⟨(d.good.valid.1 x).1.add (d.crop_symm ..), (d.good.valid.1 x).2.add (d.crop_symm ..)⟩

def mainOp (d : Backdrop Y) (i : Disk Y) : RawOps :=
  fun k => inbox (d.a.bundle Pol) i ∘ₗ qt 0 (homCut (d.dataSymbol 1 k))

def raw (i : Disk Y) : Shot Stack :=
  B.pair (mainOp d i)

lemma raw_fixed (i t) [UIdx] {x} (h : d.g x = 0) : B.raw i t x = d.f.base x := by
  simp [raw, pair, d.crop_zero h]

variable [Later] [AirAPI] [TorBoxAPI]

structure Sample (i : Disk Y) (G : PS 3 → ℝ) (y : Shot Stack) : Prop where
  stave : (B.film i).Stave y d.f.base (score (d.adm G))
  velvet : Velvet S y
  symm : ∀ᶠ t in S.hp, Ev (IsSymm (y t))

section
variable [LiftAPI] [Harmony] [QTAPI] [DeliveryAPI] [MaskTheory] [WickTheory]

theorem sample (i : Disk Y) {G} {s : RawOps}
    (e : ∀ k, Relative (inbox (bundle d.a) i) (order k) (s k) (d.dataSymbol G k)) :
    Sample B i G (B.pair s) := by
  have p := B.screen.plugs i
  let y (k) := sendFixed (s k) (play B.u)
  refine ⟨?_, ?_, .of_forall fun t => .of_forall (B.pair_symm s t)⟩
  · let C (k) := score (d.frameAmp G k)
    have he (k) : Ev (∀ z, (B.film i).w z ≠ 0 →
        d.dataSymbol G k (z.x, z.η) *ᵥ (B.film i).v z = fieldPhase k • toC (C k z)) :=
      (B.film i).far.mono fun g z hz =>
        d.data_response G k z.label.1.1 (z := (z.x, z.η)) (g z hz).1 (unitV z.label.1.2)
    have l : (B.film i).Low (y false) 0 (C false) :=
      (e false).low p (by
        simpa only [fieldPhase, Bool.false_eq_true, ↓reduceIte, one_smul] using he false)
    have h : (B.film i).High (y true) 0 (C true) :=
      (e true).high p (he true)
    let z : Shot Stack := fun t [_] x => (d.crop x (y false t x), d.crop x (y true t x))
    have b : (B.film i).Stave z 0 (score (d.adm G)) := by
      have r := macro_fixed d.crop_per d.crop_cd
      have a := l.face r
      have c := h.face r
      simp only [Pi.zero_apply, map_zero] at a c
      rw [show score (d.adm G) =
          (fun p => (d.crop p.x (C false p), d.crop p.x (C true p))) from
        funext fun _ => d.adm_eq ..]
      exact ⟨a, c⟩
    have m := macro_fixed d.good.per d.good.cd
    have ab := (Film.Stave.fixed m).add b
    simp only [add_zero, zero_add] at ab
    exact ab
  · have c (k) : Velvet S (y k) := ((e k).silk p).velvet
    unfold Velvet
    filter_upwards [c false, c true] with _ h l
    filter_upwards [h, l] with _ h l
    exact d.good.cd.add ((d.crop_cd.clm_apply h).prodMk (d.crop_cd.clm_apply l))

lemma exists_sample (i : Disk Y) {G} (g : Gain G) : ∃ y, Sample B i G y :=
  ⟨_, B.sample i (s := fun k => qt 0 (homCut (d.dataSymbol G k)) ∘ₗ inbox (bundle d.a) i)
    fun k => after_inbox _ _ (d.data_wave g k)⟩

variable [FIO.API]

lemma raw_sample (i) : Sample B i 1 (B.raw i) :=
  B.sample i fun k => before_inbox _ (d.data_wave gain_one k) (d.data_synced k)

lemma raw_model :
    Sweep.Model d.f B.film (fun _ => score (d.adm 1)) B.raw where
  stave i := (B.raw_sample i).stave
  velvet i := (B.raw_sample i).velvet
  symm i := (B.raw_sample i).symm
  matches_loc := by
    filter_upwards [Silk.play B.casted.pack] with t h
    filter_upwards [h] with _ ht
    have loc (k) : Localizes (d.a.bundle Pol)
        (fun i => sendFixed (mainOp d i k) (play B.u) t) :=
      localizes_comp _ ((d.data_wave gain_one k).sings.machine .id) (smooth_const.mpr ht)
    intro i j x ho
    obtain ⟨l, r⟩ := d.good.consistent (ho.mono (by norm_num))
    simp only [raw, pair, Prod.fst_add, Prod.snd_add, add_pull, l, r,
      d.crop_move (ho.mono (by norm_num)), loc false ho, loc true ho, and_self]

end

/-!
## Cancellation and response

The encoded wave is a scaled Note, hence silent. Its mean constraint
pulse, computed using the Note quadrature lemma, cancels the baseline on
the disk. For the cross term with a different-gain wave, insert twice
the gain in that same quadrature; hence gain probes recover `response`.
-/

variable {i : Disk Y} {G : PS 3 → ℝ}

section
variable [Plane.API]

lemma silent (i) (G) :
    Ev (∀ p, (B.film i).w p ≠ 0 → Silent p.η (d.signal G p)) := by
  filter_upwards [(B.film i).far] with _ g p hp
  rw [Backdrop.signal, score, d.coded_note]
  exact (Note.silent (d.h_pos _) (g p hp).1 _).smul _

variable [Change.API] [LiftAPI]

lemma pulse [UIdx] (r) (i x) {v} (h : Valued (d.h x) (fun η => d.f.gas (x, η) * r (x, η)) v)
    {p : Amp Tag Rh.Bill} (e : (p : Spot Tag → Rh.Bill) = score (d.spark r)) :
    (B.film i).pulse p x = -(d.maskPower i x • v) :=
  (h.mul _).integral (d.h_pos _) Backdrop.blank x (p := Film.beam _ _ x) (fun η => by
    dsimp only
    rw [e]
    exact d.beam_spark ..)

lemma pulse_one [UIdx] (i x) :
    (B.film i).pulse (Cof.mill.spark d.baseCode (d.signal 1)) x =
      -(d.maskPower i x • dose (d.h x) (fun η => d.f.gas (x, η))) := by
  apply B.pulse 1
  · simp only [Pi.one_apply, mul_one]
    exact .of_band (d.h_pos _) (d.good.band_at x)
  · ext1 z
    rw [score, Backdrop.spark, Pi.one_apply, one_smul]
    rfl

lemma reply [UIdx] (L i) :
    (B.film i).pulse
        (Cof.mill.responseAmp d.baseCode (d.signal 1) (d.signal (d.probeGain L))) =
      fun x => d.response i x L := by
  funext x
  rw [B.pulse (fun z => 2 * d.probeGain L z) _ _ (d.probeGain_valued L x), smul_neg, neg_neg]
  · rfl
  · ext1 z
    change double (d.h z.x) z.η (d.signal 1 z) (d.signal (d.probeGain L) z) = _
    simp only [Backdrop.signal, score, d.coded_gain (d.probeGain L), double_flash]
    rfl

end

variable [Harmony]

omit [Freq] [Later] [AirAPI] in
lemma cd_project {u : Constraint.Pair} (hp : TPer u) (hc : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (project u) :=
  let h := smooth_const.mp (L_sm (smooth_const.mpr ⟨hp, hc⟩))
  hc.sub (cd_compensate h.1 h.2)

variable [Change.API]

section
variable {B} {y : Shot Stack}

lemma Sample.keyed (h : B.Sample i G y) :
    (B.film i).Stave (fun t => encode (y t)) d.baseCode (d.signal G) :=
  h.stave.keyed (Sweep.base_space d.good)

lemma Sample.ok (h : B.Sample i G y) : ∀ᶠ t in S.hp, Ev (Sweep.FieldOK (y t)) :=
  Sweep.hp_ok (Sweep.base_space d.good) h.stave h.velvet h.symm

variable [LiftAPI] [Plane.API] [QTAPI] [MaskTheory] [WickTheory]

lemma Sample.cancel (h : B.Sample i 1 y) {χ} (g : Sweep.Test i χ) :
    (B.film i).Spray (fun t => χ • Cof.mill.demand (encode (y t))) := by
  refine Birth.cancel (B.marked i) h.keyed d.anchor (B.silent i 1) ?_ g
  exact .of_forall fun x hx => by rw [B.pulse_one, d.erase hx, neg_add_cancel]

end

/-!
## A soft rig for each live hoop

Construct the correcting colors (in cofactor variables) from
the sample staves with probe gains. They are made Fresh by the
fixed torus projection; localization to the hoop itself will be
done by the column solver as part of the Rh weld.

The Gram response exactly coincides with the film response; thus
its smoothness also follows abstractly from the hot-field calculation.
Use rows of the thresholded inverse, with threshold chosen using
the live point, on an open patch.
-/

structure Color (i : Disk Y) (l : Debit) (v : Shot Stack) : Prop where
  fresh : (B.film i).Fresh v (d.signal (d.probeGain l))
  good : Velvet S v
  symm : ∀ᶠ t in S.hp, Ev (IsSymm (v t))

variable [LiftAPI] [Plane.API] [QTAPI] [DeliveryAPI] [MaskTheory] [WickTheory]

lemma color (i : Disk Y) (l : Debit) : ∃ v, B.Color i l v := by
  obtain ⟨y, h⟩ := B.exists_sample i (d.probeGain_ok l)
  have f := h.keyed.fluct
  have a := d.ok.encode_ok
  refine ⟨fun t => project (encode (y t) - d.baseCode),
    f.project (B.silent i _), ?_, ?_⟩
  · unfold Velvet
    filter_upwards [f.smooth, h.ok] with t s e
    exact (s.per.and e).mono fun p =>
      cd_project p.1 (p.2.encode_ok.cd.sub a.cd)
  · exact h.ok.mono fun _ e => e.mono fun p =>
      project_symm (p.encode_ok.valid.1.sub a.valid.1)

variable [FIO.API]

include B in
lemma response_smooth (i : Disk Y) :
    TPer (d.response i) ∧ ContDiff ℝ ∞ (d.response i) := by
  have h (l : Debit) :
      let r := fun x => d.response i x l
      TPer r ∧ ContDiff ℝ ∞ r := by
    obtain ⟨_, v⟩ := B.color i l
    have w := (B.raw_sample i).keyed.turn d.anchor v.fresh.stave
    exact smooth_const.mp (w.change_base (.of_forall (B.reply l i))).bulk.smooth
  refine ⟨?_, contDiff_iff_contDiffAt.mpr fun _ => Plane.cd_clm fun l => (h l).2.contDiffAt⟩
  intro x k
  ext1 l
  exact (h l).1 x k

lemma rig (i : Disk Y) {D} (h : Sweep.Hoop d.f i D) :
    ∃ W : (B.film i).Rig Cof.mill d.baseCode (d.signal 1) D Tap, W.Soft := by
  obtain ⟨p, c⟩ := B.response_smooth i
  obtain ⟨a, U, ha, patch, rank⟩ := d.patch h p c.continuous
  let R (t : Tap) := row a t ∘ d.response i
  have r (t) : ContDiff ℝ ∞ (R t) := (cd_row ha t).comp c
  choose G hg using fun t => B.color i (fork t)
  let W : (B.film i).Rig Cof.mill d.baseCode (d.signal 1) D Tap := {
    U := U
    shell := .of_forall h.shell
    patch := .of_forall patch
    closed := .of_forall h.closed
    stdD := .const D
    stdU := .const U
    G := G
    B t := d.signal (d.probeGain (fork t))
    R t := R t
    fresh t := (hg t).fresh
    symm t := (hg t).symm
    smooth t := macro_fixed (p.map _) (r t)
    rank := .of_forall fun x hx b => by
      simp_rw [B.reply]
      exact row_sum ha (rank x hx.2) b
  }
  exact ⟨W, isOpen_lt continuous_const continuous_id.matrix_det,
    fun t => (hg t).good, .of_forall r⟩

theorem trial :
    Sweep.Trial d.f B.film (fun _ => score (d.adm 1)) d.g B.raw where
  toModel := B.raw_model
  fixed i := always fun t _ _ _ h => B.raw_fixed i t h
  spray i := (B.raw_sample i).cancel
  rig i _ h := ⟨Tap, inferInstance, B.rig i h⟩

end Experiment

end

/-! ## Assembly -/

public theorem birthAPI [Sweep.API] [NoiseAPI] [DeliveryAPI] [AirAPI] [FIO.API]
    [LiftAPI] [Plane.API] [Change.API] [Harmony] [TorBoxAPI] [QTAPI] [MaskTheory] [WickTheory]
    [SecondAPI] [CEFE.InitialAPI] [PrimitivesAPI] : BirthAPI where
  birth := by
    intro _ _ S Y _ a D hd hf
    have w := well a hd hf
    have e := balance (D := D) a
    obtain ⟨g, hg, solve⟩ := Sweep.API.solve w e.dry
    let d : Backdrop _ := ⟨⟨a, _⟩, w, e, g, hg⟩
    obtain ⟨B⟩ := draw d S
    obtain ⟨y, hy⟩ := solve (show Sweep.Movable Y (air S) from fun h _ => Sweep.blur_move h) B.trial
    refine ⟨y, hy.tiny.and hy.sheet, fun hs hc fcast => ?_⟩
    exact B.screen.seedable (B.emits hs hc) hs fcast d.good hy

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Birth.birthAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth
