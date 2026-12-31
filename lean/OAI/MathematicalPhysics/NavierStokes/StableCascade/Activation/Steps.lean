module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lights
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Charter
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.BoxTheory
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.SpeedJetTheory
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.R.Tape
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.Analysis.AsymptoticField.ValuationHistory.Retime
import Mathlib.Analysis.Calculus.LineDeriv.Basic


open OAI.Analysis.AsymptoticField.ValuationHistory

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace StableCascade.Activation

namespace R
open Analysis.AsymptoticField PhysicalCascade Main RegularStages Set Chamber Cage CavityDisplay
open scoped FastVector FastCol ContDiff

variable [Scale]

/-!
## Model of the recorder

For each backdrop (slot data), we have a regular model of the run with
a bit of play on four supplementary slots. On the section with slots
zero all these models agree — also through variation. This applies in
particular to a backdrop of slips, where a rapid slot is used to slip
the activation interface.

We use this zero section as our engine.
-/

noncomputable section
open scoped Arrow.RawVS

variable [p : Params]

lemma ballast : Represents (fun i => (blast i)⁻¹) (0 : 𝓡) := by
  apply Represents.zero.congr_rapid
  change Rapid ((fun i => (blast i)⁻¹) - 0)
  rw [sub_zero]
  simp only [blast, ← Real.exp_neg]
  exact rapid_exp_neg (p.S_pos _)

def Ready [Almanac] (s : RepresentativeSequence Extra) : Prop := Ev i, (s i).OK i

def bare : RepresentativeSequence Extra := fun _ => ⟨0, 0, 0, 0⟩

lemma bare_ready [Almanac] : Ready bare :=
  holds_of_all fun i => ⟨Slip.zero i, Slip.zero i, Mist.zero i, Mist.zero i⟩

-- Space and price for the full stage
abbrev Knobs := VS.r ×ₚ VS.r ×ₚ VS.r ×ₚ VS.r
abbrev Full [Screens] : VS :=
  { FeedIn ×ₚ Knobs with raw := Super }
abbrev price := Budget.fee 929.3

variable [Screens]

namespace Full

set_option synthInstance.maxSize 2048 in
-- Cache the raw-space instance on the nested stage input.
scoped instance : ModelNorm Full.X Full.raw :=
  inferInstanceAs (ModelNorm (FeedIn ×ₚ Knobs).X (FeedIn ×ₚ Knobs).raw)

end Full

open scoped Full

lemma dry [Downbeat] [Cloud] {i : ℕ} (s : Extra) (z : Inp i) :
    movie s (z, 0) = (load z.2).run (AmbientField.P i) 0.18 (curl z.1) := by
  simp only [movie, run, Extra.error, Extra.wind, Prod.fst_zero, Prod.snd_zero, zero_smul,
    add_zero, smul_zero, plus]
  rw [show Load.mk 0 0 0 = 0 from rfl, add_zero]

lemma slip {i : ℕ} (s : Extra) (x : Inp i) (c : ℝ × ℝ) :
    s.error (x, (blast i)⁻¹, 0, c) = s.e := by
  change blast i • (_ + (0 : ℝ) • _) = _
  rw [zero_smul, add_zero, smul_inv_smul₀ (Real.exp_pos _).ne']

variable [Width] [Script] [Nominal] [ReturnCalibration.Coupon] [ReturnCalibration.Coins]

/-- Domain: a passport on the ordinary input, and supplementary knobs small. -/
def Valid (a : Full.X) : Prop :=
  (∃ g z, Pass g z a.1) ∧ ‖a.2‖ ≤ price⁻¹

variable {a b : Full.X}

lemma Valid.safe [Separated p] (h : Valid a) (k : ‖b - a‖ ≤ price⁻¹) : Valid b := by
  rcases h with ⟨⟨g, z, hz⟩, hs⟩
  -- Each component can absorb this much perturbation.
  obtain ⟨k, hk⟩ := max_le_iff.mp k
  exact ⟨⟨g, z, hz.near (k.trans (by trop []))⟩, um_pass hk hs⟩

variable {x : ∀ i, Inp i} {z w : ∀ i, Super i}

/-- In a model neighborhood we have raw clearance, even with the knobs. -/
lemma Valid.room [Separated p] (h : Valid a) (hx : Represents x a.1) (hw : Represents w b)
    (hb : ‖b - a‖ ≤ price⁻¹) : Ev i, w i ∈ room (x i) := by
  let a' : Full.X := (a.1, 0)
  have haa : ‖a - a'‖ ≤ price⁻¹ := by
    change max ‖a.1 - a.1‖ ‖a.2 - 0‖ ≤ _
    simpa using h.2
  have hr : Represents (fun i => (x i, 0)) a' := hx.prod Represents.zero
  have hg := (hw.sub hr).norm_le_exp_iff (r := -Budget.vp 929.3) |>.mp
    (by rw [Real.exp_neg]; exact um_trans hb haa)
  simp only [in_room]
  growth [hg]

section

variable [Downbeat] [Cloud] [Tests.Cuts] [Almanac] [Castle]

/-- Model stage with play on the supplementary slots. -/
def stage (s : RepresentativeSequence Extra) : Full ⇝ CapsuleExposure.Fax :=
  Arrow.rising _ _ Valid fun i => fax (s i)

def linear {i : ℕ} (s : Extra) (z : Super i) : Super i →L[ℝ] Fax i :=
  Classical.epsilon (Rate s z.1 z)

/-- Everything ready for the raw lift, with clearance centered at
`(z.1, 0)`, not necessarily `z`. -/
structure Opened {i : ℕ} (s : Extra) (z : Super i) : Prop where
  permit : Permit s z.1
  fits : Fits i
  mem : z ∈ room z.1

omit [Width] [Script] [Nominal] [ReturnCalibration.Coupon] [ReturnCalibration.Coins] in
lemma Opened.rate [KernelTheory] [SpeedJetTheory] {i : ℕ} {s : Extra} {z : Super i}
    (h : Opened s z) : Rate s z.1 z (linear s z) :=
  Classical.epsilon_spec (h.permit.rate h.fits h.mem)

variable [Charter] [Separated p] {s : RepresentativeSequence Extra}

namespace Ready

lemma openings (hs : Ready s) (h : Valid a) (hz : Represents z a) :
    Ev i, Opened (s i) (z i) := by
  obtain ⟨_, _, hp⟩ := h.1
  have mem := h.room hz.fst hz (by
    rw [sub_self, norm_zero]; exact inv_nonneg.mpr (Real.exp_pos _).le)
  filter_upwards [fits, hs, Charter.book hp hz.fst, mem] with i k ok clear hmem
  exact ⟨⟨ok, clear⟩, k, hmem⟩

variable [KernelTheory]

lemma bounded (hs : Ready s) (h : Valid a) (hz : Represents z a) :
    (fun i => fax (s i) (z i)) ≼ ink := by
  apply Growth.of_le
  filter_upwards [hs.openings h hz] with i k
  exact (k.permit.norm_fax k.fits k.mem).trans (le_abs_self _)

variable [SpeedJetTheory]

/-- Raw coefficients work, including between any nearby inputs. -/
lemma lift (hs : Ready s) :
    Arrow.SlopeOK Full CapsuleExposure.Fax Valid (fun i => fax (s i))
      (fun i z => linear (s i) z) (Budget.vp 929.3) where
  nonneg := zero_le_one.trans (Budget.one_le_vp _)
  safe := Valid.safe
  poly h hz := ⟨_, hs.bounded h hz⟩
  slope h hz ε he := by
    filter_upwards [hs.openings h hz] with i k
    exact ⟨_, rfl, k.rate.fee.trans (scalePower_mono (le_add_of_nonneg_right he.le) _)⟩
  taylor h hb hz hw := by
    apply Growth.of_le
    filter_upwards [hs.openings h hz, h.room hz.fst hw hb] with i k hm
    exact (k.rate.taylor hm).trans (le_abs_self _)

lemma reg (hs : Ready s) : (stage s).Reg price := hs.lift.reg

lemma out (hs : Ready s) (h : Valid a) (hz : Represents z a) :
    Represents (fun i => fax (s i) (z i)) ((stage s).out a) :=
  hs.lift.rep h hz

lemma fee (hs : Ready s) (h : Valid a) : ‖(stage s).out a‖ ≤ price := by
  obtain ⟨_, hz⟩ := exists_represents a
  exact (hs.out h hz).norm_le_exp_iff.mpr (hs.bounded h hz)

lemma push (hs : Ready s) (h : Valid a) (hz : Represents z a) (hw : Represents w b)
    {u : RepresentativeSequence Movie} (hu : Ev i, Follows (s i) (z i) (w i) (u i)) :
    Represents (fun i => tape i (u i)) ((stage s).push a b) := by
  apply (hs.lift.represents_push h hz hw).congr
  filter_upwards [hs.openings h hz, hu] with i k hi
  exact (k.rate.agrees hi).symm

end Ready

end

/-! ### Restrict to the zero section -/

variable [Downbeat] [Cloud]

def plain (s : RepresentativeSequence Extra) : FeedIn ⇝ CapsuleExposure.Fax :=
  (stage s).comp (Arrow.id.prod (.const 0))

/-- The engine we install: zero knobs, no backdrop effects.
By uniqueness of the derivative, using other backdrops would not
change the model or its response on this section. -/
abbrev recorder : FeedIn ⇝ CapsuleExposure.Fax := plain bare

variable {s : RepresentativeSequence Extra} {c : FeedIn.X}

lemma ok_iff_valid : (plain s).Ok c ↔ Valid (c, 0) :=
  ⟨fun h => h.2, fun h => ⟨⟨trivial, trivial⟩, h⟩⟩

lemma gate : recorder.Ok c ↔ ∃ g z, Pass g z c := by
  have : ‖(0 : Knobs.X)‖ ≤ price⁻¹ := by
    rw [norm_zero]
    exact inv_nonneg.mpr (Real.exp_pos _).le
  rw [ok_iff_valid, Valid]
  exact and_iff_left this

variable [Tests.Cuts] [Almanac] [Castle]
variable [Charter] [KernelTheory] [SpeedJetTheory] [Separated p]

lemma plain_reg (hs : Ready s) : (plain s).Reg price := by
  have h : (plain s).Reg (price * 1) :=
    hs.reg.comp (Arrow.reg_id.prod (Arrow.reg_const _))
  rwa [mul_one] at h

lemma recorder_reg : recorder.Reg price := plain_reg bare_ready

lemma recorder_fee (h : recorder.Ok c) : ‖recorder.out c‖ ≤ price :=
  bare_ready.fee (ok_iff_valid.mp h)

namespace Ready

lemma agrees (hs : Ready s) (h : recorder.Ok c) :
    (stage s).out (c, 0) = recorder.out c := by
  obtain ⟨x, hx⟩ := exists_represents c
  have hz : Represents (fun i => (x i, 0)) ((c, 0) : Full.X) := hx.prod Represents.zero
  have v := ok_iff_valid.mp h
  apply (hs.out v hz).eq
  apply (bare_ready.out v hz).congr
  apply holds_of_all
  intro i
  change tape i (movie _ (x i, 0)) = tape i (movie _ (x i, 0))
  rw [dry, dry]

open Filter Topology in
lemma push_agrees (hs : Ready s) (h : recorder.Ok c) (d : FeedIn.X) :
    (stage s).push (c, 0) (d, 0) = recorder.push c d := by
  have e : (plain s).out =ᶠ[𝓝 c] recorder.out := by
    filter_upwards [recorder_reg.isOpen.mem_nhds h] with _ h using hs.agrees h
  have ed : (plain s).d c = recorder.d c := e.fderiv_eq
  have hv : (plain s).Ok c := h
  change (plain s).push c d = _
  rw [(plain_reg hs).push hv, recorder_reg.push h, ed]

end Ready

/-! ### Recovery with a supplemental mist

Here we really leave the section in the model, but the extra slot is
small enough that the natural price of the discrepancy is still tiny.
-/

abbrev install : Engine := ⟨recorder⟩

lemma recover : let _ := install; Recovery := by
  intro
  constructor
  intro a x e m h hx he hm
  change recorder.Ok a at h
  -- Use the amplified mist (eligible by hypothesis), played at low volume.
  let s i : Extra := ⟨e i, 0, high 954.5 i • m i, 0⟩
  have hs : Ready s := by
    filter_upwards [he, hm] with i p q using ⟨p, Slip.zero i, q, Mist.zero i⟩
  let b : Full.X := (a, 0, 0, cpowN (-Budget.vp 954.5), 0)
  let z i : Super i := (x i, (blast i)⁻¹, 0, (high 954.5 i)⁻¹, 0)
  have hz : Represents z b := by
    have k := represents_cpowN (-Budget.vp 954.5)
    rw [scalePower_neg] at k
    exact hx.prod (ballast.prod (Represents.zero.prod (k.prod Represents.zero)))
  have hd : ‖b - (show Full.X from (a, 0))‖ ≤ (Budget.fee 954.5)⁻¹ := by
    change max ‖a - a‖ ‖b.2 - 0‖ ≤ _
    rw [sub_self, norm_zero, sub_zero]
    change max 0 (max ‖(0 : 𝓡)‖ (max ‖(0 : 𝓡)‖ (max ‖cpowN _‖ ‖(0 : 𝓡)‖))) ≤ _
    rw [norm_zero, norm_cpowN]
    trop []
  have near : ‖b - (show Full.X from (a, 0))‖ ≤ price⁻¹ := hd.trans (by trop [])
  have va := ok_iff_valid.mp h
  have vb := va.safe near
  have hw i : (s i).wind (z i) = m i := by
    change (high 954.5 i)⁻¹ • _ + (0 : ℝ) • _ = _
    rw [zero_smul, add_zero]
    exact inv_smul_smul₀ (scalePower_pos ..).ne' _
  have eq i : movie (s i) (z i) = run (x i) (e i) (m i) := by
    have hj : (s i).error (z i) = e i := slip ..
    rw [movie, hj, hw]
  constructor
  · filter_upwards [hs.openings vb hz] with i k
    have g := k.permit.primal k.mem
    rw [drive, hw, eq] at g
    exact g
  refine ⟨_, (hs.out vb hz).congr (holds_of_all fun i => congrArg (tape i) (eq i)), ?_⟩
  change ‖(stage s).out b - recorder.out a‖ ≤ _
  rw [← hs.agrees h]
  exact (hs.reg.lip va near).trans (by trop [hd])

end

/-!
## Ledger entries of the recorder

Activate with slips on both input and variation at activation. Read the
response even for large variations: if the variation is polynomial-sized,
scale it into the clearance for a chartered run at a cost of only powers of N.
Obtain the through-tail estimate on the variation by taking a tiny chord.
-/

section

variable [p : Params]

/-! ### The return test -/

omit [Params] in
lemma n_rpow (a b : ℝ) (i : ℕ) : scalePower a i ^ b = scalePower (a * b) i :=
  (Real.rpow_mul (Scale.pos i).le ..).symm

lemma whisper_rapid : Rapid whisper := by
  unfold whisper big; simp only [n_rpow, ← Real.exp_neg]
  exact rapid_exp_neg (mul_pos (p.B_pos _) (by norm_num))

/-- Use the test at *all* inverse-polynomial thresholds on the normalized
variation; if the variation has returned to zero, the test succeeds. -/
lemma returning [Downbeat] (q : ℝ) {l : RepresentativeSequence Load}
    {u : RepresentativeSequence Movie}
    (h : Ev i, Returns i ((scalePower q i)⁻¹ • l i) ((scalePower q i)⁻¹ • u i))
    (s : RepresentativeSequence ℝ) (hs : Ev i, s i ∈ rest i)
    (hoff : Ev i, ∀ t ∈ Icc (s i) (lastTime i),
      (l i).H t = 0 ∧ (l i).ν t = 0 ∧ (l i).σ t = 0)
    (hz : ∀ a : RepresentativeSequence R3, Rapid fun i => u i (s i) (a i))
    (t : RepresentativeSequence ℝ) (ht : Ev i, t i ∈ Icc (s i) (lastTime i))
    (a : RepresentativeSequence R3) :
    Rapid fun i => u i (t i) (a i) := by
  suffices g : Rapid (fun i => (scalePower q i)⁻¹ • u i (t i) (a i)) by growth [g]
  apply rapid_iff_le_scalePower.mpr
  intro b
  let c := (b - Budget.vp 929) / 1e-20
  have hw := rapid_iff_le_scalePower.mp whisper_rapid c
  have hu : Ev i, ∀ x, ‖(scalePower q i)⁻¹ • u i (s i) x‖ ≤ scalePower c i := by
    refine holds_all.mpr (fun x => rapid_iff_le_scalePower.mp ?_ c)
    growth [hz x]
  filter_upwards [h, hs, hoff, ht, hw, hu] with i hi hsi hoff hti hwi hui
  have cost : cap i * scalePower c i ^ (1e-20 : ℝ) = scalePower b i := by
    change scalePower (Budget.vp 929) i * _ = _
    rw [n_rpow, ← scalePower_add_apply, show _ + c * (1e-20 : ℝ) = b by dsimp [c]; ring]
  rw [← cost]
  refine hi _ hsi ?_ _ ((le_abs_self _).trans hwi) hui _ hti _
  intro r hr
  obtain ⟨g, e, f⟩ := hoff _ hr
  simp [g, e, f]

/-! ### Interpolating for the tail -/

noncomputable abbrev hop := chilly 0.0125

lemma interpolate [sep : Separated p] {i} [Funded i] {w v u : R3} {c : ℝ}
    (hw : ‖w‖ ≤ chilly 0.0134 i) (hv : ‖v‖ ≤ chilly 0.0134 i)
    (herr : ‖v - w - hop i • u‖ ≤ 2 * cap i * hop i ^ 2)
    (hc : ‖c‖ ≤ (chilly 0.011 i)⁻¹) :
    ‖c • u‖ ≤ chilly 0.011 i := by
  have h := norm_sub_le (v - w) (v - w - hop i • u)
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h
  rw [norm_smul]
  bank [h, hw, hv, herr, hc]

/-- Normalize a direction to within `space` at polynomial cost.
Then a hop in that direction still represents the same model point. -/
lemma normalize {A : VS}
    [∀ i, SeminormedAddCommGroup (A.raw i)] [∀ i, NormedSpace ℝ (A.raw i)]
    [ModelNorm A.X A.raw]
    {z d} {a b : A.X} (hz : Represents z a) (hd : Represents d b) :
    ∃ q, (Ev i, ‖(scalePower q i)⁻¹ • d i‖ ≤ space i) ∧
      Represents (fun i => z i + hop i • (scalePower q i)⁻¹ • d i) a := by
  obtain ⟨r, hr⟩ := hd.poly
  refine ⟨r + Budget.vp 927 + 1, by growth [hr], ?_⟩
  apply hz.congr_rapid
  change Rapid (fun i => z i + _ - z i)
  simp only [add_sub_cancel_left]
  have g : Rapid hop := rapid_chilly (by norm_num)
  growth [g, hr]

variable [Screens] [Downbeat] [Cloud] [Tests.Cuts] [Almanac] {i : ℕ}

/-- Raw data for an entry in the ledger. The last property is read
on the reduced direction (scaled by `1/c`). -/
structure Entry (s : Extra) (z d : Super i) (c : ℝ) (u : Movie) : Prop where
  follows : Follows s z d u
  plays : Plays z.1 d.1 (s.error z) (s.error d) (movie s z) u (fax s z) (tape i u)
  cost (t) : t ∈ life i → bcNorm 20 (u t) ≤ c * cap i
  returns : Returns i (c⁻¹ • dload z.1.2 d.1.2) (c⁻¹ • u)

variable [Castle] [sep : Separated p] [KernelTheory] [SpeedJetTheory]

/-- Obtain an entry. Apply the charter with a short enough direction,
rescale the tangent movie and check its cost and marks.
For its tail bound, compare with a run after one hop. -/
lemma enter [Funded i] {x : Inp i} {s : Extra} {z d : Super i}
    (h : Permit s x) (k : Fits i)
    (hw : s.wind z = 0) (hu : s.wind d = 0)
    {c : ℝ} (hc : 0 < c) (hc' : ‖c‖ ≤ (chilly 0.011 i)⁻¹)
    (hd : ‖c⁻¹ • d‖ ≤ space i) (hz : z ∈ room x) (hy : z + hop i • c⁻¹ • d ∈ room x) :
    ∃ u, Entry s z d c u := by
  have g := (h.primal hz).1
  obtain ⟨v, hv, paid, ret⟩ := h.short hz hd
  have f := hv.smul c
  rw [smul_inv_smul₀ hc.ne'] at f
  have e : drive s z = load z.1.2 := by rw [drive, hw]; exact add_zero _
  have r : driveDot s z d = dload z.1.2 d.1.2 := by rw [driveDot, hu]; exact add_zero _
  refine ⟨_, f, ?_, ?_, ?_⟩
  · refine ⟨?_, movie_start .., f.initial,
      ⟨g.div, ?_, fun _ => k.tape_on g.sol.cx, fun _ => k.tape_off g.sol.cx⟩,
      ⟨?_, ?_, fun _ => k.tape_on f.smooth, fun _ => k.tape_off f.smooth⟩,
      e ▸ g.fee⟩
    · rw [← e, ← r]; exact f.sol
    · intro t ht a ha htiny
      refine (g.tail _ ht a ha (htiny.trans (by norm_num))).trans ?_
      bank []
    · intro t ht
      rw [Pi.smul_apply, coordDivergence_op.const_smul_pi, paid.div t ht, smul_zero]
    · intro t ht a ha htiny
      have tiny : D i t a ≤ 0.34 := htiny.trans (by norm_num)
      exact interpolate (g.tail _ ht a ha tiny) ((h.primal hy).1.tail _ ht a ha tiny)
        (h.line hz hd (Real.exp_pos _).le hy hv ht a) hc'
  · intro t ht
    have p₁ : SpatiallyPeriodic (↑(20 : ℕ)) (AmbientField.P i) (v t) :=
      (hv.smooth.slice _ ht).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [Pi.smul_apply, p₁.bcNorm_smul (scalePower_pos ..), Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (paid.cost _ ht) hc.le
  · rw [← r, ← driveDot_smul, inv_smul_smul₀ hc.ne']
    exact ret

/-! ### Recording with slips -/

variable [Width] [Script] [Nominal] [ReturnCalibration.Coupon] [ReturnCalibration.Coins] [Charter]

open scoped Full

lemma entries {s : RepresentativeSequence Extra} {z d : ∀ i, Super i} {a b : Full.X}
    (hs : Ready s) (h : Valid a) (hz : Represents z a) (hd : Represents d b)
    (hw : ∀ i, (s i).wind (z i) = 0) (hu : ∀ i, (s i).wind (d i) = 0) :
    ∃ q, ∃ u : RepresentativeSequence Movie, Ev i, Entry (s i)
      (z i) (d i) (scalePower q i) (u i) := by
  obtain ⟨q, hsmall, hy⟩ := normalize hz hd
  have hq : Ev i, ‖scalePower q i‖ ≤ (chilly 0.011 i)⁻¹ := by
    have pos : Ev i, 0 < chilly 0.011 i := holds_of_all fun _ => Real.exp_pos _
    growth (mode := coarse) [pos, rapid_chilly (a := 0.011) (by norm_num)]
  have y := h.room hz.fst hy (by
    rw [sub_self, norm_zero]; exact inv_nonneg.mpr (Real.exp_pos _).le)
  refine ⟨q, holds_exists.mp ?_⟩
  filter_upwards [eventually_funded, hs.openings h hz, hq, hsmall, y] with i _ k hc hsm hy
  exact enter k.permit k.fits (hw i) (hu i) (scalePower_pos ..) hc hsm k.mem hy

lemma chronicle : let _ := install; Chronicle := by
  intro
  constructor
  rintro a y x d e j ⟨ok, rfl⟩ hx hd he hj
  change recorder.Ok _ at ok
  let s i : Extra := ⟨e i, j i, 0, 0⟩
  have hs : Ready s := by
    filter_upwards [he, hj] with i m n using ⟨m, n, Mist.zero i, Mist.zero i⟩
  -- Slip with rapid knob coordinates: this is exactly the zero section in the model.
  let z (i) : Super i := (x i, (blast i)⁻¹, 0, 0)
  let v (i) : Super i := (d i, 0, (blast i)⁻¹, 0)
  have calm_knobs : Represents (fun _ => ((0 : ℝ), (0 : ℝ))) (0 : 𝓡 × 𝓡) := Represents.zero.prod Represents.zero
  have hz : Represents z ((a.val, 0) : Full.X) := hx.prod
    (ballast.prod (Represents.zero.prod calm_knobs))
  have hv : Represents v ((a.vel, 0) : Full.X) := hd.prod
    (Represents.zero.prod (ballast.prod calm_knobs))
  have h := ok_iff_valid.mp ok
  have calm (i) (y : Super i) : (s i).wind y = 0 := by simp [Extra.wind, s]
  obtain ⟨q, u, hu⟩ := entries hs h hz hv (fun _ => calm ..) (fun _ => calm ..)
  refine ⟨fun i => movie (s i) (z i), u, fun i => fax (s i) (z i), fun i => tape i (u i),
    ?_, ?_, ?_, ?_, returning q (hu.mono fun _ k => k.returns)⟩
  · change Represents _ (recorder.out a.val)
    rw [← hs.agrees ok]
    exact hs.out h hz
  · change Represents _ (recorder.push a.val a.vel)
    rw [← hs.push_agrees ok]
    exact hs.push h hz hv (hu.mono fun _ k => k.follows)
  · filter_upwards [hu] with i k
    have ze : (s i).error (z i) = e i := slip ..
    have vj : (s i).error (v i) = j i := by
      change _ • ((0 : ℝ) • _ + _) = _
      rw [zero_smul, zero_add, smul_inv_smul₀ (Real.exp_pos _).ne']
    rw [← ze, ← vj]
    exact k.plays
  · exact ⟨scalePower q * cap, (polyGrowth_scalePower _).mul (polyGrowth_scalePower _),
      hu.mono fun _ k => k.cost⟩

end

/-! ## Causality of the recorder

Matching input prefixes in model can be realized literally in
representatives. Then chamber runs are literally identical through the
prefix. Differentiate the model prefix equality.
-/

lemma splice {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X X₀]
    {f g : MCad X} {t : Hyper ℝ} {x : ∀ i, Cad (X₀ i)}
    (hx : Represents x f) (h : EqOn f g (Ico 0 t)) :
    ∃ y : ∀ i, Cad (X₀ i), Represents y g ∧ ∀ i, EqOn (x i) (y i) (Ico 0 (t.seq i)) := by
  obtain ⟨y, hy⟩ := exists_represents g
  have s : MCad.segment 0 t (f - g) = 0 := by
    apply MCad.ext
    intro u
    rw [MCad.segment_apply, MCad.zero_apply]
    split
    · rename_i hu
      rw [MCad.sub_apply, h hu, sub_self]
    · rfl
  have p := hy.add (Rep.segment (hx.sub hy) (show Represents (fun _ => 0) (0 : Hyper ℝ) from rfl)
    (show Represents t.seq t from t.mk_seq))
  rw [s, add_zero] at p
  refine ⟨_, p, fun i u hu => ?_⟩
  rw [Cad.add_apply, Cad.segment_apply, ite_eq_left hu, Cad.sub_apply, add_sub_cancel]

variable [p : Params] [Screens] {i : ℕ}

structure Match (t : ℝ) (x y : Inp i) : Prop where
  wake : x.1 = y.1
  low : EqOn x.2.1.1 y.2.1.1 (Ico 0 t)
  high : EqOn x.2.1.2 y.2.1.2 (Ico 0 t)
  viscosity : x.2.2.1 = y.2.2.1
  rate : EqOn x.2.2.2 y.2.2.2 (Ico 0 t)

lemma matching {t : Hyper ℝ} {a b : FeedIn.X} {x : ∀ i, Inp i}
    (hx : Represents x a) (e : a.1 = b.1) (h : AmbientField.Through t a.2 b.2) :
    ∃ y : ∀ i, Inp i, Represents y b ∧ ∀ i, Match (t.seq i) (x i) (y i) := by
  obtain ⟨l, hl, el⟩ := splice hx.snd.fst.fst h.low
  obtain ⟨u, hu, eu⟩ := splice hx.snd.fst.snd h.high
  obtain ⟨r, hr, er⟩ := splice hx.snd.snd.snd h.rate
  have hv := hx.snd.snd.fst
  rw [h.viscosity] at hv
  have hw := hx.fst
  rw [e] at hw
  exact ⟨_, hw.prod ((hl.prod hu).prod (hv.prod hr)), fun i => ⟨rfl, el i, eu i, rfl, er i⟩⟩

variable [Downbeat] [Cloud]

lemma prefix_fax [KernelTheory] (k : Fits i) {x y : Inp i} {s : Extra}
    (hx : Smooth i (movie s (x, 0))) (hy : Smooth i (movie s (y, 0)))
    {t : ℝ} (h : Match t x y) :
    EqOn (fax s (x, 0)) (fax s (y, 0)) (Ico 0 t) := by
  intro r hr
  by_cases hw : r ∈ window i
  swap
  · exact (k.tape_off hx hw).trans (k.tape_off hy hw).symm
  have sub : Icc (0.18 : ℝ) r ⊆ Ico 0 t := fun z hz =>
    ⟨le_trans (by norm_num) hz.1, hz.2.trans_lt hr.2⟩
  have es : EqOn (speed x.2) (speed y.2) (Icc 0.18 r) := by
    intro z hz
    rw [speed, speed, rate, rate, h.rate (sub hz)]
  have en : EqOn (load x.2).ν (load y.2).ν (Icc 0.18 r) := by
    intro z hz
    simp [load, es hz, h.viscosity]
  have eh : EqOn (load x.2).H (load y.2).H (Icc 0.18 r) := by
    intro z hz
    simp [load, read, h.low (sub hz), h.high (sub hz)]
  apply DFunLike.coe_injective
  rw [k.tape_on hx hw, k.tape_on hy hw]
  suffices movie s (x, 0) r = movie s (y, 0) r by rw [this]
  rw [dry, dry, h.wake]
  exact chamberSpeed_congr en es eh (eqOn_refl ..) (right_mem_Icc.mpr hw.1)

section
omit [Downbeat] [Cloud]

omit [Params] [Screens] in
/-- Compare variations at the output if lines have the same readout. -/
lemma along {A B : VS} {L : ℝ} {f : A ⇝ B} (h : f.Reg L)
    {x y x' y'} (a : f.At x y) (b : f.At x' y')
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] (g : B.X →L[𝓡] Z)
    (same : ∀ t : 𝓡, f.Ok (x.val + t • x.vel) → f.Ok (x'.val + t • x'.vel) →
      g (f.out (x.val + t • x.vel)) = g (f.out (x'.val + t • x'.vel))) :
    g y.vel = g y'.vel := by
  have deriv {x y} (ok : f.At x y) :
      HasDerivAt (fun t : 𝓡 => g (f.out (x.val + t • x.vel))) (g y.vel) 0 := by
    obtain ⟨hx, rfl⟩ := ok
    change HasDerivAt _ (g (f.push x.val x.vel)) _
    rw [h.push hx]
    exact (g.hasFDerivAt.comp _ (h.hasFDerivAt hx)).hasLineDerivAt x.vel
  have good {x y} (ok : f.At x y) : ∀ᶠ t in nhds (0 : 𝓡), f.Ok (x.val + t • x.vel) := by
    apply (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    apply h.isOpen.mem_nhds
    change f.Ok (x.val + (0 : 𝓡) • x.vel)
    rw [zero_smul, add_zero]
    exact ok.1
  apply (deriv a).unique ((deriv b).congr_of_eventuallyEq ?_)
  filter_upwards [good a, good b] with t u v using same t u v

omit [Params] [Screens] in
lemma syncCad {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X X₀]
    {a b x y : MCad X} {s} (c : 𝓡) (h : EqOn a b s) (k : EqOn x y s) :
    EqOn (a + c • x : MCad X) (b + c • y : MCad X) s := by
  intro r hr
  simp [h hr, k hr]

omit [Screens] in
lemma synced {a b x y : AmbientField.WEnv.X} {t} (h : AmbientField.Through t a b)
    (k : AmbientField.Through t x y) (c : 𝓡) :
    AmbientField.Through t (a + c • x) (b + c • y) := by
  exact ⟨syncCad c h.low k.low, syncCad c h.high k.high,
    congr($(h.viscosity) + c • $(k.viscosity)), syncCad c h.rate k.rate⟩
end

variable [Width] [Script] [Nominal] [ReturnCalibration.Coupon] [ReturnCalibration.Coins]
variable [Tests.Cuts] [Almanac] [Castle]
variable [Charter] [KernelTheory] [SpeedJetTheory] [Separated p]

open scoped Arrow.RawVS in
lemma causal {a b t} (ha : recorder.Ok a) (hb : recorder.Ok b)
    (e : a.1 = b.1) (h : AmbientField.Through t a.2 b.2) :
    EqOn (SmTime.trace (recorder.out a)) (SmTime.trace (recorder.out b)) (Ico 0 t) := by
  obtain ⟨x, hx⟩ := exists_represents a
  obtain ⟨y, hy, hxy⟩ := matching hx e h
  have hz : Represents (fun i => (x i, 0)) (show Full.X from (a, 0)) := hx.prod Represents.zero
  have hw : Represents (fun i => (y i, 0)) ((b, 0) : Full.X) := hy.prod Represents.zero
  have va := ok_iff_valid.mp ha
  have vb := ok_iff_valid.mp hb
  intro r hr
  have hr' : Ev i, r.seq i ∈ Ico 0 (t.seq i) := by transfer i [hr]; exact hr
  symm
  apply (SmTime.trace_at (bare_ready.out vb hw) r.mk_seq).eq
  apply (SmTime.trace_at (bare_ready.out va hz) r.mk_seq).congr
  filter_upwards [bare_ready.openings va hz, bare_ready.openings vb hw, hr'] with i ki ji ri
  exact prefix_fax ki.fits (ki.permit.smooth ki.mem) (ji.permit.smooth ji.mem) (hxy i) ri

lemma causal_vel {x y x' y' t} (a : recorder.At x y) (b : recorder.At x' y')
    (e : x.l = x'.l) (h : AmbientField.Through t x.r.val x'.r.val)
      (k : AmbientField.Through t x.r.vel x'.r.vel) :
    EqOn (SmTime.trace y.vel) (SmTime.trace y'.vel) (Ico 0 t) := by
  intro r hr
  refine along recorder_reg a b ((MCad.eval r).comp SmTime.trace) (fun c u v => ?_)
  have eq : x.l.val + c • x.l.vel = x'.l.val + c • x'.l.vel := by rw [e]
  exact causal u v eq (synced h k c) hr

end R

/-! ## What follows from reading a chronicle -/

open Analysis.AsymptoticField PhysicalCascade Main RegularStages R Set CavityDisplay
open scoped FastVector FastCol ContDiff

section
variable [Scale] [p : Params] [Almanac]

/-- Evidence the model tape is produced from actual movies with the required prices. -/
def Print (y : CapsuleExposure.Fax.X) : Prop :=
  ∃ w : RepresentativeSequence Movie, ∃ f, Represents f y ∧ ∃ A :
    RepresentativeSequence ℝ, PolyGrowth A ∧
    (Ev i, Smooth i (w i) ∧ Marks i (w i) (f i) ∧ ∀ t ∈ life i, ∀ x, ‖w i t x‖ ≤ A i)

lemma Print.glow [HarmonicTransfer.Guard.Rooms] [Lights] {y} (h : Print y) : Glows y := by
  obtain ⟨w, f, hf, A, hA, hp⟩ := h
  refine Lights.issue hf hA (rapid_chilly (a := 0.011) (by norm_num)) ?_
  filter_upwards [hp] with i hi
  obtain ⟨hw, hm, b⟩ := hi
  intro t
  by_cases ht : t ∈ window i
  · right
    have hl := Ico_subset_Icc_self ht
    refine ⟨postRad i, w i t, ?_, .inr rfl, ?_, hm.div t hl, b t hl, ?_, hm.box t ht⟩
    · exact ⟨le_trans (by norm_num) ht.1, ht.2.le⟩
    · exact (hw.slice t hl).smooth.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    · intro x hx hd
      refine hm.paid t hl x (fun j => ?_) (hd.trans (by norm_num))
      have hs : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
      apply (hs.trans hx).trans
      have hpos : 0 < cash 218 i := scalePower_pos ..
      change _ ≤ cash 218 i / 2
      linarith
  · exact .inl (hm.off t ht)

lemma Print.blend [KernelTheory] [Separated p] {y} (h : Print y) : AmbientField.Blend y := by
  obtain ⟨w, f, hf, A, hA, hp⟩ := h
  have g : PolyGrowth (fun i => reel i (w i)) := by
    have ht : PolyGrowth (fun i => boxC * AmbientField.P i * A i) :=
      ((PolyGrowth.const _).mul (polyGrowth_scalePower _)).mul hA
    apply ht.mono
    filter_upwards [fits, hp] with i k hh
    exact (k.norm_reel hh.1 hh.2.2).trans (le_abs_self _)
  refine AmbientField.High.blend g (hf.congr ?_)
  filter_upwards [fits, hp] with i k hh
  symm
  obtain ⟨hw, hm, -⟩ := hh
  rw [← k.tape_from hw]
  apply SmTime.ext
  intro t
  by_cases ht : t ∈ window i
  · exact DFunLike.coe_injective ((k.tape_on hw ht).trans (hm.box t ht).symm)
  · exact (k.tape_off hw ht).trans (hm.off t ht).symm

lemma Print.off {y} (h : Print y) {t} (ht : t ∉ Ico 0.18 Age.last) :
    SmTime.trace y t = 0 := by
  rw [Age.last_eq, ← Hyper.std_ofScientific] at ht
  have ht' : Ev i, t.seq i ∉ window i := by transfer i [ht]; exact ht
  obtain ⟨_, _, hf, _, _, hp⟩ := h
  refine (SmTime.trace_at hf t.mk_seq).eq (Represents.zero.congr ?_)
  filter_upwards [hp, ht'] with i m hi using (m.2.1.off _ hi).symm

wvariable Chronicle

lemma prints {x y} (h : Engine.run.At x y) : Print y.val ∧ Print y.vel := by
  obtain ⟨_, hx⟩ := exists_represents x.val
  obtain ⟨_, hd⟩ := exists_represents x.vel
  have hz := holds_of_all Slip.zero
  obtain ⟨w, u, f, g, k⟩ := Chronicle.record h hx hd hz hz
  constructor
  · refine ⟨w, _, k.val, cap, polyGrowth_scalePower _, ?_⟩
    filter_upwards [k.plays] with i m
    exact ⟨m.sol.cx, m.marks, fun t ht => Smooth.pay m.sol.cx ht (m.fee.cost _ ht)⟩
  · obtain ⟨A, hA, b⟩ := k.ceiling
    refine ⟨u, _, k.vel, A, hA, ?_⟩
    filter_upwards [k.plays, b] with i m b
    exact ⟨m.sol.cx₁, m.dmarks, fun t ht => Smooth.pay m.sol.cx₁ ht (b _ ht)⟩

lemma timed {x y} (h : Engine.run.At x y) : Aura.Timed 0.18 Age.last y :=
  ⟨(prints h).1.off, (prints h).2.off⟩

end

/-! ## Installing the engine and reading the results -/

public theorem light [KernelTheory] :
    WStep (Chronicle CavityDisplay.Lights) (: RegularStages.EngineLight) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  intro x h
  have w := (prints (x := (x, 0)) ⟨h, rfl⟩).1
  exact ⟨w.blend, w.glow⟩

public theorem record [KernelTheory] [Chamber.SpeedJetTheory] :
    WStep (Charter) (Engine Pace Passport Chronicle : Recovery) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  let _ := install
  have : Chronicle := chronicle
  exact ⟨install, ⟨recorder_reg, recorder_fee, timed, causal, causal_vel⟩,
    ⟨fun _ => gate⟩, chronicle, recover⟩

end StableCascade.Activation

end OAI.MathematicalPhysics.NavierStokes
