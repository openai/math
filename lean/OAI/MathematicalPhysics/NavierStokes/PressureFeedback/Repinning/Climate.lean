module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.TransfersOfClockEstimates
public import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
public import OAI.Analysis.AsymptoticField.SpacetimeFrames

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Static and moving incident fields

There are two uses of port fields here:

* static spread (a single evaluation, or a clip); I use the
  slot's bounds including the soundness lemma;
* spacetime prices on stable sky domains (regular and singular
  ports); apply the static bounds on *columns* to let a linear
  reader vary, then correct for the motion in derivative pricing.
  The moving exterior field is regular on the domain of interest:
  it can only approach the centre at times of guaranteed silence.

For ambient prices on scheduled windings see WeatherProof, which
also uses the splicing tool.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField PressureFeedback Ports Set
open scoped FastCol Fast

variable [Scale] [p : Params]

/-! ## Pricing a diagnostic clip with the spread-field bounds (II) -/

section

open VJet Slot TwoRegionControl Return MovingDomain

theorem childTimes_hours : childTimes ⊆ hours :=
  fun _ ht => Icc_subset_hours ⟨ht.1, ht.2.trans (le_trans (by norm_num [tEnter]) one_lt_last.le)⟩

private theorem shift [FarApart] {x y : AsymptoticVector3} (hx : ‖x‖ ≤ ‖rSide‖)
    (hy : y ∈ Metric.closedBall x pad) : ‖y‖ ≤ ‖rSide‖ :=
  um_transfer hx ((dist_eq_norm y x) ▸ (show dist y x ≤ pad from hy)) (by tfast)

wvariable FarApart BaselineLaw

theorem parent_loc {t} (ht : t ∈ parentTimes) : ∀ y ∈ parentPad t, ‖y‖ ≤ ‖rSide‖ := by
  rintro y ⟨x, hx, hy⟩
  exact shift (BaselineLaw.diagnoses.parent_loc t ht x hx) hy

theorem child_loc {t} (ht : t ∈ childTimes) : ∀ y ∈ childPad t, ‖y‖ ≤ ‖rSide‖ := by
  rintro y ⟨x, hx, hy⟩
  exact shift (BaselineLaw.diagnoses.child_loc t ht x hx) hy

variable [HarmCol]

theorem spread_small {n : ℕ} {r : 𝓡} {f : 𝓡 → Col (VJet n)} {A}
    (hr : ‖rSide‖ ≤ ‖r‖) (hf : NearlyInternalOn f hours) (hb : ∀ t ∈ hours, ‖f t‖ ≤ A) :
    Small (0, fun t => spreadField r (f t), fun t => spreadField r (f t)) A := by
  have wp : pad ≤ ‖r‖ := le_trans (by tfast) hr
  exact {
    side := .zero ((norm_nonneg _).trans (hb 0 zero_mem_hours))
    parent := spread_sound (fun _ ht y hy => (parent_loc ht y hy).trans hr) wp
      (hf.mono parentTimes_hours) (fun _ ht => hb _ (parentTimes_hours ht))
    child := spread_sound (fun _ ht y hy => (child_loc ht y hy).trans hr) wp
      (hf.mono childTimes_hours) (fun _ ht => hb _ (childTimes_hours ht))
  }

theorem regClip_small {h : Line} {A} (hf : NearlyInternalOn h hours) (hb : ∀ t ∈ hours, ‖h t‖ ≤ A) :
    Small (regClip h) A :=
  spread_small (r := Rc) (by tfast) hf hb

end

/-! ## Clearing skies

We work with a spacetime ledger. In particular, derivative prices
here include stability on the sharp rays; it does not suffice just to
check jets.
-/

section

open MovingDomain Slot Filter TwoRegionControl
open Return (fee)
open scoped Topology
open Function (uncurry)

local notation "ST" => 𝓡 × AsymptoticVector3

section

abbrev gust : 𝓡 := cpowN (p.B 267)

/-- Ledger for pricing the ambient field. Spatial width (open): `pad`. -/
def air (d : Dial) (S : Set ST) : Ledger AsymptoticVector3 :=
  ⟨d.clock, fun _ v => gust • v, S⟩

abbrev Stable (d : Dial) (S : Set ST) := (air d S).OK

/-- Price for a potential field, giving the `Fair` estimate on
stable domains. The ledger loan includes spatial motion in the
probe; `over` in particular will give sharp time fares even after
spatial differentiation. -/
structure Climate (d : Dial) (S : Set ST) (f : Wind) (P : ℝ) : Prop where
  wind : LineExtensionBound (air d S) (uncurry f) P
  dot : LineExtensionBound (air d S) (MovingDomain.dot (uncurry f)) P
  potential : ∀ t y, (t, y) ∈ S → Pot (f t) y

variable {d : Dial} {S T U : Set ST} {P Q : ℝ} {b : ST → AsymptoticVector3} {f g : Wind}

private theorem cap_small {v : AsymptoticVector3} : ‖gust • v‖ < 1 ↔ ‖v‖ < pad := by
  rw [norm_smul, norm_cpowN, ← lt_inv_mul_iff₀ (Real.exp_pos _), mul_one]

theorem stable_mk [FarApart] (hd : d.OK)
    (h : ∀ q ∈ S, q.1 ∈ hours)
    (k : ∀ q ∈ S, ∀ r : ST, d.clock.same q.1 r.1 → ‖r.2 - q.2‖ < pad → r ∈ S) :
    Stable d S where
  clock := hd.clock
  time := h _
  mem hq hr := k _ hq _ hr.1 (cap_small.mp hr.2)
  cap_eq _ _ := rfl
  linear _ := (gust • LinearMap.id : AsymptoticVector3 →ₗ[𝓡] AsymptoticVector3).isLinear
  upper := ⟨‖gust‖, fun _ _ _ => (norm_smul ..).le⟩
  lower := ⟨‖gust‖⁻¹, fun _ _ _ => by rw [air, norm_smul, inv_mul_cancel_left₀ (by tfast)]⟩

section
variable [FarApart]

theorem gust_small : ‖gust‖ * leeway < 1 := by tfast

theorem petite {v : AsymptoticVector3} (hv : ‖v‖ ≤ leeway) : ‖gust • v‖ < 1 := by
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt gust_small

theorem over (s : Stable d S) (h : LineExtensionBound (air d S) b P)
    (sub : T ⊆ S) : Over d T b P where
  reg := (h.reg s.sheet).mono sub
  fare {t y w} hq' hw _ hδ vs hv := by
    have hq := sub hq'
    have dir : ∀ u ∈ vs.map (fun v => ((0 : 𝓡), v)), u ∈ (air d S).dirs t := by
      intro u hu
      obtain ⟨v, m, rfl⟩ := List.mem_map.mp hu
      exact ⟨(norm_zero.trans_le (s.clock.pos (s.time hq)).le), (petite (hv v m)).le⟩
    refine (((h.day t).cds_day s (s.time hq) dir).time_fare_shift s hq hw
      ((LineExtensionBound.const _ gust).smul hδ) gust_small).congr fun z hz => ?_
    exact ((h.reg s.sheet).regAt <| s.open_dom.mem_nhds <| s.mem hq
      ⟨s.clock.same_slit (s.time hq) hw hz, by
        simpa only [add_sub_cancel_left] using! petite (hδ.bound hz)⟩).cds_right vs

theorem Climate.fair (hf : Climate d S f P) (s : Stable d S) (sub : T ⊆ S) :
    Fair d T f P where
  over := over s hf.wind sub
  wind := over s hf.dot sub
  reg := (over s hf.wind sub).reg
  jet _ h := (hf.wind.cjet_ledger s (sub h)).mono_set fun _ h => ⟨h.1, (petite h.2).le⟩
  time _ h := hf.dot.bound (sub h)
  div h := (hf.potential _ _ (sub h)).div
  curl h := (hf.potential _ _ (sub h)).curl

end

theorem Climate.mono (hf : Climate d S f P) (h : P ≤ Q) :
    Climate d S f Q :=
  ⟨hf.wind.mono h, hf.dot.mono h, hf.potential⟩

theorem Climate.mono_set (hf : Climate d S f P) (h : T ⊆ S) :
    Climate d T f P :=
  ⟨hf.wind.restrict ⟨h, fun _ => Subset.rfl⟩, hf.dot.restrict ⟨h, fun _ => Subset.rfl⟩,
    fun _ _ hq => hf.potential _ _ (h hq)⟩

theorem Climate.congr (hf : Climate d S f P) (s : Stable d S)
    (e : ∀ t y, (t, y) ∈ S → g t y = f t y) :
    Climate d S g P where
  wind := hf.wind.congr (fun _ => e _ _)
  dot := hf.dot.congr fun _ hq => dot_congr
    ((s.open_dom.eventually_mem hq).mono fun _ => e _ _)
  potential t y hq := by
    have ee : g t =ᶠ[𝓝 y] f t :=
      ((isOpen_fibre s.open_dom t).eventually_mem hq).mono fun _ => e _ _
    have h := hf.potential t y hq
    exact ⟨h.reg.congr ee, (cdiv_congr ee).trans h.div, (ccurl_congr ee).trans h.curl⟩

theorem Climate.zero (hp : 0 ≤ P) : Climate d S 0 P where
  wind := (LineExtensionBound.zero _).mono hp
  dot := ((LineExtensionBound.zero _).congr fun _ _ => dirDerivWithin_const 0 _).mono hp
  potential _ _ _ := .const _

theorem Climate.regAt (hf : Climate d S f P) (s : Stable d S)
    {q} (hq : q ∈ S) : RegularAt (uncurry f) q :=
  (hf.wind.reg s.sheet).regAt (s.open_dom.mem_nhds hq)

theorem Climate.add (hf : Climate d S f P) (hg : Climate d S g P) (s : Stable d S) :
    Climate d S (f + g) P where
  wind := hf.wind.add_same hg.wind
  dot := (hf.dot.add_same hg.dot).congr fun _ hq =>
    (hf.regAt s hq).cdr.dirDerivWithin_add (hg.regAt s hq).cdr _
  potential t y hq := (hf.potential t y hq).add (hg.potential t y hq)

/-- Splice across a time cut. Either fit includes the seam. -/
structure Splice (d : Dial) (S T U : Set ST) (a : 𝓡) : Prop where
  left : Stable d S
  right : Stable d T
  whole : Stable d U
  before {q} : q ∈ U → q.1 ≤ a → q ∈ S
  after {q} : q ∈ U → a ≤ q.1 → q ∈ T

variable {a : 𝓡}

theorem Splice.either (s : Splice d S T U a) {q} (h : q ∈ U) : q ∈ S ∨ q ∈ T :=
  (le_total q.1 a).imp (s.before h) (s.after h)

theorem Splice.loan (s : Splice d S T U a) (l : LineExtensionBound (air d S) b P)
    (r : LineExtensionBound (air d T) b P) :
    LineExtensionBound (air d U) b P := by
  refine .of_patches s.whole l.nonneg ?_ (fun _ h => ?_)
  · exact niOn_of_diff ((OpenRep.Ioi a).preimage NearlyInternalOn.id.fst)
      ((OpenRep.Iio a).preimage NearlyInternalOn.id.fst)
      (fun q _ => (le_total q.1 a).imp not_lt.mpr not_lt.mpr)
      (l.ni.mono (fun _ h => s.before h.1 (not_lt.mp h.2)))
      (r.ni.mono (fun _ h => s.after h.1 (not_lt.mp h.2)))
  · rcases s.either h with m | m
    · exact l.restrict ⟨fun _ j => s.left.mem m j.2, fun _ => Subset.rfl⟩
    · exact r.restrict ⟨fun _ j => s.right.mem m j.2, fun _ => Subset.rfl⟩

theorem Splice.climate (s : Splice d S T U a) (l : Climate d S f P)
    (r : Climate d T f P) :
    Climate d U f P :=
  ⟨s.loan l.wind r.wind, s.loan l.dot r.dot, fun t y h =>
    (s.either h).elim (l.potential t y) (r.potential t y)⟩

/-! ### Cavity clearance

The right-hand test keeps cavity clearance. At earlier times the exterior
field is zero, so we allow periods extending into empty space. The margin
continues through the seam.
-/

abbrev away (q : ST) := ‖rStar‖ ≤ ‖q.2 - center q.1‖
abbrev dally (a t : 𝓡) := Fringe 1 (psi t) a

def earlySky : Set ST :=
  {q | q.1 ∈ hours ∧ dally 0.001 q.1}

def farSky : Set ST :=
  {q | q.1 ∈ hours ∧ away q}

/-- Stable domain covering `region`: clearance or early silence,
with a fringe at the start of child time. -/
def sky : Set ST :=
  {q | q.1 ∈ hours ∧ ‖q.2‖ ≤ 1 ∧ (dally 0 q.1 ∨ away q)}

theorem earlySky_before {q} (h : q ∈ earlySky) : q.1 < phi startup := by
  unfold startup
  exact psi_lt.mp (h.2.upper (by norm_num) (by norm_num))

theorem region_sky : region ⊆ sky := by
  rintro q ⟨h, k, i⟩
  exact ⟨h, k, (le_total q.1 1).imp (fun t => .le (psi_le.mpr (t.trans_eq phi_zero.symm))) i⟩

variable [FarApart]

private theorem away_move {q r} (h : away q) (t : ‖r.1 - q.1‖ < sharpMargin)
    (v : ‖r.2 - q.2‖ < pad) : away r := by
  apply h.trans
  refine (um_eq_of_near (lt_of_lt_of_le ?_ h)).ge
  rw [sub_sub_sub_comm]
  refine um_sub_lt (v.trans (by tfast)) ?_
  rw [norm_sub_rev, center_sub_center, norm_smul]
  refine (mul_le_mul_of_nonneg_right t.le (norm_nonneg _)).trans_lt ?_
  rw [norm_boost, axial, vStar_eq]
  tfast

variable (hd : d.OK)
include hd

private theorem dally_move {t s} (ha : 0 ≤ a) (ht : t ∈ hours) (hs : d.clock.same t s) :
    dally a t → dally a s :=
  hd.same_before (k := 1) (Nat.succ_pos _) ht hs ha

theorem sky_stable : Stable d sky :=
  stable_mk hd (fun _ h => h.1) (fun _ h _ t v =>
    ⟨hd.same_hours h.1 t, um_transfer h.2.1 v.le (by tfast), h.2.2.imp
      (dally_move hd le_rfl h.1 t)
      (fun k => away_move k (t.trans_lt (hd.span_small h.1)) v)⟩)

theorem sky_splice : Splice d earlySky farSky sky (phi 0.001) where
  whole := sky_stable hd
  left := stable_mk hd (fun _ h => h.1) (fun _ h _ t _ =>
    ⟨hd.same_hours h.1 t, dally_move hd (by norm_num) h.1 t h.2⟩)
  right := stable_mk hd (fun _ h => h.1) (fun _ h _ t v =>
    ⟨hd.same_hours h.1 t, away_move h.2 (t.trans_lt (hd.span_small h.1)) v⟩)
  before h t := ⟨h.1, .le (psi_le.mpr t)⟩
  after h t := ⟨h.1, h.2.2.resolve_left (fun k => t.not_gt
    (psi_lt.mp (k.upper (by norm_num) (by norm_num))))⟩

end

/-! ### Incident prices

On any stable sky domain, spacetime jets on the pad ball imply
the ledger price: each ray direction is strictly inside, so Taylor
along the ray converges. Use this for static port columns.

For dynamic columns apply the moving linear pricing trick used in
the inward/outward transfers: multiply by scalar coordinates in an
orthonormal frame. For the derivative, the whole wind differentiates
simply along the comoving direction; this prices the actual time
derivative, correcting by a spatial derivative as needed.
-/

open VJet

variable [FarApart]
variable {d : Dial} {S : Set ST} {P : ℝ}

abbrev padBall := {v : ST | ‖v‖ ≤ pad}

theorem lineExtensionBound_air (hd : d.OK) (s : Stable d S) (hP : 0 ≤ P)
    {b : ST → AsymptoticVector3} (hr : RegularOn b S) (hj : ∀ q ∈ S, JetBound padBall b q P) :
    LineExtensionBound (air d S) b P := by
  refine s.sheet.of_cjet ?_ hP hr hj
  intro q hq v h
  have hv : ‖v‖ < pad := by
    rw [Prod.norm_def, max_lt_iff]
    rcases h with ⟨e, t⟩ | ⟨e, y⟩
    · rw [e, norm_zero]
      exact ⟨((hd.norm_le t).trans_lt (hd.span_small (s.time hq))).trans (by tfast), by tfast⟩
    · rw [e, norm_zero]
      exact ⟨by tfast, cap_small.mp y⟩
  obtain ⟨c, hc, hcv⟩ := exists_dilator hv
  exact ⟨c, hc, (norm_smul ..).trans_le hcv.le⟩

namespace SkyProof

abbrev Reader := 𝓡 → Jet →ₗ[𝓡] AsymptoticVector3 → AsymptoticVector3

/-- A port evaluation at a moving frame, priced for static inputs. -/
structure Table (S : Set ST) (v : AsymptoticVector3) (E : Reader) : Prop where
  step : ‖gust • v‖ ≤ Return.fee 268
  slide (t s y j) : E s j (y - (s - t) • v) = E t j y
  reg (j) : RegularOn (fun q => E q.1 j q.2) S
  jet (j) : ‖j‖ ≤ 1 → ∀ q ∈ S, JetBound padBall (fun p => E p.1 j p.2) q (Return.fee 268)
  clean (j t y) : (t, y) ∈ S → Pot (E t j) y

def Reader.eval (E : Reader) (q : ST) : Jet →L[𝓡] AsymptoticVector3 :=
  ((LinearMap.proj q.2).comp (E q.1)).toContinuousLinearMap

namespace Table

variable {E : Reader} {v : AsymptoticVector3} {j : Line}
variable (H : Table S v E) (hd : d.OK) (s : Stable d S)
include H hd s

theorem loan (h : LineExtensionBound d.clock j P) :
    LineExtensionBound (air d S) (uncurry (fun t => E t (j t))) (Return.fee 268 * P) := by
  exact (h.from_clock s).moving E.eval
    (fun j hj => lineExtensionBound_air hd s (by tfast) (H.reg j) (H.jet j hj))

/-- Time-space derivative along a fixed port probe. -/
theorem along (h : LineExtensionBound d.clock j P) {t y} (hq : (t, y) ∈ S) :
    dirDerivWithin univ (1, -v) (uncurry (fun t => E t (j t))) (t, y) =
      E t (deriv j t) y := by
  have tr : HasDerivAt (fun r => (r, y - (r - t) • v)) (1, -v) t :=
    (hasDerivAt_id' t).prodMk (by
      simpa using ((((hasDerivAt_id' t).sub_const t).smul_const v).const_sub y))
  have comp := ((H.loan hd s h).diff s.sheet hq).hasFDerivAt.comp_hasDerivAt_of_eq t tr (by simp)
  rw [dirDerivWithin_univ]
  refine comp.unique (((E.eval (t, y)).hasFDerivAt.comp_hasDerivAt t
    (h.diff hd.clock.sheet (s.time hq)).hasDerivAt).congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun r => H.slide t r y (j r)

theorem climate (h : PathExtensionBound d.clock j P) :
    Climate d S (fun t => E t (j t)) (Return.fee 269 * P) := by
  have low : Return.fee 268 * P ≤ Return.fee 269 * P :=
    mul_le_mul_of_nonneg_right (by tfast) h.nonneg
  have w := H.loan hd s h.val
  refine ⟨w.mono low, ?_, fun _ _ => H.clean _ _ _⟩
  have space := w.dirDerivWithin_price s.sheet (v := (0, v)) (norm_nonneg (gust • v))
    (fun c hc _ _ => .inr ⟨by simp, by
      change ‖gust • c • v‖ < 1
      rwa [smul_comm, norm_smul]⟩)
  have bill : Return.fee 268 * P * ‖gust • v‖ ≤ Return.fee 269 * P := by
    refine (mul_le_mul_of_nonneg_left H.step w.nonneg).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by tfast) h.nonneg
  refine (((H.loan hd s h.dot).mono low).add_same (space.mono bill)).congr ?_
  rintro ⟨t, y⟩ hq
  change _ = E t (deriv j t) y + _
  rw [← H.along hd s h.val hq, ← dirDerivWithin_add_dir]
  simp [MovingDomain.dot]

end Table

variable [HarmCol]

section

omit [HarmCol] in
private theorem pad_probe (q : ST) :
    CJetOffset padBall (fun p => p) q portWidth :=
  ((CJetOffset.id_box q (A := pad) (by tfast)).mono (by tfast))

theorem regular : Table sky 0 (fun _ => regFieldLinear) where
  step := by rw [smul_zero, norm_zero]; tfast
  slide _ _ _ _ := by rw [smul_zero, sub_zero]
  reg j := reg_spread Rc (.const j) RegularOn.id.snd
  jet j hj q hq :=
    (jet_spread (r := Rc) (JetBound.const j)
      (((pad_probe q).snd.mono (by tfast)).cjet (hq.2.1.trans (by tfast)))).mono
      (hj.trans (by tfast))
  clean _ _ _ _ := pot_spread ..

omit [HarmCol] in
private theorem far_ne {q} (hq : q ∈ farSky) : q.2 ≠ Slot.center q.1 :=
  sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by tfast) hq.2))

theorem exterior : Table farSky boost singFieldRLinear where
  step := by rw [norm_smul, norm_boost, axial, vStar_eq]; tfast
  slide t s y j := by
    change singFieldR s j _ = singFieldR t j _
    rw [singFieldR, singFieldR, ← center_sub_center]
    rw [sub_sub, sub_add_cancel]
  reg j := reg_singFieldR (.const j) RegularOn.id.fst RegularOn.id.snd (fun _ => far_ne)
  jet j hj q hq :=
    (jet_singFieldR (JetBound.const j) (pad_probe q).snd (pad_probe q).fst hq.2).mono
      ((mul_le_of_le_one_right (norm_nonneg _) hj).trans (by tfast))
  clean _ _ _ h := pot_singFieldR (.inl (far_ne h))

end

end SkyProof

variable [HarmCol] {h j : Line}

omit [FarApart] in
private theorem early_zero (m : Mute j (phi startup))
    {t y} (hq : (t, y) ∈ earlySky) : singFieldR t (j t) y = 0 := by
  rw [m t hq.1 (earlySky_before hq).le, singFieldR_zero, Pi.zero_apply]

variable (hd : d.OK)
include hd

theorem regular_sky (hh : PathExtensionBound d.clock h P) :
    Climate d sky (fun t => regField (h t)) (Return.fee 299 * P) :=
  (SkyProof.regular.climate hd (sky_stable hd) hh).mono
    (mul_le_mul_of_nonneg_right (by tfast) hh.nonneg)

theorem weak_sky (hh : LineExtensionBound d.clock j P) (m : Mute j (phi startup)) :
    LineExtensionBound (air d sky) (uncurry (fun t => singFieldR t (j t))) (Return.fee 299 * P) := by
  have far := (SkyProof.exterior.loan hd (sky_splice hd).right hh).mono
    (mul_le_mul_of_nonneg_right (show Return.fee 268 ≤ Return.fee 299 by tfast) hh.nonneg)
  exact (sky_splice hd).loan
    (((LineExtensionBound.zero _).mono far.nonneg).congr (fun _ q => early_zero m q)) far

theorem exterior_sky (hh : PathExtensionBound d.clock j P) (m : Mute j startup) :
    Climate d sky (Ports.exterior j) (Return.fee 299 * P) := by
  have far : Climate d farSky (Ports.exterior j) (Return.fee 299 * P) :=
    (SkyProof.exterior.climate hd (sky_splice hd).right (hd.child_pathExtensionBound hh m)).mono (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by tfast) hh.nonneg)
  exact (sky_splice hd).climate
    ((Climate.zero far.wind.nonneg).congr (sky_splice hd).left (fun _ _ q => early_zero m.child q))
    far

/-- Absolute incident field price. Receives ports at their own
slot times; exterior reads after the change of clock (its cost
included here). -/
theorem incident_sky (hh : PathExtensionBound d.clock h P)
    (hj : PathExtensionBound d.clock j P) (m : Mute j startup) :
    Climate d sky (Ports.incident h j) (Return.fee 299 * P) :=
  (regular_sky hd hh).add (exterior_sky hd hj m) (sky_stable hd)

omit hd

omit [HarmCol] in
theorem Climate.region {f} (hc : Climate d sky f P) (hd : d.OK) :
    Fair d Repinning.region f P :=
  hc.fair (sky_stable hd) region_sky

theorem Fee.fair [Return.Baseline] {x : Pack} {R D : ℝ} (g : Fee d x R P D) (hd : d.OK) :
    Fair d region x.incident (Return.fee 299 * max P R) :=
  (incident_sky hd (g.effective hd) (g.bill.j.mono (le_max_left ..)) g.bill.mute).region hd

/-- Variant for the raw exterior field without derivative price.
Uses a loan and silence interval for the given port time series;
no further change of clock. -/
theorem weak_over (hd : d.OK) (hj : LineExtensionBound d.clock j P) (m : Mute j (phi startup)) :
    Over d region (uncurry (fun t => singFieldR t (j t))) (Return.fee 299 * P) :=
  over (sky_stable hd) (weak_sky hd hj m) region_sky

end

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
