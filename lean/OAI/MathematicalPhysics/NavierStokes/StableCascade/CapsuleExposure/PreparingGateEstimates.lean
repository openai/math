module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Quote
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Booth
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic

/-!
# Preparing the gate estimates; charging the weather

Paper IV §GM. We'll lift the operations (or components thereof) with `Quote` at a common
coarse price (parameter `counter`) but different fine prices
and fees depending on the gate. This file:

* key building blocks for isotropic safety and the fee norms;
* locality tools (including how to patch representatives for
  the late-erasure argument);
* weather charges.

Here *weather* is the environmental feed to the pinned
solvers. It includes velocity and, in Main, two viscosity
controls; in Minus we also include visibility among the weather
inputs. Paying for this input: `WeatherPoint` on actual
parameters, `WeatherDisk` to vary along a complex disk. Use the
model qualifications and fees to pay on **any**
representatives, eventually: `weatherDisk_ev`. This is also
the pattern for later charges on other inputs.

Our raw estimates are based at index i with `Floor i` (`bursar`
below for basic inequalities). We have such floors eventually by
`Funding`.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages
open ResponseSwitch (Phase)
open scoped FastCol Arrow.RawVS

section

open Cost Opera Budget

/-! ## Phase cases for raw-space norms -/

namespace RawVS

set_option synthInstance.maxSize 512

variable [Scale] [Params] [Width]

scoped instance (a i) : SeminormedAddCommGroup ((Weather a).raw i) := by
  cases a <;> infer_instance

scoped instance (a i) : NormedSpace ℝ ((Weather a).raw i) := by
  cases a <;> infer_instance

scoped instance (a) : ModelNorm (Weather a).X (Weather a).raw := by
  cases a <;> infer_instance

scoped instance (a i) : SeminormedAddCommGroup ((Cup a).raw i) := by
  cases a <;> infer_instance

scoped instance (a i) : NormedSpace ℝ ((Cup a).raw i) := by
  cases a <;> infer_instance

scoped instance (a) : ModelNorm (Cup a).X (Cup a).raw := by
  cases a <;> infer_instance

scoped instance (a i) : SeminormedAddCommGroup ((Tray a).raw i) := by
  cases a <;> infer_instance

scoped instance (a i) : NormedSpace ℝ ((Tray a).raw i) := by
  cases a <;> infer_instance

scoped instance (a) : ModelNorm (Tray a).X (Tray a).raw := by
  cases a <;> infer_instance

end RawVS

/-! ## Rates for `Quote` -/

section

variable [p : Params] [Separated p]

/-- Working inverse radius in Quote proofs. -/
abbrev counter := vp 929.3

/-- Emission exponent. -/
abbrev whisper := -Expo.visc - 70 * Expo.memOrd

/-- Packet or scalar direction fee. -/
abbrev PinFee {E : Type} [Norm E] := normFee (E := E) P⁻¹

lemma counter_pos : 0 < counter := by separate

lemma whisper_neg : whisper < 0 := by separate

lemma Quote.allowance [Scale] {A B : VS}
    [∀ i, SeminormedAddCommGroup (A.raw i)] [∀ i, NormedSpace ℝ (A.raw i)]
    [∀ i, SeminormedAddCommGroup (B.raw i)] [∀ i, NormedSpace ℝ (B.raw i)]
    [ModelNorm A.X A.raw] [ModelNorm B.X B.raw]
    {Ok f fee charge} (h : Quote A B Ok f fee counter charge) (le : charge < counter) :
    Allowance (Arrow.rising A B Ok f) :=
  let l := h.lined (a := vp 929.34) counter_pos.le le_rfl le (by separate)
  ⟨l.reg, l.bound⟩

namespace Rate

lemma cap : Real.exp (-counter) ≤ CascadeTransport.cap := by trop
lemma sign : Real.exp (-counter) ≤ Q := by trop
lemma proxy : Real.exp (-counter) ≤ u 6 := by trop
lemma wind : Real.exp (-counter) ≤ u 4 := by trop
lemma factor : Real.exp (-counter) ≤ e 4 := by trop

end Rate

variable [Scale]

/-! ## Paying isotropically

Basic fee norms are `Tariff`s at the `counter` rate, and
qualifications are `Safe` at that rate. We need these
claims on the elementary components (e.g. weather, proxy); to
combine components just use `.prod` for these lemmas. -/

lemma whisper_of {x} (h : ‖x‖ ≤ Real.exp whisper) : Whisper x :=
  ⟨h.trans (by trop), h⟩

lemma proxy_tariff : Tariff Fax ProxyFee counter := tariff_norm Fax Rate.proxy
lemma proxy_safe : Safe Fax Faint counter := safe_norm Fax Rate.proxy

lemma pin_tariff (A : VS) : Tariff A PinFee counter := tariff_norm A (by trop)

private lemma shadow (x : Bell.X) (hx : ‖x‖ ≤ Real.exp (-counter)) (t : Hyper ℝ) :
    ‖SmTime.trace x t‖ ≤ u 4 :=
  (MCad.norm_apply_le ..).trans (by rw [SmTime.norm_trace]; exact hx.trans Rate.wind)

lemma sky_tariff : Tariff Sky SkyFee counter := by
  constructor
  · exact fun h => nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h.viscosity) (Real.exp_pos _)
  · intro t v c hv hc
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [Prod.smul_fst, map_smul, MCad.smul_apply, norm_smul]
      exact fee_rescale (hv.velocity s hs) hc (Real.exp_pos _).le
    · rw [Prod.smul_snd, norm_smul]
      exact fee_rescale hv.viscosity hc (Real.exp_pos _).le
  · intro v hv
    constructor
    · intro s _
      rw [one_mul]; exact shadow _ (max_le_iff.mp hv).1 _
    · rw [one_mul]; exact (max_le_iff.mp hv).2.trans Rate.factor

lemma sky_safe : Safe Sky MutedSky counter := by
  intro x y h d
  constructor
  · intro t ht
    apply um_stay (h.velocity t ht)
    rw [← MCad.sub_apply, ← map_sub]
    exact shadow _ (max_le_iff.mp d).1 _
  · apply um_stay h.viscosity
    rw [sub_sub_sub_cancel_right]; exact (max_le_iff.mp d).2.trans Rate.factor

lemma fog_tariff : Tariff Fog FogFee counter := by
  have l := tariff_norm Bell Rate.wind
  have r := tariff_norm VS.r Rate.factor
  exact ⟨fun v => l.nonneg v.velocity,
    fun v hc => ⟨l.rescale v.velocity hc, r.rescale v.visibility hc⟩,
    fun h => ⟨l.small (max_le_iff.mp h).1, r.small (max_le_iff.mp h).2⟩⟩

lemma fog_safe : Safe Fog MutedFog counter :=
  fun _ _ h d => ⟨um_stay h.velocity ((max_le_iff.mp d).1.trans Rate.wind),
    um_stay h.visibility ((max_le_iff.mp d).2.trans Rate.factor)⟩

lemma weather_tariff (a) : Tariff (Weather a) (DoseFee a) counter := by
  cases a; exact fog_tariff; exact sky_tariff

lemma weather_safe (a) : Safe (Weather a) (Mute a) counter := by
  cases a; exact fog_safe; exact sky_safe

omit [Separated p] in
lemma zero_dose (a) {t : ℝ} (ht : 0 ≤ t) : DoseFee a t 0 := by
  cases a
  · constructor <;> simp <;> exact mul_nonneg ht (Real.exp_pos _).le
  · constructor
    · intro _ _
      simp; exact mul_nonneg ht (Real.exp_pos _).le
    · simp; exact mul_nonneg ht (Real.exp_pos _).le

variable [Width]

lemma color_safe (k s) : Safe (Qty k) (TrueColor k s) counter := by
  rintro x y ⟨h, c, d, le⟩ hy
  refine ⟨um_stay h (hy.trans (by trop)), c, um_stay d ?_, le⟩
  rw [sub_sub_sub_cancel_right]
  exact hy.trans (by trop)

lemma primed_safe (a s) : Safe (Cup a) (Primed a s) counter := by
  cases a
  · exact (color_safe ..).prod ((color_safe ..).prod (color_safe ..))
  · exact (color_safe ..).prod (color_safe ..)

lemma echo_safe (a) : Safe (EchoIn a) (echoOk a) counter := by
  refine (weather_safe a).prod (proxy_safe.prod (g := fun x => ∃ s, Primed a s x) (B := Cup a) ?_)
  rintro x y ⟨s, h⟩ d
  exact ⟨s, primed_safe a s h d⟩

section

variable [Gates]

lemma seat_safe (a d k s) : Safe (Batch d k) (Seat a k s) counter := by
  rintro x y ⟨cap, small, z, ok, gloss, le⟩ h
  refine ⟨um_stay cap (h.trans Rate.cap), um_stay small
    (h.trans (by trop)), z, ok, gloss, um_stay le ?_⟩
  rw [sub_sub_sub_cancel_right, ← map_sub]
  exact (Pkt.viewAll_le _ _).trans (h.trans (by trop))

end

open MemoryGeometry
variable [Rental] [Roster] [Fleet] [Grimoire]

attribute [local instance] gates

lemma arrival_safe (a) : Safe (Batch (landing a) (Crew.busy a)) (arrival a) counter := by
  cases a
  · exact safe_norm _ Rate.cap
  · exact fun _ _ h d => fruitful_iff.mpr (seat_safe _ _ _ _ (fruitful_iff.mp h) d)

end

/-! ## Locality

First, combinators to transport locality results
through variations by differentiation along rays. -/

variable [Scale] [Params]

omit [Params] in
lemma trace_beam {m L} {t} {x y : Dot (SmTime.ModelPath m L)}
    (h : SmTime.trace x.val t = SmTime.trace y.val t)
    (g : SmTime.trace x.vel t = SmTime.trace y.vel t) (c) :
    SmTime.trace (beam x c) t = SmTime.trace (beam y c) t := by
  simp only [beam, map_add, map_smul, MCad.add_apply, MCad.smul_apply, h, g]

lemma fixed_beam {a x y} (h : FixedDot a x y) (c) : Fixed a (beam x c) (beam y c) := by
  cases a
  · rw [show x = y from Prod.ext h.1 h.2]
  · exact ⟨fun t ht => trace_beam (x := x.l) (y := y.l)
      (h.1.velocity t ht) (h.2.velocity t ht) c,
      congrArg (beam · c) (show x.r.r = y.r.r from Prod.ext h.1.viscosity h.2.viscosity)⟩

lemma suffix_beam {a x y} (h : SuffixDot a x y) (c) :
    Suffix a (beam x c) (beam y c) :=
  fun _ ht => trace_beam (h.1 ht) (h.2 ht) c

lemma Stable.indelible {a B} {f : Weather a ×ₚ Fax ⇝ B} (s : Stable f)
    (h : ∀ x y, f.Ok x → f.Ok y → Fixed a x.1 y.1 → Suffix a x.2 y.2 → f.out x = f.out y) :
    Indelible a f :=
  fun _ _ _ _ i j w d => s.eq i j fun t ht gt => h _ _ ht gt (fixed_beam w t) (suffix_beam d t)

end

open Set Packet LocalizedVorticity.SDK MemoryGeometry Cabin
open scoped FastVector RawVS
open Studio (current)
open Grimoire (desk)

variable [Scale] [p : Params]

/-! ## Matching literal inputs for locality laws -/

section

open Concert

/-- Late ignition sub-window. -/
abbrev shade (a : Phase) := Ico (Forge.mid a) (Forge.stop a)

omit [Scale] p in
lemma sunset_eq (a) : sunset a = Ico (Hyper.std (Forge.mid a)) (Hyper.std (Forge.stop a)) := by
  cases a <;> simp only [sunset, Forge.mid, Forge.stop, Hyper.std_ofScientific]

lemma suffix_patch {a x y} {X : ∀ i, Fax.raw i} (hx : Represents X x) (h : Suffix a x y) :
    ∃ Y, Represents Y y ∧ ∀ i, EqOn (X i) (Y i) (shade a) :=
  SmTime.patch _ _ hx (by rw [← sunset_eq]; exact h)

lemma suffix_rapid {a x y} {X Y : ∀ i, Fax.raw i} {δ : RepresentativeSequence ℝ}
    (hx : Represents X x) (hy : Represents Y y) (d : Rapid δ)
    (h : Ev i, ∀ t ∈ shade a, ‖X i t - Y i t‖ ≤ δ i) : Suffix a x y := by
  intro t ht
  obtain ⟨t, rfl⟩ := exists_represents t
  apply ((SmTime.trace_represents_iff.mp hx t).eq_iff (SmTime.trace_represents_iff.mp hy t)).mpr
  apply d.mono
  rw [sunset_eq] at ht
  filter_upwards [h, SmTime.range_iff.mp ht] with i hi ht
  exact (hi _ ht).trans (le_abs_self _)

variable [Width] [Rental] [Roster] [Fleet]

abbrev window (i : ℕ) (a : Phase) (m : Movement) (x : (Weather a).raw i) :=
  Slate.clip (current i) a m (Booth.env i a x)

private lemma agree {i} {x y : Sky.raw i} {I}
    (hw : EqOn x.1 y.1 I)
    (hv : ∀ t ∈ I, if t < 0.145 then x.2.1 = y.2.1 else x.2.2 = y.2.2) :
    LocalizedVorticity.Env.Agrees I (Booth.env i .early x) (Booth.env i .early y) where
  w := by
    intro t ht
    simp only [Booth.env, Hangar.main, Hangar.draft, hw ht]
  ν := by
    intro t ht
    have h := hv t ht
    by_cases lt : t < 0.145
    · rw [ite_eq_left lt] at h
      simp only [Booth.env, Hangar.main, Hangar.factor, ite_eq_left lt, h]
    · rw [ite_eq_right lt] at h
      simp only [Booth.env, Hangar.main, Hangar.factor, ite_eq_right lt, h]

lemma fixed_patch {a x y X} (hx : Represents X x) (h : Fixed a x y) :
    ∃ Y, Represents Y y ∧ ∀ i, window i a .forge (X i) = window i a .forge (Y i) := by
  cases a
  · exact ⟨X, (show x = y from h) ▸ hx, fun _ => rfl⟩
  · obtain ⟨U, hu, uv⟩ := SmTime.patch 0.147 0.153 hx.fst
      (y := y.1) (by simp only [Hyper.std_ofScientific]; exact fun _ => h.velocity _)
    have hv := hx.snd.snd
    rw [h.viscosity] at hv
    refine ⟨_, hu.prod ((represents_reprSeq y.2.1).prod hv), fun i =>
      LocalizedVorticity.Caps.clip_local _ (agree (uv i) ?_)⟩
    intro t ht; rw [ite_eq_right]
    exact not_lt.mpr ((show (0.145 : ℝ) ≤ 0.147 by norm_num).trans ht.1)

lemma quiet_patch {x y : Sky.X} {X} (hx : Represents X x)
    (hv : x.2.1 = y.2.1)
    (hw : EqOn (SmTime.trace x.1) (SmTime.trace y.1) (Ico 0.130 0.144)) :
    ∃ Y, Represents Y y ∧ ∀ i, LocalizedVorticity.Env.Agrees (Ico 0.130 0.144)
      (window i .early .entry (X i)) (window i .early .entry (Y i)) := by
  obtain ⟨U, hu, uv⟩ := SmTime.patch 0.130 0.144 hx.fst (y := y.1)
    (by simpa only [Hyper.std_ofScientific])
  have h := hx.snd.fst
  rw [hv] at h
  refine ⟨_, hu.prod (h.prod (represents_reprSeq y.2.2)), fun i => ?_⟩
  have a := agree (y := (U i, (X i).2.1, reprSeq y.2.2 i)) (uv i)
    (by intro t ht; rw [ite_eq_left (ht.2.trans (by norm_num))])
  have sub : Ico 0.130 0.144 ⊆ Movement.slot .early .entry :=
    Ico_subset_Ico le_rfl (by norm_num [Movement.finish, Movement.start])
  exact (((LocalizedVorticity.Caps.agrees_clip ..).symm.mono sub).trans a).trans
    ((LocalizedVorticity.Caps.agrees_clip ..).mono sub)

end

/-! ## Pencils for chamber weather -/

variable [Width] [Rental] [Roster] [Fleet] [Grimoire]
variable {i : ℕ}

local notation "T" => current i
local notation "D" => desk i

namespace RawVS
attribute [scoped instance] Funding.sep
end RawVS
open scoped RawVS

lemma Floor.sep (f : Floor i) : Separated p := f.tuned.sep
lemma Floor.funded (f : Floor i) : Funded i := f.tuned.funds

open Trop in
/-- The `bank` tactic on a Floor. -/
scoped macro &"bursar" f:term:max xs:(tropArgs)? : tactic =>
  `(tactic| (
    have := Floor.sep $f
    have := Floor.funded $f
    bank $[$xs:tropArgs]?))

lemma Floor.length (f : Floor i) : 0 < (T).x.L := by bursar f

lemma Floor.V (f : Floor i) : 1 ≤ (T).x.V := by bursar f
lemma Floor.active (f : Floor i) (a) : 1 ≤ (T).active a := by
  cases a <;> bursar f
lemma Floor.Ei (f : Floor i) : 1 ≤ (T).x.Ei := by bursar f

open Booth Slate
variable {a : Phase}

def fieldLine (i : ℕ) : (a : Phase) → (Weather a).raw i →
    (Weather a).raw i → ℂ → LocalizedVorticity.Env
  | .late, x, v => Hangar.minusLine (Rental.caps .late i) x.1 v.1
  | .early, x, v => Hangar.mainLine (Rental.caps .early i) x v

abbrev dyeLine (i) (a) (x v : (Weather a).raw i) (z : ℂ) :=
  dye i a x + z * dye i a v

/-- Base inputs. Costs implicit in the seal (and profiles). -/
structure WeatherPoint (i : ℕ) (a) (x : (Weather a).raw i) : Prop where
  suit : Suit (current i) a (env i a x)
  dye : ‖Booth.dye i a x‖ ≤ 1

/-- Disk of such inputs. -/
structure WeatherDisk (i : ℕ) (a) (x v : (Weather a).raw i) : Prop where
  suit z : z ∈ disk → Suit (current i) a (fieldLine i a x v z)
  dye z : z ∈ disk → ‖dyeLine i a x v z‖ ≤ 1

/-- General reality/holomorphy tests. -/
structure WeatherTest (i : ℕ) (a : Phase) (m : Mode) (e : ℂ → LocalizedVorticity.Env) : Prop where
  suit z : z ∈ disk → Suit (current i) a (e z)
  test : TestEnv m univ e

section

variable {x v : (Weather a).raw i}

omit [Grimoire]

lemma fieldLine_real (x v : (Weather a).raw i) (r : ℝ) :
    fieldLine i a x v r = env i a (x + r • v) := by
  cases a
  · exact Hangar.minusLine_real ..
  · exact Hangar.mainLine_real ..

omit [Width] [Rental] [Roster] [Fleet] [Grimoire] in
lemma dyeLine_real (x v : (Weather a).raw i) (r : ℝ) :
    dyeLine i a x v r = dye i a (x + r • v) := by
  cases a
  · change ↑x.2 + (r : ℂ) * ↑v.2 = ((x.2 + r * v.2 : ℝ) : ℂ)
    push_cast; rfl
  · simp [dyeLine, dye]

lemma WeatherDisk.real (h : WeatherDisk i a x v) {r : ℝ} (hr : (r : ℂ) ∈ disk) :
    WeatherPoint i a (x + r • v) :=
  ⟨fieldLine_real x v r ▸ h.suit _ hr, dyeLine_real x v r ▸ h.dye _ hr⟩

lemma WeatherDisk.base (h : WeatherDisk i a x v) : WeatherPoint i a x := by
  simpa using h.real (r := 0) (by simp [disk])

lemma WeatherDisk.hol (h : WeatherDisk i a x v) :
    WeatherTest i a .hol (fieldLine i a x v) := by
  refine ⟨h.suit, ?_⟩
  cases a
  · exact Hangar.minus_hol ..
  · exact Hangar.main_hol ..

lemma realWeatherTest (h : Suit T a (env i a x)) :
    WeatherTest i a .real (fun _ => env i a x) := by
  refine ⟨fun _ _ => h, ?_⟩
  cases a
  · exact Hangar.minus_real ((T).caps .late) x.1
  · exact Hangar.main_real ((T).caps .early) x

lemma WeatherPoint.real (h : WeatherPoint i a x) :
    WeatherTest i a .real (fun _ => env i a x) := realWeatherTest h.suit

end

namespace WeatherTest

variable {m e} (h : WeatherTest i a m e)
include h

omit [Grimoire] in
lemma clip (b : Concert.Movement) {I} : TestEnv m I (fun z => Slate.clip T a b (e z)) :=
  (h.test.mono (subset_univ _)).clip _

lemma profile (f : Floor i) (j) :
    TestVF m (fun z => Slate.profile T D a (e z) j) := by
  cases a
  · exact f.license.door.polished.test_profile (h.clip .entry)
      (fun z hz => ((h.suit z hz).entry.mono (subset_univ _)).mild) j
  · exact f.license.arch.test_profile (h.clip .entry)
      (fun z hz => ((h.suit z hz).entry.mono (subset_univ _)).mild) j

lemma tip (f : Floor i) (j) : TestVF m (fun z => Slate.tip T D a (e z) j) :=
  (f.license.forge a).test_profile (h.clip .forge)
    (fun z hz => ((h.suit z hz).ignition.mono (subset_univ _)).mild) j

end WeatherTest

/-! ### Input budgets and representative-level charges -/

abbrev SkyBudget (i : ℕ) := Hangar.MainFee (Rental.caps .early i) Slate.fuse (Root.system i).Eo

private structure FogBudget (i : ℕ) (x : Fog.raw i) : Prop where
  main : Hangar.MinusFee (Rental.caps .late i) (Root.system i).Em x.1
  inlet : Hangar.MinusFee (Rental.caps .late i) (Root.system i).Ei x.1
  dye : ‖dye i .late x‖ ≤ 1 / 2

lemma SkyBudget.weatherDisk {x v} (hx : SkyBudget i 1 x) (hv : SkyBudget i 0 v)
    (f : Floor i) : WeatherDisk i .early x v where
  suit _ hz :=
    (Hangar.main_seal f.length f.V (f.active .early) hx hv hz).fits
  dye _ _ := by simp [dyeLine, Booth.dye]

private lemma FogBudget.weatherDisk {x v} (hx : FogBudget i x) (hv : FogBudget i v)
    (f : Floor i) : WeatherDisk i .late x v where
  suit _ hz :=
    ⟨Hangar.minus_seal f.length f.V (f.active .late) hx.main hv.main hz,
      Hangar.minus_seal f.length f.V f.Ei hx.inlet hv.inlet hz⟩
  dye z hz := by
    refine (norm_add_le ..).trans ?_
    rw [norm_mul]
    have hz' : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    exact (add_le_add hx.dye
      ((mul_le_of_le_one_left (norm_nonneg _) hz').trans hv.dye)).trans (by norm_num)

open Cost

variable [Funding]

private abbrev wFee := -Expo.visc - 3.999 * Expo.memOrd
private abbrev fFee := -3.999 * Expo.memOrd

private lemma wind_lt : u 4 < Real.exp wFee := by trop
private lemma factor_lt : e 4 < Real.exp fFee := by trop

private lemma fogBudget_ev {x : Fog.X} {X} (h : MutedFog x) (hx : Represents X x) :
    Ev i, FogBudget i (X i) := by
  filter_upwards [Funding.floor, hx.fst.eventually_lt (h.velocity.trans_lt wind_lt),
    hx.snd.eventually_lt (h.visibility.trans_lt factor_lt)] with i f a b
  exact ⟨a.le.trans (by bursar f), a.le.trans (by bursar f), by
    simp only [dye, Complex.norm_real]
    exact b.le.trans (by bursar f)⟩

private lemma skyBudget_aux {x : Sky.X} {X} (hx : Represents X x)
    {c : 𝓡} {C : ℝ} (r : Represents (fun _ => C) c)
    (hw : ∀ t ∈ Ico 0.130 0.153, ‖SmTime.trace x.1 t‖ ≤ u 4)
    (hv : ‖x.2 - (show (VS.r ×ₚ VS.r).X from (c, c))‖ ≤ e 4) :
    Ev i, SkyBudget i C (X i) := by
  filter_upwards [Funding.floor, SmTime.trace_bound 0.130 0.153 (k := wFee) hx.fst
    (by simpa only [Hyper.std_ofScientific] using fun t ht => (hw t ht).trans_lt wind_lt),
    (hx.snd.sub (r.prod r)).eventually_lt (hv.trans_lt factor_lt)] with i f a b
  constructor
  · exact fun t ht => (a t ht).le.trans (by bursar f)
  · intro t _
    unfold Hangar.factor
    have le : scalePower fFee i ≤ Hangar.fee (Root.system i).Eo := by bursar f
    split
    · exact (max_le_iff.mp b.le).1.trans le
    · exact (max_le_iff.mp b.le).2.trans le

lemma skyBudget_ev {x : Sky.X} {X} (h : MutedSky x) (hx : Represents X x) :
    Ev i, SkyBudget i 1 (X i) :=
  skyBudget_aux hx Represents.one h.velocity h.viscosity

lemma weatherDisk_ev {x v X V} (h : Mute a x) (hx : Represents X x)
    (d : DoseFee a 1 v) (hv : Represents V v) :
    Ev i, WeatherDisk i a (X i) (V i) := by
  cases a
  · have : MutedFog v := ⟨by simpa only [one_mul] using d.velocity,
        by simpa only [one_mul] using d.visibility⟩
    filter_upwards [fogBudget_ev h hx, fogBudget_ev this hv, Funding.floor] with _ w b f
    exact w.weatherDisk b f
  · filter_upwards [skyBudget_ev h hx, skyBudget_aux (c := 0) (C := 0) hv Represents.zero
      (by simpa only [one_mul] using d.velocity)
      (by rw [Prod.mk_zero_zero, sub_zero]; simpa only [one_mul] using d.viscosity),
      Funding.floor] with _ w b f
    exact w.weatherDisk b f

lemma weatherPoint_ev {x X} (h : Mute a x) (hx : Represents X x) :
    Ev i, WeatherPoint i a (X i) :=
  (weatherDisk_ev h hx (zero_dose a zero_le_one) Represents.zero).mono fun _ q => q.base

end StableCascade.CapsuleExposure

end

end OAI.MathematicalPhysics.NavierStokes
