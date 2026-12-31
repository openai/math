module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Schema
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Strings.TransportOnSealStrip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.View
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Rest
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Survey of the pose rule

As in Paper IV GJ. We meter the pose rule of `Schema`, in the model,
on deviations from a fixed score. This carries out the gauge calculation
and supplies nonlinear prices at once.

`survey` is the conclusion for arbitrary timestamps; it includes
all the clipping conventions for the formulas. The field gauges are
`current` and `wide`, the latter with the optional post-cut similarity
probe offset; `narrow` then incorporates also the free test-window
offset. Note that beacon uses one regular-history deviation k, not
these offsets; and the velocities (`TF'` etc.) used in calculating
the differential are signals with the full registration response.

We calculate on a slightly enlarged input ball at zero (`bench`). For
an operation on the modeled histories (input → some reading) we keep
track of:

* smoothness in the model, with price (jet controls on the input ball),
* value and differential at nominal (zero). To calculate the
  differential, keep a test vector `v` fixed throughout.

The calculation is at an arbitrary fixed timestamp; we only need the
full jet property there to pass Taylor estimates to the whole payload,
not higher regularity into spaces of histories.

First: rules of calculation, including how to meter reads of all
the input data themselves. For example the translation reads from
registration are bounded (small, including speed, because the input
ball is small in the *full history norm*).

Then: metering the whole pose rule.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration
open Analysis.AsymptoticField Set Mask StableCascade
open scoped Matrix Matrix.Norms.Elementwise FastCol

open scoped FastNormed FastRealJet Strings.FastTriple

variable [Scale] [pr : Params]

abbrev rangeLimit := (stepFee 548)⁻¹
abbrev bench : Set Input.X := {x | ‖x‖ ≤ rangeLimit}
abbrev allowance := stepFee 547.2

variable {Y Z : Type} {Y₀ Z₀ : ℕ → Type} [Model Y Y₀] [Model Z Z₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- Report price A, value y and differential d in direction v.
Keep also RegOn on the whole bench (NI of derivatives is a global
requirement). -/
structure Meter (v : Input.X) (A : ℝ) (f : Input.X → Y) (y d : Y) : Prop where
  reg : RegularOn f bench
  jet : ∀ x ∈ bench, JetBound bench f x A
  value : f 0 = y
  diff : HasRegularDerivAlongAt 0 v f d

theorem zero_mem_bench : (0 : Input.X) ∈ bench := by
  simp only [bench, mem_ofPred_eq, norm_zero]
  exact (inv_pos.mpr (Real.exp_pos _)).le

theorem open_bench : IsOpen bench := by
  convert IsUltrametricDist.isOpen_closedBall (x := (0 : Input.X))
    (show 0 < rangeLimit from inv_pos.mpr (Real.exp_pos _)).ne' using 1
  ext
  simp [bench]

/-! ## Meter algebra -/

namespace Meter

variable {v : Input.X} {A B : ℝ} {f : Input.X → Y} {y d : Y}

lemma mono (h : Meter v A f y d) (e : A ≤ B) : Meter v B f y d :=
  ⟨h.reg, fun x hx => (h.jet x hx).mono e, h.value, h.diff⟩

lemma reports (h : Meter v A f y d) {y' d'} (hy : y = y') (hd : d = d') :
    Meter v A f y' d' := hy ▸ hd ▸ h

lemma of_mem_eq (h : Meter v A f y d) {g} (e : EqOn g f bench) : Meter v A g y d := by
  have he (x) (hx : x ∈ bench) : g =ᶠ[nhds x] f :=
    Filter.eventuallyEq_of_mem (open_bench.mem_nhds hx) e
  have r := h.reg.congr e
  refine ⟨r, fun x hx => (h.jet x hx).congr (he x hx), (e zero_mem_bench).trans h.value,
    r.regAt (open_bench.mem_nhds zero_mem_bench), ?_⟩
  rw [← h.diff.eqn, dirDerivWithin_univ, dirDerivWithin_univ, (he _ zero_mem_bench).fderiv_eq]

lemma const (c : Y) (e : ‖c‖ ≤ A) : Meter v A (fun _ => c) c 0 :=
  ⟨RegularOn.const _, fun _ _ => (JetBound.const _).mono e, rfl, HasRegularDerivAlongAt.const _⟩

lemma zero : Meter v 1 (fun _ => (0 : Y)) 0 0 := const 0 (by simp)

lemma one : Meter v 1 (fun _ => (1 : 𝓡)) 1 0 := const 1 (by simp)

lemma pair (hf : Meter v A f y d) {g : Input.X → Z} {z e} (hg : Meter v A g z e) :
    Meter v A (fun x => (f x, g x)) (y, z) (d, e) :=
  ⟨hf.reg.prod hg.reg, fun x hx =>
    ((hf.jet x hx).prod (hg.jet x hx)).mono (max_le le_rfl le_rfl),
   Prod.ext hf.value hg.value, hf.diff.prod hg.diff⟩

lemma fst {g : Input.X → Y × Z} {z e} (h : Meter v A g z e) :
    Meter v A (fun x => (g x).1) z.1 e.1 :=
  ⟨h.reg.fst, fun x hx => (h.jet x hx).fst, congrArg _ h.value, h.diff.fst⟩

lemma snd {g : Input.X → Y × Z} {z e} (h : Meter v A g z e) :
    Meter v A (fun x => (g x).2) z.2 e.2 :=
  ⟨h.reg.snd, fun x hx => (h.jet x hx).snd, congrArg _ h.value, h.diff.snd⟩

/-- Cut, with calculation required only in the active window. -/
lemma masked {a b t : Tm} (hA : 0 ≤ A) (h : t ∈ Ico a b → Meter v A f y d) :
    Meter v A (fun x => cut a b t (f x)) (cut a b t y) (cut a b t d) := by
  unfold cut
  split_ifs
  · exact h ‹_›
  · exact const 0 (by simpa)

lemma patched {a b t : Tm} {off : Y}
    (ha : t ∈ Ico a b → Meter v A f y d) (hb : t ∉ Ico a b → off = y ∧ ‖off‖ ≤ A) :
    Meter v A (fun x => patch a b t (f x) off) y (cut a b t d) := by
  unfold cut patch
  split_ifs
  · exact ha ‹_›
  · obtain ⟨rfl, he⟩ := hb ‹_›
    exact const off he

lemma map (hf : Meter v A f y d) (L : Y →L[𝓡] Z) (hl : NearlyInternal L) {B}
    (h : ∀ z, ‖z‖ ≤ A → ‖L z‖ ≤ B) :
    Meter v B (fun x => L (f x)) (L y) (L d) := by
  have r : Regular L := fun _ => RegularUpToOn.linear L hl
  refine ⟨r.after hf.reg, fun x hx => (hf.jet x hx).clm_maps L r h, congrArg _ hf.value,
    (r.regAt Filter.univ_mem).comp hf.diff.reg, ?_⟩
  rw [hf.diff.reg.cdr.dirDerivWithin_clm, hf.diff.eqn]

section
variable [ModelVectorSpace Y Y₀] {g : Input.X → Y} {z e : Y}

lemma add (hf : Meter v A f y d) (hg : Meter v A g z e) :
    Meter v A (fun x => f x + g x) (y + z) (d + e) :=
  ⟨hf.reg.add hg.reg, fun x hx =>
    ((hf.jet x hx).add (hg.jet x hx)).mono (max_le le_rfl le_rfl),
   congrArg₂ _ hf.value hg.value, hf.diff.add hg.diff⟩

lemma sub (hf : Meter v A f y d) (hg : Meter v A g z e) :
    Meter v A (fun x => f x - g x) (y - z) (d - e) :=
  ⟨hf.reg.sub hg.reg, fun x hx =>
    ((hf.jet x hx).sub (hg.jet x hx)).mono (max_le le_rfl le_rfl),
   congrArg₂ _ hf.value hg.value, hf.diff.sub hg.diff⟩

variable {r : Input.X → 𝓡} {a b : 𝓡}

lemma smul (hr : Meter v B r a b) (hf : Meter v A f y d) :
    Meter v (B * A) (fun x => r x • f x) (a • y) (b • y + a • d) :=
  ⟨hr.reg.smul hf.reg, fun x hx => (hr.jet x hx).smul (hf.jet x hx),
   congrArg₂ _ hr.value hf.value,
   (hr.diff.smul hf.diff).of_eq (by rw [hr.value, hf.value])⟩

lemma times (hr : Meter v 1 r a b) (hf : Meter v A f y d) :
    Meter v A (fun x => r x • f x) (a • y) (b • y + a • d) :=
  (hr.smul hf).mono (one_mul _).le

end

section

variable {r : Input.X → 𝓡} {d : 𝓡}

lemma sq (hr : Meter v 1 r 1 d) : Meter v 1 (fun x => r x ^ 2) 1 (2 * d) := by
  simp only [pow_two]
  exact (hr.times hr).reports (by simp) (by simp [two_mul])

lemma length (hr : Meter v 1 r 0 d) : Meter v 1 (fun x => length (r x)) 1 d := by
  simp only [FrameRegistration.length, pow_two]
  exact ((one.add hr).add (hr.times hr)).reports (by simp) (by simp)

lemma reciprocal (hr : Meter v 1 r 1 d) (h : ∀ x ∈ bench, 1 / 2 ≤ r x) :
    Meter v 1 (fun x => (r x)⁻¹) 1 (-d) := by
  have ne (x) (hx : x ∈ bench) := ((by norm_num : (0 : 𝓡) < 1 / 2).trans_le (h x hx)).ne'
  refine ⟨hr.reg.inv ne, fun x hx => ?_, by simp [hr.value],
    (hr.diff.inv (ne _ zero_mem_bench)).of_eq (by simp [hr.value])⟩
  have he := norm_mono (by norm_num) (h x hx)
  exact ((hr.jet x hx).inv (ne _ hx) (by simpa using he)).mono (by simp)

lemma invLength (hr : Meter v 1 r 0 d) :
    Meter v 1 (fun x => (FrameRegistration.length (r x))⁻¹) 1 (-d) :=
  hr.length.reciprocal fun _ _ => le_trans (by norm_num) (length_ge _)

lemma viscosity (hr : Meter v 1 r 0 d) :
    Meter v 1 (fun x => viscosity (r x)) 1 (-2 * d) :=
  hr.invLength.sq.reports rfl (by rw [mul_neg, neg_mul])

lemma period (hr : Meter v A r 0 d) (h : A < 1) :
    Meter v 1 (fun x => period (r x)) 1 (-d) := by
  have he (x) (hx : x ∈ bench) : 1 / 2 ≤ 1 + r x := by
    by_contra! e
    have hb := norm_mono (by norm_num) (show 1 / 2 ≤ -r x by linarith)
    simp at hb
    exact not_le.mpr ((hr.jet x hx).norm.trans_lt h) hb
  apply (((one.add (hr.mono h.le)).reports (add_zero _) (zero_add _)).reciprocal he).of_mem_eq
  intro x hx
  simp only [FrameRegistration.period, max_eq_left (he x hx)]

end

lemma turn {r z : Input.X → AsymptoticVector3} {ω w}
    (hr : Meter v 1 r 0 ω) (hz : Meter v 1 z 0 w) :
    Meter v 1 (fun x => cay (r x) *ᵥ z x) 0 w :=
  ⟨(regular_cay.after hr.reg).mulVec hz.reg,
   fun x hx => ((cjet_cay (hr.jet x hx)).mulVec (hz.jet x hx)).mono (by simp),
   by simp [hz.value],
   ((cda_cay hr.diff).mulVec hz.diff).of_eq (by simp [hr.value, hz.value])⟩

lemma blend {p : Input.X → Sim 𝓡} {w : Input.X → AsymptoticVector3} {q z χ χ'}
    (hp : Meter v 1 p origin q) (hw : Meter v 1 w 0 z) (h : ‖χ‖ ≤ 1 ∧ ‖χ'‖ ≤ 1) :
    Meter v 1 (fun x => blend χ χ' (p x) (w x))
      (origin, 0) (χ • q, χ' • q + (0, 0, χ • z)) := by
  have O := const (v := v) (origin (K := 𝓡)) (show _ ≤ 1 by simp [origin])
  have s := const (v := v) χ h.1
  exact ((O.add (s.times (hp.sub O))).pair
    (((const χ' h.2).times (hp.sub O)).add (zero.pair (zero.pair (s.times hw))))).reports
      (by simp) (by simp)

variable [FarApart]

omit [Scale] in
lemma ample : 1 < allowance := by trop

lemma cheap (h : Meter v allowance⁻¹ f y d) : Meter v 1 f y d :=
  h.mono (inv_lt_one_of_one_lt₀ ample).le

lemma full (h : Meter v 1 f y d) : Meter v allowance f y d :=
  h.mono ample.le

lemma purchase [ModelVectorSpace Y Y₀] {r : Input.X → 𝓡} {b c}
    (hr : Meter v allowance⁻¹ r 0 b) (hc : ‖c‖ ≤ allowance) :
    Meter v 1 (fun x => r x • c) (0 : Y) (b • c) :=
  ((hr.smul (const c hc)).reports (by simp) (by simp)).mono
    (inv_mul_cancel₀ (one_pos.trans ample).ne').le

lemma reorient [HarmCol] [HarmColAlgebra] [HarmColShift] [HarmColRecovery] [HarmGauge]
    {p : Input.X → FrameAt 𝓡} {f : Input.X → FieldsAt} {ω l c u y dj}
    (hp : Meter v 1 p (0, 1, 0, 0) (ω, l, c, u)) (hf : Meter v allowance f y dj) :
    Meter v allowance (fun x => reorient Rc⁻¹ (p x) (f x)) y
      (dj + l • y - VJet.cgen (l, ω, Rc⁻¹ • c) y - VJet.cconstant (pr.K 1070) u) :=
  ⟨reg₂ _ (regular_reorient _) hp.reg hf.reg,
   fun x hx => jet_reorient ample.le (by trop) (hp.jet x hx) (hf.jet x hx),
   by rw [hp.value, hf.value, reorient_id],
   (diff_reorient hp.diff hf.diff hp.value _).of_eq (by rw [hf.value])⟩

end Meter

lemma Meter.atTime
    [∀ i, NormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]
    {v A} {f : Input.X → MCad Y} {d} (h : Meter v A f 0 d) (t : Tm) :
    Meter v A (fun x => f x t) 0 (d t) :=
  (h.map (MCad.eval t) (NearlyInternalOn.atCad NearlyInternalOn.id (NearlyInternalOn.const t))
    (fun z hz => (MCad.norm_apply_le z t).trans hz)).reports (map_zero _) rfl

/-! ## Reads -/

namespace Survey
open Beacon Registry Anchor

lemma input (v) : Meter v rangeLimit (fun x => x) 0 v :=
  ⟨RegularOn.id, fun _ hx => JetBound.id hx fun _ h => h, rfl, HasRegularDerivAlongAt.id⟩

variable [FarApart] (v : Input.X)

lemma limited : Meter v allowance⁻¹ (fun x => x) 0 v :=
  (input v).mono (by trop)

variable [Beacon] [Price]

lemma readBeat : Meter v allowance⁻¹ (fun x => beat x.1) 0 (beat v.1) :=
  ((input v).fst.map _ Price.ni (fun z hz => by trop [hz, Strings.beat_norm z])).reports
    (map_zero _) rfl

private lemma readTravel {U : Fields →L[𝓡] Trail} {W : Trail} (h : NearlyInternal U)
    (hu : ‖U‖ ≤ stepFee 547) (hw : ‖W‖ ≤ stepFee 547) :
    Meter v 1 (fun x => U x.1 - (beat x.1).sigma • W) 0
      (U v.1 - (beat v.1).sigma • W) := by
  have f := (input v).fst.map U h (B := 1) (fun z hz => by trop [hu, hz])
  have g := (readBeat v).snd.fst.fst.purchase (c := W) (by trop [hw])
  exact (f.sub g).reports (by simp) rfl

end Survey

namespace Survey
variable [FarApart] (v : Input.X) {t : Tm}
open MCad

lemma readLag (ht : t ∈ Age.life) :
    Meter v 1 (fun x => lag x.2.1 t) 0 (lag v.2.1 t) := by
  unfold lag
  split_ifs with h
  · have hl := (Age.good.up_lifespan t).mpr ⟨h, ht.2⟩
    let u := (Age.up t).col
    have lo : ‖u‖ ≤ 1 := (Age.slow_of_life hl).norm_col
    have ni : NearlyInternal (ii (X := 𝓡) 0 u) :=
      niOn_ii (.const _) (.const _) .id
    have e : Meter v 1 (fun x => ii 0 u x.2.1) _ _ :=
      (limited v).snd.fst.map (ii 0 u) ni
        (fun z hz => by trop [lo, opNorm_ii_le (X := 𝓡) 0 u, hz])
    simp only [div_eq_inv_mul]
    exact ((Meter.const (Nscl ^ 2)⁻¹ (by trop)).times e).reports (by simp) (by simp [u])
  · exact Meter.zero

end Survey

set_option synthInstance.maxSize 2000 in -- BundleAt (large product)
/-- Taking the clipped phase feeds doesn't change the price. -/
lemma Meter.pack {v : Input.X} {A} {f : Input.X → GearAt 𝓡 FieldsAt} {y d}
    (h : Meter v A f y d) (t : Tm) :
    Meter v A (fun x => bundle t (f x)) (bundle t y) (bundle t d) := by
  have a := (h.jet 0 zero_mem_bench).nonneg
  have k := h.fst.fst.fst
  have kd := k.pair h.fst.fst.snd.fst
  have charts := h.snd.snd
  exact h.pair
    (((masked a (fun _ => k)).pair (masked a (fun _ => k))).pair
      (((masked a (fun _ => kd)).pair
          ((masked a (fun _ => charts.fst)).pair h.fst.snd.snd.fst.snd.fst)).pair
        (masked a (fun _ => kd.pair charts.snd))))

end StableCascade.FrameRegistration

end

public section

namespace StableCascade.FrameRegistration
open Analysis.AsymptoticField Set Mask Beacon Registry Score StableCascade
open scoped Matrix Matrix.Norms.Elementwise FastCol
open scoped FastNormed FastRealJet Strings.FastTriple

namespace Survey

variable [Scale]

abbrev active : Set Tm := Ico 0.129 Age.last

lemma runs : active ⊆ stamp := Ico_subset_Ico_left (by norm_num)

noncomputable abbrev live (t : Tm) : 𝓡 := cut 0 Age.last t 1

private lemma live_one {t} (ht : t ∈ stamp) : live t = 1 := ite_eq_left (View.stamp_life ht)

private lemma live_norm (t) : ‖live t‖ ≤ 1 := by unfold live cut; split_ifs <;> simp

private noncomputable abbrev home (t : Tm) : Sim 𝓡 := (0, live t, 0)

private lemma home_eq {t} (ht : t ∈ stamp) : home t = origin := by simp [home, live_one ht, origin]

private lemma home_norm (t) : ‖home t‖ ≤ 1 := by simp [home, live_norm]

end Survey

variable [Scale] [pr : Params] [FarApart]

namespace Survey

variable (v : Input.X) {t : Tm}

omit [Scale] in
private lemma ample : 0 ≤ allowance := zero_le_one.trans Meter.ample.le

/-! ## Slot clock -/

variable [Score] [Beacon] [Registry]

section

omit [FarApart]

lemma age_eq (ht : t ∈ Age.life) (x) : (shoot x t).age = t.col := ite_eq_left ht

lemma lag_eq (ht : t ∈ Age.life) (x) : (shoot x t).lag = lag x.2.1 t := by
  by_cases h : 1 ≤ t <;> simp [shoot, lag, cut, ht.2, h]

lemma rush_eq (ht : t ∈ Age.life) (x) : (shoot x t).rush = rush x.2.1 t := by
  simp [shoot, rush, cut, ht.2]

end

lemma duration (ht : t ∈ Age.life) :
    Meter v 1 (fun x => (shoot x t).lag) 0 (lag v.2.1 t) := by
  simp only [lag_eq ht]
  exact readLag v ht

lemma speed (ht : t ∈ Age.life) :
    Meter v allowance⁻¹ (fun x => (shoot x t).rush) 0 (rush v.2.1 t) := by
  simp only [rush_eq ht, rush]
  split_ifs
  · exact (limited v).snd.fst.atTime _
  · exact Meter.const _ (by simp [ample])

variable [Price]

lemma scale (t) : Meter v 1 (fun x => (shoot x t).l) 1 (beat v.1).lam :=
  (readBeat v).fst.fst.cheap.length

lemma gain (t) : Meter v 1 (fun x => (shoot x t).gain) 0 (2 * (beat v.1).lam) :=
  ((scale v t).sq.sub Meter.one).reports (sub_self _) (sub_zero _)

lemma target (ht : t ∈ Age.life) :
    Meter v 1 (fun x => (shoot x t).q) 0 ((beat v.1).q t.col) := by
  simp only [Sample.q, age_eq ht]
  have ha := Meter.const (v := v) t.col (Age.slow_of_life ht).norm_col
  exact (((gain v t).times ha).add (readBeat v).fst.snd.cheap).reports (by simp)
    (by simp [Θ.q, Θ.beta])

lemma warp (ht : t ∈ Age.life) :
    Meter v 1 (fun x => (shoot x t).warp) 0 (Ramp.clock (beat v.1) t.col + lag v.2.1 t) := by
  simp only [Sample.warp, Sample.step, age_eq ht]
  have hs : ‖Ramp.switch t.col‖ ≤ 1 :=
    (Ramp.cheap _ (Ramp.width (by norm_num)) _).1
  exact (((Meter.const _ hs).times (target v ht)).add
    ((scale v t).sq.times (duration v ht))).reports (by simp) (by simp [Ramp.clock])

lemma excess (ht : t ∈ Age.life) :
    Meter v 1 (fun x => (shoot x t).excess) 0 (Ramp.rate (beat v.1) t.col + rush v.2.1 t) := by
  simp only [Sample.excess, Sample.step, Sample.step', age_eq ht]
  have hs := Ramp.cheap 0.126 (w := 0.002) (Ramp.width (by norm_num)) t.col
  have h := ((Meter.const _ hs.1).times (gain v t)).add
    ((Meter.const _ hs.2).times (target v ht))
  exact (h.add ((scale v t).sq.times (speed v ht).cheap)).reports
    (by simp) (by simp [Ramp.rate_eq, Ramp.switch])

section
variable [Valid]

lemma regular (ht : t ∈ Age.life) :
    Meter v allowance (fun x => (shoot x t).regular) (H t)
      (v.1 t + (Ramp.clock (beat v.1) t.col + lag v.2.1 t) • H' t) := by
  have h : ‖H t‖ ≤ allowance := by trop [Valid.H_norm, MCad.norm_apply_le H t]
  have h' : ‖H' t‖ ≤ allowance := by trop [Valid.H'_norm, MCad.norm_apply_le H' t]
  exact (((Meter.const _ h).add ((limited v).fst.atTime t).cheap.full).add
    ((warp v ht).times (Meter.const _ h'))).reports (by simp) (by simp)

lemma slotting (t) :
    Meter v allowance (fun x => (shoot x t).slotting)
      (cut 0 Age.last t (H t), 0, 0)
      (Tangent.slotting v.1 v.2.1 t) :=
  (Meter.masked ample fun (ht : t ∈ Age.life) =>
    (regular v ht).pair ((excess v ht).full.pair (warp v ht).full)).reports
      (by unfold cut; split_ifs <;> rfl) rfl
end

/-! ## Frames -/

lemma spin (t) : Meter v 1 (fun x => (shoot x t).spin) 0 (beat v.1).spin :=
  (readBeat v).snd.fst.snd.cheap

omit [Price] in
lemma afterCut (t) :
    Meter v allowance⁻¹ (fun x => (shoot x t).after) 0
      (if Tests.cut ≤ t then v.2.2.2.1 else 0) := by
  change Meter v allowance⁻¹ (fun x => if Tests.cut ≤ t then x.2.2.2.1 else 0) 0 _
  split_ifs
  · exact (limited v).snd.snd.snd.fst
  · exact Meter.const _ (by simp [ample])

lemma similarity (t) :
    Meter v allowance⁻¹ (fun x => (shoot x t).similarity) 0
      (Tangent.slope v.1 v.2.2.2.1 t) :=
  ((readBeat v).snd.fst.fst.add (afterCut v t)).reports (add_zero _) rfl

omit [Price] in
lemma period (ht : t ∈ Age.life) :
    Meter v 1 (fun x => FrameRegistration.period (shoot x t).rush) 1 (-rush v.2.1 t) :=
  (speed v ht).period (inv_lt_one_of_one_lt₀ Meter.ample)

omit [Score] [Beacon] [Registry] [Price] in
private lemma drift_price : ‖-Slot.boost‖ ≤ allowance := by trop [Rest.boost_cost]

omit [Price] in
lemma center (ht : t ∈ Age.life) :
    Meter v allowance (fun x => (shoot x t).Cpos)
      (Slot.center t.col) (Tangent.center v.2.1 t) := by
  simp only [Sample.Cpos, age_eq ht]
  have h := ((Meter.const _ (Age.slow_of_life ht).norm_col).sub Meter.one).add (duration v ht)
  exact (h.times (Meter.const _ drift_price)).reports
    (by rw [add_zero, smul_neg, ← neg_smul, neg_sub]; rfl) (by simp [Tangent.center])

variable [Anchor] [Law]

lemma z (ht : t ∈ stamp) :
    Meter v 1 (fun x => (shoot x t).z) 0 (Tangent.slope v.1 v.2.2.2.1 t • Z t) := by
  have he (x) : (shoot x t).Z = Z t := ite_eq_left ht
  simp only [Sample.z, he]
  exact (similarity v t).purchase (by trop [Law.Z_norm, MCad.norm_apply_le Z t])

lemma z' (ht : t ∈ stamp) :
    Meter v 1 (fun x => (shoot x t).z') 0 (Tangent.slope v.1 v.2.2.2.1 t • Z' t) := by
  have he (x) : (shoot x t).Z' = Z' t := ite_eq_left ht
  simp only [Sample.z', he]
  exact (similarity v t).purchase (by trop [Law.Z'_norm, MCad.norm_apply_le Z' t])

lemma intrinsic (ht : t ∈ stamp) :
    Meter v 1 (fun x => (shoot x t).M) (1, 0, 0)
      (let s := Tangent.slope v.1 v.2.2.2.1 t; (s, s • Z t, s • Z' t)) :=
  (similarity v t).cheap.length.pair
    ((z v ht).pair (((period v (View.stamp_life ht)).times (z' v ht)).reports
      (by simp) (by simp)))

lemma position (ht : t ∈ stamp) :
    Meter v 1 (fun x => (shoot x t).TF) 0 (TF v.1 t) := by
  have he (x) : (shoot x t).TF = TF x.1 t := ite_eq_left ht
  simp only [he]
  exact (readTravel v Law.ni_T Law.T_norm Law.Z_norm).atTime t

lemma velocity (ht : t ∈ stamp) :
    Meter v 1 (fun x => (shoot x t).TF') 0 (TF' v.1 t) := by
  have he (x) : (shoot x t).TF' = TF' x.1 t := ite_eq_left ht
  simp only [he]
  exact (readTravel v Law.ni_T' Law.T'_norm Law.Z'_norm).atTime t

lemma pose (ht : t ∈ stamp) :
    Meter v 1 (fun x => (shoot x t).F) (0, 1, 0, 0)
      ((beat v.1).spin, (beat v.1).lam, TF v.1 t, TF' v.1 t) := by
  have hp := (readBeat v).fst.fst.cheap.invLength.sq.times (period v (View.stamp_life ht))
  exact (spin v t).pair ((scale v t).pair ((position v ht).pair
    ((hp.times (velocity v ht)).reports (by simp) (by simp))))

lemma chart (ht : t ∈ stamp) :
    Meter v 1 (fun x => (shoot x t).P) origin (Tangent.chart v.1 v.2.2.2.1 t) := by
  have h := scale v t
  have hl := h.times (intrinsic v ht).fst
  have hp := (position v ht).add (h.times ((spin v t).turn (z v ht)))
  refine (spin v t).pair (Meter.pair (hl.reports (by simp) ?_) (hp.reports (by simp) ?_))
  · simp [Tangent.slope, Θ.ell, add_assoc]
  · simp [TF, Tangent.slope, add_smul, ← add_assoc]

/-- Includes the two blended travel segments and clipping cut. -/
private lemma travel (t) :
    Meter v 1 (fun x => (shoot x t).travel) ((home t, 0), (home t, 0), home t)
      (Tangent.travel v.1 v.2.2.2.1 t) := by
  have hoff : ‖(home t, (0 : Sim 𝓡))‖ ≤ 1 := by simp [live_norm]
  refine Meter.pair (Meter.patched ?_ (fun _ => ⟨rfl, hoff⟩))
    (Meter.pair (Meter.patched ?_ (fun _ => ⟨rfl, hoff⟩))
      (Meter.patched ?_ (fun _ => ⟨rfl, home_norm t⟩)))
  · intro hr
    have ht := runs ⟨hr.1, hr.2.trans ((by norm_num : (0.13 : Tm) < 1).trans Age.good.one_lt_last)⟩
    rw [home_eq ht]
    simp only [Sample.landing, age_eq (View.stamp_life ht)]
    have hp := chart v ht
    have off : ¬ Tests.cut ≤ t := not_le.mpr (hr.2.trans (by norm_num [Tests.cut]))
    simp only [Tangent.chart, ite_eq_right off, add_zero, zero_smul] at hp
    refine hp.blend ?_ (Ramp.cheap _ (Ramp.width (by norm_num)) _)
    exact ((velocity v ht).add
      ((scale v t).times ((spin v t).turn (z' v ht)))).reports (by simp)
        (by simp [TF', Tangent.slope, off])
  · intro hr
    have ht := runs ⟨le_trans (by norm_num) hr.1, hr.2.trans Age.good.one_lt_last⟩
    rw [home_eq ht]
    simp only [Sample.side, age_eq (View.stamp_life ht)]

    exact ((spin v t).pair ((scale v t).pair (position v ht))).blend (velocity v ht)
      (Ramp.cheap _ (Ramp.width (by norm_num)) _)
  · intro hr
    rw [home_eq (runs hr)]
    exact chart v (runs hr)

end Survey

namespace Registry
open VJet

variable [Beacon] [Score] [Registry] [Anchor] [Law]
omit [FarApart]

/-- Similarity summand with its boost. -/
lemma specimen_part {t} (ht : t ∈ stamp) (s : 𝓡) :
    s • specimen t =
      cgen (s, 0, Rc⁻¹ • (s • Z t)) (H t) + cconstant (pr.K 1070) (s • Z' t) := by
  have e : (s, 0, Rc⁻¹ • (s • Z t)) = s • (1, (0 : AsymptoticVector3), Rc⁻¹ • Z t) := by
    simp [smul_comm s Rc⁻¹]
  simp only [Law.specimen_spec _ ht, e, map_smul, smul_apply, smul_add]

/-- Registered response with the similarity summand added back in.
Thus the gauge removal remaining in h corresponds to the F frame. -/
lemma h_spec {t} (ht : t ∈ stamp) (k : Fields) :
    let θ := beat k
    h k t = k t + θ.q t.col • H' t + (2 * θ.lam) • H t -
      cgen (θ.lam, θ.spin, Rc⁻¹ • TF k t) (H t) - cconstant (pr.K 1070) (TF' k t) := by
  intro θ
  have e : (θ.lam, θ.spin, Rc⁻¹ • TF k t) =
      (θ.ell, θ.spin, Rc⁻¹ • T k t) - (θ.sigma, 0, Rc⁻¹ • (θ.sigma • Z t)) := by
    simp [Θ.ell, TF, smul_sub, θ]
  simp only [e, map_sub, sub_apply, TF', MCad.sub_apply,
    h, MCad.add_apply, MCad.smul_apply, specimen_part ht, Law.y_spec _ _ ht]
  abel

end Registry

namespace Survey

/-! ## Velocity gauges -/

variable [Score] [Beacon] [Registry] [Anchor]
variable [Valid] [Price] [Law]
variable [HarmCol] [HarmColAlgebra] [HarmColShift] [HarmGauge] [HarmColRecovery]
variable (v : Input.X) {t : Tm}

lemma current (ht : t ∈ active) :
    Meter v allowance (fun x => (shoot x t).current) (H t)
      (Tangent.current v.1 v.2.1 t) := by
  have hs := runs ht
  refine ((scale v t).times ((pose v hs).reorient (regular v (View.stamp_life hs)))).reports
    (one_smul _ _) ?_
  have late : 0.128 ≤ t.col :=
    (Hyper.projectsTo_ofScientific ..).le (View.moderate hs).represents
      (le_trans (by norm_num) ht.1)
  simp only [one_smul, (Ramp.full (beat v.1) late).1, Tangent.current, h_spec hs, two_mul, add_smul]
  abel

/-- In the second frame, even with offset entering, similarity
  contributes exactly the corresponding multiple of the specimen.
  The offset part is added back on a window. -/
lemma wide (ht : t ∈ active) :
    Meter v allowance (fun x => (shoot x t).wide) (H t)
      (Tangent.wide v.1 v.2.1 v.2.2.2.1 t) := by
  have hs := runs ht
  have q := (Meter.zero.pair (intrinsic v hs)).reorient (current v ht)
  have hφ : ‖Tests.φ t‖ ≤ 1 := (MCad.norm_apply_le _ _).trans Tests.norm_φ_le
  have hx : ‖specimen t‖ ≤ allowance := by trop [Law.specimen_norm, MCad.norm_apply_le specimen t]
  have e := ((Meter.const _ hφ).times (afterCut v t).cheap).times (Meter.const _ hx)
  refine (((similarity v t).cheap.invLength.times q).add e).reports (by simp) ?_
  rw [one_smul, sub_sub, ← specimen_part hs]
  simp only [zero_mul, smul_zero, zero_add, add_zero, Tangent.current, h, MCad.add_apply,
    MCad.smul_apply, Tangent.slope, Tangent.wide, neg_smul, add_smul, smul_eq_mul, sub_mul, one_mul,
    sub_smul]
  abel

lemma narrow (ht : t ∈ active) :
    Meter v allowance (fun x => (shoot x t).narrow) (resize (H t))
      (resize (Tangent.wide v.1 v.2.1 v.2.2.2.1 t) +
        cut Tests.left Tests.right t (v.2.2.2.2 t)) := by
  have w := (wide v ht).map resize (NearlyInternalOn.id.clm resize)
    (fun z hz => (norm_resize_apply_le z).trans hz)
  exact (w.add (Meter.masked ample (fun _ =>
    ((limited v).snd.snd.snd.snd.atTime t).cheap.full))).reports
      (by erw [cut_zero, add_zero]) rfl

/-! ## All the meters -/

private lemma note (t) :
    Meter v allowance (fun x => (shoot x t).note)
      (Rest.nominal H J t).2.1 (Tangent.note v.1 v.2.1 v.2.2.2.1 t) := by
  have eo (x) : (shoot x t).one = live t := rfl
  simp only [Sample.note, eo, Tangent.note, Rest.nominal, Mask.neutral]
  refine Meter.pair (Meter.patched ?_ ?_) (Meter.pair (Meter.patched ?_ ?_) (Meter.masked ample ?_))

  · intro ht
    have e : cut 0.129 Age.last t (H t) = H t := ite_eq_left ht
    rw [e, show cut 0 Age.last t (1 : 𝓡) = 1 from live_one (runs ht)]
    exact (current v ht).pair (pose v (runs ht)).full
  · intro ht
    have e : cut 0.129 Age.last t (H t) = 0 := ite_eq_right ht
    rw [e]
    exact ⟨rfl, le_trans (by simp [live_norm]) Meter.ample.le⟩
  · intro ht
    rw [show cut 0 Age.last t (1 : 𝓡) = 1 from live_one (runs ht)]
    exact (intrinsic v (runs ht)).full
  · exact fun _ => ⟨rfl, le_trans (by simp [live_norm]) Meter.ample.le⟩
  · exact fun ht => (center v ⟨zero_le_one.trans ht.1, ht.2⟩).pair (Meter.const _ drift_price)

private lemma main (t) :
    Meter v allowance (fun x => (shoot x t).feed (foreign x t))
      (Rest.nominal H J t).1.2
      (Tangent.main v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 t) := by
  have s := (readBeat v).snd.fst.fst.cheap
  have p := (s.add (limited v).snd.snd.snd.fst.cheap).reports (add_zero _) rfl
  simp only [Sample.feed, Rest.nominal, Mask.neutral, Tangent.main, feed]
  refine (Meter.pair ((Meter.masked ample ?_).pair (Meter.masked ample ?_))
    (((Meter.masked ample ?_).pair (s.viscosity.full.pair p.viscosity.full)).pair
      ((Meter.masked ample ?_).pair ((Meter.masked ample ?_).pair p.length.full))))
  · exact fun ht => narrow v (Ico_subset_Ico_left (by norm_num) ht)
  · exact fun ht => wide v (Ico_subset_Ico_left
      ((show (0.129 : Tm) ≤ Tests.left by norm_num [Tests.left]).trans Tests.left_lt_right.le) ht)
  · intro ht
    have h := speed v ⟨zero_le_one.trans ht.1, ht.2⟩
    rw [rush, ite_eq_left ht.1] at h
    exact h.cheap.full
  · intro ht
    have hs := runs (Ico_subset_Ico_left (by norm_num) ht)
    have hz := z v hs
    rw [Tangent.slope, ite_eq_left (le_trans (by norm_num [Tests.cut]) ht.1)] at hz
    exact ((center v (View.stamp_life hs)).sub hz.full).reports (sub_zero _) rfl

  · intro ht
    have h : ‖J (Age.up t)‖ ≤ allowance := by trop [Valid.J_norm, MCad.norm_apply_le J (Age.up t)]
    have e (x) : foreign x t = J (Age.up t) + x.2.2.1 (Age.up t) := ite_eq_left ht
    simp only [e]
    exact ((Meter.const _ h).add ((limited v).snd.snd.fst.atTime _).cheap.full).reports
      (add_zero _) (zero_add _)

set_option synthInstance.maxSize 2000 in -- BundleAt (large product)
theorem survey (t : Tm) :
    Meter v allowance (fun x => display x t)
      (bundle t (Rest.nominal H J t)) (bundle t (Tangent.gear v t)) :=
  (((slotting v t).pair (main v t)).pair
    ((note v t).pair (travel v t).full)).pack t

end Survey
end StableCascade.FrameRegistration

end

end OAI.MathematicalPhysics.NavierStokes
