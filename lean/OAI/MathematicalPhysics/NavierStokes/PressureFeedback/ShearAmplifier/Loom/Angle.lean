module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Commission
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Placard
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Seat
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Pattern
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Ribbon
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Pitch


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier.Loom

open Analysis.AsymptoticField Set
open scoped FastCol
open KernelSynthesis LocalProgram PressureLaw Sharp Cadence
open Apt (slot_strict slot_tick slot_low of_slot)
open BufferedCylinder (Day Hall)

@[expose] public section

section

/-!
## Charging aperture masks

Uniform jet budget on the whole position space with label
directions specified, angular steps of unit size allowed
(and no limit on the final angular steps, of which there is
here no dependence). Together with full periodicity.
-/

variable [Scale]

open NonlinearStack (Banner)
open Filter Topology

/-- Angular directions. -/
def toes : Set Sharp.Ang := {v | ∀ i, i < 17 → ‖v i‖ ≤ 1}

/-- Periodic, through-width price. -/
structure Cloth (D : Set AsymptoticVector3) (f : Stop → 𝓡) (c : ℝ) : Prop where
  tab : Tab (Box.jet univ (D ×ˢ toes)) f c
  loop (i x) : f (x + Banner.e i) = f x

variable {D : Set AsymptoticVector3} {f g : Stop → 𝓡} {c d : ℝ}

namespace Cloth

lemma norm (hf : Cloth D f c) (x) : ‖f x‖ ≤ c := hf.tab.jet_norm trivial

lemma one : Cloth D (fun _ => 1) 1 :=
  ⟨(Tab.const 1).mono norm_one.le, fun _ _ => rfl⟩

lemma mul (hf : Cloth D f c) (hg : Cloth D g d) :
    Cloth D (fun x => f x * g x) (c * d) :=
  ⟨hf.tab.mul hg.tab, fun i x => by rw [hf.loop, hg.loop]⟩

lemma mul_one (hf : Cloth D f c) (hg : Cloth D g 1) :
    Cloth D (fun x => f x * g x) c := by
  simpa only [_root_.mul_one] using hf.mul hg

lemma one_mul (hf : Cloth D f 1) (hg : Cloth D g c) :
    Cloth D (fun x => f x * g x) c := by
  simpa only [_root_.one_mul] using hf.mul hg

lemma neg (hf : Cloth D f c) : Cloth D (fun x => -f x) c :=
  ⟨hf.tab.neg, fun i x => by rw [hf.loop]⟩

lemma product {ι : Type} {s : Finset ι} {f : ι → Stop → 𝓡}
    (hf : ∀ i, Cloth D (f i) 1) :
    Cloth D (fun x => ∏ i ∈ s, f i x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    exact (hf i).mul_one ih

lemma shading (hf : Cloth D f 1) (a) :
    Cloth D (fun x => shade a (f x)) 1 :=
  ⟨tab_shade hf.tab a, fun i x => by rw [hf.loop]⟩

lemma label {f : AsymptoticVector3 → 𝓡} (hf : Tab (Box.jet univ D) f c) :
    Cloth D (fun x => f x.1) c :=
  ⟨hf.jet_comp_linear (P := D ×ˢ toes) (.fst 𝓡 _ _) (mapsTo_univ ..) (fun _ h => h.1),
    fun i x => by simp [Banner.e]⟩

lemma phase {f : 𝓡 → 𝓡}
    (hf : Tab (Box.jet univ {v | ‖v‖ ≤ 1}) f c)
    (hp : Function.Periodic f 1) {i : Fin 19} (hi : i < 17) :
    Cloth D (fun x => f (x.2 i)) c := by
  refine ⟨hf.jet_comp_linear (P := D ×ˢ toes) ((ContinuousLinearMap.proj i).comp (.snd 𝓡 _ _))
    (mapsTo_univ ..) (fun _ h => h.2 i hi), fun j x => ?_⟩
  change f (x.2 i + (Pi.single j 1 : Sharp.Ang) i) = _
  by_cases h : i = j
  · rw [h, Pi.single_eq_same, hp]
  rw [Pi.single_eq_of_ne h, add_zero]

end Cloth

variable [Params] {x y : Stop}

lemma close_nearby (h : Close x y) : Nearby x.1 y.1 := ⟨h.1, h.2.1⟩

private lemma region : DiscRegion 𝓡 univ (loomWidth ×ˢ toes) := by
  have ht : toes ∈ 𝓝 0 := by
    refine mem_of_superset (Metric.closedBall_mem_nhds _ zero_lt_one) ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact fun i _ => (norm_le_pi_norm v i).trans hv
  exact ⟨prod_mem_nhds steps_nhds ht, by simp⟩

variable [HarmonicTransfer.FarApart]

lemma Cloth.thin (hf : Cloth loomWidth f c) : Cloth threadWidth f c :=
  ⟨hf.tab.restrict (.jet Subset.rfl (fun _ h => ⟨thread_loom h.1, h.2⟩)), hf.loop⟩

lemma Cloth.diff (hf : Cloth loomWidth f c) (h : Close x y) :
    ‖f y - f x‖ ≤ ‖tick‖ * c := by
  refine hf.tab.jet_diff region trivial y tick tick_ne tick_lt ⟨(close_nearby h).slow, ?_⟩
  intro i hi
  change ‖tick⁻¹ • (y.2 i - x.2 i)‖ ≤ 1
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (h.2.2 i hi) (norm_nonneg _)).trans (by tfast)

lemma Cloth.diff_lt (hf : Cloth loomWidth f 1) (h : Close x y) :
    ‖f y - f x‖ < 1 :=
  (hf.diff h).trans_lt ((_root_.mul_one _).trans_lt tick_lt)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act]
  [Encore] [Material.Farm] [LaunchLabels.Address]
variable [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
variable [GridOK] [FinalInsertion.Location]

lemma Cloth.slow (hf : Cloth loomWidth f c) (h : ‖tick‖ * c ≤ d / cap 759) :
    Apt.Slow f d :=
  fun _ _ _ xy => (hf.diff (lease_close xy)).trans h

private lemma flag_thread : (FinalInsertion.flag false).dirs ⊆ threadWidth ×ˢ toes := by
  intro v hv
  have h := dirs_close (x := 0) (y := v) (by rwa [sub_zero])
  have hn := (close_nearby h).norm
  simp only [Prod.fst_zero, sub_zero] at hn
  unfold Close at h
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, sub_zero] at h
  exact ⟨⟨hn.trans (by tfast), h.2.1.trans (by tfast)⟩,
    fun i hi => (h.2.2 i hi).trans (by tfast)⟩

lemma Cloth.nice (hf : Cloth threadWidth f c) : (FinalInsertion.flag false).Nice f :=
  ⟨hf.tab.reg.mono (subset_univ _), fun i x _ => hf.loop i x,
    c, fun _ _ => (hf.tab.jet_cjet trivial).mono_set flag_thread⟩

end

/-!
## Angular sheet

Slot masks before applying thresholds. Each has the common
label beam times a product of earlier plate selectors for the
slots which hold (i.e., all except brushes). At a brush include
its soft label mask. Also use a common clearance for writing.
-/

namespace Angle

open ApertureScript Weave

/-- Angle coordinate at a pre-final slot. -/
abbrev dial (j : Fin 14) := Apt.tick j.castSucc

lemma dial_small (j) : dial j < 17 := by
  simp [dial, Apt.tick, Fin.lt_def]
  omega

def prior (i : I) : Finset Part := {p | p.place < i ∧ p.holds}

lemma prior_member {i p} : p ∈ prior i ↔ p.place < i ∧ p.holds := by
  simp [prior]

def brush (j : Fin 4) : I := (Part.brush j).place

def softSet (i : I) : Finset (Fin 4) := {j | i = brush j}

def Dry (i : I) : Prop := softSet i = ∅

lemma dry {p : Part} (h : p.holds) : Dry p.place := by
  refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
  have e := Part.index_bij.1 (Fin.castSucc_inj.mp (Finset.mem_filter.mp hj).2)
  rw [e] at h
  cases h

lemma dry_last : Dry 14 := by
  refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
  exact (Fin.castSucc_lt_last _).ne' (Finset.mem_filter.mp hj).2

variable [Scale]

/-- Width for the plate selectors. -/
abbrev slit : 𝓡 := 1 / 1000

lemma slit_mem : slit ∈ Ioc (0 : 𝓡) (1 / 8) := by
  constructor <;> norm_num [slit]

lemma slit_norm : ‖(slit : 𝓡)‖ = 1 := by rw [slit, norm_div, norm_one, norm_ofNat_col, div_one]

abbrev stripelet := blink slit 1

def belt (i : I) (θ : Sharp.Ang) :=
  ∏ p ∈ prior i, stripelet (θ (dial p.index))

section

variable {ι : Type} {s t : Finset ι} {f : ι → 𝓡}

private lemma lp (h : ∀ i, f i ∈ level) : ∏ i ∈ s, f i ∈ level :=
  ⟨Finset.prod_nonneg fun i _ => (h i).1,
    Finset.prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

private lemma fewer (h : ∀ i, f i ∈ level) (hs : t ⊆ s) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hs]
  exact mul_le_of_le_one_left (lp h).1 (lp h).2

end

private lemma stripelet_range (u) : stripelet u ∈ level :=
  (fold_blink slit u 1).bound 1 le_rfl

private lemma belt_range (i θ) : belt i θ ∈ level :=
  lp fun _ => stripelet_range _

lemma pattern_cloth {D} {f} (hf : Pattern 1 f 1) (j) :
    Cloth D (fun z => f (z.2 (dial j))) 1 :=
  .phase (.of_jet hf.reg zero_le_one fun x _ => hf.jet x) hf.period (dial_small j)

lemma stripelet_cloth {D} (j) :
    Cloth D (fun z => stripelet (z.2 (dial j))) 1 := by
  have h := blink_pattern slit_mem (show 1 ≤ 64 by decide)
  rw [slit_norm] at h
  exact pattern_cloth h j

private lemma belt_cloth {D} (i) : Cloth D (fun z => belt i z.2) 1 :=
  .product fun p => stripelet_cloth p.index

variable [Weave]

/-- Soft mask of a brush if applicable. -/
def softness (i : I) (x : AsymptoticVector3) :=
  ∏ j ∈ softSet i, soft j x

def sheet (i : I) (z : Stop) :=
  (beam z.1 * softness i z.1) * belt i z.2

def clearance (x : AsymptoticVector3) := beam x * ∏ j, soft j x

variable {i : I} {x : AsymptoticVector3} {z : Stop}

lemma dry_sheet (hi : Dry i) (z) :
    sheet i z = beam z.1 * belt i z.2 := by
  simp [sheet, softness, show softSet i = ∅ from hi]

lemma sheet_congr {θ η : Sharp.Ang} (h : ∀ p ∈ prior i, θ (dial p.index) = η (dial p.index)) :
    sheet i (x, θ) = sheet i (x, η) := by
  have : belt i θ = belt i η := Finset.prod_congr rfl fun p hp => congrArg _ (h p hp)
  simp only [sheet, this]

lemma sheet_prefix {θ η : Sharp.Ang} (h : ∀ k, FinalInsertion.Master.slot k < slot i → θ k = η k) :
    sheet i (x, θ) = sheet i (x, η) :=
  sheet_congr fun _ hp => h _ ((slot_tick _).trans_lt (slot_strict (prior_member.mp hp).1))

lemma brush_live {j} (h : sheet (brush j) z ≠ 0) : soft j z.1 ≠ 0 :=
  Finset.prod_ne_zero_iff.mp
    (right_ne_zero_of_mul (left_ne_zero_of_mul h)) j (by simp [softSet])

lemma bright_clear (h : Bright x) : clearance x = 1 := by
  simp [clearance, h.1, h.2]

variable [Params] [Measured]

private lemma softness_range (i x) : softness i x ∈ level :=
  lp fun j => Measured.soft_range j x

private lemma sheet_base (i z) :
    sheet i z ≤ beam z.1 * belt i z.2 :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Measured.beam_range _).1
    (softness_range i z.1).2) (belt_range i z.2).1

lemma sheet_beam (i z) : sheet i z ≤ beam z.1 :=
  (sheet_base i z).trans
    (mul_le_of_le_one_right (Measured.beam_range _).1 (belt_range i z.2).2)

lemma sheet_prior {p} (hp : p ∈ prior i) (z) :
    sheet i z ≤ sheet p.place z := by
  obtain ⟨lt, h⟩ := prior_member.mp hp
  rw [dry_sheet (dry h)]
  refine (sheet_base i z).trans (mul_le_mul_of_nonneg_left
    (fewer (fun _ => stripelet_range _) ?_) (Measured.beam_range _).1)
  intro q hq
  obtain ⟨l, h⟩ := prior_member.mp hq
  exact prior_member.mpr ⟨l.trans lt, h⟩

lemma sheet_stripe {p} (hp : p ∈ prior i) (z) :
    sheet i z ≤ stripelet (z.2 (dial p.index)) := by
  calc
    _ ≤ belt i z.2 := (sheet_base i z).trans
      (mul_le_of_le_one_left (belt_range i z.2).1 (Measured.beam_range _).2)
    _ ≤ ∏ q ∈ ({p} : Finset Part), stripelet (z.2 (dial q.index)) :=
      fewer (fun _ => stripelet_range _) (Finset.singleton_subset_iff.mpr hp)
    _ = _ := Finset.prod_singleton ..

lemma clear_sheet (h : ∀ j, stripelet (z.2 (dial j)) = 1) (i) :
    clearance z.1 ≤ sheet i z := by
  simp only [sheet, belt, h, Finset.prod_const_one, mul_one]
  exact mul_le_mul_of_nonneg_left (fewer (fun j => Measured.soft_range j _)
    (Finset.subset_univ _)) (Measured.beam_range _).1

/-! ### Sheet prices -/

lemma dry_cloth (hi : Dry i) : Cloth loomWidth (sheet i) 1 := by
  rw [funext (dry_sheet hi)]
  exact (Cloth.label Measured.beam).mul_one (belt_cloth _)

variable [HarmonicTransfer.FarApart]

lemma sheet_cloth (i) : Cloth threadWidth (sheet i) 1 :=
  ((Cloth.label Measured.beam).thin.mul_one
    (.product fun j => .label (Measured.soft j))).mul_one (belt_cloth _)

lemma clearance_cloth : Cloth threadWidth (fun z => clearance z.1) 1 :=
  (Cloth.label Measured.beam).thin.mul_one (.product fun j => .label (Measured.soft j))

end Angle

/-!
## Ranks of each aperture

Each aperture uses the following ranks with increasing thresholds:
0. license, buffer mask
1. lit mask
2. gate, locked
3. shutter taper, or final offset mask
4. final pair mask
5. final aura mask
6. final halo mask
7. gate, probe too locked.

Earlier required sheet and selector each dominate the current sheet.
-/

namespace Angle

variable [Scale]

def bar (i : I) (r : Fin 8) : 𝓡 :=
  ((i.val + 1) * 10 + r.val) / 200

private lemma bar_low (i r) : (0.01 : 𝓡) ≤ bar i r := by
  unfold bar
  linarith [Nat.cast_nonneg (α := 𝓡) i.val, Nat.cast_nonneg (α := 𝓡) r.val]

private lemma bar_high (i r) : bar i r ≤ (0.9 : 𝓡) := by
  have h : (i.val : 𝓡) < 15 := by exact_mod_cast i.isLt
  have k : (r.val : 𝓡) < 8 := by exact_mod_cast r.isLt
  unfold bar
  linarith

private lemma gap (i) {r s} (h : r < s) : bar i r + (0.002 : 𝓡) ≤ bar i s := by
  have h : (r.val : 𝓡) + 1 ≤ s.val := by exact_mod_cast (show r.val + 1 ≤ s.val from h)
  unfold bar
  linarith

private lemma skipped {i j} (h : i < j) : bar i 7 ≤ (bar j 0 : 𝓡) := by
  have h : (i.val : 𝓡) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  norm_num [bar]
  linarith

variable [Weave]

def veil (i : I) (r : Fin 8) (z : Stop) := shade (bar i r) (sheet i z)

def High (i : I) (r : Fin 8) (z : Stop) : Prop := bar i r ≤ sheet i z

variable {i : I} {r s : Fin 8} {z z' : Stop}

lemma high (h : veil i r z ≠ 0) : High i r z := (shade_lt h).le

namespace High

lemma down (h : High i s z) (k : r ≤ s) : High i r z := by
  rcases k.eq_or_lt with rfl | k
  · exact h
  exact (le_add_of_nonneg_right (by positivity)).trans ((gap i k).trans h)

lemma license (h : High i r z) : High i 0 z := h.down (Fin.zero_le _)

lemma full (h : High i s z) (k : r < s) : veil i r z = 1 :=
  shade_through ((gap i k).trans h) (by simp)

lemma low (h : High i r z) : 0.01 ≤ sheet i z := (bar_low i r).trans h

lemma brush {j} (h : High (Angle.brush j) r z) : Weave.soft j z.1 ≠ 0 :=
  brush_live ((by norm_num : (0 : 𝓡) < 0.01).trans_le h.low).ne'

variable [Params] [Measured]

lemma beam (h : High i r z) : 0.01 ≤ Weave.beam z.1 :=
  h.low.trans (sheet_beam i z)

lemma beam_ne (h : High i r z) : Weave.beam z.1 ≠ 0 :=
  ((by norm_num : (0 : 𝓡) < 0.01).trans_le h.beam).ne'

lemma prior (h : High i r z) {p} (hp : p ∈ Angle.prior i) :
    High p.place 7 z :=
  (skipped (prior_member.mp hp).1).trans (h.license.trans (sheet_prior hp z))

variable [HarmonicTransfer.FarApart]

lemma through (h : High i s z) (hi : Dry i) (k : r < s) (hz : Close z z') :
    veil i r z' = 1 :=
  shade_through ((gap i k).trans h) ((dry_cloth hi).diff_lt hz)

lemma plate (h : High i r z) {p} (hp : p ∈ Angle.prior i) (hz : Close z z') :
    veil p.place 3 z' = 1 ∧ stripelet (z'.2 (dial p.index)) ≠ 0 :=
  ⟨(h.prior hp).through (dry (prior_member.mp hp).2) (by decide) hz,
    persists (le_trans (by norm_num) (h.low.trans (sheet_stripe hp z)))
      ((stripelet_cloth p.index).diff_lt hz)⟩

end High

variable [Params] [Measured]

lemma all_high (h : 0.9 ≤ clearance z.1)
    (g : ∀ j, stripelet (z.2 (dial j)) = 1) (i) :
    High i 7 z :=
  (bar_high i 7).trans (h.trans (clear_sheet g i))

lemma veil_dry (hi : Dry i) (r) : Cloth loomWidth (veil i r) 1 :=
  (dry_cloth hi).shading _

variable [HarmonicTransfer.FarApart]

lemma veil_cloth (i r) : Cloth threadWidth (veil i r) 1 :=
  (sheet_cloth i).shading _

end Angle

/-!
## KH ribbon

Each gate is a slotwise aperture. Allowed motions are confined
to that slot; at high aperture lock the tick; higher, lock all
(important at the last slot where there are two angles).
-/

namespace Angle

variable [Scale]

private lemma single {k i} (h : FinalInsertion.Master.slot k = slot i) :
    Apt.changes i (Pi.single k 1) :=
  fun _ hj => Pi.single_eq_of_ne (by rintro rfl; exact hj h) _

variable [Weave]

def latch (i : I) (a : Sharp.Ang) : Set Stop :=
  {_z | Apt.changes i a} ∩
    {z | High i 2 z → a (Apt.tick i) = 0} ∩
    {z | High i 7 z → a = 0}

class Latched [FinalInsertion.RibbonK] : Prop where
  gate (i) : FinalInsertion.RibbonK.band (slot i) = latch i

/-- Endpoint test general enough to include shifts through any gate. -/
def Related (x : AsymptoticVector3) (θ η : Sharp.Ang) : Prop :=
  ∀ i, High i 2 (x, θ) ∨ High i 2 (x, η) →
    θ (Apt.tick i) = η (Apt.tick i)

variable {x : AsymptoticVector3} {θ η : Sharp.Ang} {i : I}

lemma Related.symm (h : Related x θ η) : Related x η θ :=
  fun i k => (h i k.symm).symm

section
variable [Params] [Measured]

lemma Related.veil (h : Related x θ η) (i r) :
    veil i r (x, θ) = veil i r (x, η) := by
  unfold Angle.veil
  by_cases a : Angle.veil i r (x, θ) = 0
  · by_cases b : Angle.veil i r (x, η) = 0
    · exact a.trans b.symm
    rw [sheet_congr (θ := θ) (η := η) (fun p hp => h p.place (.inr
      (((high b).prior hp).down (by decide))))]
  rw [sheet_congr (θ := θ) (η := η) (fun p hp => h p.place (.inl
    (((high a).prior hp).down (by decide))))]

end

variable [FinalInsertion.Room] [FinalInsertion.Stage]
  [FinalInsertion.RibbonQ] [FinalInsertion.RibbonK] [FinalInsertion.Gates]
variable [Params] [FinalInsertion.BandLaw] [Latched]

lemma main (i) : FinalInsertion.Gates.main (Apt.slot i) = latch i :=
  (FinalInsertion.BandLaw.k _ (slot_low i)).trans (Latched.gate i)

variable {z : Stop}

lemma gate_related (hz : z ∈ (FinalInsertion.flag false).S) {j a}
    (ha : z ∈ (FinalInsertion.flag false).gate j a) : Related z.1 (z.2 + a) z.2 := by
  have g := FinalInsertion.BandLaw.gates false
  have sh := g.shift hz.1 ha
  intro i hi
  rw [Pi.add_apply, add_eq_left]
  by_cases e : slot i = j
  · subst j
    have moved := g.cylinder hz.1 ha (θ' := z.2 + a)
      (fun k hk => by rw [Pi.add_apply, sh k hk.ne, add_zero])
    change z ∈ FinalInsertion.Gates.main (Apt.slot i) a at ha
    change _ ∈ FinalInsertion.Gates.main (Apt.slot i) a at moved
    rw [main] at ha moved
    exact hi.elim moved.1.2 ha.1.2
  exact sh _ ((slot_tick i).trans_ne e)

lemma zero_shift (i z) : z ∈ FinalInsertion.Gates.main (Apt.slot i) 0 := by
  rw [main]
  exact ⟨⟨fun _ _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

lemma active : Apt.Active i z ↔ High i 2 z := by
  constructor
  · rintro ⟨a, ha, h⟩
    rw [main] at h
    by_contra hh
    exact h ⟨⟨ha, fun k => (hh k).elim⟩, fun k => (hh (k.down (by decide))).elim⟩
  intro hi
  refine ⟨_, single (slot_tick i), ?_⟩
  rw [main]
  intro h
  exact one_ne_zero ((Pi.single_eq_same _ _).symm.trans (h.1.2 hi))

private lemma last : FinalInsertion.Gates.main 16 = latch 14 := main 14

lemma live : Apt.Live z ↔ High 14 7 z := by
  constructor
  · rintro ⟨a, ha, h17, h⟩
    rw [last] at h
    by_contra hh
    exact h ⟨⟨ha, fun _ => h17⟩, fun k => (hh k).elim⟩
  intro hi
  refine ⟨Pi.single 18 1, single rfl, Pi.single_eq_of_ne (by decide) _, ?_⟩
  rw [last]
  intro h
  simpa using congrFun (h.2 hi) 18

lemma solo (hz : Apt.Active 14 z) {a} (ha : z ∈ FinalInsertion.Gates.main 16 a) : a 17 = 0 := by
  rw [last] at ha
  exact ha.1.2 (active.mp hz)

lemma probe (hz : Apt.Live z) {a} (ha : z ∈ FinalInsertion.Gates.main 16 a) : a = 0 := by
  rw [last] at ha
  exact ha.2 (live.mp hz)

end Angle

end

/-!
## Installing the KH ribbon
-/

namespace Angle

variable [Scale] [Params] [Weave] [Measured] [HarmonicTransfer.FarApart]

lemma latch_open (i a) : IsOpen (latch i a) := by
  have cond (r) (P : Prop) : IsOpen {z | High i r z → P} := by
    by_cases h : P
    · simp [h]
    simpa [h, High] using isOpen_lt
      (continuousOn_univ.mp (sheet_cloth i).tab.reg.continuousOn)
      (continuous_const (y := bar i r))
  refine IsOpen.inter (IsOpen.inter ?_ (cond 2 _)) (cond 7 _)
  by_cases h : Apt.changes i a <;> simp [h]

local instance band : FinalInsertion.RibbonK :=
  ⟨fun j => latch (Function.invFun slot j)⟩

local instance latched : Latched :=
  ⟨fun i => congrArg latch (Function.leftInverse_invFun slot_strict.injective i)⟩

variable [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Strung]

lemma hung : FinalInsertion.HungK := by
  constructor
  intro j hj
  obtain ⟨i, rfl⟩ := of_slot hj
  let b := FinalInsertion.banner FinalInsertion.Stage.reed FinalInsertion.RibbonK.band
  have eq : b.gate (slot i) = latch i := Latched.gate i
  change NonlinearStack.Wick.Laws b (slot i)
  constructor
  · rw [eq]
    exact fun _ h => h.1.1
  · rw [eq]
    exact fun _ => (latch_open _ _).inter (FinalInsertion.Strung.space.isOpen.prod isOpen_univ)
  · rw [eq]
    intro a x θ η _ h same
    have carry (r) (hr : High i r (x, η)) : High i r (x, θ) := by
      unfold High at hr
      rwa [sheet_prefix same] at hr
    exact ⟨⟨h.1.1, fun k => h.1.2 (carry _ k)⟩, fun k => h.2 (carry _ k)⟩

end Angle

public theorem ribbon :
    WStep (HarmonicTransfer.FarApart Measured FinalInsertion.Stage FinalInsertion.Strung)
      (FinalInsertion.RibbonK Angle.Latched : FinalInsertion.HungK) := by
  filter_upwards
  intros
  exact ⟨Angle.band, Angle.latched, Angle.hung⟩

end PressureFeedback.ShearAmplifier.Loom

end

end OAI.MathematicalPhysics.NavierStokes
