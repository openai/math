module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Weave.StableTrajectory
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.PrescribingOutputHorizontalCurl
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Data and pilot envelope construction

* Data deposited in just one seat using the finite Neumann series.
  Then follow gears exactly.
* Pilot in each seat: slow window times row pulse times frozen vector.
  Follows gears up to tiny error (slow so accurate freezing); window
  squares on sorting. We check the gears with that window factor from
  the sending seat inserted: harmless on data by support.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Weave

open Set Metric VortexLayer
open scoped FastNormed FastVector ContDiff ComplexConjugate

variable {p : TierBudgets}

/-!
## The data envelope
-/

abbrev compR (i : Fin 3) : R3 →L[ℝ] ℝ := EuclideanSpace.proj i

lemma compR_norm (i) : ‖compR i‖ ≤ 1 := norm_euc_proj_le i

lemma wave_cloth {r k} (h : r * |k| ≤ 1) :
    Cloth r (wave k) 3 := by
  intro n x
  apply (jetAt_wave (compR 0) ?_).weaken Real.exp_one_lt_three.le
  pay [h, compR_norm 0]

lemma wave_freq (k l x) : wave (k + l) x = wave k x * wave l x := by
  rw [wave_as, add_mul, cis_add]; rfl

inductive Beat
  | deposit
  | atBeat (j i : ℕ)

open Beat

def Beat.j : Beat → ℕ
  | deposit => 0
  | atBeat j _ => j

def Beat.OK (p : TierBudgets) : Beat → Prop
  | deposit => True
  | atBeat j i => j ≤ p.rounds ∧ i ≤ p.modules

lemma Beat.OK.le {b : Beat} (hb : b.OK p) : b.j ≤ p.rounds := by
  cases b
  · exact Nat.zero_le _
  exact hb.1

structure Job (p : TierBudgets) where
  a : Setting p
  d : Port
  K : Set R3
  Λ : Finset ℝ
  taut : Taut a
  port : d.OK p
  canvas : CanvasOK p d K
  list : ListOK p Λ

namespace Job
variable (w : Job p)

attribute [instance] taut

abbrev Request (f : Target) := RequestOK p w.d w.K w.Λ f

lemma scaleKey {k} (hk : k ∈ w.Λ) : SnapTrack p k := Tuned.schedule w.list hk

def step (k : ℝ) (b : Beat) (c : Bool) : Gear :=
  match b with
  | deposit => Gear.byMatrix 1
  | atBeat j i => path w.a k j i c

lemma step_mirror (k b c) : Mirrors (w.step k b c) (w.step (-k) b c) := by
  cases b
  · exact Mirrors.byMatrix (fun _ => rfl)
  exact path_mirror ..

/-- Arrow between beats carried by a gear. -/
def Arrow (k : ℝ) (c : Bool) (b b' : Beat) (g : Gear) : Prop :=
  w.step k b' c = g.comp (w.step k b c)

lemma load_arrow (k c) :
    w.Arrow k c deposit (atBeat 0 p.modules)
      (wash p (frame 0 c) (carrier p 0 k)) := by
  rw [Arrow, step, step, path_zero]; rfl

lemma sort_arrow (k j c) :
    w.Arrow k c (atBeat j p.modules) (atBeat (j + 1) 0)
      (sorting p (frame j c) (carrier p j k) (sent w.a k j (!c))) :=
  path_sort ..

lemma amp_arrow (k j i c) :
    w.Arrow k c (atBeat (j + 1) i) (atBeat (j + 1) (i + 1))
      (amplify w.a (frame (j + 1) c) (carrier p (j + 1) k) (oddFlag i)) :=
  path_amp ..

end Job

/-- Detune from requested to actual carrier; negate for the curl reading. -/
def retune (p : TierBudgets) (k : ℝ) : Line :=
  if k = 0 then fun _ => 1 else -wave (k - carrier p p.rounds k)

def message (p : TierBudgets) (k : ℝ) : VortexLayer.Target →ₗ[ℝ] Line where
  toFun f x := retune p k x * f k x
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' t f := funext fun x => mul_smul_comm t _ (f k x)

lemma message_zero (p : TierBudgets) (f) : message p 0 f = f 0 := by
  funext x
  change retune p 0 x * _ = _
  rw [retune, ite_eq_left rfl, one_mul]

lemma message_high {k} (hne : k ≠ 0) (f x) :
    -(wave (carrier p p.rounds k) x * message p k f x) = f k x * wave k x := by
  change -(_ * (retune p k x * f k x)) = _
  rw [retune, ite_eq_right hne, Pi.neg_apply, neg_mul, mul_neg, neg_neg, ← mul_assoc,
    ← wave_freq, add_sub_cancel, mul_comm]

lemma retune_mirror (p : TierBudgets) (k x) : retune p (-k) x = conj (retune p k x) := by
  rw [retune, retune]; simp only [neg_eq_zero]
  split
  · rw [map_one]
  rw [carrier_neg, show -k - -carrier p p.rounds k = -(k - carrier p p.rounds k) by abel,
    Pi.neg_apply, Pi.neg_apply, wave_neg, map_neg]

lemma retune_cloth (k) : Cloth (dataScale p).length (retune p k) 3 := by
  rw [retune]; split
  · exact (Cloth.const _).relax (by norm_num)
  have h : (dataScale p).length * |k - carrier p p.rounds k| ≤ 1 := by
    rw [abs_sub_comm]
    payfund [Tuned.off (p := p) k]
  exact fun n x => (wave_cloth h n x).neg

abbrev placeSlot (p : TierBudgets) := p.tierBudget 8

namespace Job
variable (w : Job p)

def dataSite (k : ℝ) (c : Bool) :=
  {x ∈ w.K | c = false ∧ (k ≠ 0 → w.d.h * x 0 ≤ 1.1 * w.d.e)}

def initial (k : ℝ) := (prepare w.a k).comp (message p k)

/-- Normalized data envelope. Only lives in first seat. -/
def dataLm (k : ℝ) (b : Beat) (c : Bool) :=
  if c = false then (w.step k b c).run ∘ₗ insertY ∘ₗ w.initial k else 0

def data (f : Target) (k : ℝ) (b : Beat) (c : Bool) := w.dataLm k b c f

lemma data_first (f k b) :
    w.data f k b false = (w.step k b false).run (insertY (w.initial k f)) := rfl

lemma data_second (f k b) : w.data f k b true = 0 := rfl

lemma Arrow.data {w : Job p} {k c b b' g} (h : w.Arrow k c b b' g) (f) :
    g.run (w.data f k b c) = w.data f k b' c := by
  cases c
  · rw [data_first, data_first, h]; rfl
  exact g.run.map_zero

variable {f : Target} (hf : w.Request f) {k} (hk : k ∈ w.Λ)
include hf hk

lemma initial_mirror : w.initial (-k) f = conj ∘ w.initial k f := by
  have h : message p (-k) f = conj ∘ message p k f := by
    funext x
    change retune p (-k) x * f (-k) x = conj (retune p k x * f k x)
    rw [retune_mirror, hf.conj k hk, map_mul]; rfl
  change prepare _ _ (message p (-k) f) = _
  rw [h]
  exact neumann_mirror ..

lemma data_mirror (b c) : w.data f (-k) b c = bar ∘ w.data f k b c := by
  cases c
  · rw [data_first, data_first, w.initial_mirror hf hk, mirror_y, (w.step_mirror ..).run]
  exact funext fun _ => bar.map_zero.symm

lemma request_cloth :
    Cloth (dataScale p).length (f k) (p.D ^ (0.99 : ℝ)) :=
  fun n x => (hf.budget k hk n x trivial).shrink (by payfund [])

lemma message_swatch :
    Swatch (dataScale p) (w.dataSite k false) 0 (message p k f) (3 * p.D ^ (0.99 : ℝ)) := by
  constructor
  · rw [Scale.rad_zero]
    exact (retune_cloth k).smul (w.request_cloth hf hk)
  intro x h
  have hd := hf.support k hk x (right_ne_zero_of_mul
    (show retune p k x * f k x ≠ 0 from h))
  exact ⟨x, ⟨hd.1, rfl, hd.2⟩, by simp [halo]⟩

lemma tell_accuracy :
    Swatch (dataScale p) (w.dataSite k false) (p.tierBudget 7)
      (message p k f - tell w.a k (w.initial k f)) (p.D ^ 100) :=
  (prepare_bound w.a _ (w.scaleKey hk) (w.message_swatch hf hk)).2.relax (by payfund [])

lemma data_info {b : Beat} (hb : b.OK p) (c) :
    Swatch (dataScale p) (w.dataSite k c) (placeSlot p) (w.data f k b c)
      (p.D ^ (0.98 : ℝ)) ∧
    (k = 0 → Transverse (w.data f k b c)) := by
  cases c with
  | true => exact ⟨Swatch.zero.relax (by payfund []), fun _ _ => rfl⟩
  | false =>
    rw [data_first]
    have hu := (prepare_bound w.a _ (w.scaleKey hk) (w.message_swatch hf hk)).1.threaded
    cases b with
    | deposit =>
      exact ⟨(hu.pad (by payfund [])).relax (by payfund []), fun _ => transverse_y _⟩
    | atBeat j i =>
      have g := propagate w.a _ (w.scaleKey hk) hu (by payfund []) (by payfund [])
        hb.1 hb.2 false
      exact ⟨(g.1.pad (by payfund [])).relax (by payfund []),
        fun e => g.2 e (transverse_y _)⟩

end Job

section
/-!
## Slow pilot windows

The stripe weight comes with a row primitive; the wider macroscopic
window powers up with each round, still extremely slow.
-/

open Filter Real

def rowL (p : TierBudgets) := p.stripe⁻¹ • compR 1

def rowMark (p : TierBudgets) (c : Bool) (x : R3) :=
  stripeMark (-pilotRow c + rowL p x)

lemma row_cloth (c) : Cloth (p.V ^ (0.24 : ℝ)) (rowMark p c) 1e9 := by
  apply mark_cloth.pull
  rw [rowL, norm_smul]
  payfund [compR_norm 1]

lemma rowL_apply (x) : rowL p x = x 1 / p.stripe := (div_eq_inv_mul ..).symm

lemma mark_row {c x} (hne : rowMark p c x ≠ 0) : InRow p (pilotRow c) 0.01 x := by
  obtain ⟨j, h⟩ := mark_loc hne
  use j
  rw [← rowL_apply, show rowL p x - (j : ℝ) - pilotRow c =
      -(j : ℝ) + (-pilotRow c + rowL p x) by abel]
  exact h.trans (by norm_num)

/-! ### Broad box -/

namespace Job
variable (w : Job p)

@[scoped trop_rule]
lemma size : Tropical.Trop.Trigger w.d.δ
    (w.d.δ ≤ p.tierBudget 30500 * 1 ∧ 1 ≤ p.tierBudget 30500 * w.d.δ) := w.port.size

@[scoped trop_rule]
lemma cell : Tropical.Trop.Trigger w.d.h
    (w.d.h ≤ p.tierBudget 30500 * p.h₀ ∧ p.h₀ ≤ p.tierBudget 30500 * w.d.h) := w.port.cell

lemma epos : 0 < w.d.e := by payfund []

lemma hpos : 0 < w.d.h := by payfund []

def cap (x : R3) := smoothTransition (8 + (-5 * w.d.h / w.d.e) * x 0)

def box (x : R3) :=
  cutBall 0 (260 * w.d.e) (300 * w.d.e) (w.d.h • x) * w.cap x

def window (j : ℕ) (x : R3) := w.box x ^ (2 ^ j : ℕ)

lemma gap : 260 * w.d.e < 300 * w.d.e := by
  exact mul_lt_mul_of_pos_right (by norm_num) w.epos

lemma cap_cloth : Cloth (p.V ^ (0.6 : ℝ)) w.cap 36 := by
  apply transition_cloth.pull 8 ((-5 * w.d.h / w.d.e) • compR 0)
  rw [norm_smul]
  payfund [compR_norm 0]

lemma box_cloth : Cloth (p.V ^ (0.6 : ℝ)) w.box (36 * 36) := by
  have h : Cloth ((300 * w.d.e - 260 * w.d.e) / 8192)
      (cutBall (0 : R3) (260 * w.d.e) (300 * w.d.e)) 36 :=
    fun _ _ => jetAt_cutBall (by payfund []) w.gap
  let L : Mat 3 3 := w.d.h • (1 : Mat 3 3)
  have hl : ‖L‖ * p.V ^ (0.6 : ℝ) ≤ (300 * w.d.e - 260 * w.d.e) / 8192 := by
    rw [← sub_mul]; norm_num
    unfold L; rw [norm_smul, norm_one]
    payfund []
  have g := h.pull 0 L hl
  simp only [zero_add] at g
  exact g.smul w.cap_cloth

lemma box_norm (x) : ‖w.box x‖ ≤ 1 := by
  rw [box, cap, norm_mul, Real.norm_of_nonneg cutBall_nonneg,
    Real.norm_of_nonneg (smoothTransition.nonneg _)]
  exact ProductBound.le_one cutBall_le_one (smoothTransition.nonneg _) (smoothTransition.le_one _)

lemma box_tight :
    Cloth (p.V ^ (0.50 : ℝ)) w.box (Real.exp (p.V ^ (-0.04 : ℝ))) := by
  intro n x
  refine ((w.box_cloth n x).tighten (by payfund []) (by payfund [])).weaken ?_
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [add_comm _ (1 : ℝ)]
  exact add_le_add (w.box_norm x) (by payfund [])

lemma window_cloth {j} (hj : j ≤ p.rounds) :
    Cloth (p.V ^ (0.50 : ℝ)) (w.window j) 3 := by
  intro n x
  apply ((w.box_tight n x).pow (2 ^ j)).weaken
  rw [← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply le_trans _ Real.exp_one_lt_three.le
  rw [Real.exp_le_exp]
  payfund [Tuned.rounds_cap (p := p), pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj]

lemma window_step (j x) : w.window (j + 1) x = w.window j x * w.window j x := by
  rw [window, window, pow_succ, pow_mul, pow_two]

lemma window_one (j) {x}
    (h : w.d.h * ‖x‖ ≤ 260 * w.d.e) (hx : w.d.h * x 0 ≤ 1.4 * w.d.e) :
    w.window j x = 1 := by
  have hc : w.cap x = 1 := by
    apply smoothTransition.one_of_one_le
    rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ w.epos]
    linarith only [hx]
  rw [window, box, hc, mul_one, cutBall_one w.gap _, one_pow]
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg w.hpos.le]
  exact h

lemma window_loc {j x} (hne : w.window j x ≠ 0) :
    w.d.h * ‖x‖ ≤ 300 * w.d.e ∧ w.d.h * x 0 ≤ 1.6 * w.d.e := by
  have hb : w.box x ≠ 0 := fun e => hne (by rw [window, e, zero_pow (by positivity)])
  rw [box, mul_ne_zero_iff] at hb
  constructor
  · by_contra! h
    apply hb.1
    apply cutBall_zero (by payfund []) w.gap
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg w.hpos.le]
    exact h.le
  by_contra! h
  apply hb.2
  apply smoothTransition.zero_of_nonpos
  rw [← le_sub_iff_add_le', div_mul_eq_mul_div, div_le_iff₀ w.epos]
  linarith only [h]

lemma canvas_size {x} (hx : x ∈ w.K) : w.d.h * ‖x‖ ≤ 250 * w.d.e := by
  refine (mul_le_mul_of_nonneg_left (norm_le_sum_coord x) w.hpos.le).trans ?_
  rw [Finset.mul_sum]
  have h i : w.d.h * ‖x i‖ ≤ 0.02 * w.d.δ := by
    have hi := w.canvas.box x hx i
    rwa [abs_mul, abs_of_pos w.hpos] at hi
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, Port.e]
  linarith only [show 0 < w.d.δ by payfund []]

lemma unit_on_data {k c} (hne : k ≠ 0) {y} (hy : y ∈ w.dataSite k c)
    {x} (hx : dist x y ≤ 1) (j) : w.window j x = 1 := by
  rw [dist_eq_norm_sub] at hx
  apply window_one
  · have ht := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add x y) w.hpos.le
    linarith only [ht, w.canvas_size hy.1, show w.d.h * ‖x - y‖ ≤ w.d.e by payfund [hx],
      w.epos]
  have ht : w.d.h * (x 0 - y 0) ≤ 0.3 * w.d.e := by
    change w.d.h * (x - y) 0 ≤ _
    payfund [hx, PiLp.norm_apply_le (x - y) 0]
  linarith only [ht, hy.2.2 hne]

end Job

end

/-!
## Pilot envelope and complete envelope by seat
-/

def slow (p : TierBudgets) : Scale p := ⟨p.V ^ (0.20 : ℝ), by payfund []⟩

@[scoped trop_rule]
lemma slow_length (p) : (slow p).length = p.V ^ (0.20 : ℝ) := rfl

lemma Swatch.enlarge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Scale p} {K L n} {f : R3 → E} {A}
    (hf : Swatch s K n f A) (h : K ⊆ L) : Swatch s L n f A where
  cloth := hf.cloth
  loc x hx := by
    obtain ⟨y, hy, hd⟩ := hf.loc x hx
    exact ⟨y, h hy, hd⟩

namespace Job
variable (w : Job p)

def pilotSite (c : Bool) : Set R3 :=
  {x | InRow p (pilotRow c) 0.01 x ∧
    w.d.h * ‖x‖ ≤ 300 * w.d.e ∧ w.d.h * x 0 ≤ 1.6 * w.d.e}

def site (k : ℝ) (c : Bool) := w.dataSite k c ∪ w.pilotSite c

/-- Pilot vector (zeroed for low). -/
def vane (k : ℝ) (b : Beat) (c : Bool) :=
  (w.step k b c).matrix (if k = 0 then 0 else pilotSeed c)

/-- Pilot envelope. -/
def pilot (k : ℝ) (b : Beat) (c : Bool) (x : R3) :=
  w.window b.j x • rowMark p c x • w.vane k b c

lemma pilot_zero (b c) : w.pilot 0 b c = 0 := by
  funext x
  simp [pilot, vane]

lemma Arrow.vane {w : Job p} {k c b b' g} (h : w.Arrow k c b b' g) :
    g.matrix (w.vane k b c) = w.vane k b' c := by
  rw [Job.vane, Job.vane, h]; rfl

lemma vane_mirror (k b c) : w.vane (-k) b c = bar (w.vane k b c) := by
  rw [vane, vane, ← (w.step_mirror ..).matrix]
  simp only [neg_eq_zero]
  split
  · rw [bar.map_zero]
  rw [pilotSeed_bar]

lemma pilot_mirror (k b c) : w.pilot (-k) b c = bar ∘ w.pilot k b c := by
  funext x
  rw [Function.comp_apply, pilot, pilot, vane_mirror, map_smul, map_smul]

lemma vane_high {k} (hne : k ≠ 0) (j i c) :
    w.vane k (atBeat j i) c = pilotVec w.a k j i c := by
  rw [vane, ite_eq_right hne]; rfl

lemma vane_bound {k} (hk : k ∈ w.Λ) {b : Beat} (hb : b.OK p) (c) :
    ‖w.vane k b c‖ ≤ 1024 := by
  rw [vane]; split
  · rw [map_zero, norm_zero]; norm_num
  cases b
  · exact (pilotSeed_norm _).trans_le (by norm_num)
  exact pilotVec_bound w.a (w.scaleKey hk) hb.1 hb.2 c

lemma pilot_loc {k b c x} (hne : w.pilot k b c x ≠ 0) : x ∈ w.pilotSite c := by
  rw [pilot, smul_ne_zero_iff, smul_ne_zero_iff] at hne
  exact ⟨mark_row hne.2.1, w.window_loc hne.1⟩

lemma pilot_slow {k} (hk : k ∈ w.Λ) {b : Beat} (hb : b.OK p) (c) :
    Swatch (slow p) (w.pilotSite c) 0 (w.pilot k b c) 1e14 := by
  constructor
  · rw [Scale.rad_zero]
    apply (((w.window_cloth hb.le).shrink (by payfund [])).smul
      (((row_cloth c).shrink (by payfund [])).smul (Cloth.const _))).relax
    pay [w.vane_bound hk hb c]
  intro x hne
  exact ⟨x, w.pilot_loc hne, by simp [halo]⟩

lemma pilot_fast {k} (hk : k ∈ w.Λ) {b : Beat} (hb : b.OK p) (c) :
    Swatch (dataScale p) (w.pilotSite c) (placeSlot p) (w.pilot k b c) 1e14 := by
  have h := w.pilot_slow hk hb c
  apply Swatch.pad _ (by payfund [] : 0 ≤ placeSlot p)
  exact ⟨h.cloth.shrink (by rw [Scale.rad_zero, Scale.rad_zero]; payfund []), h.loc⟩

/-- Complete normalized reference envelope in a seat. -/
def part (f : Target) (k : ℝ) (b : Beat) (c : Bool) :=
  w.data f k b c + w.pilot k b c

lemma part_low (f b c) : w.part f 0 b c = w.data f 0 b c := by
  rw [part, pilot_zero, add_zero]

lemma part_mirror {f} (hf : w.Request f) {k} (hk : k ∈ w.Λ) (b c) :
    w.part f (-k) b c = bar ∘ w.part f k b c := by
  rw [part, part, w.data_mirror hf hk, pilot_mirror]
  exact funext fun _ => (bar.map_add ..).symm

lemma part_info {f} (hf : w.Request f) {k} (hk : k ∈ w.Λ)
    {b : Beat} (hb : b.OK p) (c) :
    Swatch (dataScale p) (w.site k c) (placeSlot p) (w.part f k b c) 1e16 :=
  (((w.data_info hf hk hb c).1.enlarge subset_union_left).add
    ((w.pilot_fast hk hb c).enlarge subset_union_right)).relax (by payfund [])

lemma part_transverse {f} (hf : w.Request f) {b : Beat} (hb : b.OK p) (c) :
    Transverse (w.part f 0 b c) := by
  rw [part_low]
  exact (w.data_info hf w.list.zero hb c).2 rfl

/-! ### Straight transfers

For load and amplifier modules, the broad window is unchanged; thus
the gear error comes only from applying a gear versus its exact matrix,
on the slowly varying pilot.
-/

lemma straight_error {k} (hk : k ∈ w.Λ) {b b' : Beat}
    {c g} (h : w.Arrow k c b b' g) (hb : b.OK p) (hj : b.j = b'.j)
    {low t ε} (hg : Near (slow p) low g t g.matrix ε) (ht : t ≤ limit p)
    (f) :
    Cloth (p.V ^ (0.19 : ℝ)) (g.run (w.part f k b c) - w.part f k b' c)
      (ε * 1e14) := by
  have hp : w.pilot k b' c = g.matrix ∘ w.pilot k b c := by
    funext x
    rw [Function.comp_apply, pilot, pilot, hj, g.matrix.map_smul_of_tower,
      g.matrix.map_smul_of_tower, h.vane]
  rw [part, part, map_add, h.data, hp, add_sub_add_left_eq_sub]
  have hu : 0 + t ≤ limit p := (zero_add _).trans_le ht
  exact (hg.advance (w.pilot_slow hk hb c) le_rfl hu).1.cloth.shrink
    (by payfund [(slow p).rad_min hu])

lemma load_error {k} (hk : k ∈ w.Λ) (f c) :
    Cloth (p.V ^ (0.19 : ℝ))
      ((wash p (frame 0 c) (carrier p 0 k)).run (w.part f k deposit c) -
        w.part f k (atBeat 0 p.modules) c) (p.V ^ (-0.10 : ℝ)) :=
  (w.straight_error hk (w.load_arrow k c) trivial rfl
    (mist_near _ _ True _ false) (by payfund []) f).relax (by payfund [])

lemma amp_error {k} (hk : k ∈ w.Λ) {j i} (hj : j < p.rounds) (hi : i < p.modules)
    (f c x) :
    ‖(amplify w.a (frame (j + 1) c) (carrier p (j + 1) k) (oddFlag i)).run
      (w.part f k (atBeat (j + 1) i) c) x - w.part f k (atBeat (j + 1) (i + 1)) c x‖ ≤
      p.V ^ (-0.10 : ℝ) :=
  ((w.straight_error hk (w.amp_arrow k j i c) ⟨hj, hi.le⟩ rfl
    (amplify_near w.a _ ((w.scaleKey hk).snapped hj) _ _ True)
      (by payfund []) f).value x).trans (by payfund [])

lemma sort_low (f j c) :
    (heat p (frame (j + 1) c)).run
      ((finish p (frame j c) 0).run (w.part f 0 (atBeat j p.modules) c)) =
        w.part f 0 (atBeat (j + 1) 0) c := by
  rw [part_low, part_low, ← (w.sort_arrow 0 j c).data f,
    carrier_zero, sorting, ite_eq_left rfl, frame_step]
  rfl

end Job

lemma Swatch.factor {s : Scale p} {K n} {F : Field} {u : R3 → ℝ} {A B}
    (hF : Swatch s K n F A) (hu : Cloth (s.rad n) u B) :
    Swatch s K n (fun x => u x • F x) (B * A) :=
  ⟨hu.smul hF.cloth, fun x h => hF.loc x (smul_ne_zero_iff.mp h).2⟩

namespace Job
variable (w : Job p)

/-! ### High transfer

`heard`: the vortex in reference coordinates, at the tilted frequency.
`activated` is the input to the final heat, incorporating the incoming pressure.
-/

def heard (f : Target) (k : ℝ) (j : ℕ) (c : Bool) :=
  (hear p (frame j c) (carrier p j k)).run (w.part f k (atBeat j p.modules) c)

abbrev respond (k : ℝ) (j : ℕ) (c : Bool) :=
  kick (frame j c) (sent w.a k j (!c))

def activated (f : Target) (k : ℝ) (j : ℕ) (c : Bool) (x : R3) :=
  w.window j x • w.respond k j c (w.heard f k j c x)

def heardData (f : Target) (k : ℝ) (j : ℕ) (c : Bool) :=
  (hear p (frame j c) (carrier p j k)).run (w.data f k (atBeat j p.modules) c)

def static (k : ℝ) (j : ℕ) (c : Bool) :=
  (hear p (frame j c) (carrier p j k)).matrix ∘ w.pilot k (atBeat j p.modules) c

/-- Error in freezing the pilot while listening. -/
def flaw (k : ℝ) (j : ℕ) (c : Bool) :=
  (hear p (frame j c) (carrier p j k)).run (w.pilot k (atBeat j p.modules) c) -
    w.static k j c

lemma heard_split (f k j c x) :
    w.heard f k j c x = w.heardData f k j c x + w.static k j c x + w.flaw k j c x := by
  rw [heard, part, map_add, flaw, Pi.sub_apply, add_assoc, add_sub_cancel]
  rfl

lemma window_rad {j} (hj : j < p.rounds) {s : Scale p}
    (hl : s.length ≤ p.V ^ (0.50 : ℝ)) {n} (hn : 0 ≤ n) :
    Cloth (s.rad n) (w.window j) 3 :=
  (w.window_cloth hj.le).shrink ((s.anti hn).trans (s.rad_zero.trans_le hl))

variable {k : ℝ} {j : ℕ}

lemma static_z (hne : k ≠ 0) (j c x) :
    w.static k j c x 2 = w.window j x • rowMark p c x • - sent w.a k j c := by
  rw [static, Function.comp_apply, pilot, w.vane_high hne]
  let M := (hear p (frame j c) (carrier p j k)).matrix
  rw [M.map_smul_of_tower, M.map_smul_of_tower, sent, send, neg_neg]
  rfl

lemma static_silent (j c) {x} (h : ¬ InRow p (pilotRow c) 0.01 x) :
    w.static k j c x = 0 := by
  rw [static, Function.comp_apply]
  exact (congrArg _ (not_ne_iff.mp fun he => h (w.pilot_loc he).1)).trans (map_zero _)

lemma static_step (hc : carrier p j k ≠ 0) (c x) :
    w.window j x • w.respond k j c (w.static k j c x) =
      w.pilot k (atBeat (j + 1) 0) c x := by
  rw [static, Function.comp_apply, ← mul_apply_eq_comp, respond,
    ← sorting_high _ hc, pilot, pilot]
  let M := (sorting p (frame j c) (carrier p j k) (sent w.a k j (!c))).matrix
  rw [M.map_smul_of_tower, M.map_smul_of_tower, (w.sort_arrow k j c).vane]
  simp only [Beat.j, window_step, mul_smul]

lemma data_step (hc : carrier p j k ≠ 0) (f c) :
    (heat p (frame (j + 1) c)).run (w.respond k j c ∘ w.heardData f k j c) =
      w.data f k (atBeat (j + 1) 0) c := by
  rw [← (w.sort_arrow k j c).data, sorting, ite_eq_right hc, frame_step]
  rfl

variable (hk : k ∈ w.Λ) (hne : k ≠ 0) (hj : j < p.rounds)
include hk hj

lemma response_bound (c) : ‖w.respond k j c‖ ≤ 8 := by
  apply (kick_bound ..).trans
  pay [sent_bound w.a (w.scaleKey hk) hj.le (!c)]

include hne

lemma hearing {K F A} (hF : Swatch (dataScale p) K (placeSlot p) F A) (c) :
    Swatch (dataScale p) K (placeSlot p + 3)
      ((hear p (frame j c) (carrier p j k)).run F) (8 * A) := by
  have g := hear_near (frame j c) (dataScale p) ((w.scaleKey hk).snapped hj.le)
    (mt (w.scaleKey hk).zero.mp hne) not_false
  apply (g.run hF (by payfund []) (by payfund [])).relax
  payfund [hF.nn, hear_bound (p := p) (frame j c) (carrier p j k)]

lemma flaw_info (c) :
    Swatch (slow p) (w.pilotSite c) 3 (w.flaw k j c) (p.V ^ (-0.15 : ℝ)) := by
  have g := hear_near (frame j c) (slow p) ((w.scaleKey hk).snapped hj.le)
    (mt (w.scaleKey hk).zero.mp hne) not_false
  rw [← zero_add (3 : ℝ)]
  exact (g.advance (w.pilot_slow hk (b := atBeat j p.modules) ⟨hj.le, le_rfl⟩ c)
    le_rfl (by payfund [])).1.relax
    (by payfund [])

def blemish (k : ℝ) (j : ℕ) (c : Bool) (x : R3) :=
  w.window j x • w.respond k j c (w.flaw k j c x)

lemma blemish_info (c) :
    Swatch (slow p) (w.pilotSite c) 3 (w.blemish k j c) (p.V ^ (-0.14 : ℝ)) :=
  (((w.flaw_info hk hne hj c).post (w.respond k j c)).factor
    (w.window_rad hj (by payfund []) (by norm_num))).relax
      (by payfund [w.response_bound hk hj c])

variable {f} (hf : w.Request f)
include hf

lemma heard_info (c) :
    Swatch (dataScale p) (w.site k c) (placeSlot p + 3) (w.heard f k j c) 1e18 := by
  apply (w.hearing hk hne hj (w.part_info hf hk (b := atBeat j p.modules)
    ⟨hj.le, le_rfl⟩ c) c).relax
  norm_num

lemma activated_info (c) :
    Swatch (dataScale p) (w.site k c) (placeSlot p + 3) (w.activated f k j c) 1e20 :=
  (((w.heard_info hk hne hj hf c).post (w.respond k j c)).factor
    (w.window_rad hj (by payfund []) (by payfund []))).relax
      (by pay [w.response_bound hk hj c])

lemma heard_data_info (c) :
    Swatch (dataScale p) (w.dataSite k c) (placeSlot p + 3)
      (w.heardData f k j c) (8 * p.D ^ (0.98 : ℝ)) :=
  w.hearing hk hne hj (w.data_info hf hk (b := atBeat j p.modules) ⟨hj.le, le_rfl⟩ c).1 c

lemma static_near (c x) :
    ‖w.heard f k j c x - w.static k j c x‖ ≤ p.D ^ (0.97 : ℝ) := by
  rw [heard_split, add_sub_right_comm, add_sub_cancel_right]
  payfund [(w.flaw_info hk hne hj c).cloth.value x,
    (w.heard_data_info hk hne hj hf c).cloth.value x]

lemma active_decomposition (c) :
    w.activated f k j c =
      w.respond k j c ∘ w.heardData f k j c +
      w.pilot k (atBeat (j + 1) 0) c +
      w.blemish k j c := by
  funext x
  have hd : w.window j x • w.respond k j c (w.heardData f k j c x) =
      w.respond k j c (w.heardData f k j c x) := by
    by_cases e : w.heardData f k j c x = 0
    · rw [e, map_zero, smul_zero]
    obtain ⟨y, hy, h⟩ := (w.heard_data_info hk hne hj hf c).loc x e
    rw [w.unit_on_data hne hy (h.trans (by payfund [])), one_smul]
  rw [activated, heard_split, map_add, map_add, smul_add, smul_add, hd,
    w.static_step (mt (w.scaleKey hk).zero.mp hne)]
  rfl

lemma sort_high (c x) :
    ‖(heat p (frame (j + 1) c)).run (w.activated f k j c) x -
      w.part f k (atBeat (j + 1) 0) c x‖ ≤ p.V ^ (-0.10 : ℝ) := by
  have g := mist_near (frame (j + 1) c) (slow p) True 0 true
  rw [mist_zero] at g
  have h₁ := (g.advance (w.pilot_slow hk (b := atBeat (j + 1) 0)
    ⟨hj, Nat.zero_le _⟩ c) le_rfl (by payfund [])).1.cloth.value x
  have h₂ := (g.run (w.blemish_info hk hne hj c) (by norm_num)
    (by payfund [])).cloth.value x
  rw [norm_one] at h₂
  rw [w.active_decomposition hk hne hj hf c, map_add, map_add,
    w.data_step (mt (w.scaleKey hk).zero.mp hne),
    part, Pi.add_apply, Pi.add_apply, Pi.add_apply, add_assoc, add_sub_add_left_eq_sub,
    add_sub_right_comm]
  refine (norm_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  payfund []

end Job

end VorticityPreparation.LayerGeneration.Purify.Weave

end

end OAI.MathematicalPhysics.NavierStokes
