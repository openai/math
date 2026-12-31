module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorTheory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorRoughDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorUtilities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Solvability and uniqueness in powers (EInvert)

Here is the common inversion argument for nominal and rough problems,
given parametrix and forward properties (`Ready`) and an anchor in the
nominal case. It's an alternative to using classical Fredholm theory to
infer invertibility from right solvability. We work on all-axis histories
with exponential weights.

Roadmap:

* Finite iteration and then saturation yield solvability; for rough jobs
  we can even impose a past start.
* To rule out a kernel (even on prefixes), first get an **internal**
  test for existence of a counterexample.
* Rule out rough counterexamples with a past start by propagating the
  endpoint. This and the weight argument below exploit internality:
  we can step by positive increments even if tiny.
* Now use modulation. Full prefix uniqueness, rough: can impose a past
  start by modulating (extremely slowly) from 0 to 1. Nominal: use
  propagation in the exponential weight, via the anchor.
* Deduce rough a priori estimates (`rough_red`, `rough_c`). Show compatibility
  with shift/past agreement, select an internal inverse and conclude
  `nominal_inverse` for the unweighted problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open scoped Price
open Ep

/-! ## Internal tests and saturation -/

lemma eem (p : ℋ Prop) : Ev p ∨ Ev (¬ p) := Ev.or_iff.mp (Ev.all (em p))

/-- Internal version of the value tests, for detectability of uniqueness
failure as well as internal selection of solutions. -/
structure Test (E : Type) where
  has : E → Prop
  w : E → ℝ

section

variable {E F : Type} {t : ℋ (Test E)} {d : View K E}

/-- The internal test reproduces the domain and weight (so in
particular value bounds transfer, up to the usual power margins). -/
def Test.Fits (t : ℋ (Test E)) (d : View K E) :=
  (∀ y : ℋ E, d.has y ↔ Ev (t.has y)) ∧ Ev (d.w = t.w)

lemma Test.Fits.sat (h : Test.Fits t d) : Sat fun y : ℋ E => ¬ d.has y :=
  (Sat.ev (fun y => ¬ t.has y)).iff fun y => by rw [h.1, Ev.not_iff]

variable [Norm F]

def Test.bound [Cur] (t : Test E) (c : ℝ) (f : E → F) :=
  ∀ y, t.has y → ‖f y‖ ≤ |t.w y * K.val ^ c|

variable {f : ℋ (E → F)} {c c' : ℝ}

lemma Test.Fits.bd (h : Test.Fits t d) (b : Ev (t.bound c f)) : d.Bd c f := by
  intro y hy
  apply Gauge.Dom.of_le
  evt [(h.1 y).mp hy, h.2, b] with hy w b
  rw [w]
  exact b y hy

lemma Test.Fits.bound (h : Test.Fits t d) (b : d.Bd c f) (l : c < c') : Ev (t.bound c' f) := by
  apply Ev.forall_iff.mpr
  intro y
  refine Ev.imp_iff.mpr fun hy => ?_
  evt [h.2, b y ((h.1 y).mpr hy) (c'-c) (sub_pos.mpr l)] with w e
  rw [← w]
  refine e.trans (le_of_eq ?_)
  conv_lhs => lhs; rw [← abs_of_pos (Real.rpow_pos_of_pos K.pos _)]
  rw [← abs_mul, mul_left_comm, ← Real.rpow_add K.pos, sub_add_cancel]

end

structure Tests where
  bulk : Test (X 4)
  frame : Test ℤ
  scale : Test ℤ

namespace Tests

structure Fits (T : ℋ Tests) (d : SView) : Prop where
  bulk : Test.Fits T.bulk d.bulk
  frame : Test.Fits T.frame d.frame
  scale : Test.Fits T.scale d.scale

variable [Epoch] {ι : Type} [Fintype ι] {T : ℋ Tests} {d : SView}
variable {u : ℋ (State ι)} {c c' : ℝ}

def bound [Cur] (T : Tests) (c : ℝ) (u : State ι) :=
  T.bulk.bound c u.h ∧ T.frame.bound c u.F ∧ T.scale.bound c u.M

lemma Fits.bd (h : Fits T d) (b : Ev (T.bound c u)) : d.Bd c u where
  h := h.bulk.bd (b.mono (·.1))
  F := h.frame.bd (b.mono (·.2.1))
  M := h.scale.bd (b.mono (·.2.2))

lemma Fits.bound (h : Fits T d) (b : d.Bd c u) (l : c < c') : Ev (T.bound c' u) :=
  (h.bulk.bound b.h l).and ((h.frame.bound b.F l).and (h.scale.bound b.M l))

lemma Fits.sat_band (h : Fits T d) {n : ℕ} {x : ℝ} :
    Sat (fun u : ℋ (State ι) => d.Band n x c u) := by
  have h₁ := (View.sat_band (n := n) (x := x) (b := c) h.bulk.sat).comp
    (fun u : State ι => u.h)
  have h₂ := (View.sat_bd (b := c) h.frame.sat).comp (fun u : State ι => u.F)
  have h₃ := (View.sat_bd (b := c) h.scale.sat).comp (fun u : State ι => u.M)
  exact (h₁.and (h₂.and h₃)).iff fun _ =>
    ⟨fun b => ⟨b.1, b.2.1, b.2.2⟩, fun b => ⟨b.h, b.F, b.M⟩⟩

lemma Fits.sat_null (h : Fits T d) : Sat (fun u : ℋ (State ι) => d.Null u) := by
  refine (Sat.all (fun n : ℕ => h.sat_band (n := 0) (x := 1) (c := -(n : ℝ)))).iff ?_
  intro u
  refine ⟨fun b => (SView.null_iff_band 0 1).mpr (fun c => ?_), fun b n => b.band⟩
  obtain ⟨n, l⟩ := exists_nat_gt (-c)
  exact (b n).grow (neg_le.mpr l.le)

end Tests

section
variable [Epoch]

/-- Global tests (everywhere, not just on the cylinder). -/
def whole (γ : ℋ ℝ) : SView := ⟨globalV γ, streamV γ, streamV γ⟩

namespace Tests

def stream [Cur] (γ : ℝ) (p : ℤ → Prop := fun _ => True) : Test ℤ :=
  ⟨p, fun i => Real.exp (γ * mark i)⟩

def all [Cur] (γ : ℝ) : Tests where
  bulk := ⟨fun _ => True, fun x => Real.exp (γ * x 0)⟩
  frame := stream γ
  scale := stream γ

def workTests [Cur] (γ : ℝ) : Tests where
  bulk := ⟨fun x => x ∈ work 20, fun x => Real.exp (γ * x 0)⟩
  frame := stream γ
  scale := stream γ

def past [Cur] (γ t : ℝ) : Tests where
  bulk := ⟨fun x => x ∈ work 20 ∧ x 0 ≤ t, fun x => Real.exp (γ * x 0)⟩
  frame := stream γ fun i => earlyTime i ≤ t
  scale := stream γ fun i => scaleStamp i ≤ t

lemma all_fit (γ : ℋ ℝ) : Fits (all γ) (whole γ) := by
  constructor <;> exact ⟨fun _ => ⟨fun _ => Ev.all trivial, fun _ => trivial⟩, Ev.all rfl⟩

lemma zone_fit (γ : ℋ ℝ) : Fits (workTests γ) (zone γ) :=
  ⟨⟨fun _ => Iff.rfl, Ev.all rfl⟩, (all_fit γ).frame, (all_fit γ).scale⟩

lemma past_fit (γ t : ℋ ℝ) : Fits (past γ t) (zoneT γ t) := by
  constructor
  · exact ⟨fun _ => Ev.and_iff.symm, Ev.all rfl⟩
  all_goals exact ⟨fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩, Ev.all rfl⟩

end Tests

variable {j : Job} {γ : ℋ ℝ}

lemma sat_ok (a : Start j) : Sat (fun u : ℋ j.St => a.Ok γ u) :=
  .imp (X := j.St) (P := fun _ => a.ret) (.const _) (Tests.past_fit γ a.time).sat_null

/-! ## Right solvability -/

namespace Ready

variable [Ladder] {a : Start j} {x c : ℝ}
variable (h : Ready j γ)
include h

/-- Iterate the parametrix, spending the cheap budget on restarts. -/
lemma approx (n : ℕ) {g : ℝ} (bg : j.Budget x g) {f : ℋ j.St}
    (bf : (zone γ).Band j.order x c f) (zf : a.Ok γ f) :
    ∃ u : ℋ j.St, (zone γ).Band j.order (x + χ) (c+g) u ∧ a.Ok γ u ∧
      (zone γ).Band j.order (x + χ) (c+g-j.base-0.001*((n : ℝ)+1)) (f-j.L u) := by
  induction n generalizing x c g f with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_one]
    obtain ⟨u, d, ⟨bu, zu⟩, ⟨bd, _⟩, er⟩ := h.param a bg bf zf (c+g-j.base-0.001)
    exact ⟨_, bu, zu, er.of_sub (bd.widen bg.1.le_step)⟩
  | succ n ih =>
    obtain ⟨u, d, ⟨bu, zu⟩, ⟨bd, zd⟩, er⟩ :=
      h.param a bg bf zf (c+g-j.base-0.001*((↑(n+1 : ℕ) : ℝ)+1))
    have bg' : j.Budget eps0 j.base := ⟨j.cheap, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨v, bv, zv, er'⟩ := ih bg' bd zd
    have w : eps0 + χ ≤ x + χ := by price only [bg.1.1]
    have nn := h.add (bu.cap.mono bg.1.step) (bv.cap.mono bg'.1.step)
    refine ⟨u + v, bu.add ((bv.widen w).grow (by price only)), zu.add zv, ?_⟩
    refine ((er.add ((er'.widen w).grow (by push_cast; price only))).sub nn.band).congr ?_
    evt []
    abel

/-- Right solvability. Saturate to solve without error, then
recover the input cap without losing the budget. -/
lemma solve [Ground] (r : j.Range x) {f : ℋ j.St}
    (bf : (zone γ).Band j.order x c f) (zf : a.Ok γ f) :
    ∃ u : ℋ j.St, (zone γ).Band j.order x (c+j.loss) u ∧ a.Ok γ u ∧
      (zone γ).Null (j.L u-f) := by
  let P (n : ℕ) (u : ℋ j.St) :=
    (zone γ).Band j.order (x + χ) (c+j.loss) u ∧ a.Ok γ u ∧
    (zone γ).Band j.order (x + χ) (c+j.loss-j.base-0.001*((n : ℝ)+1)) (f-j.L u)
  have k := Tests.zone_fit γ
  have sat : ∀ n, Sat (P n) := fun _ =>
    k.sat_band.and ((sat_ok a).and (k.sat_band.comp (fun u : j.St => f-j.L u)))
  obtain ⟨u, pu⟩ := Sat.compact_nat sat (by
    intro n
    obtain ⟨u, b, z, er⟩ := h.approx n ⟨r, Or.inl rfl⟩ bf zf
    exact ⟨u, fun _ le => ⟨b, z, er.grow (by gcongr)⟩⟩)
  have b := (pu 0).1
  have er : (zone γ).Null (f-j.L u) := by
    refine (SView.null_iff_band j.order (x + χ)).mpr fun d => ?_
    obtain ⟨n, l⟩ := exists_nat_gt ((c+j.loss-j.base-d)*1000)
    exact (pu n).2.2.grow (by price only [l])
  have cap := h.sharp r.1 (b.cap.mono r.step) (bf.cap.of_null er)
  exact ⟨u, b.renew cap (zone_reg h.toWeight), (pu 0).2.1, er.symm⟩

end Ready

/-! ### Extension from prefix; solvability there -/

lemma everywhere : (zone γ).Sub (whole γ) :=
  ⟨fun _ _ => ⟨trivial, .refl⟩, .refl, .refl⟩

lemma past_mono {s t : ℋ ℝ} (l : Ev (s ≤ t)) :
    (zoneT γ s).Sub (zoneT γ t) where
  bulk := through_mono l
  frame _ hi := ⟨⟨hi.1, (hi.2.and l).mono fun k => k.1.trans k.2⟩, .refl⟩
  scale _ hi := ⟨⟨hi.1, (hi.2.and l).mono fun k => k.1.trans k.2⟩, .refl⟩

namespace Start

/-- An internal version of the retarded condition (on global representatives). -/
def later (a : Start j) [Cur] (u : j.St) : Prop :=
  a.ret → (∀ y : X 4, y 0 ≤ a.time → u.h y = 0) ∧
    (∀ i, earlyTime i ≤ a.time → u.F i = 0) ∧
    (∀ i, scaleStamp i ≤ a.time → u.M i = 0)

variable [Ground] {a : Start j} {u : ℋ j.St} {x : ℝ}

lemma later_ok (z : Ev (a.later u)) (w : Weight γ) (hu : (zone γ).Cap x u) : a.Ok γ u := by
  intro r
  constructor
  · refine (past_reg w _).null (hu.through _).h (fun _ y hy => ?_)
    exact Gauge.Dom.zero.congr ((hy.2.and z).mono fun k => ((k.2 r).1 y k.1).symm)
  · exact fun _ i hi => Gauge.Dom.zero.congr
      ((hi.2.and z).mono fun k => ((k.2 r).2.1 i k.1).symm)
  · exact fun _ i hi => Gauge.Dom.zero.congr
      ((hi.2.and z).mono fun k => ((k.2 r).2.2 i k.1).symm)

variable {t : ℋ ℝ} {c : ℝ}

omit [Ground] in
lemma stream {E : Type} [NormedAddCommGroup E]
    {stamp : ℋ (ℤ → ℝ)} {f : ℋ (ℤ → E)}
    (b : ((streamV γ).stampThrough stamp t).Bd c f)
    (z : a.ret → ((streamV γ).stampThrough stamp a.time).Tiny f) :
    ∃ g : ℋ (ℤ → E), (streamV γ).Bd c g ∧
      ((streamV γ).stampThrough stamp t).Tiny (g-f) ∧
      Ev (a.ret → ∀ i, stamp i ≤ a.time → g i = 0) := by
  let P : ℋ (ℤ → Prop) := fun i => stamp i ≤ t ∧ (a.ret → ¬ stamp i ≤ a.time)
  classical
  let g : ℋ (ℤ → E) := fun i => if P i then f i else 0
  refine ⟨g, ?_, ?_, Ev.all ?_⟩
  · intro i hi
    rcases eem (P i) with h | h
    · exact (b i ⟨hi, h.mono (·.1)⟩).congr (h.mono fun h => (ite_eq_left h).symm)
    · exact Gauge.Dom.zero.congr (h.mono fun h => (ite_eq_right h).symm)
  · intro d i hi
    rcases eem (P i) with h | h
    · exact Gauge.Dom.zero.congr (h.mono fun h => (sub_eq_zero.mpr (ite_eq_left h)).symm)
    · have k : Ev (a.ret ∧ stamp i ≤ a.time) := by
        evt [hi.2, h] with k h
        simpa [P, k] using h
      exact (z (Ev.const_iff.mp (k.mono (·.1))) d i ⟨hi.1, k.mono (·.2)⟩).neg.congr
        (h.mono fun h => by simp [g, h])
  · exact fun r i hi => ite_eq_right (fun p => p.2 r hi)

/-- Extend data from prefix, arranging any required zero past literally. -/
lemma extend {n : ℕ} (w : Weight γ)
    (b : (zoneT γ t).Band n x c u) (z : a.Ok γ u) :
    ∃ v : ℋ j.St, (whole γ).Band n x c v ∧ (zoneT γ t).Null (v-u) ∧ Ev (a.later v) := by
  have d := (full_domain w at20).through t
  obtain ⟨g, bg, eg, zg⟩ := d.extend_zero b.h a.ret (fun r =>
    (z r).h.restrict ((((zone γ).prefix_sub t).through a.time).bulk))
  obtain ⟨f, bf, ef, zf⟩ := stream b.F (fun r => (z r).F)
  obtain ⟨m, bm, em, zm⟩ := stream b.M (fun r => (z r).M)
  refine ⟨(g, f, m), ⟨bg, bf, bm⟩, ⟨eg, ef, em⟩, ?_⟩
  evt [zg, zf, zm]
  exact fun r => ⟨zg r, zf r, zm r⟩

end Start

variable {u v : ℋ j.St} {t : ℋ ℝ}

lemma Ready.sub (h : Ready j γ)
    (cu : (zone γ).Cap j.top u) (cv : (zone γ).Cap j.top v) :
    (zone γ).Null (j.L (u-v) - (j.L u-j.L v)) := by
  apply (h.add (cu.sub cv) cv).neg.congr
  evt []
  rw [sub_add_cancel]
  abel

lemma Ready.past_congr (h : Ready j γ)
    (cu : (zone γ).Cap j.top u) (cv : (zone γ).Cap j.top v)
    (d : (zoneT γ t).Null (u-v)) :
    (zoneT γ t).Null (j.L u-j.L v) :=
  ((h.sub cu cv).symm.through t).of_sub (h.past (cu.sub cv) d)

/-- Global witness solving through t; band bound on f only required
through t. The start requirement is separate. -/
lemma Ready.solve_past [Ground] [Ladder] (h : Ready j γ) {a : Start j}
    {x c : ℝ} (r : j.Range x) {f : ℋ j.St}
    (bf : (zoneT γ t).Band j.order x c f) (zf : a.Ok γ f) :
    ∃ u : ℋ j.St, (zone γ).Band j.order x (c+j.loss) u ∧ a.Ok γ u ∧
      (zoneT γ t).Null (j.L u-f) := by
  obtain ⟨g, bg, eg, zg⟩ := Start.extend h.toWeight bf zf
  have b := bg.restrict everywhere
  obtain ⟨u, bu, zu, e⟩ := h.solve r b (Start.later_ok zg h.toWeight b.cap)
  exact ⟨u, bu, zu, (e.through _).trans eg⟩

/-! ## Testing uniqueness -/

/-- Prefix kernel counterexample exists (respecting the start).
The state must be capped globally on the cylinder, but the homogeneous
equation only tested through t. -/
def Failure (a : Start j) (γ t : ℋ ℝ) : Prop :=
  ∃ u : ℋ j.St, (zone γ).Cap j.top u ∧ a.Ok γ u ∧
    (zoneT γ t).Null (j.L u) ∧ ¬ (zoneT γ t).Null u

namespace Ready

def smoothen [Cur] (u : j.St) : j.St := (soften 1 u.h, u.F, u.M)

/-- An internal detector: prescribe a continuous (in the field component)
representative bounded at values (with weights), and causally smooth to
test states with a cap *without* needing an external predicate. -/
def Detects (a : Start j) [Cur] (γ t : ℝ) :=
  ∃ u : j.St, Continuous u.h ∧ (Tests.all γ).bound 1 u ∧ a.later u ∧
    (Tests.past γ t).bound (-3-j.loss-j.order) (j.L (smoothen u)) ∧
    ¬ (Tests.past γ t).bound (-1) (smoothen u)

lemma continuous_low {c : ℝ} :
    (globalV γ).Low 0 c u.h ↔ Ev (Continuous u.h) ∧ (globalV γ).Bd c u.h := by
  constructor
  · intro b
    refine ⟨?_, b.bd⟩
    simp only [continuous_iff_continuousAt]
    apply Ev.forall_iff.mpr
    intro y
    exact (b.uc y trivial 0 le_rfl).mono fun k => k.continuousAt
  · rintro ⟨co, b⟩
    refine View.Low.intro (fun y _ => ?_) (fun w l => ?_)
    · intro n l
      have en : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast l)
      subst n
      exact co.mono fun k => (contDiff_zero.mpr k).contDiffAt
    · rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l)]
      exact b

variable {a : Start j}

lemma later_smoothen (z : Ev (a.later u)) : Ev (a.later (smoothen u)) := by
  by_cases r : a.ret
  · have s := soften.zero (z.mono fun k => (k r).1) 1
    exact (s.and z).mono fun k _ => ⟨k.1, (k.2 r).2⟩
  · exact Ev.all (fun hr => False.elim (r hr))

variable [Ladder] [Ground] (h : Ready j γ)
include h

/-- Detector is sound: renew the tiny defect, correct via solvability.
The correction is too small to erase the detected value. -/
lemma detected (p : Ev (Detects a γ t)) : Failure a γ t := by
  obtain ⟨v, p⟩ := Ev.exists_iff.mp p
  simp only [Ev.and_iff, Ev.not_iff] at p
  obtain ⟨co, b, z, bL, n⟩ := p
  let u : ℋ j.St := smoothen v
  have w := h.toWeight
  have r : j.Range 1 := ⟨by price, j.one_le_limit⟩
  have c : (zone γ).Cap 1 u := by
    have bv := (Tests.all_fit γ).bd b
    have bu : (whole γ).Band 0 1 1 u :=
      ⟨soften.low_band w.nonneg (continuous_low.mpr ⟨co, bv.h⟩) 1, bv.F, bv.M⟩
    exact bu.cap.restrict everywhere
  have cu := c.mono r.le_top
  have zu := Start.later_ok (later_smoothen z) w c
  have zl := zu.forward cu h.toForward
  have bl : (zoneT γ t).Band j.order 1 (-3-j.loss) (j.L u) := by
    have cl := (h.cap r.1 r.le_top c).through t
    have b0 := ((Tests.past_fit γ t).bd bL).renew cl (past_reg w _)
    refine (b0.trade _).grow ?_
    simp only [Nat.sub_zero, max_eq_left zero_le_one, mul_one, sub_add_cancel, le_refl]
  obtain ⟨y, by', zy, e⟩ := h.solve_past r bl zl
  have cy := by'.cap.mono r.le_top
  refine ⟨u-y, cu.sub cy, zu.sub zy, ?_, fun null => n ?_⟩
  · exact ((h.sub cu cy).through _).of_sub e.symm
  · have b := (by'.restrict ((zone γ).prefix_sub t)).of_null null.symm
    exact (Tests.past_fit γ t).bound b.bd (by price only)

omit [Ladder] in
/-- A counterexample can be sharpened and normalized (on the prefix). -/
lemma normalized (f : Failure a γ t) :
    ∃ u : ℋ j.St, (zone γ).Cap j.top u ∧ a.Ok γ u ∧ (zoneT γ t).Null (j.L u) ∧
      (zoneT γ t).Band 0 eps0 0 u ∧ ¬ (zoneT γ t).Bd (-1) u := by
  obtain ⟨v, cv, z, l, n⟩ := f
  have cp := h.sharp_past le_rfl cv l.cap
  obtain ⟨c, b, nb⟩ : ∃ c, (zoneT γ t).Bd c v ∧ ¬ (zoneT γ t).Bd (c-1) v := by
    by_contra! descend
    exact n (SView.Null.of_improves cp (past_reg h.toWeight t) descend)
  let r : ℋ ℝ := K.val ^ (-c)
  have k : K.Mag (-c) r := K.pow_mag _
  have kr := k.bd.modt
  refine ⟨r • v, cv.const_smul kr, fun hr => (z hr).const_smul kr, ?_, ?_, ?_⟩
  · exact ((h.smul h.toWeight cv kr).through t).of_sub (l.const_smul kr)
  · exact ((b.const_smul k.bd).mono (neg_add_cancel c).le).renew (cp.const_smul kr)
      (past_reg h.toWeight _)
  · intro bb
    have b := (bb.const_smul k.lo.inv).mono (show - -c + -1 ≤ c-1 by simp [sub_eq_add_neg])
    exact nb (b.congr (k.lo.ne_zero.mono fun hh => inv_smul_smul₀ hh _))

/-- Internality for varying rate or endpoint. To detect any failure,
normalize, extend from the endpoint and smooth: here `v` as an input
to the detector, `smoothen v` giving the same history in powers there. -/
lemma internal_iff : Failure a γ t ↔ Ev (Detects a γ t) := by
  refine ⟨fun f => ?_, h.detected⟩
  obtain ⟨u, c, z, l, b, n⟩ := h.normalized f
  have w := h.toWeight
  obtain ⟨v, bv, e, zv⟩ := Start.extend w b z
  have err : (whole γ).Null (smoothen v - v) := by
    refine ⟨soften.error w.nonneg bv.h.cap (by price), ?_, ?_⟩
    all_goals exact fun _ _ _ => Gauge.Dom.zero.congr (Ev.all (sub_self _).symm)
  have cv := ((bv.of_null err.symm).restrict everywhere).cap.mono j.eps_le_top
  have ev := ((err.restrict everywhere).through t).trans e
  have lv := (h.past_congr cv c ev).of_sub l
  refine Ev.of_ex ⟨v, ?_⟩
  simp only [Ev.and_iff, Ev.not_iff]
  have d := Tests.past_fit γ t
  refine ⟨(continuous_low.mp bv.h.low).1, (Tests.all_fit γ).bound bv.bd zero_lt_one, zv,
    d.bound lv.bd (sub_one_lt _), fun bb => n ?_⟩
  exact (ev.symm.bd.add (d.bd bb)).congr (Ev.all (sub_add_cancel ..))

end Ready

end

section

/-! ## Persistence -/

lemma persist_real (P : ℝ → Prop) {a b d : ℝ} (le : a ≤ b) (pos : 0 < d)
    (step : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y - x ≤ d → P x → P y)
    (start : P a) : P b := by
  have aux (n : ℕ) : P (min b (a + n*d)) := by
    induction n with
    | zero => rwa [Nat.cast_zero, zero_mul, add_zero, min_eq_right le]
    | succ n ih =>
      rw [Nat.cast_succ]
      exact step _ _ (by price) (by price) (min_le_left ..) (by price) ih
  obtain ⟨n, h⟩ := exists_nat_gt ((b-a)/d)
  simpa only [min_eq_left (sub_le_iff_le_add'.mp ((div_lt_iff₀ pos).mp h).le)] using aux n

/-- Propagation in internally many steps. -/
lemma persist (P : ℋ (ℝ → Prop)) {a b d : ℋ ℝ} (le : Ev (a ≤ b)) (pos : Ev (0 < d))
    (step : ∀ x y : ℋ ℝ, Ev (a ≤ x) → Ev (x ≤ y) → Ev (y ≤ b) →
      Ev (y-x ≤ d) → Ev (P x) → Ev (P y)) (start : Ev (P a)) : Ev (P b) := by
  have s : Ev (∀ x y, a ≤ x → x ≤ y → y ≤ b → y-x ≤ d → P x → P y) := by
    simpa only [Ev.forall_iff, Ev.imp_iff] using step
  evt [le, pos, s, start]
  exact persist_real P le pos s start

/-! ### Through-time uniqueness (rough, retarded) -/

variable [Epoch] {j : Job} {γ : ℋ ℝ}

lemma rough_streams (r : j.rough) {u : ℋ j.St} {d : SView} (l : d.Null (j.L u)) :
    d.frame.Tiny u.F ∧ d.scale.Tiny u.M := by
  cases j
  · cases r
  all_goals exact ⟨l.F, l.M⟩

namespace Ready

variable [Ground] [Ladder] {a : Start j} {t : ℋ ℝ}

/-- Rough failure necessarily persists to a slightly earlier endpoint.
Otherwise the state is null through s. Extend from t with this past start
and smooth; the resulting strict delay covers up to t. (Streams don't
matter by the equation.) -/
lemma earlier (h : Ready j γ) (r : j.rough) (f : Failure a γ t)
    {s : ℋ ℝ} (le : Ev (s ≤ t)) (l : Ev (t - s ≤ soften.delay 1)) :
    Failure a γ s := by
  obtain ⟨u, c, z, e, n⟩ := f
  refine ⟨u, c, z, e.restrict (past_mono le), fun zero => n ?_⟩
  obtain ⟨F, M⟩ := rough_streams r e
  refine ⟨?_, F, M⟩
  have w := h.toWeight
  have dom := (full_domain w at20).through t
  have cp := h.sharp_past le_rfl c e.cap
  obtain ⟨_, b⟩ := cp.h
  obtain ⟨v, _, _, err, lag⟩ := dom.smooth_extend b True (t := s)
    (fun _ => zero.h.restrict fun _ hy => ⟨⟨hy.1.1, hy.2⟩, .refl⟩)
    (show max eps0 0 < 1 by price)
  have tiny : (zoneT γ t).bulk.Null v := by
    refine View.Null.of_off fun y hy => ?_
    evt [lag trivial, hy.2, l] with lag yt lt
    exact fun e => (yt.trans (sub_le_iff_le_add'.mp lt)).not_gt (lag e)
  exact (tiny.sub err).congr (Ev.all (sub_sub_cancel ..))

lemma retarded (h : Ready j γ) (r : a.ret) : ¬ Failure a γ t := by
  have first (q : ℋ ℝ) (l : Ev (q ≤ a.time)) : ¬ Failure a γ q := by
    rintro ⟨_, _, z, _, n⟩
    exact n ((z r).restrict (past_mono l))
  rcases Ev.or_iff.mp (Ev.all (le_total t a.time)) with le | le
  · exact first _ le
  have test (s : ℋ ℝ) : Ev (¬ Detects a γ s) ↔ ¬ Failure a γ s :=
    Ev.not_iff.trans (not_congr h.internal_iff.symm)
  refine (test t).mp (persist (fun s => ¬ Detects a γ s) le (soften.delay_pos 1) ?_
    ((test _).mpr (first _ (Ev.all le_rfl))))
  intro x y _ le' _ l hx
  exact (test y).mpr fun f => (test x).mp hx (h.earlier (a.ok r) f le' l)

end Ready

end

/-! ## The two modulations

Both are profiles composed with an affine time of negligible speed.
We handle the exponential profile (change of rate), and compactly
supported profiles (cutoff). -/

namespace Profile

open scoped ContDiff

variable {δ a p : ℋ ℝ} {f : ℝ → ℝ}

-- Explicit lambdas/`@` conventions here avoid eta-expanding indices in
-- the predicates used for dependent cases.

/-- Profile admissibility at speed a and center p for weight δ. -/
inductive OK (a : ℋ ℝ) : (δ p : ℋ ℝ) → (ℝ → ℝ) → Prop where
  | wind : @OK @a @a (fun [Cur] => 0) Real.exp
  | bump {p : ℋ ℝ} {f} : ContDiff ℝ ∞ f → HasCompactSupport f → @OK @a (fun [Cur] => 0) @p f

variable (h : @OK @a @δ @p f)
include h

lemma smooth : ContDiff ℝ ∞ f := by
  cases h with
  | wind => exact Real.contDiff_exp
  | bump s _ => exact s

lemma derivative : OK a δ p (deriv f) := by
  cases h with
  | wind => rw [Real.deriv_exp]; exact .wind
  | bump s c => exact .bump (s.of_le (by simp) |>.deriv') c.deriv

lemma bd : (globalV δ).Bd 0 (fun x => f (a*(x 0-p))) := by
  intro y _
  change K.g.Dom (f (a*(y 0-p))) (Real.exp _ * K.val ^ (0 : ℝ))
  simp only [Real.rpow_zero, mul_one]
  cases h with
  | wind =>
    simp only [sub_zero]
    exact .refl
  | bump s c =>
    simp only [zero_mul, Real.exp_zero]
    obtain ⟨C, b⟩ := c.exists_bound_of_continuous s.continuous
    exact (Gauge.Dom.const C).mono_left (Ev.all ((b _).trans (le_abs_self C)))

omit h in
lemma exp_change (r x y : ℝ) (l : |r*(x-y)| ≤ 1) :
    ‖Real.exp (r*x) - Real.exp (r*y)‖ ≤ Real.exp (r*x) * (2 * ‖r*(x-y)‖) := by
  rw [norm_sub_rev, Real.norm_eq_abs, show r*y = r*x + -(r*(x-y)) by ring,
      Real.exp_add, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simpa only [abs_neg, Real.norm_eq_abs] using Real.abs_exp_sub_one_le
    (show |-(r*(x-y))| ≤ 1 by rwa [abs_neg])

lemma near_bound : ∃ C : ℝ, Ev (∀ x y, |a*(x-y)| ≤ 1 →
    ‖f (a*(x-p)) - f (a*(y-p))‖ ≤ Real.exp (δ*x) * (C * ‖a*(x-y)‖)) := by
  cases h with
  | wind =>
    refine ⟨2, Ev.all ?_⟩
    intro _ x y l
    rw [sub_zero, sub_zero]
    exact exp_change _ x y l
  | bump s c =>
    obtain ⟨C, b⟩ := c.deriv.exists_bound_of_continuous
      ((s.of_le (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)).deriv').continuous
    refine ⟨C, Ev.all ?_⟩
    intro _ x y _
    rw [zero_mul, Real.exp_zero, one_mul, show a*(x-y) = a*(x-p) - a*(y-p) by ring]
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => s.differentiable (by simp) z) (fun z _ => b z)
      (convex_univ) (Set.mem_univ _) (Set.mem_univ _)

omit h in
lemma pd_eq {g : ℝ → ℝ} (s : ContDiff ℝ ∞ g) (A P R : ℝ) (i : Fin 4) (x : X 4) :
    pd i (fun y : X 4 => g (A*(y 0-P))-R) x =
      (A * axis (X 4) i 0) * deriv g (A*(x 0-P)) := by
  let e : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have he := ((e.hasFDerivAt (x := x)).sub_const P).const_smul A
  have hf := ((s.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp x he).sub_const R
  exact congrArg (fun L : X 4 →L[ℝ] ℝ => L (axis (X 4) i)) hf.fderiv

/-- A value bound for this profile (minus a constant) automatically
holds through any order: each first derivative already gives a
negligible multiplier on another profile. -/
lemma low (ha : K.Negl a) (m : ℕ) {d : View K (X 4)} (sub : d.Sub (globalV δ))
    {r : ℋ ℝ} {c : ℝ} (b : d.Bd c (fun x => f (a*(x 0-p))-r)) :
    d.Low m c (fun x => f (a*(x 0-p))-r) := by
  induction m using Nat.strong_induction_on generalizing f d r c with
  | h m ih =>
    have s := smooth h
    refine View.Low.intro (fun x _ n _ => ?_) (fun w len => ?_)
    · evt []
      have q : ContDiff ℝ ∞ (fun x : X 4 => f (a*(x 0-p))-r) := by fun_prop
      exact (q.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    induction w using List.reverseRecOn with
    | nil => exact b
    | append_singleton w i _ =>
      have lt : w.length < m := by simpa using len
      have l := ih _ lt (derivative h) .refl (r := 0)
        (by simp only [sub_zero]; exact bd (derivative h))
      have k := (l.restrict sub).const_mul
        ((ha.mul_modt (K.const_bd (axis (X 4) i 0)).modt) c)
      simp only [sub_zero, add_zero] at k
      have el : d.Low w.length c (pd i (fun x => f (a*(x 0-p))-r)) :=
        k.congr (Ev.all (funext fun _ => (pd_eq s a p r i _).symm))
      simp only [pds_append]
      exact el.jet w le_rfl

lemma modulator (ha : K.Negl a) : Modulator δ (fun t => f (a*(t-p))) := by
  constructor
  · refine ⟨0, View.band_slow_iff.mpr fun m => ?_⟩
    have k := low h ha m .refl (r := 0) (by simp only [sub_zero]; exact bd h)
    simpa only [sub_zero] using k
  · intro t C m c
    refine low h ha m ?_ ?_
    · exact fun _ _ => ⟨trivial, .refl⟩
    intro x hx
    have mx : K.Modt (x 0-t) :=
      (((K.const_bd C).mul K.log_mag.bd).mono_left
        (hx.2.mono fun l => l.trans (le_abs_self _))).modt
    have q := ha.mul_modt mx
    obtain ⟨D, b⟩ := near_bound h
    have k := ((K.const_bd D).modt.mul_negl q.norm) c
    refine ((Gauge.Dom.refl (a := Real.exp (δ * x 0))).mul k.dom).mono_left ?_
    evt [b, q (-1) 0 (by norm_num)] with b arg
    rw [Real.rpow_zero] at arg
    exact (b _ _ arg).trans (le_abs_self _)

end Profile

lemma wind_mod {δ : ℋ ℝ} (h : K.Negl δ) : Modulator δ (fun t => Real.exp (δ*t)) := by
  simpa only [sub_zero] using Profile.modulator .wind h

lemma tiny_pos : ∃ d : ℋ ℝ, Ev (0 < d) ∧ K.Negl d := by
  refine ⟨K.val ^ (-K.val), Ev.all (Real.rpow_pos_of_pos K.pos _), fun b => .of_le ?_⟩
  evt [K.large (-b)] with l
  rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (neg_le.mpr l)

/-- Slow cutoff for testing near time p. -/
lemma cutoff (p : ℋ ℝ) :
    ∃ (s : ℋ ℝ) (m : ℋ (ℝ → ℝ)), Modulator 0 m ∧
      Ev (m p = 1) ∧ Ev (∀ t, t ≤ s → m t = 0) := by
  obtain ⟨a, pos, k⟩ := tiny_pos
  let f : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  refine ⟨p - a⁻¹, fun t => f (a*(t-p)),
    Profile.modulator (.bump f.contDiff f.hasCompactSupport) k, ?_, ?_⟩
  · evt []
    simp only [sub_self, mul_zero]
    exact f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  · evt [pos]
    intro t l
    apply f.zero_of_le_dist
    rw [dist_zero_right]
    refine le_trans ?_ (neg_le_abs _)
    change 1 ≤ -(a*(t-p))
    price only [l, pos]

section

/-! ## Uniqueness via modulation -/

variable [Epoch] {j : Job} {γ γ' t : ℋ ℝ} {m : ℋ (ℝ → ℝ)} {u : ℋ j.St}

lemma mod_null (p : Modulator (γ'-γ) m) (n : (zoneT γ t).Null u) :
    (zoneT γ' t).Null (modState m u) :=
  Table.null p n

lemma Ready.mod_kernel (h : Ready j γ) (w : Weight γ') (p : Modulator (γ'-γ) m)
    (cu : (zone γ).Cap j.top u) (l : (zoneT γ t).Null (j.L u)) :
    (zone γ').Cap j.top (modState m u) ∧
      (zoneT γ' t).Null (j.L (modState m u)) :=
  ⟨Table.cap p cu, ((h.modulate w p cu).through _).of_sub (mod_null p l)⟩

/-- Rough job: to test at x, modulate from 0 to 1. We can undo
the modulation at x after proving the modulated solution vanishes,
by retarded uniqueness. -/
lemma Ready.rough_unique [Ground] [Ladder] (h : Ready j γ) (r : j.rough) :
    prefixUnique j γ := by
  intro t u cu l
  obtain ⟨F, M⟩ := rough_streams r l
  refine ⟨(past_reg h.toWeight t).null (cu.through t).h ?_, F, M⟩
  intro c x hx
  obtain ⟨s, m, p, one, z⟩ := cutoff (x 0)
  have p' : Modulator (γ - γ) m := by simp only [sub_self]; exact p
  obtain ⟨cv, e⟩ := h.mod_kernel h.toWeight p' cu l
  let a : Start j := ⟨true, min s t, fun _ => r⟩
  have n : (zoneT γ t).Null (modState m u) := by
    by_contra n
    refine h.retarded (a := a) rfl ⟨_, cv, fun _ => ?_, e, n⟩
    have e' := e.restrict (past_mono (s := a.time) (Ev.all (min_le_right ..)))
    obtain ⟨f, g⟩ := rough_streams r e'
    refine ⟨(past_reg h.toWeight _).null (cv.through _).h ?_, f, g⟩
    intro _ y hy
    refine Gauge.Dom.zero.congr ?_
    evt [hy.2, z] with hy z
    change 0 = m (y 0) • u.h y
    rw [z _ (hy.trans (min_le_left ..)), zero_smul]
  refine (n.bd.h x hx).congr ?_
  evt [one]
  change m (x 0) • u.h x = _
  rw [one, one_smul]

lemma unwind [Cur] (a b : ℝ) (v : j.St) :
    modState (fun t => Real.exp ((a-b)*t)) (modState (fun t => Real.exp ((b-a)*t)) v) = v := by
  unfold modState modField modStream
  simp only [State.h, State.F, State.M, smul_smul,
    ← Real.exp_add, ← add_mul, sub_add_sub_cancel, sub_self, zero_mul,
    Real.exp_zero, one_smul, Prod.mk.eta]

lemma Ready.wind (h : Ready j γ) (w : Weight γ') (n : K.Negl (γ'-γ)) :
    Failure ({} : Start j) γ t → Failure ({} : Start j) γ' t := by
  rintro ⟨_, cu, _, l, nz⟩
  obtain ⟨cv, e⟩ := h.mod_kernel w (wind_mod n) cu l
  refine ⟨_, cv, Start.always, e, fun z => nz ?_⟩
  have n' : K.Negl (γ-γ') := n.neg.congr (Ev.all (neg_sub ..))
  exact (mod_null (wind_mod n') z).congr (Ev.all (unwind ..))

/-- Unweighted nominal uniqueness via continuation in weight. -/
lemma nominal_unique [Ground] [Ladder]
    (h : ∀ r : ℋ ℝ, Weight r → Ready .nominal r) (ha : Anchor) :
    prefixUnique .nominal 0 := by
  intro t u cu l
  by_contra n
  obtain ⟨d, pos, nd⟩ := tiny_pos
  obtain ⟨r, w, unique⟩ := ha
  let a : Start .nominal := {}
  have wgt (x : ℋ ℝ) (lo : Ev (0 ≤ x)) (hi : Ev (x ≤ r)) : Weight x := by
    obtain ⟨A, b⟩ := w.bounded
    exact ⟨lo, A, (hi.and b).mono fun k => k.1.trans k.2⟩
  have f : Failure a r t := by
    refine (h _ w).internal_iff.mpr <| persist (fun x => Ready.Detects a x t) w.nonneg pos ?_
      ((h _ Weight.zero).internal_iff.mp ⟨u, cu, Start.always, l, n⟩)
    intro x y lo le hi gap fail
    have wx := wgt x lo ((le.and hi).mono fun k => k.1.trans k.2)
    have wy := wgt y ((lo.and le).mono fun k => k.1.trans k.2) hi
    have tiny : K.Negl (y-x) := by
      refine fun c => (nd c).mono_left ?_
      evt [le, gap]
      rw [Real.norm_of_nonneg (sub_nonneg.mpr le)]
      exact gap.trans (le_abs_self _)
    exact (h _ wy).internal_iff.mp ((h _ wx).wind wy tiny ((h _ wx).internal_iff.mpr fail))
  obtain ⟨_, c, _, e, z⟩ := f
  exact z (unique _ c e)

lemma Ready.diff_iff (h : Ready j γ) (unique : prefixUnique j γ) {v : ℋ j.St}
    (cu : (zone γ).Cap j.top u) (cv : (zone γ).Cap j.top v) :
    (zoneT γ t).Null (j.L u-j.L v) ↔ (zoneT γ t).Null (u-v) :=
  ⟨fun e => unique t (cu.sub cv) (((h.sub cu cv).through t).of_sub e), h.past_congr cu cv⟩

/-! ## Rough estimates -/

lemma Ready.rough [Ground] [Ladder] (h : Ready j γ) (rough : j.rough)
    {c x : ℝ} (r : j.Range x) (cu : (zoneT γ t).Cap j.top u)
    (b : (zoneT γ t).Band j.order x c (j.L u)) :
    (zoneT γ t).Band j.order x (c+j.loss) u := by
  obtain ⟨v, bv, _, ev⟩ := h.solve_past r b Start.always
  -- v solves with the estimate. For uniqueness we need a global history:
  -- extend u to g first.
  obtain ⟨_, bu⟩ := cu.band 0
  obtain ⟨g, bg, d, _⟩ := Start.extend h.toWeight bu Start.always
  have cg := bg.cap.restrict everywhere
  have e : (zoneT γ t).Null (j.L g - j.L v) :=
    (h.agree rough (cg.through t) d).trans ev.symm
  have n := (h.diff_iff (h.rough_unique rough) cg (bv.cap.mono r.le_top)).mp e
  exact (bv.restrict ((zone γ).prefix_sub t)).of_null (n.symm.trans d)

variable [Ladder] [Ground]

/-- Reduced a priori estimate from inversion inputs at just this rate. -/
public theorem rough_red (h : Ready .red γ) :
    RoughEstimate γ (law.linF gStar) := by
  intro t x c r u _ cap b
  have r : Job.red.Range x := r
  exact (h.rough rfl r (.field (cap.mono r.le_top)) ⟨b, .zero, .zero⟩).h

/-- Constraint analogue. -/
public theorem rough_c (h : Ready .c γ) :
    RoughEstimate γ (law.cF gStar) := by
  intro t x c r u _ cap b
  have r : Job.c.Range x := r
  exact (h.rough rfl r (.field (cap.mono r.le_top)) ⟨b, .zero, .zero⟩).h

end

section

/-! ## Synchronization

Agreement comparisons in macroscopic past (or at all times) are
equivalent to prefix Null comparisons. Thus we get the needed
synchronization of forward and inverse, using that forward respects
prefixes and shifts, and inverse is unique on prefixes. -/

variable [Epoch]

variable {u v : ℋ XState} {τ : RefTime}

lemma early_has (early : Ev (printTime false ∈ Set.Ioo 0 (Δ-1))) (i : ℋ ℤ) :
    τ.has (earlyTime i) ↔ τ.has (mark i) := by
  constructor
  · exact fun hi => hi.mono (early.mono fun h => le_add_of_nonneg_left h.1.le)
  · exact fun hi => hi.of_le (Δ-1) (early.mono fun h =>
      (add_comm (printTime false) _).le.trans (by gcongr; exact h.2.le))

lemma scale_has (i : ℋ ℤ) : τ.has (scaleStamp i) ↔ τ.has (mark i) :=
  ⟨fun hi => hi.of_le (-(Δ - 0.75)) (Ev.all (add_neg_cancel_right ..).ge),
   fun hi => hi.of_le _ (Ev.all le_rfl)⟩

variable [Ground]

lemma shift_band (k : ℋ ℤ) {c : ℝ}
    (b : (zone 0).Band 0 1 c u) : (zone 0).Band 0 1 c (shiftState k u) := by
  rw [zone.zero] at b ⊢
  refine ⟨b.h.translate ?_, fun _ _ => b.F _ trivial, fun _ _ => b.M _ trivial⟩
  intro y hy
  refine ⟨?_, .refl⟩
  obtain ⟨_, p⟩ := Ground.wedges.point
  change Ev (y ∈ work 20) at hy
  change Ev (y + X.cons (mark k) 0 ∈ work 20)
  evt [p, hy, at20] with p hy l
  exact ((p.work _ l).echo.int_mul k y).mpr hy

lemma shift_cap (k : ℋ ℤ) (b : (zone 0).Cap 1 u) :
    (zone 0).Cap 1 (shiftState k u) :=
  b.elim fun _ b => (shift_band k b).cap

lemma shift_null (k : ℋ ℤ) (n : (zone 0).Null (u-v)) :
    (zone 0).Null (shiftState k u - shiftState k v) :=
  (SView.null_iff_band 0 1).mpr fun _ => shift_band k n.band

omit [Epoch] [Ground] in
lemma bd_one {E : Type} [Norm E] {x : ℋ E} {c : ℝ} :
    K.Bd c x ↔ K.g.Dom x (1 * K.val ^ c) := by
  simp only [Scale.bd_iff_dom, one_mul]

lemma sync_iff (early : Ev (printTime false ∈ Set.Ioo 0 (Δ-1)))
    (cu : (zone 0).Cap 1 u) (cv : (zone 0).Cap 1 v) :
    τ.SyncState (workV 20) u v ↔
      ∀ t : ℋ ℝ, τ.has t → (zoneT 0 t).Null (u-shiftState τ.epochs v) := by
  constructor
  · intro s t ht
    have cp := ((cu.sub (shift_cap τ.epochs cv)).through t).h
    refine ⟨(past_reg Weight.zero _).null cp ?_, ?_, ?_⟩ <;> (unfold zoneT; rw [zone.zero])
    · intro c x hx
      exact bd_one.mp (s.h x hx.1 (ht.mono hx.2) c)
    · intro c i hi
      exact bd_one.mp (s.F i ((early_has early i).mp (ht.mono hi.2)) c)
    · intro c i hi
      exact bd_one.mp (s.M i ((scale_has i).mp (ht.mono hi.2)) c)
  · unfold zoneT
    rw [zone.zero]
    intro n
    constructor
    · intro x hx t c
      exact bd_one.mpr ((n _ t).bd.h x ⟨hx, Ev.all le_rfl⟩)
    · intro i t c
      exact bd_one.mpr ((n _ ((early_has early i).mpr t)).bd.F i ⟨trivial, Ev.all le_rfl⟩)
    · intro i t c
      exact bd_one.mpr ((n _ ((scale_has i).mpr t)).bd.M i ⟨trivial, Ev.all le_rfl⟩)

end

/-! ## Nominal inversion -/

variable [Epoch]

local notation "D" => (zone 0)
local notation "S" => (XState)
local notation "J" => (Job.nominal)
local notation "Sync" τ:arg => (RefTime.SyncState τ (workV 20))

variable {u v f g : ℋ S}

/-- Inputs at rate zero to conclude nominal inversion. -/
structure Kit : Prop where
  ready : Ready J 0
  unique : prefixUnique J 0
  shifts : ForwardShift
  early : Ev (printTime false ∈ Set.Ioo 0 (Δ-1))

/-- Graph of the would-be inverse: solution and source under cap 1.
We get a two-way map in powers (via existence and uniqueness).
In particular we can reason on this relation about both forward and
inverse respecting past/shift comparisons (`Solves.sync`). -/
structure Solves (u f : ℋ S) : Prop where
  cap : (D).Cap 1 u
  src : (D).Cap 1 f
  eq : (D).Null (nominal u-f)

lemma high (b : (D).Cap 1 u) : (D).Cap (J).top u :=
  b.mono (by rw [Job.nominal_top]; norm_num)

lemma Solves.add (k : Kit) (p : Solves u f) (q : Solves v g) :
    Solves (u+v) (f+g) :=
  ⟨p.cap.add q.cap, p.src.add q.src,
    (k.ready.add (high p.cap) (high q.cap)).trans
      ((p.eq.add q.eq).congr (Ev.all (sub_add_sub_comm ..)))⟩

lemma Solves.smul (k : Kit) (p : Solves u f) {r : ℋ ℝ} (hr : K.Modt r) :
    Solves (r • u) (r • f) :=
  ⟨p.cap.const_smul hr, p.src.const_smul hr,
    (k.ready.smul Weight.zero (high p.cap) hr).trans
      ((p.eq.const_smul hr).congr (Ev.all (smul_sub ..)))⟩

lemma Solves.agree (k : Kit) (p : Solves u f) (q : Solves v f) : (D).Null (u-v) :=
  SView.of_all_prefix fun t =>
    (k.ready.diff_iff k.unique (high p.cap) (high q.cap)).mp ((p.eq.trans q.eq.symm).through t)

variable [Ground]

lemma Solves.shift (k : Kit) (p : Solves u f) (i : ℋ ℤ) :
    Solves (shiftState i u) (shiftState i f) := by
  have e : ∀ {z : ℋ S}, (D).Cap 1 z → (D).Null
      (nominal (shiftState i z)-shiftState i (nominal z)) := by
    rw [zone.zero]
    exact fun c => k.shifts c i
  exact ⟨shift_cap i p.cap, shift_cap i p.src, (e p.cap).trans (shift_null i p.eq)⟩

lemma Solves.sync (k : Kit) (p : Solves u f) (q : Solves v g) {τ : RefTime} :
    (Sync τ) u v ↔ (Sync τ) f g := by
  rw [sync_iff k.early p.cap q.cap, sync_iff k.early p.src q.src]
  have r := q.shift k τ.epochs
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  rw [← k.ready.diff_iff k.unique (high p.cap) (high r.cap)]
  have e := p.eq.through t
  have e' := r.eq.through t
  exact ⟨fun n => (e.symm.trans n).trans e', fun n => (e.trans n).trans e'.symm⟩

variable [Ladder]

omit [Ground] [Ladder] in
lemma range {x : ℝ} (lo : eps0 ≤ x) (hi : x ≤ 1) : (J).Range x := ⟨lo, hi⟩

omit [Ground] in
lemma one : (J).Range 1 := range (by price) le_rfl

omit [Ground] in
lemma Kit.out (k : Kit) (c : (D).Cap 1 u) : Solves u (nominal u) :=
  ⟨c, k.ready.cap one.1 one.le_top c, SView.Null.zero.congr (Ev.all (sub_self _).symm)⟩

lemma Kit.into (k : Kit) {x c : ℝ} (r : (J).Range x) (b : (D).Band root x c f) :
    ∃ u : ℋ S, Solves u f ∧ (D).Band root x (c+(J).loss) u := by
  obtain ⟨u, bu, _, e⟩ := k.ready.solve r b Start.always
  exact ⟨u, ⟨bu.cap.mono r.2, b.cap.mono r.2, e⟩, bu⟩

lemma Solves.band (k : Kit) (p : Solves u f) {x c : ℝ}
    (r : (J).Range x) (b : (D).Band root x c f) :
    (D).Band root x (c+(J).loss) u := by
  obtain ⟨_, q, bv⟩ := k.into r b
  exact bv.of_null (q.agree k p)

/-! ### Internal selection

To retain an internal representative for the inverse, select solutions
by saturation. We use a relation that is a countable intersection of
internal relations, in spite of not having an absolute cost bound:
impose conditional bounds using the internal value size of the input. -/

/-- Internal R taking sources to solutions. No conditions imposed
outside the cap. -/
lemma Kit.selector (k : Kit) :
    ∃ R : ℋ (S → S), ∀ {s : ℋ S}, (D).Cap 1 s → Solves (R s) s := by
  let guard : ℋ (ℕ → S → Prop) := fun n s => (Tests.workTests 0).bound n s
  let cost (n : ℕ) := (n : ℝ) + ((root-0 : ℕ) : ℝ) * max 1 0 + (J).loss
  let P (s y : ℋ S) :=
    (D).Null (nominal y - s) ∧
    ∀ n : ℕ, Ev (guard n s) → (D).Band root 1 (cost n) y
  have fit := Tests.zone_fit 0
  -- Select a solution obeying the conditional bounds, whenever such exists.
  obtain ⟨R, h⟩ := Sat.selector (R := P) (by
    let X := S × S
    have q (n : ℕ) : Sat (fun v : ℋ X => Ev (guard n v.1) →
        (D).Band root 1 (cost n) v.2) :=
      Sat.imp (P := fun v : ℋ X => Ev (guard n v.1))
        ((Sat.ev (fun v : X => ¬ guard n v.1)).iff fun _ => Ev.not_iff)
        ((fit.sat_band (n := root) (x := 1) (c := cost n)).comp (fun v : X => v.2))
    exact (fit.sat_null.comp (fun v : X => nominal v.2 - v.1)).and (Sat.all q))
  -- Existence via the solves relation and the band estimates. Value tests
  -- suffice both to trigger and (via renewal) to justify the targets.
  refine ⟨R, fun {s} c => ?_⟩
  obtain ⟨a, b⟩ := c.band root
  obtain ⟨u, p, _⟩ := k.into one b
  obtain ⟨e, l⟩ := h s ⟨u, p.eq,
    fun n g => p.band k one (((fit.bd g).renew c (zone_reg Weight.zero)).trade _)⟩
  obtain ⟨n, gt⟩ := exists_nat_gt a
  exact ⟨(l n (fit.bound b.bd gt)).cap, c, e⟩

/-! ### Assembly -/

omit [Ground] in
lemma engine_map {L : ℋ (S → S)} {c : ℝ}
    (band : ∀ {u : ℋ S} {x b : ℝ}, (J).Range x → (D).Band root x b u →
      (D).Band root x (b+c) (L u))
    (add : ∀ {u v : ℋ S}, (D).Cap 1 u → (D).Cap 1 v →
      (D).Null (L (u+v)-(L u+L v)))
    (smul : ∀ {u : ℋ S} {r : ℋ ℝ}, (D).Cap 1 u → K.Modt r →
      (D).Null (L (r • u)-r • L u))
    (sync : ∀ {u v : ℋ S}, (D).Cap 1 u → (D).Cap 1 v → ∀ {τ : RefTime},
      (Sync τ) u v → (Sync τ) (L u) (L v)) :
    EngineMap c L := by
  have null {u : ℋ S} (n : (D).Null u) : (D).Null (L u) :=
    (SView.null_iff_band root 1).mpr fun a =>
      (band one (n.band (a := a-c))).grow (sub_add_cancel ..).le
  constructor <;> rw [← zone.zero]
  · exact fun lo hi _ => band (range lo hi)
  · intro x lo hi u b
    obtain ⟨_, p⟩ := b.band root
    exact (band (range lo hi) p).cap
  · exact @add
  · exact @smul
  · exact @sync
  · intro u v b n
    apply ((add n.cap (b.of_null n)).add (null n)).congr
    evt []
    rw [sub_add_cancel]
    abel
  · exact fun n => null n

lemma Kit.map (k : Kit) : EngineMap (0.001*b) nominal :=
  engine_map
    (fun r => k.ready.band r.1 r.le_top)
    (fun u v => k.ready.add (high u) (high v))
    (fun u => k.ready.smul Weight.zero (high u))
    (fun u v => ((k.out u).sync k (k.out v)).mp)

lemma Kit.inverse (k : Kit) : ∃ R : ℋ (S → S), EngineInverse R := by
  obtain ⟨R, h⟩ := k.selector
  refine ⟨R, k.map, engine_map ?_ ?_ ?_ ?_, ?_, ?_⟩
  · exact fun r c => (h (c.cap.mono r.2)).band k r c
  · exact fun c d => (h (c.add d)).agree k ((h c).add k (h d))
  · exact fun c d => (h (c.const_smul d)).agree k ((h c).smul k d)
  · exact fun c d => ((h c).sync k (h d)).mpr
  · rw [← zone.zero]
    exact fun c => (h c).eq
  · rw [← zone.zero]
    exact fun c => (h (k.out c).src).agree k (k.out c)

/-- Inputs imply nominal inversion. -/
public theorem nominal_inverse
    (h : ∀ γ : ℋ ℝ, Weight γ → Ready .nominal γ)
    (ha : Anchor) (hs : ForwardShift)
    (early : Ev (printTime false ∈ Set.Ioo 0 (Δ-1))) :
    ∃ R : ℋ (XState → XState), EngineInverse R :=
  Kit.inverse ⟨h _ Weight.zero, nominal_unique h ha, hs, early⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
