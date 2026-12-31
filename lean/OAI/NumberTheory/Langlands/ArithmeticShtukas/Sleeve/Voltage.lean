module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.ReactorLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Ohm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Provision

/-!
# Voltage

Given two local stations (`Joint`) in a loop, improve the ceiling
at an arbitrary entry and width with initial ceiling 1.
Work at the first station's resized pin, with unchanged ceiling
characterization (`Ohm`); there is a hot launch from there.
Choose a grid below both station thresholds. Alternate for
the remaining steps, strictly growing width but sustaining the boosts
and hence getting an armed provision; thus an approximate calendar,
so an improvement on effective objects by the Approx API. The
porosity argument extends it to all objects.

Thus (conditionally) the drop for active bronze pairs.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications PIT Supply Emission Years
open Reservoir UpperHalfPlane _root_.CategoryTheory
open scoped Water CloudYears

variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι} {A : ι → Cloud}
    {U : UFrame ι} [∀ i, QLinear (A i).C]

namespace Voltage
open Sweep (Rigging Grid)
open Auric.Inertial
variable [Probe.PricingAPI]

variable (K S A U) in
abbrev Pin := (x : Auric K S A U) × x.Inertial

variable {a b x : Pin K S A U} {d : ℕ} {R : Rigging} {T : ℚ}

/-- A local station. Incoming pin `a`, working pin `x`, outgoing pin `b`. -/
structure Joint (d : ℕ) (R : Rigging) (T : ℚ) (a x b : Pin K S A U) : Prop where
  side : b.2.Balanced
  spin : x.2.Calibrated
  caps (w c) : a.2.Ceiling w c ↔ x.2.Ceiling w c
  boost {v w} (lt : v < w) : ∃ F : (a.2.davit v).Act ⥤ (x.2.davit w).Act,
    ∃ i, Whirl F i 1 ∧ x.2.Boosted F
  lead {t} (neg : t ≤ T) (w) : x.2.Leads b.2 d R w t

def Phase (d : ℕ) (R : Rigging) (a b : Pin K S A U) := ∃ T x, Joint d R T a x b

private theorem armed (G : Grid)
    (spacing : ∀ n, G.label (n+1) ≤ G.label n - 1)
    (a : ℕ → Pin K S A U)
    (joints : ∀ n, ∃ T x, Joint G.d R T (a (n+1)) x (a n) ∧ G.label n ≤ T)
    (w : ℕ → Width) (ramp : ∀ n, n ≤ G.d + 4 → w (n+1) < w n)
    (μ : Mesh) (thin : μ.Thin) :
    Armed (fun n => (a n).2.davit (w n)) G μ R := by
  constructor
  · obtain ⟨_, _, j, _⟩ := joints 0
    obtain ⟨C, m⟩ := j.side.bounded
    have c : (a 0).2.Ceiling (w 0) C := m _
    exact ⟨_, le_max_left 1 C, (c.softer (le_max_right _ _)).inside⟩
  refine ⟨fun n => (a n).2.Marked μ (G.label n), ?_⟩
  intro n hn η ε he hp k hk
  obtain ⟨_, _, j, e⟩ := joints n
  obtain ⟨F, _, whirl, large⟩ := j.boost (ramp n hn)
  obtain ⟨_, _, _, power, serves, quiet, mark, finishes⟩ :=
    (j.lead e _).step F large μ thin _ (spacing n) η ε he hp k hk
  exact ⟨_, _, _, F, _, power, serves, fun _ => quiet, fun _ => mark,
    fun _ _ h => finishes _ (h.whirl whirl)⟩

omit [WaterLaw] [Probe.PricingAPI] in
private theorem grid (d : ℕ) (t : ℚ) : ∃ G : Grid, G.d = d ∧
    (∀ n, G.label (n+1) ≤ G.label n - 1) ∧ ∀ n, G.label n ≤ t := by
  obtain ⟨h, e⟩ := exists_nat_gt (max (-t) ((1048576 * (d + 1) : ℕ) : ℚ))
  obtain ⟨et, ed⟩ := max_lt_iff.mp e
  have hp : (1 : ℚ) ≤ h := le_trans (by push_cast; linarith) ed.le
  refine ⟨⟨d, h, by exact_mod_cast ed.le⟩, rfl, fun n => ?_, fun n => ?_⟩
  · simp only [Grid.label, Nat.cast_add, Nat.cast_one]
    linarith
  · simp only [Grid.label]
    nlinarith [show (0 : ℚ) ≤ n by positivity]

omit [WaterLaw] [Probe.PricingAPI] in
private theorem ramp (k : ℕ) (v : Width) : ∃ w : ℕ → Width, w (k+1) = v ∧
    ∀ n, n ≤ k → w (n+1) < w n := by
  refine ⟨fun n => ⟨v.val + ((k+1 - n : ℕ) : ℝ),
    add_pos_of_pos_of_nonneg v.prop (by positivity)⟩, Subtype.ext (by simp), fun n hn => ?_⟩
  change v.val + _ < v.val + _
  apply add_lt_add_right
  exact Nat.cast_lt.mpr (by omega)

private theorem provision (rig : R.OK) (j : Joint d R T a x b) (ba : Phase d R b a)
    {v} (ceiling : x.2.Ceiling v 1) :
    Provision (x.2.davit v) := by
  obtain ⟨T', _, k⟩ := ba
  obtain ⟨G, rfl, spacing, neg⟩ := grid d (min T T')
  let chain n := if n % 2 = (G.d + 5) % 2 then b else a
  have joints (n) : ∃ S y, Joint G.d R S (chain (n+1)) y (chain n) ∧ G.label n ≤ S := by
    obtain ⟨jn, kn⟩ := le_min_iff.mp (neg n)
    unfold chain
    split_ifs
    · omega
    · exact ⟨_, _, k, kn⟩
    · exact ⟨_, _, j, jn⟩
    · omega
  obtain ⟨w, tip, ramp⟩ := ramp (G.d + 4) v
  have arm := armed G spacing chain joints w ramp _ (Mesh.fine_thin v)
  obtain ⟨g, hg, man⟩ := (j.lead (le_min_iff.mp (neg (G.d+5))).1 v).warm
    (fun u => by simpa only [one_mul] using ceiling u)
  refine ⟨_, G, R, _, g, j.spin.layers _ le_rfl, rig, arm, hg, ?_⟩
  rw [show chain (G.d + 5) = b by simp [chain], tip]
  exact man

theorem improve [Shuttle.TicketLaw] [ProvidedAPI] (approx : ApproxAPI) (rig : R.OK)
    (ab : Phase d R a b) (ba : Phase d R b a)
    {v} (ceiling : a.2.Ceiling v 1) :
    ∃ q < 1, a.2.Ceiling v q := by
  obtain ⟨_, _, j⟩ := ab
  have old := (j.caps _ _).mp ceiling
  obtain ⟨_, _, _, _, layers, cal⟩ := ProvidedAPI.ready (provision rig j ba old)
  obtain ⟨q, _, hq, bound⟩ := approx _ _ layers cal
  exact ⟨q, hq, (j.caps _ _).mpr (old.lower bound)⟩

omit [Probe.PricingAPI] in
private theorem pin_eq {x y : Auric K S A U} {a : x.Inertial} {b : y.Inertial}
    (e : (⟨x, a.fee⟩ : (z : Auric K S A U) × z.Wage) = ⟨y, b.fee⟩) :
    (⟨x, a⟩ : Pin K S A U) = ⟨y, b⟩ := by
  cases a; cases b; cases e; rfl

variable [MintLaw] [DG.RoofLaw] {M : Type}
  [GeneralizedBooleanAlgebra M] {B C : Bronze K S A U M}

private theorem bright (h : B.Active) : B.baseX.Bright ∧ B.Y.Bright := by
  obtain ⟨_, _, f⟩ := h.fuel mold 0
  obtain ⟨_, _, _, fueled⟩ := f 1 one_pos 1 Nat.zero_lt_one
  have p := (h.offers _ fueled.attend).permit
  have r := (p mold).ready
  have v := (p mold).layout.yok
  exact ⟨Auric.Bright.cinch ⟨⟨_, _, fun w => (p w).fx⟩, r.x⟩ v,
    Auric.Bright.cinch ⟨⟨_, _, fun w => (p w).fy⟩, r.y⟩ v⟩

private def entry (h : B.Active) : Pin K S A U :=
  ⟨B.baseX, ⟨(bright h).1, B.baseFee, h.base.charge⟩⟩

variable [U.CI] [ShrinkLaw] [EnlargeLaw] [DayLaw]

private theorem flow (core : ReactorLaw) (h : B.Active) (k : C.Active) (p : B.Pairs C) :
    Phase B.o.d B.r (entry h) (entry k) := by
  let a : B.baseX.Inertial := (entry h).2
  let b : B.Y.Inertial := ⟨(bright h).2, B.feeY, h.side.charge⟩
  have glue : (⟨_, b⟩ : Pin K S A U) = entry k := pin_eq p.1
  rw [← glue]
  obtain ⟨_, s⟩ := h.slots
  have ax : a.Balanced := ⟨h.base.widens, h.base.bounded⟩
  have bx : b.Balanced := ⟨h.side.widens, h.side.bounded⟩
  have ox := ax.ohm s
  obtain ⟨T, e⟩ := core h (a.ohm s) b rfl rfl ox.spun bx.spun
  exact ⟨T, ⟨_, a.ohm s⟩, bx, ox.calibrated,
    fun _ _ => ⟨Ceiling.ohm s, ceiling_of_ohm s⟩,
    fun lt => ox.calibrated.boost s ox lt,
    fun neg => e _ neg⟩

public theorem drop_bound [Shuttle.TicketLaw] [ProvidedAPI]
    (approx : ApproxAPI) (core : ReactorLaw)
    (h : B.Active) (k : C.Active) (p : B.Pairs C) (q : C.Pairs B) (w : Width)
    (cap : B.Bound w 1) : ∃ q < 1, B.Bound w q := by
  have ret := flow core k h q
  rw [q.2.1, q.2.2] at ret
  exact improve (v := w) approx h.rig (flow core h k p) ret cap

end Voltage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
