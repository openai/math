module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Chips
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthPathHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# EXBand: budgeting and patching

We localize the source with a finite spacetime partition; bills and claims
record debts and how we can pay them in solutions, including the required
estimates. Build claims by linearity, paying little to patch. This amounts
to a reduction to three steps (ruling, inlet, clear), each one making an
increasing clearance assumption on the source.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open scoped Dominance Price
open Ep Cyl ER

variable [Epoch]

@[expose] public section

/-- Cost envelope number `i`, in powers of K. With 0≤i≤3000000 these run
from band input costs to exterior vacuum precision. -/
@[price_unfold] def coin (i : ℕ) : ℝ :=
  a * Epoch.big (20_000_000 + i)

@[price_unfold] def dull : ℝ := a * (Epoch.tiny 19_100_000 * 2)

/-- Zone of solution. -/
def zone [Cur] (s : Side) : Set (X 4) :=
  zoneX s 2 (widthX^4)

def coeff [Cur] (s : Side) : Wave.LinearEq IdS :=
  s.region.frozen.eWave s.region.actual

def op [Cur] (s : Side) : TenF → TenF :=
  Twin.single (coeff s)

/-- Clearance from rulings. -/
def Clear (s : Side) (x : ℋ (X 4)) : Prop :=
  ∀ l : ℋ Ruling, Ev (l ∈ s.region.rulings) →
    ∀ t : ℋ ℝ, Ev (t ∈ l.times) → K.Lo 0 (x - l.pt t)

/-- Inlet margin, given the support condition. -/
def Lit (s : Side) (x : ℋ (X 4)) : Prop :=
  K.Lo 0 (startX s x - 3)

abbrev plain : View K (X 4) := View.all K (X 4)

/-- A field at cap b and cost c, with an arbitrary support criterion
on its nonzeros. Smoothness is internal; estimates and support are
external, in the powers language. -/
structure Charge {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : (ℋ (X 4)) → Prop) (b c : ℝ) (f : ℋ (X 4 → F)) : Prop where
  smooth : Ev (COn ⊤ f Set.univ)
  band : plain.Band 0 b c f
  hit : ∀ x : ℋ (X 4), Ev (f x ≠ 0) → P x

/-- Support criterion on sources. -/
structure Here (s : Side) (x : ℋ (X 4)) : Prop where
  start : Ev (3 ≤ startX s x)
  time : K.Bd a (x 0)

/-- Support criterion on solutions. -/
structure LocalHit (s : Side) (x : ℋ (X 4)) : Prop extends Here s x where
  space : Ev (‖X.tail x‖ ≤ 2)

/-- Support criterion on slow debts. -/
structure SlowHit (s : Side) (x : ℋ (X 4)) : Prop extends LocalHit s x where
  lit : Lit s x
  host : Ev (s.region.actual x = s.region.host x)

abbrev Bill (s : Side) (c : ℝ) (f : ℋ TenF) := Charge (Here s) c c f

structure Base (s : Side) (x : ℋ (X 4)) : Prop extends Here s x where
  zone : Ev (x ∈ zone s)

/-- Bill near a point of the zone. -/
structure Patch (s : Side) (c : ℝ) (f : ℋ TenF) (x : ℋ (X 4)) : Prop
    extends Base s x where
  bill : Bill s c f
  small : Ev (∀ y, f y ≠ 0 → dist y x ≤ H.val⁻¹)

/-- Payment: solution plus a slow-debt field. -/
structure Paid (s : Side) (c : ℝ) (f u r : ℋ TenF) : Prop where
  solution : Charge (LocalHit s) c c u
  debt : Charge (SlowHit s) dull c r
  equation : ∀ x : ℋ (X 4), Ev (x ∈ zone s) →
    K.Bd (c - coin 210) (op s u x + r x - f x)

/-- The payment problem can be solved. -/
def Claim (s : Side) (c : ℝ) (f : ℋ TenF) : Prop :=
  ∃ u r : ℋ TenF, Paid s c f u r

/-- An exact payment up to residual sources at better locations. -/
def Roll (s : Side) (c : ℝ) (f : ℋ TenF) (good : (ℋ (X 4)) → Prop) : Prop :=
  ∃ u : ℋ TenF, Charge (LocalHit s) c c u ∧ Bill s c (op s u) ∧
    ∀ y : ℋ (X 4), Ev (y ∈ zone s) → Ev (op s u y ≠ f y) → good y

def RulingStep (s : Side) : Prop :=
  ∀ f x, Patch s (coin 0) f x → ¬ Clear s x →
    Roll s (coin 10) f (Clear s)

def InletStep (s : Side) : Prop :=
  ∀ f x, Patch s (coin 10) f x → Clear s x → ¬ Lit s x →
    Roll s (coin 30) f (fun y => Clear s y ∧ Lit s y)

def ClearStep (s : Side) : Prop :=
  ∀ f x, Patch s (coin 30) f x → Clear s x → Lit s x →
    Claim s (coin 80) f

def Covers (s : Side) : Prop :=
  ∀ f, Bill s (coin 0) f → Claim s (coin 90) f

end

/-! ## Algebra -/

public section
open scoped Sat.Tactic
variable {s : Side} {c d : ℝ} {f g : ℋ TenF} {y : ℋ (X 4)}
variable {P : (ℋ (X 4)) → Prop}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Epoch] in
theorem Charge.raise {b b' : ℝ} {f : ℋ (X 4 → F)}
    (h : Charge P b c f) (hb : b ≤ b') (hc : c ≤ d) :
    Charge P b' d f :=
  { h with band := h.band.mono le_rfl hb hc }

theorem Charge.basic {b : ℝ} (h : Charge (LocalHit s) b c f) : Charge (Here s) b c f :=
  ⟨h.smooth, h.band, fun x hx => (h.hit x hx).toHere⟩

theorem Charge.localize {b : ℝ} (h : Charge (SlowHit s) b c f) :
    Charge (LocalHit s) b c f :=
  ⟨h.smooth, h.band, fun x hx => (h.hit x hx).toLocalHit⟩

theorem Charge.starts {b : ℝ} (h : Charge (Here s) b c f) : Ev (StartsX s 3 f) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun low => ?_
  by_contra nz
  exact Ev.not_iff.mp (low.mono not_le.mpr) (h.hit x (Ev.not_iff.mpr nz)).start

theorem Bill.grow (h : Bill s c f) (le : c ≤ d) : Bill s d f :=
  h.raise le le

theorem Patch.grow (h : Patch s c f y) (le : c ≤ d) : Patch s d f y :=
  { h with bill := h.bill.grow le }

omit [Epoch] in
theorem Charge.sub {b : ℝ} (h : Charge P b c f) (k : Charge P b c g) :
    Charge P b c (f - g) := by
  refine ⟨?_, h.band.sub k.band, ?_⟩
  · evt [h.smooth, k.smooth] with h k
    exact fun x hx => (h x hx).sub (k x hx)
  intro x hx
  by_cases hf : Ev (f x = 0)
  · apply k.hit
    evt [hx, hf]
    intro hg
    exact hx (by rw [Pi.sub_apply, hf, hg, sub_self])
  · exact h.hit x (Ev.not_iff.mpr hf)

theorem Claim.grow (h : Claim s c f) (le : c ≤ d) : Claim s d f := by
  obtain ⟨u, r, p⟩ := h
  exact ⟨u, r, p.solution.raise le le, p.debt.raise le_rfl le,
    fun x hx => (p.equation x hx).mono (by gcongr)⟩

theorem Claim.congr (h : Claim s c f) (e : Ev (Set.EqOn f g (zone s))) :
    Claim s c g := by
  obtain ⟨u, r, p⟩ := h
  refine ⟨u, r, p.solution, p.debt, fun x hx => (p.equation x hx).congr ?_⟩
  evt [hx, e]
  rw [e hx]

omit [Epoch] in
theorem Charge.zero {b : ℝ} : Charge P b c (0 : ℋ TenF) := by
  refine ⟨Ev.all fun _ _ => contDiffAt_const, .zero, fun x hx => ?_⟩
  exact (Ev.not_iff.mp hx (Ev.all rfl)).elim

theorem Claim.by_solution (u : ℋ TenF) (h : Charge (LocalHit s) c c u)
    (e : ∀ x : ℋ (X 4), Ev (x ∈ zone s) → K.Bd (c - coin 210) (op s u x - f x)) :
    Claim s c f := by
  refine ⟨u, 0, h, .zero, ?_⟩
  simpa only [Pi.zero_apply, add_zero] using e

/-! ## Additivity -/

/-- Payments can be chosen internally, without any linearity. -/
theorem payment : ∃ p : ℋ (TenF → TenF × TenF),
    ∀ f : ℋ TenF, Claim s c f → Paid s c f (p f).1 (p f).2 := by
  obtain ⟨p, h⟩ := Sat.selector
    (R := fun (f : ℋ TenF) (k : ℋ (TenF × TenF)) => Paid s c f k.1 k.2)
    (by sati)
  refine ⟨p, ?_⟩
  rintro f ⟨u, r, k⟩
  exact h f ⟨(u, r), k⟩

section
variable {ι : ℋ Type} [∀ [Cur], Nonempty ι] {S : ℋ (Finset ι)} {b : ℝ}

omit [Epoch] in
theorem Charge.sum {u : ℋ (ι → X 4 → F)} (count : K.Bd d (S.card : ℋ ℝ))
    (h : ∀ i : ℋ ι, Ev (i ∈ S) → Charge P b c (u i)) :
    Charge P b (d+c) (∑ i ∈ S, u i) := by
  have hu : Ev (∀ i ∈ S, COn ⊤ (u i) Set.univ) := by
    simp only [Ev.forall_dep, Ev.imp_iff]
    exact fun i hi => (h i hi).smooth
  refine ⟨?_, ?_, ?_⟩
  · evt [hu]
    rw [Finset.sum_fn]
    exact fun x _ => ContDiffAt.sum (fun i hi => hu i hi x trivial)
  · rw [add_comm d c]
    conv => arg 5; ext _; rw [Finset.sum_fn]
    exact View.Band.dhsum count (fun i hi => (h i hi).band)
  · intro x hx
    simp only [Finset.sum_apply] at hx
    have hit := hx.mono fun nz => Finset.exists_ne_zero_of_sum_ne_zero nz
    simp only [Ev.exists_dep, Ev.and_iff] at hit
    obtain ⟨i, hi, nz⟩ := hit
    exact (h i hi).hit x nz

theorem Paid.sum {f r u : ℋ (ι → TenF)} (nn : 0 ≤ d) (count : K.Bd d (S.card : ℋ ℝ))
    (h : ∀ i : ℋ ι, Ev (i ∈ S) → Paid s c (f i) (u i) (r i)) :
    Paid s (d+c) (∑ i ∈ S, f i) (∑ i ∈ S, u i) (∑ i ∈ S, r i) := by
  refine ⟨(Charge.sum count (fun i hi => (h i hi).solution)).raise
      (le_add_of_nonneg_left nn) le_rfl,
    Charge.sum count (fun i hi => (h i hi).debt), ?_⟩
  intro x hx
  rw [add_sub_assoc]
  have hb := count.dhsum (f := fun i => op s (u i) x + r i x - f i x)
    (fun i hi => (h i hi).equation x hx)
  apply hb.congr
  have hu : Ev (∀ i ∈ S, COn ⊤ (u i) Set.univ) := by
    simp only [Ev.forall_dep, Ev.imp_iff]
    exact fun i hi => (h i hi).solution.smooth
  evt [hu]
  unfold op
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_apply, Finset.sum_apply,
    Twin.single_sum _ (fun i hi => (hu i hi x trivial).of_le (WithTop.coe_le_coe.mpr le_top))]

/-- Claims add even with only external payments. Spend a cardinality fee. -/
theorem Claim.sum {g : ℋ (ι → TenF)} (nn : 0 ≤ d) (count : K.Bd d (S.card : ℋ ℝ))
    (each : ∀ i : ℋ ι, Ev (i ∈ S) → Claim s c (g i)) :
    Claim s (d+c) (∑ i ∈ S, g i) := by
  obtain ⟨p, h⟩ := payment (s := s) (c := c)
  exact ⟨_, _, Paid.sum nn count (u := fun i => (p (g i)).1) (r := fun i => (p (g i)).2)
    (fun i hi => h _ (each i hi))⟩

end

theorem Claim.add (h : Claim s c f) (k : Claim s c g) : Claim s c (f + g) := by
  let a : ℋ (Fin 2 → TenF) := Fin.cases f (fun _ => g)
  have ha (i : ℋ (Fin 2)) (_hi : Ev (i ∈ Finset.univ)) : Claim s c (a i) := by
    by_cases h0 : Ev (i = 0)
    · apply h.congr
      evt [h0]
      rw [h0]
      intro _ _; rfl
    · apply k.congr
      evt [Ev.not_iff.mpr h0] with hne
      rw [show i = 1 by omega]
      intro _ _; rfl
  have count : K.Bd 0 ((Finset.univ : Finset (Fin 2)).card : ℋ ℝ) := K.const_bd _
  have := Claim.sum le_rfl count ha
  rw [zero_add] at this
  exact this.congr (Ev.all fun x => by rw [Fin.sum_univ_two]; rfl)

end

/-! ## Patching radius H⁻¹ -/

variable {s : Side} {b c d : ℝ} {f : ℋ TenF} {good : (ℋ (X 4)) → Prop}

/-- Partition about points of impact in the zone. -/
theorem impact_chips (h : Bill s b f) :
    ∃ p : ℋ (Chips 4),
      Ev (p.Valid {x ∈ zone s | f x ≠ 0} H.val⁻¹) ∧
      K.Bd (20*a) (p.keys.card : ℋ ℝ) ∧
      ∀ i : ℋ ℕ, plain.Band 0 a 0 (p.cut i) := by
  let D : ℋ (Set (X 4)) := {x ∈ zone s | f x ≠ 0}
  have small : Ev (D ⊆ Metric.closedBall 0 (H.val ^ 2)) := by
    apply Ev.forall_iff.mpr
    intro x
    apply Ev.imp_iff.mpr
    intro hx
    have t : Ev (‖x 0‖ ≤ H.val ^ 2) := by
      dominance only [(h.hit x (hx.mono And.right)).time, a_pos]
    evt [t, hx]
    rw [Metric.mem_closedBall, dist_zero_right, ← X.cons_tail x, X.norm_cons]
    refine max_le t (((norm_le_len _).trans hx.1.1).trans ?_)
    exact one_le_pow₀ H.one_lt.le
  have pos : Ev (0 < H.val⁻¹) := Ev.all (inv_pos.mpr H.pos)
  have lo : K.Lo (-a) H.val⁻¹ := by dominance only
  have radius : K.Bd (2*a) (H.val ^ 2) := by dominance only
  obtain ⟨p, valid, cost, cut⟩ := Chips.on_ball pos lo radius small
  exact ⟨p, valid, cost.mono (by price only [a_pos]), cut⟩

/-- Local to global via Chips made about the points of impact. -/
theorem partition (lb : a ≤ b)
    (patches : ∀ g x, Patch s b g x → good x → Claim s c g)
    (h : Bill s b f)
    (points : ∀ x : ℋ (X 4), Ev (x ∈ zone s) → Ev (f x ≠ 0) → good x)
    (pay : 20*a + c ≤ d) :
    Claim s d f := by
  obtain ⟨p, v, count, k⟩ := impact_chips h
  let pieces : ℋ (ℕ → TenF) := fun i x => p.cut i x • f x
  have each (i : ℋ ℕ) (hi : Ev (i ∈ p.keys)) : Claim s c (pieces i) := by
    have ctr : Ev (p.ctr i ∈ zone s ∧ f (p.ctr i) ≠ 0) := by
      evt [v, hi]; exact v.mem i hi
    obtain ⟨in_zone, hit⟩ := Ev.and_iff.mp ctr
    have pass (x : ℋ (X 4)) (hx : Ev (pieces i x ≠ 0)) : Ev (f x ≠ 0) := by
      evt [hx]
      exact fun hn => hx (by unfold pieces; rw [hn, smul_zero])
    refine patches (pieces i) (p.ctr i) ?_ (points _ in_zone hit)
    refine ⟨⟨h.hit _ hit, in_zone⟩, ⟨?_, ?_, fun x hx => h.hit x (pass x hx)⟩, ?_⟩
    · evt [v, hi, h.smooth] with v hi hf
      exact fun x hx => (v.smooth i hi).contDiffAt.smul (hf x hx)
    · have kp := (k i).widen lb
      have hf := h.band.smul_left kp
      rw [zero_add] at hf
      exact hf
    · evt [v, hi]
      intro y hy
      exact v.supp i hi (subset_tsupport _ (fun e => hy (by unfold pieces; rw [e, zero_smul])))
  apply ((Claim.sum (mul_nonneg (by norm_num) a_pos.le) count each).grow pay).congr
  evt [v]
  intro x hx
  rw [Finset.sum_apply]
  unfold pieces
  rw [← Finset.sum_smul]
  by_cases hit : f x = 0
  · rw [hit, smul_zero]
  · rw [v.sum x ⟨hx, hit⟩, one_smul]

theorem Roll.redeem (r : Roll s b f good)
    (patches : ∀ g x, Patch s b g x → good x → Claim s c g)
    (h : Bill s b f)
    (lb : a ≤ b) (bd : b ≤ d) (pay : 20*a + c ≤ d) :
    Claim s d f := by
  obtain ⟨u, hu, bu, k⟩ := r
  have h₁ : Claim s d (f - op s u) := partition lb patches (h.sub bu)
    (fun x hx gap => k x hx (gap.mono fun g => (sub_ne_zero.mp g).symm)) pay
  have h₂ : Claim s b (op s u) :=
    Claim.by_solution u hu fun x _ => by simp only [sub_self]; exact .zero
  exact (h₁.add (h₂.grow bd)).congr (Ev.all fun _ => sub_add_cancel ..)

/-- Patch-debt reduction. Pay the issuance cost each time we split
into spacetime patches. In three phases, successively get rid of
errors at contact with rulings, at contact with the inlet, and in
the fully clear case. -/
public theorem covers [Ladder] (r : RulingStep s) (i : InletStep s)
    (k : ClearStep s) : Covers s := by
  have clear (g x) (p : Patch s (coin 10) g x) (h : Clear s x) :
      Claim s (coin 81) g := by
    by_cases l : Lit s x
    · exact (k g x (p.grow (by price only)) h l).grow (by price only)
    exact (i g x p h l).redeem (fun g x p h => k g x p h.1 h.2)
      (p.bill.grow (by price only)) (by price only) (by price only) (by price only)
  have all (g x) (p : Patch s (coin 0) g x) : Claim s (coin 82) g := by
    by_cases h : Clear s x
    · exact (clear g x (p.grow (by price only)) h).grow (by price only)
    exact (r g x p h).redeem clear (p.bill.grow (by price only))
      (by price only) (by price only) (by price only)
  exact fun _ b => partition (good := fun _ => True) (by price only)
    (fun g x p _ => all g x p) b (fun _ _ _ => trivial) (by price only)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand
