module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cable
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Contract
public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PocketCash
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.CableStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PackingEstimates
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.LimitingProfile


open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set

namespace VorticityPreparation.LocalizedVorticity

/-! ## Range and stride for level changes -/

namespace Cell

/-- Choose the range of the ladder when building an operation. Cost
will be linear in `Knob.width` × log V. -/
class Knob (p : Cell) where
  width : ℝ
  ok : width ∈ Icc 1 (p.N ^ (1e-6 : ℝ))

variable (p : Cell) [Knob p]

def span := Knob.width p * Real.log p.V

def reach : ℝ := Real.exp p.span

def levelRange : Set ℝ := Icc p.reach⁻¹ p.reach

theorem reach_pos : 0 < p.reach := Real.exp_pos _

theorem reach_eq (h : 0 < p.V) : p.reach = p.V ^ Knob.width p := by
  rw [Real.rpow_def_of_pos h, reach, span, mul_comm]

/-- Number of small settings; accommodates also products of two ratios. -/
def rungs : ℕ := ⌈4 * p.span⌉₊ + 1

def stride (t : ℝ) : ℝ := Real.exp (Real.log t / p.rungs)

theorem stride_pos (t : ℝ) : 0 < p.stride t := Real.exp_pos _

theorem rungs_pos : 0 < p.rungs := Nat.succ_pos _

theorem stride_pow {t : ℝ} (ht : 0 < t) :
    p.stride t ^ p.rungs = t := by
  rw [stride, ← Real.exp_nat_mul, mul_div_cancel₀, Real.exp_log ht]
  exact_mod_cast p.rungs_pos.ne'

variable {p}

theorem level_pos {t} (ht : t ∈ p.levelRange) : 0 < t :=
  (inv_pos.mpr p.reach_pos).trans_le ht.1

private theorem level_log {t} (ht : t ∈ p.levelRange) :
    |Real.log t| ≤ p.span := by
  have lo := Real.log_le_log (inv_pos.mpr p.reach_pos) ht.1
  have hi := Real.log_le_log (level_pos ht) ht.2
  rw [Real.log_inv, reach, Real.log_exp] at lo
  rw [reach, Real.log_exp] at hi
  exact abs_le.mpr ⟨lo, hi⟩

theorem stride_mem {s t : ℝ}
    (hs : s ∈ p.levelRange) (ht : t ∈ p.levelRange) :
    p.stride (s * t) ∈ Icc (1 / 2) 2 := by
  have hp : 0 < (p.rungs : ℝ) := by exact_mod_cast p.rungs_pos
  have hr : 4 * p.span ≤ p.rungs :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hd : |Real.log (s * t) / p.rungs| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp,
      Real.log_mul (level_pos hs).ne' (level_pos ht).ne']
    refine (abs_add_le ..).trans ((add_le_add (level_log hs) (level_log ht)).trans ?_)
    linarith only [hr]
  let z := Real.log (s * t) / p.rungs
  obtain ⟨hl, hu⟩ := abs_le.mp (show |z| ≤ 1 / 2 from hd)
  change Real.exp z ∈ _
  constructor
  · linarith only [Real.add_one_le_exp z, hl]
  · apply (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos z)).mp
    rw [← Real.exp_neg]
    linarith only [Real.add_one_le_exp (-z), hu]

theorem stride_between {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : n ≤ p.rungs) :
    p.stride t ^ n ≤ max 1 t := by
  rcases le_total (p.stride t) 1 with h | h
  · exact le_max_of_le_left (pow_le_one₀ (p.stride_pos t).le h)
  · exact le_max_of_le_right ((pow_le_pow_right₀ h hn).trans_eq (p.stride_pow ht))

end Cell

/-!
## Scale estimates for gates

In the pocket regime `N` grows at least as a power, `E` much larger than `N`,
and `log V` is smaller than every fixed positive power of `N`. This lets us
easily pay for polynomial size in the number of rungs.

Use `open scoped Gate.Pay` with `[Gate.Cash p]` to enable rules. These
include that `readCost` fits easily (even within a tiny power of `N`).
`p.unit` gets only positivity, because when it appears in gate estimates
it's usually the same factor throughout; unfold to compare with other scales.
-/

open Analysis.AsymptoticField Filter

namespace Gate

class Cash (p : Cell) : Prop extends PocketCash p where
  fee : readCost ≤ p.N ^ (1e-7 : ℝ)

end Gate

namespace PocketScale

variable [Scale] {p : RepresentativeSequence Cell} {r R a g s b} (h : PocketScale p r R a g s b)
include h

theorem cash : Ev i, Gate.Cash (p i) := by
  have he : (0 : ℝ) < 1e-7 := by norm_num
  filter_upwards [h.pocketCash, ((tendsto_rpow_atTop he).comp
    h.tendsto_N).eventually (eventually_ge_atTop readCost)] with i hi hc
  exact ⟨hc⟩

end PocketScale

namespace Gate.Pay

-- Use stroke and pocket rules, except for log V (pocket rule only)
-- and unit (needn't unfold).
attribute [scoped trop_rule]
  StrokePay.E StrokePay.V StrokePay.h StrokePay.L Cell.a.eq_def
  PocketCash.N_surplus PocketCash.log_sandwich

variable (p : Cell)

@[scoped trop_rule] theorem regRad : p.regRad = p.N ^ (0.1 : ℝ) := rfl

@[scoped trop_rule] theorem read : Trop.Trigger readCost (10 ≤ readCost) :=
  ten_le_readCost

variable [h : Cash p]

@[scoped trop_rule] theorem fee : Trop.Trigger p.E (readCost ≤ p.N ^ (1e-7 : ℝ)) := h.fee

@[scoped trop_rule] theorem reach [p.Knob] :
    Trop.Trigger p.reach (p.V ≤ p.reach) := by
  rw [p.reach_eq (zero_lt_one.trans_le h.V_one)]
  exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le h.V_one
    (Cell.Knob.ok (p := p)).1)

@[scoped trop_rule] theorem unit : Trop.Trigger p.unit (0 < p.unit) := by
  change 0 < p.a * p.h
  pay []

@[scoped trop_rule] theorem rungs [p.Knob] :
    Trop.Trigger (p.rungs : ℝ) (1 ≤ (p.rungs : ℝ) ∧ p.rungs ≤ p.N ^ (1e-5 : ℝ)) := by
  constructor
  · exact_mod_cast p.rungs_pos
  · unfold Cell.rungs Cell.span
    have ⟨hl, hu⟩ := Cell.Knob.ok (p := p)
    rw [Nat.cast_add, Nat.cast_one]
    refine (add_le_add_left (Nat.ceil_lt_add_one (by pay [hl])).le 1).trans ?_
    pay [hl, hu]

end Gate.Pay

open scoped Gate.Pay

theorem PocketScale.space [Scale] {p r R a g s b} (h : PocketScale p r R a g s b)
    (ha : a ≤ g) : Ev i, R i ∈ Set.Icc 1 (p i).E := by
  filter_upwards [h.cash, h.radius, h.toRigScale.numbers] with i hi hr hn
  have hu : R i ≤ (p i).E :=
    hr.2.trans ((scalePower_mono ha i).trans (by pay [hn.facts]))
  exact ⟨hr.1, hu⟩

/-! ## Scheduling -/

/-- Charges for n primitive groups. -/
def Cell.charges (p : Cell) (n : ℕ) : Budget where
  amp := p.groupBudget.amp
  rough := n * p.groupBudget.rough
  gain := p.groupBudget.gain ^ n
  err := n * p.groupBudget.err

theorem Cell.charges_add (p : Cell) (m n : ℕ) :
    p.charges (m + n) = (p.charges m).seq (p.charges n) := by
  simp [charges, Budget.seq, add_mul, pow_add]

theorem Cell.charges_one (p : Cell) : p.charges 1 = p.groupBudget := by
  simp [charges]

/-- Group allowance for one instruction. -/
def Cell.chargeCap (p : Cell) [Knob p] := 1000 * (p.rungs + 1)

theorem Cell.cost_bound (p : Cell) [Gate.Cash p] [p.Knob] {m : ℕ}
    (h : m ≤ p.chargeCap) : (m : ℝ) ≤ p.N ^ (0.0001 : ℝ) := by
  apply le_trans (Nat.cast_le.mpr h)
  unfold chargeCap
  push_cast
  pay []

theorem Cell.affordable (p : Cell) [Gate.Cash p] [p.Knob] (n : ℕ)
    (h : n ≤ p.chargeCap) : p.charges n ≤ p.gateBudget := by
  have hn := p.cost_bound h
  have hV : 0 < p.V := by pay []
  have hn' : 0 ≤ (n : ℝ) := by positivity
  have gain : (p.V ^ (100000 : ℝ)) ^ n ≤ Real.exp (p.N ^ (0.001 : ℝ)) := by
    rw [Real.rpow_def_of_pos hV, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by pay [hn, hn'])
  have err : n * p.expTail 0.009 ≤ p.expTail 0.0088 := by
    unfold Cell.expTail
    have h : (n : ℝ) ≤ Real.exp (Real.log p.V) :=
      (Real.exp_log hV).symm ▸ show (n : ℝ) ≤ p.V by pay [hn]
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, ← sub_eq_add_neg, sub_le_iff_le_add,
      neg_add_eq_sub, le_sub_iff_add_le]
    pay []
  refine ⟨?_, ?_, gain, err⟩
  · dsimp [charges, groupBudget, gateBudget]
    pay []
  · dsimp [charges, groupBudget, gateBudget]
    pay [hn, hn']

def Wire.HolMap {ι κ : Type} (f : Wire ι → Wire κ) : Prop :=
  ∀ {x : ℂ → Wire ι} {U}, Hol x U → Hol (fun z => f (x z)) U

/-- Chain WP proofs via an intermediate assertion `P`. -/
theorem Contract.chain {X Y Z : Type} {A : Contract X Y} {B : Contract Y Z}
    {x} {P : Y → Prop} {Q : Z → Prop}
    (h : A.wp x P) (next : ∀ y, P y → B.wp y Q) :
    (A.seq B).wp x Q :=
  Contract.step h.1 (fun y hy => next y (h.2 _ hy))

namespace Gate
open Lens

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable {p : Cell} {A A' : WireSpec ι κ} {D : WireSpec κ τ}

/-- Prescribed timetable; can also use the tail of the timetable. -/
structure Clock (p : Cell) (r : Rig) where
  time : ℕ → ℝ
  increment n : time (n + 1) - time n ∈ Icc (p.tick r) 1

def Clock.drop {p : Cell} {r : Rig} (T : Clock p r) (m : ℕ) : Clock p r where
  time n := T.time (m + n)
  increment n := T.increment (m + n)

/-- Realizability at given group count, using the given clock. -/
abbrev Build (p : Cell) (r : Rig) (T : Clock p r) (n : ℕ)
    (u : ι → R3) (v : κ → R3) (A : WireSpec ι κ) : Prop :=
  Executable p r.pay r.work (T.time 0) (T.time n) (p.charges n)
    (p.port ∘ u) (p.port ∘ v) A

theorem Clock.schedule {p : Cell} {r : Rig} {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (hl : n * p.tick r ≤ b - a) (hu : b - a ≤ 1) :
    ∃ T : Clock p r, T.time 0 = a ∧ T.time n = b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let d := (b - a) / n
  have hd : d ∈ Icc (p.tick r) 1 := by
    refine ⟨(le_div_iff₀' hn').mpr hl, (div_le_one hn').mpr ?_⟩
    exact hu.trans (by exact_mod_cast hn)
  refine ⟨⟨fun k => a + k * d, fun i => ?_⟩, by simp, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc,
      add_sub_cancel_left] using hd
  · exact (congrArg (a + ·) (mul_div_cancel₀ _ hn'.ne')).trans (add_sub_cancel ..)

/-- Realizability within a given number of groups, positive actual count
chosen before the timetable. -/
def BuildWithin (p : Cell) (r : Rig) (cap : ℕ) (u : ι → R3) (v : κ → R3)
    (A : WireSpec ι κ) : Prop :=
  ∃ n ∈ Icc 1 cap, ∀ T, Build p r T n u v A

variable {r : Rig} {T : Clock p r} {m n : ℕ} {u : ι → R3} {v : κ → R3} {w : τ → R3}

/-- Pure rearrangement (or change of units, padding with zero wires,
addition of colocated fields, etc.). The precondition expresses exact
conservation of the actual and passive field. -/
def repack (p : Cell) (u : ι → R3) (v : κ → R3) (f : Wire ι → Wire κ) : WireSpec ι κ where
  pre x := (f x).mass p.toRoom (p.port ∘ v) = x.mass p.toRoom (p.port ∘ u)
  post x y := y = f x

/-! ## Composition and verification -/

theorem repack_wp {f : Wire ι → Wire κ} {x : Wire ι} {Q : Wire κ → Prop}
    (h : (f x).mass p.toRoom (p.port ∘ v) = x.mass p.toRoom (p.port ∘ u)) (next : Q (f x)) :
    (repack p u v f).wp x Q :=
  ⟨h, fun _ he => (show _ = _ from he) ▸ next⟩

namespace Build

/-- Wrapper for a primitive on a tick. -/
theorem tick (h : Prints p r (T.time 0) (T.time 1) u v A) :
    Build p r T 1 u v A := by
  rw [Build, Cell.charges_one]
  exact h

theorem verify (h : Build p r T m u v A) (href : A.Refines A') :
    Build p r T m u v A' := by
  obtain ⟨M, hl, hr, hM, out⟩ := h
  exact ⟨M, hl, hr, hM.restrict (fun x hx => (href x hx).1),
    fun e x he hx => (href x hx).2 _ (out e x he (href x hx).1)⟩

/-- Chaining contracts. For the second stage we need the head output to
satisfy its precondition; this is part of the precondition of `A.seq D`.
The environment remains allowed on each smaller interval. -/
theorem seq (h : Build p r T m u v A)
    (k : Build p r (T.drop m) n v w D) :
    Build p r T (m + n) u w (A.seq D) := by
  unfold Build
  rw [Cell.charges_add]
  obtain ⟨M, hl, hr, hM, out⟩ := h
  obtain ⟨N, hl', hr', hN, out'⟩ := k
  have heq := hr.trans hl'.symm
  refine ⟨M.seq N, hl, hr', ?_, fun e x he hx => ?_⟩
  · refine (hM.restrict ?_).seq hN heq ?_
    · exact fun _ hx => hx.1
    · exact fun _ _ he hx => hx.2 _ (out _ _ he hx.1)
  · have hm := out _ _ (he.mono (MotionSchedule.left_subset heq hN.le)) hx.1
    exact ⟨_, hm, out' _ _ (he.mono (MotionSchedule.right_subset heq hM.le)) (hx.2 _ hm)⟩

theorem pre (h : Build p r T m v w D) (u : ι → R3)
    {f : Wire ι → Wire κ} (hf : Wire.HolMap f) :
    Build p r T m u w ((repack p u v f).seq D) := by
  obtain ⟨M, hl, hr, hM, out⟩ := h
  refine ⟨M.wrap f (fun _ y => y), hl, hr, hM.wrap ?_ ?_ (fun _ _ _ _ => rfl)
    (fun _ _ hx => hf hx) (fun _ _ _ _ hy => hy), ?_⟩
  · exact fun _ hx => hx.2 _ rfl
  · exact fun _ hx => hx.1.symm
  · exact fun e x he hx => ⟨_, rfl, out _ _ he (hx.2 _ rfl)⟩

theorem post (h : Build p r T m u v A) (w : τ → R3)
    {g : Wire κ → Wire τ} (hg : Wire.HolMap g) :
    Build p r T m u w (A.seq (repack p v w g)) := by
  obtain ⟨M, hl, hr, hM, out⟩ := h
  refine ⟨M.wrap id (fun _ => g), hl, hr,
    hM.wrap (fun _ hx => hx.1) (fun _ _ => rfl) ?_
      (fun _ _ hx => hx) (fun _ _ _ _ hy => hg hy), ?_⟩
  · exact fun _ _ he hx => hx.2 _ (out _ _ he hx.1)
  · exact fun _ _ he hx => ⟨_, out _ _ he hx.1, rfl⟩

end Build

namespace BuildWithin

theorem verify (h : BuildWithin p r m u v A) (href : A.Refines A') :
    BuildWithin p r m u v A' :=
  let ⟨s, hs, k⟩ := h
  ⟨s, hs, fun T => (k T).verify href⟩

/-- Schedule and pay for a block. -/
theorem execute [Cash p] [p.Knob] (h : BuildWithin p r p.chargeCap u v A)
    (speed : 1 ≤ r.speed) {B : Budget} (hb : ∀ n ≤ p.chargeCap, p.charges n ≤ B)
    {a b : ℝ} (hd : b - a ∈ Icc ((p.N * r.speed) ^ (-900 : ℝ)) 1) :
    Executable p r.pay r.work a b B (p.port ∘ u) (p.port ∘ v) A := by
  obtain ⟨n, hn, h⟩ := h
  have low : n * p.tick r ≤ b - a := by
    exact le_trans (by pay [p.cost_bound hn.2, speed]) hd.1
  obtain ⟨T, rfl, rfl⟩ := Clock.schedule hn.1 low hd.2
  obtain ⟨M, hl, hr, hM, out⟩ := h T
  exact ⟨M, hl, hr, hM.mono (hb n hn.2), out⟩

end BuildWithin
end Gate

/-! ## Wires, weights, normalization

A normalized field near an ideal multiple has nearly the expected reading;
we do not need derivative norms for this. We budget errors in profiles and
errors in their readings separately.

We have pure operations with no charge:

* Change the unit of strength and inversely scale the field.
* Permute the wires.
* Add two fields when colocated with *both* weights matching.

These conserve actual and passive mass, and are holomorphic in the
sense needed for composition of programs.
-/

open scoped FastVector

variable {p : Cell} {R R' N A B ε ε' : ℝ} {r : Register}

namespace Near

variable {x y : ℂ} {f : VF}

theorem mono (h : Near r f x ε) (le : ε ≤ ε') : Near r f x ε' := SupLe.mono h le

theorem read (h : Near r f x ε) (hr : r.Good N) :
    ‖r.read f - x‖ ≤ readCost * ε := by
  simpa only [map_sub, map_smul, hr.read_profile, smul_eq_mul, mul_one]
    using hr.read_bd h

theorem sup (h : Near r f x ε) (hr : r.Good N) : SupLe f (ε + ‖x‖ * 10) := by
  simpa only [sub_add_cancel] using SupLe.add h (hr.bd.smul x)

theorem change (h : Near r f x ε) (hr : r.Good N)
    (le : ε + ‖x - y‖ * 10 ≤ ε') : Near r f y ε' := by
  have hg := hr.bd.smul (x - y)
  rw [sub_smul] at hg
  exact (SupLe.trans h hg).mono le

theorem smul (h : Near r f x ε) (c : ℂ) : Near r (c • f) (c * x) (‖c‖ * ε) := by
  rw [Near, mul_smul, ← smul_sub]
  exact SupLe.smul h _

end Near

variable {ι : Type} {w : Wire ι}
variable {u u' : Bool → ι → ℂ} {z z' : ι → ℂ}

theorem Wire.Valid.mono (h : w.Valid p R A) (hU : 0 ≤ p.unit)
    (hrad : R ≤ R') (hle : A ≤ B) : w.Valid p R' B :=
  ⟨fun i => (h.packet i).mono hrad,
   fun i => (h.sup i).mono hle,
   fun b i => (h.coeff b i).trans (mul_le_mul_of_nonneg_right hle hU)⟩

theorem Wire.Valid.bound (h : w.Valid p R A) (hr : r.Good N) (i : ι) :
    ‖w.read r i‖ ≤ readCost * A := hr.read_bd (h.sup i)

namespace Effect

theorem mono (h : Effect p r w u z ε) (le : ε ≤ ε') : Effect p r w u z ε' :=
  ⟨h.packet, h.ink, fun i => (h.near i).mono le⟩

theorem read (h : Effect p r w u z ε) (hr : r.Good N) (i : ι) :
    ‖w.read r i - z i‖ ≤ readCost * ε := (h.near i).read hr

theorem valid (h : Effect p r w u z ε) (hr : r.Good N)
    (hrad : p.N ^ (0.09 : ℝ) ≤ R)
    (hs : ∀ i, ε + ‖z i‖ * 10 ≤ B) (hu : ∀ b i, ‖u b i‖ ≤ B * p.unit) :
    w.Valid p R B :=
  ⟨fun i => (h.packet i).mono hrad,
   fun i => ((h.near i).sup hr).mono (hs i),
   fun b i => (h.ink b i) ▸ hu b i⟩

theorem change (h : Effect p r w u z ε) (hr : r.Good N)
    (hu : ∀ b i, u b i = u' b i)
    (hz : ∀ i, ε + ‖z i - z' i‖ * 10 ≤ ε') :
    Effect p r w u' z' ε' :=
  ⟨h.packet, fun b i => (h.ink b i).trans (hu b i),
    fun i => (h.near i).change hr (hz i)⟩

end Effect

/-! ## Change units -/

variable {t : ι → ℝ}
namespace Wire

def relevel (t : ι → ℝ) (w : Wire ι) : Wire ι where
  f i := (t i : ℂ)⁻¹ • w.f i
  ink b i := t i * w.ink b i

theorem hol_relevel (t : ι → ℝ) : HolMap (relevel t) := fun h =>
  ⟨fun i x => (h.1 i x).const_smul _,
    fun i => (h.2 i).const_mul _⟩

theorem mass_relevel [Fintype ι] (ht : ∀ i, 0 < t i)
    (r : Room) (d : ι → Port) (w : Wire ι) :
    (w.relevel t).mass r d = w.mass r d := by
  funext b
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : (t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht i).ne'
  dsimp only [relevel]
  rw [Port.packet_smul, smul_smul, mul_comm _ (w.ink b i),
    mul_assoc, mul_inv_cancel₀ hne, mul_one]

end Wire

theorem Effect.relevel (h : Effect p r w u z ε) (hr : r.Good N)
    (hu : ∀ b i, t i * u b i = u' b i)
    (hz : ∀ i, |t i|⁻¹ * ε + ‖(t i : ℂ)⁻¹ * z i - z' i‖ * 10 ≤ ε') :
    Effect p r (w.relevel t) u' z' ε' where
  packet i := (h.packet i).smul _
  ink b i := by dsimp only [Wire.relevel]; rw [h.ink]; exact hu b i
  near i := ((h.near i).smul _).change hr (by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact hz i)

/-! ## Folding colocated outputs -/

variable {κ : Type}

/-- Collapse a few colocated wires to a single representative index each. -/
structure Fold (dst : ι → κ) where
  fibers : κ → Finset ι
  mem i j : i ∈ fibers j ↔ dst i = j
  small j : (fibers j).card ≤ 2
  rep : κ → ι

namespace Fold
variable {dst : ι → κ} (F : Fold dst)

def wire (x : Wire ι) : Wire κ where
  f j := ∑ i ∈ F.fibers j, x.f i
  ink b j := x.ink b (F.rep j)

theorem hol : Wire.HolMap F.wire := by
  intro x U h
  refine ⟨?_, fun j => h.2 _⟩
  intro j y
  simp only [wire, Finset.sum_apply]
  exact DifferentiableOn.fun_sum (fun i _ => h.1 i y)

theorem effect (h : Effect p r w u z ε) (he : 0 ≤ ε) :
    Effect p r (F.wire w) (fun b j => u b (F.rep j))
      (fun j => ∑ i ∈ F.fibers j, z i) (2 * ε) where
  packet _ := IsPacket.sum (fun i _ => h.packet i)
  ink b j := h.ink b _
  near j := by
    dsimp [Near, wire]
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine (SupLe.sum (fun i _ => h.near i)).mono ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast F.small j) he

theorem mass [Fintype ι] [Fintype κ] [Gate.Cash p] (y : κ → R3)
    (h : Effect p r w u z ε) (hu : ∀ b i, u b (F.rep (dst i)) = u b i) :
    (F.wire w).mass p.toRoom (p.port ∘ y) =
      w.mass p.toRoom (p.port ∘ (y ∘ dst)) := by
  classical
  funext b
  unfold Wire.mass
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := dst)
    (fun i _ => Finset.mem_univ (dst i)) _)
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [wire]
  rw [Port.packet_sum (by pay) (show 0 < p.h by pay) (fun i _ => (h.packet i).compact),
    Finset.smul_sum]
  refine Finset.sum_congr (by ext; simp [F.mem]) fun i hi => ?_
  rw [← (Finset.mem_filter.mp hi).2, h.ink, h.ink, hu]

end Fold

/-! ## Reindexing -/

/-- Relabel outlet wires. -/
def Wire.rename (τ : κ → ι) (x : Wire ι) : Wire κ where
  f := x.f ∘ τ
  ink b := x.ink b ∘ τ

theorem Wire.hol_rename (τ : κ → ι) : HolMap (rename τ) := fun h =>
  ⟨fun i => h.1 (τ i), fun i => h.2 (τ i)⟩

theorem Wire.mass_rename [Fintype ι] [Fintype κ] {τ : κ → ι}
    (h : Function.Bijective τ) (r : Room) {u : ι → Port} {v : κ → Port}
    (hv : v = u ∘ τ) (x : Wire ι) :
    (rename τ x).mass r v = x.mass r u := by
  subst v
  funext b
  exact Fintype.sum_bijective _ h _ _ (fun _ => rfl)

theorem Effect.rename {p : Cell} {r : Register} {x : Wire ι} {wt z ε}
    (h : Effect p r x wt z ε) (τ : κ → ι) :
    Effect p r (Wire.rename τ x) (fun b => wt b ∘ τ) (z ∘ τ) ε :=
  ⟨fun _ => h.packet _, fun _ _ => h.ink _ _, fun _ => h.near _⟩

theorem Wire.Valid.rename (h : w.Valid p R A) (τ : κ → ι) : (w.rename τ).Valid p R A :=
  ⟨fun _ => h.packet _, fun _ => h.sup _, fun _ _ => h.coeff _ _⟩

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
