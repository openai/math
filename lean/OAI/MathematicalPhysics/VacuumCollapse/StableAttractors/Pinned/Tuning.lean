module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Bell
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

/-!
# Tuning the WKB phase; reduction of the amplitude

Several parts of WKB ([V] I2 and M3–4).

* Preliminaries: saturation. We'll work only to finite target orders
  for phase and amplitude; we can saturate in the launch algebra.
* Next, the phase. Starting from the geometric-optics phase, we
  correct both slow and circle components. For slow we use one
  ordinary transport; for circle inversion a partial inverse that
  improves both family order and conormal order by one. (The latter
  gain is not from averaging but from nonresonance with the background
  circle.) The phase corrections have no prescribed localization.
* Then, reduction of the amplitude construction. We reduce to an
  extension problem for slow test functions (`Extension`). For
  that the only input needed from the corrected phase is a slow
  scalar, the mixed phase symbol, close to the original one. This
  file ends at the point where the direct and adjoint algorithms
  should diverge.

**Estimates.** As in `Bell`, we work with a gear B (with `Sound`
data in force) and write the bounds using `Bill` with three orders,
for the family, split, and total tail. Family-order gain steps are
normally of size `B.δ`; on the circle the partial inverse gives gain
**one**, which the wave operator can also cost. Most symbol estimates
are by `cash` (recursive bounds plus arithmetic to weaken; can use
local hypotheses, including the anonymous inequality hypotheses).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

noncomputable section

section
namespace Germ

variable {P : Patch}

public theorem wheel_mul (x y : Germ P) :
    wheel (x*y) = wheel x * y + x * wheel y := dif_mul ..

public theorem wheel_sum {I : Type} (s : Finset I) (f : I → Germ P) :
    wheel (∑ i ∈ s, f i) = ∑ i ∈ s, wheel (f i) := dif_sum ..

end Germ
end

namespace Gear
open scoped Est TensRing

open Set Germ Engine

variable (B : Gear)
variable {q d : ℝ}

/-! ## Finite-order targets and saturation

Work with the rate δ of `Gear.Sound`. We set finite-order goals for
phase and amplitude using `Tuned` (good phase) and `Volume`
(approximate solution). We'll saturate (first phase, then amplitude)
to eventually get a `Part`.

**Saturation in the algebra.** We pull back along arbitrary
representatives. `Closed` is our class of saturable assertions on
tuples of germs; they are expressed, on representatives, by `Sat`
predicates. It suffices that

* admissibility (`Fine`) for representatives is itself `Sat`, and
* our finite-order targets have suitable translations. These are
  conjunctions, with quantifiers, of some atomic tests (`Bill`,
  equalities etc.) applied to differential polynomials. We use
  `est_core` to translate, synthesizing right-hand sides for `Iff`
  (propositions) and `Holds` (raw functions representing terms).
  The result is `Sat` by `sati`. In particular it is important that
  all quantitative bounds *in the targets* are for the
  **subpower** gauge; the ordinary gauge also used elsewhere in the
  construction is not well-suited for saturation.
-/

/-- Regularity of a corrected phase, independently of the order to
which we have solved the eikonal. -/
@[mk_iff] class Tuned [B.Sound] (p : B.R) : Prop where
  real : cc p = p
  trace : B.Trace p (fun x => Complex.ofReal (B.r.p ⬝ᵥ x))
  near : Bill B.G (p - B.old) B.δ (B.level+1) 0
  tick : Bill B.G (wheel p) (B.δ+2) (B.level+1) (B.level+1)

open ER

/-- Amplitude to a given order: support and regularity, and errors in
the equation and in the launch boundary condition. -/
@[mk_iff] structure Volume (p : B.R) (q : ℝ) (z : B.Vec) : Prop where
  off (n) : Off B.dark (z n)
  size (n) : Bill B.G (z n) 0 B.level 0
  err (n) : Bill B.G (B.W p z n) q (B.level-1) 0
  launch (n) : ∃ f : ℋ (X 4 → ℂ),
    B.Trace (B.edge p z n) (fun x => B.r.a x n + f x) ∧ B.Data B.G (B.ε q) f

namespace Saturate
open scoped Sat.Tactic

abbrev Raw := Point → ℂ

variable {B} {I : Type}

def Closed (B : Gear) (P : (I → B.R) → Prop) : Prop :=
  ∃ Q, Sat Q ∧ ∀ z (x : ℋ (I → Raw)), (∀ n, Holds (z n) (x n)) → (P z ↔ Q (@x))

attribute [local estimate a -b] Iff
attribute [local est] and_congr exists_congr forall_congr'
attribute [local est 500] Iff.rfl

attribute [local estimate a -f] Holds
attribute [local est] Holds.add Holds.mul Holds.sub Holds.dif Holds.cc Holds.sum
attribute [local est 500] rep_self

variable {a : B.R} {u : ℋ Raw}
variable {d' : ℋ (X 4 → ℂ)}

@[local est] theorem off_iff (h : a.Holds u) (s : ℋ (Set Base)) :
    Off s a ↔ Ev (∀ x ∈ B.page.area, x.1 ∈ s → u x = 0) := by
  refine ⟨fun g => ?_, h.off⟩
  evt [g, h]
  intro x hx sx
  rw [← h x hx, g x hx sx]

@[local est] theorem trace_iff (h : a.Holds u) :
    B.Trace a d' ↔ Ev (∀ x ∈ B.diag, ∀ t, u (start x, t) = d' x) := by
  constructor <;> intro g <;> evt [g, h] <;> intro x hx t
  · rw [← h _ hx, g _ hx]
  · rw [h _ hx, g _ hx]

@[local est] theorem eq_iff {b : B.R} {p : Prop} (h : Off univ (a-b) ↔ p) :
    a = b ↔ p := by
  rw [← h, ← sub_eq_zero]
  exact ⟨fun h => h ▸ Off.zero, Off.all⟩

open Ink
variable {m r : ℝ}

@[local est] theorem bill_iff (h : a.Holds u) :
    Bill B.G a q m r ↔
      Line B.toBook u q m B.K.g ∧ Edge B.toBook u q r B.K.g := by
  refine ⟨fun b => ?_, fun ⟨l, e⟩ => l.bill_aux e h⟩
  have ha : Same B.toBook u a.rep := h.mono fun he _ hx => (he _ hx).symm
  exact ⟨b.split.congr ha, b.tail.congr ha⟩

/-- Reach all orders simultaneously by lifting to representatives. -/
theorem compact [Countable I] {P : ℝ → (I → B.R) → Prop}
    (hp : ∀ q, Closed B (P q))
    (mono : ∀ {q d z}, P q z → d ≤ q → P d z)
    (h : ∀ q : ℝ, 0 ≤ q → ∃ z, P q z) :
    ∃ z, ∀ q, P q z := by
  choose Q sat lift using hp
  have good : Sat (fun x : ℋ (I → Raw) => ∀ n, Fine B.page (x n)) := by sati
  obtain ⟨x, hx⟩ := Sat.compact_nat (fun n => good.and (sat n)) (by
    intro n
    obtain ⟨z, hz⟩ := h n (Nat.cast_nonneg _)
    exact ⟨fun k => (z k).rep, fun i hi => ⟨fun k => (z k).fine,
      (lift _ _ _ (fun k => rep_self (z k))).mp (mono hz (Nat.cast_le.mpr hi))⟩⟩)
  refine ⟨fun k => wrap ((hx 0).1 k), fun q => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt q
  exact mono ((lift _ _ (@x) (fun k => wrap_eq _)).mpr (hx n).2) hn.le

theorem volume (p : B.R) : Closed B (B.Volume p q) := by
  refine ⟨?_, ?_, ?lift⟩
  case lift =>
    intro z x hz
    rw [volume_iff]
    unfold W driftOp wave edge D dx ds wheel
    est_core
  sati

theorem phase [B.Sound] : Closed B (fun z =>
    B.Tuned (z ()) ∧ Bill B.G (B.eik (z ())) q B.level 0) := by
  refine ⟨?_, ?_, ?lift⟩
  case lift =>
    intro z x hz
    dsimp only
    rw [tuned_iff]
    unfold eik D dx wheel
    est_core
  sati

end Saturate

theorem Volume.mono {B : Gear} {p : B.R} {z} (hz : B.Volume p q z) (le : d ≤ q) :
    B.Volume p d z := by
  obtain ⟨off, size, w, e⟩ := hz
  refine ⟨off, size, fun n => (w n).mono le le_rfl le_rfl, fun n => ?_⟩
  obtain ⟨f, t, a⟩ := e n
  exact ⟨f, t, fun x hx => (a x hx).mono (Book.ε_dom le)⟩

/-! ## Phase recursion -/

variable [B.Sound]

/-! ### Common inverse for the circle part -/

/-- Partial inverse of `k * gap * wheel` (using nonresonance on the
circle-support). -/
def ringBack (f : B.R) := B.α * (B.key * anti f)

/-- Leading transport. -/
def flow (f : B.R) := ∑ i, B.velocity i * B.D i f

omit [B.Sound] in
theorem ringBack_off {S : ℋ (Set Base)} {f : B.R}
    (h : Off S f) : Off S (B.ringBack f) :=
  (h.anti.mul_left _).mul_left _

theorem ringBack_gain {f : B.R} {m : ℝ}
    (h : Bill B.G f q m 0) :
    Bill B.G (B.ringBack f) (q+1) (m+1) (m+1) := by
  unfold ringBack
  cash

theorem ringBack_trace (f : B.R) : B.Trace (B.ringBack f) (fun _ => 0) :=
  .ofOff (((anti_still f).mul_left _).mul_left _) B.stock.diag

theorem ringBack_tick (f : B.R) :
    wheel (B.ringBack f) = B.α * (B.key * osc f) := by
  rw [ringBack, wheel, dif_mul, Book.dif_α, zero_mul, zero_add, dif_mul,
    show dif _ B.key = 0 from B.slow_key, zero_mul, zero_add, ← wheel, wheel_anti]

theorem ringBack_gap (f : B.R) :
    B.k * B.gap * wheel (B.ringBack f) = osc f := by
  rw [ringBack_tick]
  tens_ring [B.cancel, B.key_turns (osc_still f)]

theorem ringBack_flow (f : B.R) :
    B.flow (B.ringBack f) = osc f + ∑ i, B.velocity i * dx i (B.ringBack f) := by
  rw [← ringBack_gap]
  unfold flow gap D
  tens_ring

/-! ### Bounds for tuned phases -/

attribute [local est 1100] Tuned.near

theorem bill_phase (p : B.R) [B.Tuned p] :
    Bill B.G p 0 (B.level+1) 0 := by
  rw [← sub_add_cancel p B.old]; cash [B.rate]

@[local est 1100]
theorem near_D (p : B.R) [B.Tuned p] (i) :
    Bill B.G (B.D i p - dx i B.old) B.δ B.level 0 := by
  rw [D, add_sub_right_comm, dx, ← dif_sub, ← dx]
  cash [Tuned.tick (p := p)]

@[local est]
theorem bill_D (p : B.R) [B.Tuned p] (i) : Bill B.G (B.D i p) 0 B.level 0 := by
  rw [← sub_add_cancel (B.D i p) (dx i B.old)]; cash [B.rate]

@[local est 1100]
theorem tick_D (p : B.R) [B.Tuned p] (i) :
    Bill B.G (wheel (B.D i p)) (B.δ+1) B.level B.level := by
  rw [wheel_D, D]
  cash [Tuned.tick (p := p)]

@[local est 1100]
theorem near_wind (p : B.R) [B.Tuned p] (i) :
    Bill B.G (B.wind p i - B.velocity i) B.δ B.level 0 := by
  rw [show B.wind p i - B.velocity i =
      2 * ∑ j, (B.a i j - B.a₀ i j) * B.D j p +
      2 * ∑ j, B.a₀ i j * (B.D j p - dx j B.old) by
    unfold wind velocity; tens_ring]
  cash [B.rate]

@[local est 1100]
theorem tick_wind (p : B.R) [B.Tuned p] (i) :
    Bill B.G (wheel (B.wind p i)) (B.δ+1) B.level B.level := by
  rw [wind, wheel_mul, show wheel (2 : B.R) = 0 from dif_ofNat .., zero_mul, zero_add]
  simp only [wheel_sum, wheel_mul]
  cash [B.rate]

theorem tick_eik (p : B.R) [B.Tuned p] :
    Bill B.G (wheel (B.eik p)) (B.δ+1) B.level B.level := by
  simp only [eik, wheel_sum, wheel_mul]
  cash [B.rate]

theorem real_eik (p : B.R) [B.Tuned p] : cc (B.eik p) = B.eik p := by
  simp only [eik, cc_sum, cc_mul, cc_D, B.stock.real_a, Tuned.real]

theorem real_velocity (i) : cc (B.velocity i) = B.velocity i :=
  (B.bend i).real

theorem cc_flow (g : B.R) : cc (B.flow g) = B.flow (cc g) := by
  simp only [flow, cc_sum, cc_mul, real_velocity, cc_D]

/-! ### Phase correction and iteration -/

omit [B.Sound] in
theorem flow_add (g h : B.R) : B.flow (g+h) = B.flow g + B.flow h := by
  simp only [flow, D_add, mul_add, Finset.sum_add_distrib]

/-- Invert reference transport up to a gain (zero trace). -/
theorem phase_correction (f : B.R)
    (hf : Bill B.G f q B.level 0)
    (ht : Bill B.G (wheel f) (B.δ+1) B.level B.level) :
    ∃ g, B.Trace g (fun _ => 0) ∧
      Bill B.G g q (B.level+1) 0 ∧
      Bill B.G (wheel g) (B.δ+2) (B.level+1) (B.level+1) ∧
      (∀ i, Bill B.G (B.D i g) q B.level 0) ∧
      Bill B.G (f - B.flow g) (q+B.δ) B.level 0 := by
  obtain ⟨h, s, b, e, t⟩ := B.roll (slow_avg f) hf.avg
  have b' := B.ringBack_gain hf
  refine ⟨h+B.ringBack f, ?_, by cash, ?_, ?_, ?_⟩
  · simpa using t.add (B.ringBack_trace f)
  · rw [wheel, dif_add, ← wheel, s, zero_add, ringBack_tick, ← anti_wheel]
    cash
  · intro i; rw [D_add, B.D_slow _ s, D]; cash
  · have e' : B.flow h = avg f := by simp only [flow, fun i => B.D_slow i s, e]
    rw [flow_add, e', ringBack_flow, ← add_assoc, osc_eq,
      add_sub_cancel, ← sub_sub, sub_self, zero_sub]
    cash [B.rate]

theorem update (p g : B.R) :
    B.eik (p-g) =
      ((B.eik p - B.flow g) -
        ∑ i, (B.wind p i - B.velocity i) * B.D i g) + B.eik g := by
  simp only [eik, wind, flow, D_sub]
  tens_ring [B.a_symm]

/-- Applying the linear correction to gain δ. -/
theorem step (p : B.R) [B.Tuned p] (_ : B.δ ≤ q) (_ : d ≤ q+B.δ)
    (hp : Bill B.G (B.eik p) q B.level 0) :
    ∃ p', B.Tuned p' ∧ Bill B.G (B.eik p') d B.level 0 := by
  -- Solve for half the correction, then symmetrize.
  let f := c (2⁻¹) * B.eik p
  have hf : f + cc f = B.eik p := by
    simp only [f, cc_mul, cc_c, map_inv₀, map_ofNat, B.real_eik, ← add_mul, ← c_add]
    norm_num
  have hf' : Bill B.G (wheel f) (B.δ+1) B.level B.level := by
    rw [wheel_mul, show wheel _ = 0 from dif_c _ _, zero_mul, zero_add]
    cash [B.tick_eik p]
  obtain ⟨g, tr, cost, tick, dg, e⟩ :=
    B.phase_correction (q := q) f (by unfold f; cash) hf'
  let h := g + cc g
  refine ⟨p - h, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [cc_sub, Tuned.real, cc_add, cc_twice, add_comm]
  · simpa using (Tuned.trace (p := p)).sub (tr.add tr.cc)
  · rw [sub_right_comm]; unfold h; cash
  · rw [wheel, dif_sub, dif_add, dif_cc]
    exact (Tuned.tick (p := p)).sub (tick.add tick.cc)
  · have dh (i) : Bill B.G (B.D i h) q B.level 0 := by
      rw [D_add, ← B.cc_D]; cash
    have e' : Bill B.G (B.eik p - B.flow h) (q+B.δ) B.level 0 := by
      rw [← hf, flow_add, ← B.cc_flow, add_sub_add_comm, ← cc_sub]
      exact e.add e.cc
    rw [B.update]
    have ee : Bill B.G (B.eik h) d B.level 0 := by unfold eik; cash
    cash

theorem start_phase :
    B.Tuned B.old ∧ Bill B.G (B.eik B.old) B.δ B.level 0 := by
  refine ⟨⟨?_, B.plane, ?_, ?_⟩, ?_⟩
  · exact Sound.old.real
  · rw [sub_self]; exact Bill.zero
  · rw [B.slow_old]; exact Bill.zero
  · have e : B.eik B.old =
        ∑ i, ∑ j, (B.a i j - B.a₀ i j) * dx i B.old * dx j B.old := by
      simp only [eik, fun i => B.D_slow i B.slow_old]
      tens_ring [B.null]
    rw [e]
    cash [B.rate]

theorem phase (d : ℝ) :
    ∃ p, B.Tuned p ∧ Bill B.G (B.eik p) d B.level 0 := by
  rcases le_total d B.δ with h|h
  · obtain ⟨t, e⟩ := B.start_phase
    exact ⟨B.old, t, e.mono h le_rfl le_rfl⟩
  apply arch_up (fun d => ∃ p, B.Tuned p ∧ Bill B.G (B.eik p) d B.level 0)
    h B.rate.1 ⟨_, B.start_phase⟩
  rintro _ _ h₁ _ _ h₂ ⟨p, t, e⟩
  exact B.step p h₁ h₂ e

/-- Reduction to the amplitude problem, at any desired finite
order and assuming a well-behaved phase given. -/
theorem of_volume
    (build : ∀ (p : B.R), B.Tuned p → ∀ d : ℝ, 0 ≤ d → ∃ z, B.Volume p d z) :
    ∃ p z, B.Part p z := by
  obtain ⟨v, hv⟩ := Saturate.compact (fun _ => Saturate.phase (B := B))
    (fun h le => ⟨h.1, h.2.mono le le_rfl le_rfl⟩) (by
      intro q _
      obtain ⟨p, hp⟩ := B.phase q
      exact ⟨fun _ => p, hp⟩)
  let p := v ()
  have t : B.Tuned p := (hv 0).1
  obtain ⟨z, hz⟩ :=
    Saturate.compact (fun _ => Saturate.volume p) Volume.mono (build p t)
  exact ⟨p, z, Tuned.real, Tuned.trace, (hz 0).off, B.bill_phase p,
    ⟨_, B.rate.1, Tuned.near⟩, (hz 0).size, fun q => (hv q).2,
    fun n q => (hz q).err n, fun n q => (hz q).launch n⟩

/-! ## Amplitude: target a slow extension problem

The class of slow symbols here is the ball about the leading mixed
phase symbol (the gap). Define the *fast operator* `A` as
`k * σ * wheel + τ * wave`. We will split W into iA plus
ordinary transport (also carrying a factor i), modulo terms gaining
a power, with some σ in this ball.

This is where the two scales interact. A can lose a full
power on general fields, while on oscillations we can invert
its leading part by `ringBack`. All that will remain after
this file is `Extension`:

> Each slow amplitude (e.g. transport solution) can be altered by
> a subleading term so that A applied to the result gains a power.

This is not automatic from the inversion of oscillations. Its proof
uses the structure (rank-one singularity and circle-shift mode).
-/

@[expose] public def τ := -ι * B.b

@[expose] public def A (σ : B.R) (z : B.Vec) : B.Vec :=
  fun n => B.k * σ * wheel (z n) + B.τ * B.wave z n

@[expose] public def Extension : Prop :=
  ∀ σ : B.R, Slow σ → Bill B.G (σ - B.gap) B.δ (-1) (-1) →
  ∀ (q : ℝ) (u : B.Vec),
    (∀ n, Slow (u n)) →
    (∀ n, Bill B.G (u n) q B.level 0) →
    (∀ n, Off B.dark (u n)) →
    ∃ z : B.Vec,
      (∀ n, Off B.dark (z n)) ∧
      (∀ n, Bill B.G (z n - u n) (q+B.δ) B.level 0) ∧
      (∀ n, Bill B.G (B.A σ z n) (q+B.δ) (B.level-1) 0)

@[est] public theorem bill_τ : Bill B.G B.τ B.δ (B.level+100) 0 := by
  unfold τ; cash

@[est] public theorem bill_gap : Bill B.G B.gap 0 (-1) (-1) := by
  unfold gap; cash

omit [B.Sound] in
@[est] public theorem slow_τ : Slow B.τ :=
  Slow.i.neg.mul (Slow.c _)

omit [B.Sound] in
public theorem A_add (σ : B.R) (z w : B.Vec) :
    B.A σ (z+w) = B.A σ z + B.A σ w := by
  funext n
  simp only [A, Pi.add_apply, wheel, dif_add, wave_add, mul_add]
  abel

public theorem A_off (σ : B.R) {z : B.Vec} (hz : ∀ n, Off B.dark (z n)) (n) :
    Off B.dark (B.A σ z n) :=
  (((hz n).dif B.open_dark _).mul_left _).add ((B.wave_off hz n).mul_left _)

/-! ### The first and zeroth order coefficients -/

variable {G : Gauge}

omit [B.Sound] in
@[local est] theorem bill_branch (p : Prop) [Decidable p] {a : B.R} {m r : ℝ}
    (h : Bill G a q m r) : Bill G (if p then a else 0) q m r := by
  split
  · exact h
  · exact Bill.zero

/-- Nominal first order coefficient (using reference principal
coefficients and the mean drift). -/
def first₀ (i) (n m : IdS) :=
  if B.transpose then
    (if n = m then 2 * ∑ j, dx j (B.a₀ i j) else 0) - avg (B.drift i m n)
  else avg (B.drift i n m)

@[local est] theorem slow_first₀ (i n m) : Slow (B.first₀ i n m) := by
  unfold first₀; split_ifs <;> cash

@[local est] theorem bill_first₀ (i n m) : Bill G (B.first₀ i n m) 0 (B.level+2) 0 := by
  unfold first₀; split <;> cash

@[local est 1100] theorem a_close (i j) :
    Bill B.G (B.D j (B.a i j) - dx j (B.a₀ i j)) B.δ (B.level+2) 0 := by
  rw [D, add_sub_right_comm, dx, ← dif_sub, ← dx]
  cash [B.rate]

@[local est] theorem bill_Da (i j) :
    Bill B.G (B.D j (B.a i j)) 0 (B.level+2) 0 := by
  unfold D; cash

@[local est 1100] theorem near_first (i n m) :
    Bill B.G (B.first i n m - B.first₀ i n m) B.δ (B.level+2) 0 := by
  unfold first first₀
  split
  · rw [sub_sub_sub_comm, ite_sub_ite, sub_zero, ← mul_sub,
      ← Finset.sum_sub_distrib, ← osc_eq, ← anti_wheel]
    cash [B.rate]
  · rw [← osc_eq, ← anti_wheel]
    cash [B.rate]

@[local est] theorem bill_first (i n m) :
    Bill B.G (B.first i n m) 0 (B.level+2) 0 := by
  rw [← sub_add_cancel (B.first i n m) (B.first₀ i n m)]; cash [B.rate]

omit [B.Sound] in
public theorem mass_eq (n m) :
    B.mass n m = B.charge0 n m + B.k * wheel (B.hum n) * B.β m := by
  unfold charge0; ring

@[local est] theorem bill_mass' (n m) : Bill B.G (B.mass n m) (-1) (B.level+1) 0 := by
  rw [mass_eq]; cash

theorem rough (i) {f : B.R} {m : ℝ} (_ : 1 ≤ m) (hf : Bill B.G f q m 0) :
    Bill B.G (B.D i f) (q-1) (m-B.wt i) 0 := by
  unfold D; cash

@[local est] theorem bill_potential (n m) :
    Bill B.G (B.potential n m) (-1) (B.level+1) 0 := by
  unfold potential; split
  · cash [fun i j => B.rough i (by ledger) (B.bill_Da i j),
      fun i => B.rough i (by ledger) (B.bill_drift i m n)]
  · cash

/-! ### Inverting oscillations to leading order -/

/-- With two fast derivatives, the charge of a principal
coefficient reduces the conormal loss to one. Background
eikonal cancellation reduces family loss to one as well. -/
public theorem wave_loss {z : B.Vec} (hz : ∀ n, Bill B.G (z n) q B.level 0) (n) :
    Bill B.G (B.wave z n) (q-1) (B.level-1) 0 := by
  have chain (i j) :
      B.D i (B.D j (z n)) =
        (dx i (B.D j (z n)) + B.k * B.φ i * dx j (wheel (z n))) +
        B.k * B.k * B.φ i * B.φ j * wheel (wheel (z n)) := by
    rw [D, wheel_D]
    conv_lhs => arg 2; arg 2; rw [D]
    ring
  have e :
      (∑ i, ∑ j, B.a i j * B.D i (B.D j (z n))) =
      (∑ i, ∑ j, (B.a i j * dx i (B.D j (z n)) +
        B.a i j * B.k * B.φ i * dx j (wheel (z n)))) +
      B.k * B.k * B.defect * wheel (wheel (z n)) := by
    have k := (wheel_still (wheel (z n))).either B.stock.eik
    simp only [chain]
    tens_ring [k]
  have bd i n := B.rough i (by ledger) (hz n)
  rw [wave, e]
  cash

/-- Invert the fast operator on oscillations to leading order.
This works for both orientations and preserves support. -/
public theorem ripple {σ : B.R} {f : B.Vec}
    (near : Bill B.G (σ - B.gap) B.δ (-1) (-1))
    (off : ∀ n, Off B.dark (f n))
    (cost : ∀ n, Bill B.G (f n) q (B.level-1) 0) :
    ∃ y : B.Vec, (∀ n, Off B.dark (y n)) ∧
      (∀ n, Bill B.G (y n) (q+1) B.level 0) ∧
      (∀ n, Bill B.G (B.A σ y n - osc (f n)) (q+B.δ) (B.level-1) 0) := by
  let y : B.Vec := fun n => B.ringBack (f n)
  have hy (n) : Bill B.G (y n) (q+1) B.level 0 :=
    (B.ringBack_gain (cost n)).mono le_rfl (by ledger) (by ledger)
  refine ⟨y, fun n => B.ringBack_off (off n), hy, fun n => ?_⟩
  rw [← ringBack_gap, A]
  change Bill _ (_ + _ - B.k * B.gap * wheel (y n)) _ _ _
  rw [add_sub_right_comm, ← sub_mul, ← mul_sub]
  cash [B.wave_loss hy n]

/-! ### The ordinary transport part -/

/-- Nominal matrix potential for transport. -/
def M₀ (n m : IdS) :=
  (if n = m then ∑ i, ∑ j, B.a₀ i j * dx i (dx j B.old) else 0) +
  ∑ i, B.first₀ i n m * dx i B.old

/-- Slow transport. -/
def T (z : B.Vec) : B.Vec := fun n =>
  (∑ i, B.velocity i * dx i (z n)) + ∑ m, B.M₀ n m * z m

theorem slow_M (n m) : Slow (B.M₀ n m) := by
  unfold M₀; split <;> cash

@[local est] theorem bill_M (n m) : Bill G (B.M₀ n m) 0 (B.level-1) 0 := by
  unfold M₀; cash

variable (p : B.R) [B.Tuned p]

@[local est 1100] theorem near_DD (i j) :
    Bill B.G (B.D i (B.D j p) - dx i (dx j B.old)) B.δ (B.level-1) 0 := by
  rw [D, add_sub_right_comm, dx, ← dif_sub, ← dx]
  cash

@[local est 1100] theorem near_M (n m) :
    Bill B.G (B.shift p n m - B.M₀ n m) B.δ (B.level-1) 0 := by
  unfold shift M₀
  rw [add_sub_add_comm, ite_sub_ite, sub_zero]
  simp only [← Finset.sum_sub_distrib]
  have e (a b c d : B.R) : a*b - c*d = a*(b-d) + (a-c)*d := by ring
  simp only [e]
  cash [B.rate]

/-- The mixed phase symbol with tuned phase.
We will take just its average for the fast operator. -/
def mixed := ∑ i, B.wind p i * B.φ i

theorem symbol_near : Bill B.G (avg (B.mixed p) - B.gap) B.δ (-1) (-1) := by
  rw [← B.slow_gap.avg_eq, ← avg_sub, mixed, gap, ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  cash

@[local est 1100] theorem symbol_osc :
    Bill B.G (osc (B.mixed p)) (B.δ+1) (-1) (-1) := by
  have e (i) : wheel (B.φ i) = 0 := B.slow_φ i
  rw [← anti_wheel, mixed]
  simp only [wheel_sum, wheel_mul, e, mul_zero, add_zero]
  cash

/-- The WKB operator up to power gain is the fast operator
plus ordinary transport (both multiplied by i). In the latter we can
also replace the argument by anything equal to leading order. -/
theorem compare {z u : B.Vec} (hz : ∀ n, Bill B.G (z n) q B.level 0)
    (hu : ∀ n, Bill B.G (z n - u n) (q+B.δ) B.level 0) (n) :
    Bill B.G (B.W p z n - ι * (B.T u n + B.A (avg (B.mixed p)) z n))
      (q+B.δ) (B.level-1) 0 := by
  rw [show B.W p z n - ι * (B.T u n + B.A (avg (B.mixed p)) z n) =
      ι * ((∑ i, (B.wind p i - B.velocity i) * dx i (z n)) +
        (∑ m, (B.shift p n m - B.M₀ n m) * z m) +
        B.k * osc (B.mixed p) * wheel (z n) + B.T (z-u) n) by
    rw [osc_eq, mixed]
    simp only [W, driftOp, T, A, τ, D, Pi.sub_apply, dx, dif_sub]
    tens_ring [@ι_mul B.page]]
  have ht : Bill B.G (B.T (z-u) n) (q+B.δ) (B.level-1) 0 := by
    simp only [T, Pi.sub_apply]; cash
  cash

/-- The leading approximation on the launch diagonal.
The nominal differentiation losses in the error are harmless
for taking this trace. -/
theorem leading {z u : B.Vec} (hz : ∀ n, Bill B.G (z n) q B.level 0)
    (hu : ∀ n, Bill B.G (z n - u n) (q+B.δ) B.level 0) (n) :
    ∃ f : ℋ (X 4 → ℂ), B.Trace (ι * B.lock * u n - B.edge p z n) f ∧
      B.Data B.G (B.ε (q+B.δ)) f := by
  -- The term with apparent power loss vanishes in trace.
  let bad := B.b * (2 * ∑ i, B.a i 0 * (B.k * B.φ i * wheel (z n)))
  have tr : B.Trace bad (fun _ => 0) := by
    apply Trace.ofOff _ B.stock.diag
    exact ((Off.sum _ _ (fun i =>
      ((wheel_still _).mul_left _).mul_left _)).mul_left _).mul_left _
  refine ⟨_, B.traced _, ?_⟩
  have tr' := (B.traced (ι * B.lock * u n - B.edge p z n)).add tr
  simp only [add_zero] at tr'
  apply B.trace_bill (m := B.level-1) _ tr'
  rw [show ι * B.lock * u n - B.edge p z n + bad =
      -(ι * B.lock * (z n - u n) +
        ι * (ds (p - B.old) + (B.wind p 0 - B.velocity 0)) * z n +
        B.b * (ds (z n) + 2 * (∑ i, B.a i 0 * dx i (z n)) +
          ∑ m, B.first 0 n m * z m)) by
    simp only [bad, lock, edge, D, ds, dif_sub]
    tens_ring]
  cash

/-! ### Correcting an amplitude -/

/-- Lift a slow transport solution to solve W to leading
order, maintaining dark vanishing. -/
theorem correction (ext : B.Extension) {f u : B.Vec}
    (off : ∀ n, Off B.dark (f n))
    (hf : ∀ n, Bill B.G (f n) q (B.level-1) 0)
    (slow : ∀ n, Slow (u n))
    (hu : ∀ n, Bill B.G (u n) q B.level 0)
    (offu : ∀ n, Off B.dark (u n))
    (eq : ∀ n, ι * B.T u n = avg (f n)) :
    ∃ z : B.Vec,
      (∀ n, Off B.dark (z n)) ∧
      (∀ n, Bill B.G (z n) q B.level 0) ∧
      (∀ n, Bill B.G (z n - u n) (q+B.δ) B.level 0) ∧
      (∀ n, Bill B.G (f n - B.W p z n) (q+B.δ) (B.level-1) 0) := by
  let σ := avg (B.mixed p)
  obtain ⟨x, offx, dx', ex⟩ :=
    ext σ (slow_avg _) (B.symbol_near p) q u slow hu offu
  obtain ⟨y, offy, dy', ey⟩ :=
    B.ripple (f := fun n => -ι * f n) (σ := σ) (q := q)
      (B.symbol_near p) (fun n => (off n).mul_left _) (fun n => by cash)
  let z := x+y
  have dz (n) : Bill B.G (z n - u n) (q+B.δ) B.level 0 := by
    unfold z
    rw [Pi.add_apply, add_sub_right_comm]
    cash [B.rate]
  have hz (n) : Bill B.G (z n) q B.level 0 := by
    rw [← sub_add_cancel (z n) (u n)]; cash [B.rate]
  refine ⟨z, fun n => (offx n).add (offy n), hz, dz, fun n => ?_⟩
  rw [show f n - B.W p z n =
      -(B.W p z n - ι * (B.T u n + B.A σ z n)) -
      ι * (B.A σ x n + (B.A σ y n - osc (-ι * f n))) by
    rw [osc_scale Slow.i.neg, osc_eq, ← eq]
    dsimp only [z]
    rw [A_add, Pi.add_apply]
    tens_ring [@ι_mul B.page]]
  cash [B.compare p hz dz n]

/-- Apply the preceding leading-order correction to both the equation
and launch residual (compatibility: both vanish in the dark). -/
theorem improve (ext : B.Extension) (_ : 0 ≤ q) {z : B.Vec} (vol : B.Volume p q z) :
    ∃ z', B.Volume p (q+B.δ) z' := by
  obtain ⟨off, hz, err, launch⟩ := vol
  choose s tr hs using launch
  have offs (n) : Ev (EqOn (s n) 0 (B.diag ∩ start ⁻¹' B.dark)) := by
    obtain ⟨_, g⟩ := B.geom
    evt [tr n, B.edge_off p off n, g.fit] with t e f
    intro x hx
    have a : B.r.a x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => (f h).2 hx.2)
    simpa [t x hx.1, a] using e (start x, 0) hx.1 hx.2
  have offW := B.W_off p off
  obtain ⟨u, slow, hu, offu, eq, tu⟩ :=
    B.carrier (d := fun n => s n) B.slow_M B.bill_M err hs offW offs
  obtain ⟨y, offy, hy, dy, ey⟩ := B.correction p ext offW err slow hu offu eq
  refine ⟨z-y, fun n => (off n).sub (offy n), ?_, ?_, ?_⟩
  · intro n; rw [Pi.sub_apply]; cash
  · rw [W_sub]; exact ey
  · rw [edge_sub]
    intro n
    obtain ⟨f, ty, hf⟩ := B.leading p hy dy n
    refine ⟨f, ?_, hf⟩
    rw [Pi.sub_apply, show B.edge p z n - B.edge p y n =
      B.edge p z n - ι * B.lock * u n + (ι * B.lock * u n - B.edge p y n) by abel]
    simpa using ((tr n).sub (tu n)).add ty

omit [B.Tuned p] in
theorem start_volume : B.Volume p 0 0 := by
  refine ⟨fun _ => Off.zero, fun _ => Bill.zero, ?_, ?_⟩
  · rw [W_zero]; exact fun _ => Bill.zero
  · rw [edge_zero]
    intro n
    refine ⟨fun x => -B.r.a x n, ?_, ?_⟩
    · simp only [add_neg_cancel]; exact Trace.zero
    · simp only [Book.ε_zero]
      exact fun x _ => ((B.burst.a x).clm (ContinuousLinearMap.proj n)).neg

/-- End of reduction. -/
public theorem of_extension (ext : B.Extension) : ∃ p z, B.Part p z := by
  apply B.of_volume
  intro p t d hd
  apply arch_up (fun q => ∃ z, B.Volume p q z) hd B.rate.1 ⟨_, B.start_volume p⟩
  rintro _ _ h _ _ le ⟨_, v⟩
  obtain ⟨_, v'⟩ := B.improve p ext h v
  exact ⟨_, v'.mono le⟩

end Gear

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
