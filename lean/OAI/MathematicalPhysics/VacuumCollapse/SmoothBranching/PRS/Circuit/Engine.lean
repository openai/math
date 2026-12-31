module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Badge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Cycle tuning criterion

The algebra side of our feedback design (PRS IV.C). First a general finite
robust scalar test, then the special cycle tuner, then criteria to certify
smooth circuits of the indicated design.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

/-!
# The finite model of a feedback circuit

In the large twist design of PRS IV.C, after collapsing each narrow physical
device to an angular symbol, signals are **scalar** per port. Here we set up
a robust test at that level. Supports both circles (homogeneous test) and
bordered tests with one input and one output; the latter will detect a pole
crossing without following any eigenvalues individually.

The circuit is tested **forward** in outward coordinates, so unlike stabilization
to zero we will design cycles of large gain. Robustness is on a fixed segment
(finite ticks, with all variations compact), not globally uniform as rates rise.
-/

@[expose] public section
noncomputable section

open Filter Ultra
open scoped Topology

/-- Ideal signal map on a finite set of ports, optionally bordered at one port.
When unbordered we still include a *trivial* scalar channel through the test,
with target response one. -/
structure Model (ι : Type) where
  active : Finset ι
  pin : Option ι
  weight : ι → ι → ℂ
  target : ℂ

lemma near_close {X : Type} [PseudoMetricSpace X] {x y : Hy X} {a : X} {d : Hy ℝ}
    (hy : Near (𝓝 a) y) (hd : Near (𝓝 0) d) (h : Ev (dist x y ≤ d)) :
    Near (𝓝 a) x := by
  refine hy.trans_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hd.tendsto)
  exact h.mono (fun he => (dist_comm ..).trans_le he)

namespace Model

variable {ι : Type} (m : Model ι)

open scoped Classical in
def feed (q : ℂ) (i : ι) : ℂ := if m.pin = some i then q else 0

/-- Would-be output voltages, given port values `x` and defect `q`.
The argument `A` is the actual matrix, close to `m.weight`. -/
def send (A : ι → ι → ℂ) (x : ι → ℂ) (q : ℂ) (i : ι) : ℂ :=
  m.feed q i + ∑ j ∈ m.active, A i j * x j

/-- Observation row (or identity in the unbordered case). -/
def observe (x : ι → ℂ) (q : ℂ) : ℂ :=
  match m.pin with
  | some i => x i
  | none => q

def size (x : ι → ℂ) (q : ℂ) : ℝ :=
  max ‖fun i : {i // i ∈ m.active} => x i‖ ‖q‖

/-- Exact no-kernel and defect rule. -/
structure Exact : Prop where
  pin {i : ι} : m.pin = some i → i ∈ m.active
  response (x : ι → ℂ) (q : ℂ) :
    (∀ i ∈ m.active, x i = m.send m.weight x q i) →
    q = m.target * m.observe x q ∧
    (m.observe x q = 0 → ∀ i ∈ m.active, x i = 0)

/-- A perturbed matrix and approximate solution with wanted observation `v`.
Here `ε` governs all errors; in the loop it permits also a relative error on
each voltage. -/
structure Trial (ε : ℝ) (A : ι → ι → ℂ) (x : ι → ℂ) (q v : ℂ) : Prop where
  error : ∀ i ∈ m.active, ∀ j ∈ m.active, ‖A i j - m.weight i j‖ ≤ ε
  loop (i : ι) : i ∈ m.active →
    ‖x i - m.send A x q i‖ ≤ ε * ‖m.send A x q i‖ + ε
  row : ‖m.observe x q - v‖ ≤ ε

/-- Robust no-kernel and defect test. If observation is unit, the defect has to
be near the ideal one. If it is zero, uniqueness holds at unit size. -/
structure Stable (ε : ℝ) : Prop where
  check {A : ι → ι → ℂ} {x : ι → ℂ} {q v : ℂ} :
    m.Trial ε A x q v → 1 ≤ max (m.size x q) ‖v‖ →
    ‖q - m.target * v‖ < ‖v‖ / 8

variable {m}

theorem Trial.smul {ε : ℝ} {A : ι → ι → ℂ} {x : ι → ℂ} {q v a : ℂ}
    (h : m.Trial ε A x q v) (hl : ‖a‖ ≤ 1) : m.Trial ε A (a • x) (a * q) (a * v) := by
  have he : ‖a‖ * ε ≤ ε := mul_le_of_le_one_left ((norm_nonneg _).trans h.row) hl
  refine ⟨h.error, fun i hi => ?_, ?_⟩
  · have f : m.feed (a * q) i = a * m.feed q i := by
      unfold feed
      split
      · rfl
      · rw [mul_zero]
    have e : m.send A (a • x) (a * q) i = a * m.send A x q i := by
      simp only [send, f, mul_add, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact congrArg (_ + ·)
        (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)
    rw [e, Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (h.loop i hi) (norm_nonneg _))
    rw [mul_add, mul_left_comm]
    exact add_le_add_right he _
  · have e : m.observe (a • x) (a * q) = a * m.observe x q := by
      unfold observe
      cases m.pin <;> rfl
    rw [e, ← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left h.row (norm_nonneg _)).trans he

lemma stable_of_unit {ε : ℝ} (h : ∀ A x q v, m.Trial ε A x q v →
    max (m.size x q) ‖v‖ = 1 → ‖q - m.target * v‖ < ‖v‖ / 8) : m.Stable ε := by
  refine ⟨?_⟩
  intro A x q v ht hn
  let R := max (m.size x q) ‖v‖
  have hR : 0 < R := zero_lt_one.trans_le hn
  let a : ℂ := (R⁻¹ : ℝ)
  have ha : ‖a‖ = R⁻¹ := (Complex.norm_real _).trans (Real.norm_of_nonneg (inv_nonneg.mpr hR.le))
  have ha1 : ‖a‖ ≤ 1 := ha.trans_le (inv_le_one_of_one_le₀ hn)
  have e : m.size (a • x) (a * q) = ‖a‖ * m.size x q := by
    unfold size
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), norm_mul]
    exact congrArg (max · _) (norm_smul a (fun i : {i // i ∈ m.active} => x i))
  have et : max (m.size (a • x) (a * q)) ‖a * v‖ = 1 := by
    rw [e, norm_mul, ← mul_max_of_nonneg _ _ (norm_nonneg _), ha]
    exact inv_mul_cancel₀ hR.ne'
  have hs := h _ _ _ _ (ht.smul ha1) et
  rwa [mul_left_comm, ← mul_sub, norm_mul, norm_mul, mul_div_assoc, ha,
    mul_lt_mul_iff_right₀ (inv_pos.mpr hR)] at hs

/-! ## Stability by compactness -/

/-- Componentwise proximity on active indices. -/
structure Shadow (a : Hy (Model ι)) (m : Model ι) : Prop where
  active : Ev (a.active = m.active)
  pin : Ev (a.pin = m.pin)
  weight (i : ι) : i ∈ m.active → ∀ j ∈ m.active, Near (𝓝 (m.weight i j)) (a.weight i j)
  target : Near (𝓝 m.target) a.target

section

variable {a : Hy (Model ι)} {x : Hy (ι → ℂ)} {x₀ : ι → ℂ} {q : Hy ℂ} {q₀ : ℂ}

private lemma Shadow.size_near (h : Shadow a m)
    (hx : ∀ i ∈ m.active, Near (𝓝 (x₀ i)) (x i))
    (hq : Near (𝓝 q₀) q) :
    Near (𝓝 (m.size x₀ q₀)) (a.size x q) := by
  have hf : Near (𝓝 (fun i : { i // i ∈ m.active } => x₀ i)) (fun i => x i) :=
    tendsto_pi_nhds.mpr (fun i => hx i i.property)
  have hs : Near (𝓝 (m.size x₀ q₀)) (m.size x q) :=
    hf.norm.max hq.norm
  exact hs.congr (by
    filter_upwards [h.active] with _ eq
    unfold size
    rw [eq])

private lemma Shadow.feed_near (h : Shadow a m) (hq : Near (𝓝 q₀) q) (i : ι) :
    Near (𝓝 (m.feed q₀ i)) (a.feed q i) := by
  have hf : Near (𝓝 (m.feed q₀ i)) (m.feed q i) := by
    by_cases hi : m.pin = some i
    · simpa only [feed, ite_eq_left hi]
    · simp only [feed, ite_eq_right hi]
      exact tendsto_const_nhds
  exact hf.congr (by
    filter_upwards [h.pin] with _ eq
    unfold feed
    rw [eq])

private lemma Shadow.observe_near (h : Shadow a m) (he : m.Exact)
    (hx : ∀ i ∈ m.active, Near (𝓝 (x₀ i)) (x i))
    (hq : Near (𝓝 q₀) q) :
    Near (𝓝 (m.observe x₀ q₀)) (a.observe x q) := by
  have hf : Near (𝓝 (m.observe x₀ q₀)) (m.observe x q) := by
    unfold observe
    cases eq : m.pin with
    | none => exact hq
    | some i => exact hx _ (he.pin eq)
  exact hf.congr (by
    filter_upwards [h.pin] with _ eq
    unfold observe
    rw [eq])

private lemma Shadow.send_near (h : Shadow a m) {A : Hy (ι → ι → ℂ)}
    (hA : ∀ i ∈ m.active, ∀ j ∈ m.active, Near (𝓝 (m.weight i j)) (A i j))
    (hx : ∀ i ∈ m.active, Near (𝓝 (x₀ i)) (x i))
    (hq : Near (𝓝 q₀) q) {i : ι} (hi : i ∈ m.active) :
    Near (𝓝 (m.send m.weight x₀ q₀ i)) (a.send A x q i) := by
  unfold send
  refine (h.feed_near hq i).tendsto.add ?_
  have hs : Near (𝓝 (∑ j ∈ m.active, m.weight i j * x₀ j))
      (∑ j ∈ m.active, A i j * x j) :=
    tendsto_finsetSum _ (fun j hj => (hA i hi j hj).tendsto.mul (hx j hj).tendsto)
  exact hs.congr (by
    filter_upwards [h.active] with _ eq
    rw [eq])

end

/-- Stability for infinitesimal errors, assuming the exact test at the shadow.
One gains uniform positive tolerances from this when the models vary in a compact
family of exactly passing ones. -/
theorem Shadow.stable {a : Hy (Model ι)} (h : Shadow a m) (he : m.Exact)
    {ε : Hy ℝ} (hε : Near (𝓝 0) ε) :
    Ev (a.Stable ε) := by
  suffices Ev (∀ A x q v, a.Trial ε A x q v → max (a.size x q) ‖v‖ = 1 →
      ‖q - a.target * v‖ < ‖v‖ / 8) from
    this.mono (fun hh => stable_of_unit hh)

  refine ev_forall.mpr fun A => ev_forall.mpr fun x => ev_forall.mpr fun q =>
    ev_forall.mpr fun v => ev_imp.mpr fun ht => ev_imp.mpr fun hn => ?_
  -- Take limits at normalized size.
  obtain ⟨v₀, hv⟩ := exists_near_of_norm_le (x := v)
    (hn.mono (fun ne => (le_max_right ..).trans ne.le))
  obtain ⟨q₀, hq⟩ := exists_near_of_norm_le (x := q)
    (hn.mono (fun ne => (le_max_right ..).trans ((le_max_left ..).trans ne.le)))
  have ex (i : ι) : ∃ z, i ∈ m.active → Near (𝓝 z) (x i) := by
    by_cases hi : i ∈ m.active
    · have bd : Ev (‖x i‖ ≤ 1) := by
        filter_upwards [hn, h.active] with _ ne eq
        have hi' : i ∈ a.active := eq.symm ▸ hi
        exact (norm_le_pi_norm (fun j : {j // j ∈ a.active} => x j) ⟨i, hi'⟩).trans
          ((le_max_left ..).trans ((le_max_left ..).trans ne.le))
      obtain ⟨z, hz⟩ := exists_near_of_norm_le bd
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun hi' => (hi hi').elim⟩
  choose x₀ hx using ex
  have hA (i : ι) (hi : i ∈ m.active) (j : ι) (hj : j ∈ m.active) :
      Near (𝓝 (m.weight i j)) (A i j) := by
    refine near_close (h.weight i hi j hj) hε ?_
    filter_upwards [ht, h.active] with _ tr eq
    rw [dist_eq_norm]
    exact tr.error i (eq.symm ▸ hi) j (eq.symm ▸ hj)
  have hn₀ : max (m.size x₀ q₀) ‖v₀‖ = 1 :=
    ((h.size_near hx hq).max hv.norm).eq_of_const hn
  -- Exact equations at the limit.
  have hl (i : ι) (hi : i ∈ m.active) : x₀ i = m.send m.weight x₀ q₀ i := by
    have hy := h.send_near hA hx hq hi
    have hub : Near (𝓝 (0 * ‖m.send m.weight x₀ q₀ i‖ + 0))
        (ε * ‖a.send A x q i‖ + ε) :=
      (hε.mul hy.norm).add hε
    rw [zero_mul, add_zero] at hub
    refine (hx i hi).unique (near_close hy hub ?_)
    filter_upwards [ht, h.active] with _ tr eq
    rw [dist_eq_norm]
    exact tr.loop i (eq.symm ▸ hi)
  have ho : m.observe x₀ q₀ = v₀ :=
    (h.observe_near he hx hq).unique
      (near_close hv hε (ht.mono (fun tr => (dist_eq_norm ..).trans_le tr.row)))
  have hr := he.response x₀ q₀ hl
  rw [ho] at hr
  -- Limit observation cannot be zero.
  have hv₀ : v₀ ≠ 0 := by
    intro hv₀
    have hq₀ : q₀ = 0 := hr.1.trans (by rw [hv₀, mul_zero])
    have hx₀ : (fun i : {i // i ∈ m.active} => x₀ i) = 0 :=
      funext (fun i => hr.2 hv₀ i i.property)
    rw [size, hx₀, hq₀, hv₀, norm_zero, norm_zero, max_self, max_self] at hn₀
    exact zero_ne_one hn₀
  -- Now there's room to perturb.
  have hp : ‖q₀ - m.target * v₀‖ < ‖v₀‖ / 8 := by
    rw [hr.1, sub_self, norm_zero]
    exact div_pos (norm_pos_iff.mpr hv₀) (by norm_num)
  exact (hq.tendsto.sub (h.target.tendsto.mul hv.tendsto)).norm.eventually_lt
    (hv.tendsto.norm.div_const _) hp

/-! ## Passage to the smooth loop -/

open Stab.Port.Control.Loop

/-- Agreement with a smooth circuit board, at the scalar level. In particular the
defect state feeds the one designated port in the collapsed input equations, and the
state row observes the designated port. When unbordered neither is coupled. -/
structure Match (m : Model ι) (a : Board ι Unit) (ε : ℝ) : Prop where
  active : a.active = m.active
  column (i : ι) : i ∈ a.active → ∀ q, eye (a.C i ()) * q = m.feed q i
  state (x : ι → ℂ) (q : Unit → ℂ) :
    a.row q () - (∑ i ∈ a.active, eye (a.E () i) * ((a.jack i).g * x i)) =
      m.observe x (q ())
  error (i : ι) : i ∈ a.active → ∀ j ∈ a.active,
    ‖testBoth (a.K i j) * (a.jack j).g - m.weight i j‖ ≤ ε
  bias (i : ι) : i ∈ a.active → 2 * ‖(a.jack i).bias‖ ≤ ε

variable {a : Board ι Unit} {ε : ℝ}

lemma Stable.check_approx (st : m.Stable ε) (h : m.Match a ε)
    {r : Unit → ℂ} {x : ι → ℂ} {q : Unit → ℂ} (hx : a.Approx ε r x q)
    (hn : 1 ≤ max (a.size x q) ‖r ()‖) :
    ‖q () - m.target * r ()‖ < ‖r ()‖ / 8 := by
  let A := fun i j => testBoth (a.K i j) * (a.jack j).g
  apply st.check (A := A) (x := x)
  · refine ⟨?_, fun i hi => ?_, ?_⟩
    · rw [← h.active]
      exact h.error
    · rw [← h.active] at hi
      have e : a.signal x q i = m.send A x (q ()) i := by
        unfold Board.signal send
        rw [Fintype.sum_unique, ← h.active, ← h.column i hi]
        exact congrArg (_ + ·) (Finset.sum_congr rfl (fun _ _ => (mul_assoc ..).symm))
      rw [← e]
      exact (hx.loop i hi).trans (add_le_add_left
        (mul_le_mul_of_nonneg_right (h.bias i hi) (norm_nonneg _)) _)
    · rw [← h.state]
      exact hx.edge ()
  · have eq : ‖q‖ = ‖q ()‖ := by
      apply le_antisymm _ (norm_le_pi_norm ..)
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => le_rfl)
    rwa [Board.size, h.active, eq] at hn

lemma Stable.strong (st : m.Stable ε) (h : m.Match a ε) : a.Strong ε := by
  intro x q hn hx
  have hq := st.check_approx h hx (hn.ge.trans (le_max_left ..))
  rw [Pi.zero_apply, norm_zero, zero_div] at hq
  exact (norm_nonneg _).not_gt hq

lemma Stable.transfer (st : m.Stable ε) (h : m.Match a ε)
    {B : ℝ} (good : a.Good B ε)
    {y : ι → Strip} {q : Unit → ℂ} (hy : a.Plays 0 1 y q) :
    ‖q () - m.target‖ ≤ 1 / 8 := by
  obtain ⟨x, hx⟩ := good.transfer hy (by
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => norm_one.le))

  have hq := st.check_approx h hx (norm_one.ge.trans (le_max_right ..))
  simpa only [Pi.one_apply, norm_one, mul_one] using hq.le

end Model

end
end

/-!
# Short-ray cycle tuner

This is our ideal macro design, cf. PRS IV.C. We use short rays and several ports
per echo, so aiming each port at its successor. All step gains in a given cycle
have the same target size, but split over two siblings. Also the last cycle may
be ramping up; we keep its resonant norm **below** the upper test band even if
missing one of the siblings.

We verify no resonance on bands and the exact defect rule on the bordered interval,
thereby proving a robust Model test uniformly over one leg.
-/

@[expose] public section
noncomputable section

open Filter Set Ultra
open scoped Topology

/-- Target gain before sibling split. -/
def step (n : ℕ) (t : unitInterval) (D : ℝ) (c : ℕ) : ℝ :=
  D * 4 ^ (n-c) * (if c = n then (t : ℝ) else 1)

lemma step_nonneg {n c : ℕ} {t : unitInterval} {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ step n t D c :=
  mul_nonneg (mul_nonneg hD (by positivity))
    (by split <;> [exact t.property.1; exact zero_le_one])

lemma MildSplit.abs {n : ℕ} {height : Bool → ℕ} {d : Bool → ℝ}
    (h : MildSplit n height d) (b : Bool) : |d b| ≤ 1 := by
  have hf : 0 ≤ d false ^ 4 := by positivity
  have ht : 0 ≤ d true ^ 4 := by positivity
  by_contra! e
  have hgt := one_lt_pow₀ e (by decide : 4 ≠ 0)
  rw [← abs_pow, abs_of_nonneg (by positivity)] at hgt
  cases b <;> linarith only [hgt, hf, ht, h.1]

structure Tuner (n p : ℕ) where
  t : unitInterval
  D : ℝ
  z : ℂ
  height : Bool → ℕ
  d : Bool → ℝ
  side : Bool
  border : Bool

namespace Tuner
open Ultra.Extensions

variable {n p : ℕ} (a : Tuner n p)

/-- Admissible settings for the leg. -/
structure Pass : Prop where
  pitch : 2 ≤ p
  D : 10 ≤ a.D
  height (b : Bool) : a.height b ≤ n+1
  test : Test n p a.t a.D a.height a.d a.border a.z

def active : Finset UnitID :=
  (UnitID.roster n p).filter fun i => i.origin = a.side ∧ i.cycle < a.height i.sib

theorem mem_active {i : UnitID} :
    i ∈ a.active ↔ (i.Active n ∧ i.Home p) ∧ i.origin = a.side ∧ i.cycle < a.height i.sib := by
  rw [active, Finset.mem_filter, UnitID.mem_roster]

def root : UnitID := ⟨⟨n, 0, false⟩, a.side, false⟩

/-- Source weight of one color. -/
def port (c : ℕ) (b : Bool) : ℝ :=
  step n a.t a.D c * a.d b ^ 4

/-- Ideal transmission for one echo. -/
def edge (i j : UnitID) (e : ℕ) : ℝ :=
  if j.toTag.succ = i.toTag.shift (e*p) then a.port j.cycle j.sib else 0

def pin : Option UnitID :=
  if a.border then some a.root else none

def model : Model UnitID where
  active := a.active
  pin := a.pin
  weight i j := (a.edge i j 0 : ℂ) + a.z⁻¹ * (a.edge i j 1 : ℂ)
  target := if a.border then 1 - (a.D : ℂ)^(2*p) / a.z else 1

def colors (c : ℕ) : Finset Bool := Finset.univ.filter fun b => c < a.height b

/-- Effective step gain. -/
def P (c : ℕ) : ℝ := ∑ b ∈ a.colors c, a.port c b

variable {a}

lemma Pass.dpos (h : a.Pass) : 0 < a.D := lt_of_lt_of_le (by norm_num) h.D

lemma Pass.z_ne (h : a.Pass) : a.z ≠ 0 := by
  have := h.dpos
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity)
    (h.test.norm_lower h.pitch this.le))

lemma Pass.p_pos (h : a.Pass) : 0 < p := lt_of_lt_of_le (by decide) h.pitch

lemma Pass.solo (h : a.Pass) (hb : a.border) :
    Solo n a.height a.d ∧ a.t = 1 := by
  have u := h.test
  rw [Test, ite_eq_left hb] at u
  exact ⟨u.1, u.2.1⟩

lemma Pass.pin {i : UnitID} (h : a.Pass) (hi : a.pin = some i) : i ∈ a.active := by
  unfold Tuner.pin at hi
  split at hi
  · next hb =>
    obtain rfl := Option.some.inj hi
    exact (mem_active _).mpr ⟨⟨le_rfl, le_rfl, Int.natCast_pos.mpr h.p_pos⟩, rfl,
      (h.solo hb).1.2.2⟩
  · cases hi

/-! ## Separation of moduli -/

theorem mem_colors {c : ℕ} {b : Bool} : b ∈ a.colors c ↔ c < a.height b := by
  rw [colors, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

lemma Pass.P_nonneg (h : a.Pass) (c : ℕ) : 0 ≤ a.P c :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (step_nonneg h.dpos.le) (by positivity)

private lemma Pass.sum_port (h : a.Pass) (c : ℕ) :
    ∑ b, a.port c b = step n a.t a.D c := by
  rw [Fintype.sum_bool, port, port, ← mul_add, add_comm, h.test.split.1, mul_one]

lemma Pass.P_top (h : a.Pass) : a.P n ≤ a.D := by
  have h₁ : a.P n ≤ step n a.t a.D n := by
    rw [← h.sum_port]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg (step_nonneg h.dpos.le) (by positivity))
  rw [step, Nat.sub_self, pow_zero, mul_one, ite_eq_left rfl] at h₁
  exact h₁.trans (mul_le_of_le_one_right h.dpos.le a.t.property.2)

lemma Pass.P_prev (h : a.Pass) {c : ℕ} (hc : c < n) : 4 * a.D ≤ a.P c := by
  have h₁ : a.P c = step n a.t a.D c := by
    rw [← h.sum_port]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    rcases h.test.split.2 b with e | e
    · rw [port, e, zero_pow (by decide), mul_zero]
    · exact False.elim (hb (mem_colors.mpr (hc.trans_le e)))
  rw [h₁, step, ite_eq_right hc.ne, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) h.dpos.le

lemma top_solo (hs : Solo n a.height a.d) (ht : a.t = 1) (b : Bool) :
    a.port n b = if b then 0 else a.D := by
  rw [port, step, Nat.sub_self, pow_zero, mul_one, ite_eq_left rfl, ht,
    show ((1 : unitInterval) : ℝ) = 1 from rfl, mul_one]
  cases b
  · rw [hs.1, one_pow, mul_one, ite_eq_right (by decide)]
  · rw [hs.2.1, zero_pow (by decide), mul_zero, ite_eq_left rfl]

lemma P_solo (hs : Solo n a.height a.d) (ht : a.t = 1) : a.P n = a.D := by
  rw [P, Finset.sum_eq_single_of_mem false (mem_colors.mpr hs.2.2),
    top_solo hs ht, ite_eq_right (by decide)]
  intro b _ hb
  rw [top_solo hs ht, ite_eq_left (Bool.eq_true_of_not_eq_false hb)]

/-- No cycle except for the bordered one can resonate at a test multiplier. -/
lemma Pass.separate (h : a.Pass) {c : ℕ} (hc : c ≤ n) (hb : a.border → c ≠ n) :
    (a.P c : ℂ)^(2*p) ≠ a.z := by
  intro he
  have hn := congrArg norm he
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (h.P_nonneg _)] at hn
  have hd := h.dpos
  have hp : 2*p ≠ 0 := mul_ne_zero (by decide) h.p_pos.ne'
  rcases hc.eq_or_lt with heq | hc
  · subst c
    have ht := h.test
    rw [Test, ite_eq_right (fun e => hb e rfl)] at ht
    rcases ht with ⟨_, hu⟩|⟨hs, ht, hl⟩
    · have hlt : a.P n < 1.5 * a.D := h.P_top.trans_lt (by linarith only [hd])
      exact (pow_lt_pow_left₀ hlt (h.P_nonneg _) hp).not_ge (hu.1.trans hn.ge)
    · have hlt : 0.7 * a.D < a.P n := by
        rw [P_solo hs ht]
        linarith only [hd]
      exact (pow_lt_pow_left₀ hlt (by positivity) hp).not_ge (hn.le.trans hl.2)
  · have hlt : 2.5 * a.D < a.P c :=
      lt_of_lt_of_le (by linarith only [hd]) (h.P_prev hc)
    exact (pow_lt_pow_left₀ hlt (by positivity) hp).not_ge
      (hn.le.trans (h.test.norm_upper h.pitch hd.le))

/-! ## One link -/

/-- Tag edge with both ends reduced; lag `e`. -/
structure Link (p : ℕ) (s r : Tag) (e : ℕ) : Prop where
  src : s.Home p
  dst : r.Home p
  eq : s.succ = r.shift (e*p)

namespace Link

variable {s r : Tag} {e : ℕ}

lemma cycle (l : Link p s r e) : s.cycle = r.cycle :=
  have h := congrArg Tag.cycle l.eq
  h

lemma lag_le (l : Link p s r e) : e ≤ 1 := by
  have src := l.src.2
  have pos := l.src.1
  have dst := l.dst.1
  have h := congrArg Tag.slot l.eq
  rw [Tag.succ_slot, Tag.shift_slot] at h
  by_contra! he
  have hm : (2 : ℤ)*p ≤ (e : ℤ)*p :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  split at h <;> omega

lemma src_eq (l : Link p s r e) : s = r.prev.shift (e*p) := by
  have h := congrArg Tag.prev l.eq
  rwa [Tag.prev_succ, Tag.prev_shift] at h

lemma neg_lag (l : Link p s r e) : r.prev.epoch p + e = 0 := by
  have hp : 0 < p := Int.natCast_pos.mp (l.src.1.trans_lt l.src.2)
  rw [← Tag.epoch_shift_mul _ _ hp, ← l.src_eq, Tag.epoch_eq_zero l.src]

lemma unique {s' : Tag} {e' : ℕ} (l : Link p s r e) (l' : Link p s' r e') :
    s = s' ∧ e = e' := by
  have h := l.neg_lag
  have h' := l'.neg_lag
  have he : e = e' := by omega
  exact ⟨by rw [l.src_eq, l'.src_eq, he], he⟩

lemma previous (hr : r.Home p) : ∃ s e, Link p s r e := by
  obtain ⟨lo, hi⟩ := hr
  by_cases h : 0 ≤ r.prev.slot
  · refine ⟨r.prev, 0, ⟨h, ?_⟩, ⟨lo, hi⟩, by simp⟩
    rw [Tag.prev_slot]
    split <;> omega
  · refine ⟨_, 1, ?_, ⟨lo, hi⟩, (r.prev.succ_shift _).trans (by rw [Tag.succ_prev])⟩
    have hlo : -1 ≤ r.prev.slot := by rw [Tag.prev_slot]; split <;> omega
    constructor <;> rw [Tag.shift_slot, Nat.cast_one, one_mul] <;> omega

end Link

lemma edge_far {i j : UnitID} (hi : i.Home p) (hj : j.Home p)
    {e : ℕ} (he : 2 ≤ e) : a.edge i j e = 0 := by
  rw [edge, ite_eq_right]
  exact fun h => (show 1 < e by omega).not_ge (Link.lag_le ⟨hj, hi, h⟩)

lemma edge_self (i : UnitID) : a.edge i i 0 = 0 := by
  rw [edge, Nat.cast_zero, zero_mul, Tag.shift_zero, ite_eq_right i.toTag.lt_succ.ne']

private lemma weight_eq {i j : UnitID} {s : Tag} {e : ℕ}
    (l : Link p s i.toTag e) (hj : j.Home p) :
    a.model.weight i j =
      if j.toTag = s then ((a.z^e)⁻¹ * a.port s.cycle j.sib : ℂ) else 0 := by
  change (a.edge i j 0 : ℂ) + a.z⁻¹ * _ = _
  have h (u : ℕ) (hf : ¬(j.toTag = s ∧ u = e)) : a.edge i j u = 0 := by
    rw [edge, ite_eq_right]
    exact fun eq => hf (Link.unique ⟨hj, l.dst, eq⟩ l)
  by_cases hj' : j.toTag = s
  · subst s
    rw [ite_eq_left rfl]
    have hu : a.edge i j e = a.port j.cycle j.sib := ite_eq_left l.eq
    have := l.lag_le
    rcases show e = 0 ∨ e = 1 by omega with rfl | rfl
    · rw [hu, h 1 (by omega), Complex.ofReal_zero, mul_zero, add_zero,
        pow_zero, inv_one, one_mul]
    · rw [hu, h 0 (by omega), Complex.ofReal_zero, zero_add, pow_one]
  · rw [ite_eq_right hj', h 1 (mt And.left hj'), h 0 (mt And.left hj'),
      Complex.ofReal_zero, mul_zero, add_zero]

/-! ## Cycle equations -/

variable (a)

/-- Weighted total at a tag, including the next step gain. -/
def signal (x : UnitID → ℂ) (s : Tag) : ℂ :=
  ∑ b ∈ a.colors s.cycle, (a.port s.cycle b : ℂ) * x ⟨s, a.side, b⟩

/-- Exact homogeneous port equations. -/
structure Wired (x : UnitID → ℂ) (q : ℂ) : Prop extends a.Pass where
  eq (i : UnitID) : i ∈ a.active → x i = a.model.send a.model.weight x q i

variable {a}

namespace Wired

variable {x : UnitID → ℂ} {q : ℂ} (w : a.Wired x q)

include w

lemma receive {i : UnitID} {s : Tag} {e : ℕ} (hi : i ∈ a.active) (l : Link p s i.toTag e) :
    x i = a.model.feed q i + (a.z ^ e)⁻¹ * a.signal x s := by
  have hs : s.Active n := l.cycle.trans_le ((mem_active _).mp hi).1.1
  rw [w.eq i hi, Model.send]
  apply congrArg (a.model.feed q i + ·)
  symm
  rw [← Finset.sum_subset (Finset.filter_subset (fun j => j.toTag = s) _), signal, Finset.mul_sum]
  · refine Finset.sum_bij (fun b _ => (⟨s, a.side, b⟩ : UnitID)) ?_ ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_filter.mpr ⟨(mem_active _).mpr ⟨⟨hs, l.src⟩, rfl, mem_colors.mp hb⟩, rfl⟩
    · intro b _ b' _ h
      exact UnitID.mk.inj h |>.2.2
    · intro j hj
      obtain ⟨hj', he⟩ := Finset.mem_filter.mp hj
      obtain ⟨_, ho, hh⟩ := (mem_active _).mp hj'
      subst s
      exact ⟨j.sib, mem_colors.mpr hh, UnitID.eq_of rfl ho.symm rfl⟩
    · intro b _
      rw [weight_eq l l.src, ite_eq_left rfl, mul_assoc]
  · intro j hj hj'
    have hne : j.toTag ≠ s := fun h => hj' (Finset.mem_filter.mpr ⟨hj, h⟩)
    rw [weight_eq l ((mem_active _).mp hj).1.2, ite_eq_right hne, zero_mul]

lemma advance {s r : Tag} {e : ℕ} (l : Link p s r e) (hr : r.Active n)
    (hn : a.border → r ≠ a.root.toTag) :
    a.signal x r = (a.P r.cycle : ℂ) * ((a.z ^ e)⁻¹ * a.signal x s) := by
  rw [signal, P, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  let i : UnitID := ⟨r, a.side, b⟩
  have hi : i ∈ a.active :=
    (mem_active _).mpr ⟨⟨hr, l.dst⟩, rfl, mem_colors.mp hb⟩
  have hp : a.pin ≠ some i := by
    unfold pin
    split
    · next hb => exact fun h => hn hb (congrArg UnitID.toTag (Option.some.inj h).symm)
    · intro e; cases e
  change a.model.pin ≠ some i at hp
  rw [w.receive hi l, Model.feed, ite_eq_right hp, zero_add]

lemma local_step {s : Tag} (hs : s.Active n) (ht : s.Home p) (hu : s.succ.Home p) :
    a.signal x s.succ = (a.P s.cycle : ℂ) * a.signal x s := by
  have hn : s.succ ≠ a.root.toTag := by
    intro eq
    have hk := congrArg Tag.slot eq
    have hh := congrArg Tag.half eq
    have := ht.1
    change s.slot + (if s.half then 1 else 0) = 0 at hk
    change (!s.half) = false at hh
    have he : s.half := by simpa using hh
    rw [ite_eq_left he] at hk
    omega
  rw [w.advance (e := 0) ⟨ht, hu, by simp⟩ hs (fun _ => hn), pow_zero, inv_one, one_mul,
    Tag.succ_cycle]

private lemma half {c k : ℕ} (hc : c ≤ n) (hk : k < p) :
    a.signal x ⟨c, k, true⟩ = (a.P c : ℂ) * a.signal x ⟨c, k, false⟩ := by
  let s : Tag := ⟨c, k, false⟩
  have he : s.succ = ⟨c, k, true⟩ := by simp [Tag.succ, s]
  rw [← he]
  have ht : s.Home p := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hk⟩
  exact w.local_step hc ht (by rw [he]; exact ht)

lemma even {c k : ℕ} (hc : c ≤ n) (hk : k < p) :
    a.signal x ⟨c, k, false⟩ = (a.P c : ℂ)^(2*k) * a.signal x ⟨c, 0, false⟩ := by
  induction k with
  | zero => rw [mul_zero, pow_zero, one_mul, Nat.cast_zero]
  | succ k ih =>
    have hk' : k < p := by omega
    let s : Tag := ⟨c, k, true⟩
    have he : s.succ = ⟨c, ↑(k+1 : ℕ), false⟩ := by simp [Tag.succ, s]
    have ht : s.Home p := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hk'⟩
    have hu : s.succ.Home p := by
      rw [he]; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hk⟩
    rw [← he, w.local_step (s := s) hc ht hu, w.half hc hk', ih hk',
      show 2 * (k+1) = 2*k+1+1 by omega, pow_succ', pow_succ', mul_assoc, mul_assoc]

lemma odd {c k : ℕ} (hc : c ≤ n) (hk : k < p) :
    a.signal x ⟨c, k, true⟩ = (a.P c : ℂ)^(2*k+1) * a.signal x ⟨c, 0, false⟩ := by
  rw [w.half hc hk, w.even hc hk, pow_succ', mul_assoc]

omit w in
private lemma wrap (c : ℕ) (hp : 0 < p) :
    Link p ⟨c, ↑(p-1 : ℕ), true⟩ ⟨c, 0, false⟩ 1 := by
  refine ⟨⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (by omega)⟩,
    ⟨le_rfl, Int.natCast_pos.mpr hp⟩, ?_⟩
  simp [Tag.shift, Tag.succ]
  omega

lemma start_zero {c : ℕ} (hc : c ≤ n) (hn : a.border → c ≠ n) :
    a.signal x ⟨c, 0, false⟩ = 0 := by
  have hp := w.toPass.p_pos
  have h := w.advance (wrap c hp) hc
    (fun hb he => hn hb (congrArg Tag.cycle he))
  rw [pow_one, w.odd hc (by omega), mul_left_comm, ← mul_assoc (a.P c : ℂ)] at h
  rw [← pow_succ', show 2*(p-1)+1+1 = 2*p by omega] at h
  have he := congrArg (a.z * ·) h
  rw [← mul_assoc a.z, mul_inv_cancel₀ w.toPass.z_ne, one_mul] at he
  by_contra hne
  exact w.toPass.separate hc hn (mul_right_cancel₀ hne he.symm)

lemma start_border (hb : a.border) :
    a.signal x ⟨n, 0, false⟩ = (a.D : ℂ) * x a.root := by
  obtain ⟨hs, ht⟩ := w.toPass.solo hb
  change ∑ b ∈ a.colors n, (a.port n b : ℂ) * _ = _
  rw [Finset.sum_eq_single_of_mem false (mem_colors.mpr hs.2.2), top_solo hs ht, ite_eq_right (by decide)]
  · rfl
  · intro b _ hb
    rw [top_solo hs ht, ite_eq_left (Bool.eq_true_of_not_eq_false hb), Complex.ofReal_zero, zero_mul]

lemma defect_border (hb : a.border) :
    q = (1 - (a.D : ℂ)^(2*p) / a.z) * x a.root := by
  obtain ⟨hs, ht⟩ := w.toPass.solo hb
  have hp := w.toPass.p_pos
  have hi : a.model.pin = some a.root := ite_eq_left hb
  have h := w.receive (w.toPass.pin hi) (wrap n hp)
  rw [pow_one, Model.feed, ite_eq_left hi, w.odd le_rfl (by omega), w.start_border hb,
    P_solo hs ht, ← mul_assoc _ (a.D : ℂ), ← pow_succ, show 2*(p-1)+1+1=2*p by omega] at h
  rw [sub_mul, one_mul, div_eq_inv_mul, mul_assoc]
  exact eq_sub_of_add_eq h.symm

lemma defect : q = a.model.target * a.model.observe x q := by
  simp only [Model.observe, model, pin]
  split
  · next hb => exact w.defect_border hb
  · exact (one_mul q).symm

lemma signal_zero (ho : a.model.observe x q = 0) (s : Tag) (hs : s.Active n) (ht : s.Home p) :
    a.signal x s = 0 := by
  have hz : a.signal x ⟨s.cycle, 0, false⟩ = 0 := by
    by_cases hb : a.border → s.cycle ≠ n
    · exact w.start_zero hs hb
    · push Not at hb
      have hi : a.model.pin = some a.root := ite_eq_left hb.1
      rw [Model.observe, hi] at ho
      change x a.root = 0 at ho
      rw [hb.2, w.start_border hb.1, ho, mul_zero]
  obtain ⟨c, k, h⟩ := s
  obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k from ht.1)
  change c ≤ n at hs
  change a.signal x ⟨c, 0, false⟩ = 0 at hz
  have hu : u < p := Int.ofNat_lt.mp ht.2
  cases h
  · rw [w.even hs hu, hz, mul_zero]
  · rw [w.odd hs hu, hz, mul_zero]

lemma zero (ho : a.model.observe x q = 0) (i : UnitID) (hi : i ∈ a.active) :
    x i = 0 := by
  have hq : q = 0 := w.defect.trans (by rw [ho, mul_zero])
  obtain ⟨ha, hh⟩ := ((mem_active _).mp hi).1
  obtain ⟨s, e, l⟩ := Link.previous hh
  rw [w.receive hi l, w.signal_zero ho s (l.cycle.trans_le ha) l.src,
    mul_zero, add_zero, hq]
  unfold Model.feed
  exact ite_self _

end Wired

theorem Pass.exact (h : a.Pass) : a.model.Exact := by
  refine ⟨fun hi => h.pin hi, fun x q he => ?_⟩
  have w : a.Wired x q := ⟨h, he⟩
  exact ⟨w.defect, w.zero⟩

/-! ## Compact variation of settings -/

structure Shadow (w : Hy (Tuner n p)) (a : Tuner n p) : Prop where
  t : Near (𝓝 a.t) w.t
  D : Near (𝓝 a.D) w.D
  z : Near (𝓝 a.z) w.z
  height : Ev (w.height = a.height)
  d (b : Bool) : Near (𝓝 (a.d b)) (w.d b)
  side : Ev (w.side = a.side)
  border : Ev (w.border = a.border)

variable {w : Hy (Tuner n p)}

private lemma ev_discrete {X : Type} [TopologicalSpace X] [DiscreteTopology X]
    {x : Hy X} {x₀ : X} (h : Near (𝓝 x₀) x) : Ev (x = x₀) := by
  rw [nhds_discrete] at h
  exact h.tendsto.eventually (show ∀ᶠ y in pure x₀, y = x₀ by simp)

lemma exists_shadow (hw : Ev w.Pass) {H : ℝ} (hH : Ev (w.D ≤ H)) :
    ∃ a, Shadow w a := by
  obtain ⟨t, ht⟩ := exists_near_of_compactSpace w.t
  obtain ⟨side, hs⟩ := exists_near_of_compactSpace w.side
  obtain ⟨border, hb⟩ := exists_near_of_compactSpace w.border
  have hd : Ev (w.D ∈ Icc 10 H) :=
    (ev_and.mpr ⟨hw.mono (fun h => h.D), hH⟩)
  obtain ⟨D, _, hD⟩ := isCompact_Icc.exists_near hd
  have hz' : Ev (‖w.z‖ ≤ (2.5 * H)^(2*p)) := by
    filter_upwards [hw, hH] with _ h hD
    have hp := h.dpos
    exact (h.test.norm_upper h.pitch hp.le).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hD (by norm_num)) _)
  obtain ⟨z, hz⟩ := exists_near_of_norm_le hz'
  have hh : IsCompact {f : Bool → ℕ | ∀ b, f b ∈ Icc 0 (n+1)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨height, _, he⟩ := hh.exists_near (x := w.height)
    (hw.mono fun h b => ⟨Nat.zero_le _, h.height b⟩)
  have ex (b : Bool) : ∃ d ∈ Icc (-1 : ℝ) 1, Near (𝓝 d) (w.d b) :=
    isCompact_Icc.exists_near
      (hw.mono fun h => abs_le.mp (h.test.split.abs _))
  choose d _ hd using ex
  exact ⟨⟨t, D, z, height, d, side, border⟩, ht, hD, hz, ev_discrete he, hd,
    ev_discrete hs, ev_discrete hb⟩

private lemma near_interval {u l r : Hy ℝ} {u₀ l₀ r₀ : ℝ}
    (hu : Near (𝓝 u₀) u) (hl : Near (𝓝 l₀) l) (hr : Near (𝓝 r₀) r)
    (h : Ev (u ∈ Icc l r)) : u₀ ∈ Icc l₀ r₀ :=
  ⟨hl.le hu (h.mono fun he => he.1), hu.le hr (h.mono fun he => he.2)⟩

lemma Shadow.pass (h : Shadow w a) (hw : Ev w.Pass) : a.Pass := by
  have ht : Ev (Test n p w.t w.D a.height w.d a.border w.z) := by
    filter_upwards [hw, h.height, h.border] with _ hw hh hb
    rw [← hh, ← hb]
    exact hw.test
  refine ⟨ev_const.mp (hw.mono fun he => he.pitch),
    ge_of_tendsto h.D.tendsto (hw.mono fun he => he.D), fun b => ?_, ?_⟩
  · apply ev_const.mp
    filter_upwards [hw, h.height] with _ hw hh
    rw [← hh]
    exact hw.height _
  have solo (hs : Ev (Solo n a.height w.d)) : Solo n a.height a.d := by
    unfold Solo at hs
    exact ⟨(h.d _).eq_of_const hs.left, (h.d _).eq_of_const hs.right.left, ev_const.mp hs.right.right⟩
  have band (k : ℝ) : Near (𝓝 ((k*a.D)^(2*p))) ((k*w.D)^(2*p)) :=
    (h.D.tendsto.const_mul k).pow _
  have norm : Near (𝓝 ‖a.z‖) ‖w.z‖ := h.z.norm
  unfold Test at ht ⊢
  by_cases hb : a.border
  · simp only [ite_eq_left hb] at ht ⊢
    refine ⟨solo ht.left, h.t.eq_of_const ht.right.left, ?_⟩
    have hl := ht.right.right
    unfold Between at hl
    have i : Near (𝓝 a.z.im) w.z.im := h.z.map_nhds Complex.continuous_im.continuousAt
    have r : Near (𝓝 a.z.re) w.z.re := h.z.map_nhds Complex.continuous_re.continuousAt
    have l : Near (𝓝 (left p a.D)) (left p w.D) := (h.D.tendsto.pow _).div_const _
    have u : Near (𝓝 (right p a.D)) (right p w.D) := (h.D.tendsto.pow _).const_mul _
    exact ⟨i.eq_of_const hl.left, near_interval r l u hl.right⟩
  · simp only [ite_eq_right hb] at ht ⊢
    rcases ev_or.mp ht with u|l
    · refine Or.inl ⟨?_, near_interval norm (band _) (band _) u.right⟩
      have hm := u.left
      unfold MildSplit at hm
      have s : Near (𝓝 (a.d false ^ 4 + a.d true ^ 4)) (w.d false ^ 4 + w.d true ^ 4) :=
        ((h.d false).pow _).add ((h.d true).pow _)
      refine ⟨s.eq_of_const hm.left, fun b => ?_⟩
      rcases ev_or.mp (ev_forall.mp hm.right b) with e|e
      · exact Or.inl ((h.d _).eq_of_const e)
      · exact Or.inr (ev_const.mp e)
    · exact Or.inr ⟨solo l.left, h.t.eq_of_const l.right.left,
        near_interval norm (band _) (band _) l.right.right⟩

lemma Shadow.edge_near (h : Shadow w a) (i j : UnitID) (e : ℕ) :
    Near (𝓝 (a.edge i j e)) (w.edge i j e) := by
  have ht : Near (𝓝 (a.t : ℝ)) w.t.val :=
    h.t.map_nhds continuous_subtype_val.continuousAt
  have hp (c : ℕ) (b : Bool) : Near (𝓝 (a.port c b)) (w.port c b) := by
    have hu : Near (𝓝 (if c=n then (a.t : ℝ) else 1)) (if c=n then (w.t : ℝ) else 1) := by
      split
      · exact ht
      · exact tendsto_const_nhds
    exact ((h.D.tendsto.mul_const _).mul hu.tendsto).mul ((h.d b).tendsto.pow _)
  unfold edge
  split
  · exact hp _ _
  · exact tendsto_const_nhds

lemma Shadow.model_shadow (h : Shadow w a) (ha : a.Pass) :
    Model.Shadow w.model a.model where
  active := by
    filter_upwards [h.side, h.height] with _ hs hh
    simp only [model, active, hs, hh]
  pin := by
    filter_upwards [h.side, h.border] with _ hs hb
    simp only [model, pin, root, hs, hb]
  weight i _ j _ :=
    (h.edge_near i j 0).tendsto.ofReal.add
      ((h.z.tendsto.inv₀ ha.z_ne).mul (h.edge_near i j 1).tendsto.ofReal)
  target := by
    have ht : Near (𝓝 a.model.target)
        (if a.border then 1 - (w.D : ℂ)^(2*p) / w.z else 1) := by
      simp only [model]
      split
      · exact tendsto_const_nhds.sub ((h.D.tendsto.ofReal.pow _).div h.z.tendsto ha.z_ne)
      · exact tendsto_const_nhds
    exact ht.congr (by
      filter_upwards [h.border] with _ hb
      simp only [model, hb])

/-- Uniform robust test on a leg. -/
theorem exists_stable (n p : ℕ) (H : ℝ) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ a : Tuner n p, a.Pass → a.D ≤ H → a.model.Stable ε := by
  have hs : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a : Tuner n p, a.Pass → a.D ≤ H → a.model.Stable ε := by
    refine eventually_iff_near.mpr fun ε hε => ev_forall.mpr fun w =>
      ev_imp.mpr fun hw => ev_imp.mpr fun hd => ?_
    obtain ⟨a, h⟩ := exists_shadow hw hd
    have ha := h.pass hw
    exact (h.model_shadow ha).stable ha.exact hε
  have ht : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  exact (ht.and (hs.filter_mono nhdsWithin_le_nhds)).exists

end Tuner

end
end

/-!
# Tuning criterion

Put the cycle tuner and the smooth loop together. Provide leg-wise tolerance for
errors at the ideal level, and after upper costs on kernels and amplitudes,
provide a smallness threshold for widths.

The threshold does not care about the number of echoes used in the loop: we sum
with geometric gains after applying the twist.
-/

public section
noncomputable section

open Stab.Port.Control Stab.Port.Control.Loop
open scoped ContDiff FastInstances

namespace Tune

/-! ## Linearity and bounds for smooth tests -/

private lemma finite_le_inf (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar multiple of a real function. -/
private def lift (z : ℂ) (f : E → ℝ) : E → ℂ := fun x => z * f x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma lift_alt (z : ℂ) (f : E → ℝ) :
    lift z f = (fun x => f x • z) := by
  funext x
  rw [lift, Complex.real_smul, mul_comm]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma lift_one (f : E → ℝ) :
    lift 1 f = (fun x => (f x : ℂ)) :=
  funext (fun _ => one_mul _)

private lemma lift_cd {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    ContDiff ℝ ∞ (lift z f) := by
  rw [lift_alt]
  exact hf.smul contDiff_const

omit [NormedSpace ℝ E] in
private lemma lift_compact {f : E → ℝ} (hf : HasCompactSupport f) (z : ℂ) :
    HasCompactSupport (lift z f) := by
  rw [lift_alt]
  exact hf.smul_right (f' := fun _ => z)

private lemma lift_jnorm {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) (j : ℕ) (x : E) :
    jnorm j (lift z f) x ≤ ‖z‖ * jnorm j f x := by
  rw [lift_alt]
  exact jnorm_smul_const (hf.contDiffAt.of_le (finite_le_inf _)) _

private lemma mixed_lift {f : V 2 → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    mixed (lift z f) = z * mixed f := by
  rw [lift_alt, mul_comm, ← Complex.real_smul]
  let L := ContinuousLinearMap.toSpanSingleton ℝ z
  change mixed (L ∘ f) = _
  rw [mixed, L.iteratedFDeriv_comp_left hf.contDiffAt (finite_le_inf _)]
  rfl

private lemma mixed_sum {ι : Type} {s : Finset ι} {f : ι → V 2 → E}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    mixed (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mixed (f i) := by
  rw [mixed, iteratedFDeriv_sum (fun i hi => (hf i hi).of_le (finite_le_inf _)),
    Finset.sum_apply, sum_apply]
  rfl

private lemma mixed_param {f : V 2 → V 2 → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun x => mixed (f x)) := by
  have hd : ContDiff ℝ ∞ (Function.uncurry (fun x => fderiv ℝ (f x))) :=
    (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).fderiv
      (f := fun x => f x.1) contDiff_snd (by simp)
  simp only [mixed, iteratedFDeriv_two_apply]
  exact (hd.fderiv_apply contDiff_const contDiff_const (by simp)).clm_apply contDiff_const

private lemma cut_param {K : Desk × Desk → E} (h : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (Function.uncurry (fun u v => K ((0, u), (0, v)))) :=
  h.comp ((contDiff_const.prodMk contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd))

private lemma cut_inner {K : Desk × Desk → E} (h : ContDiff ℝ ∞ K) (u : V 2) :
    ContDiff ℝ ∞ (fun v => K ((0, u), (0, v))) :=
  h.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

end

private lemma test_lift {K : Desk × Desk → ℝ} (h : ContDiff ℝ ∞ K) (z : ℂ) :
    testBoth (lift z K) = z * Signal.DD K := by
  have e : (fun u => mixed (fun v => lift z K ((0, u), (0, v)))) =
      lift z (fun u => mixed (fun v => K ((0, u), (0, v)))) :=
    funext fun u => mixed_lift (cut_inner h u) z
  change mixed (fun u => mixed (fun v => lift z K ((0, u), (0, v)))) = _
  rw [e]
  exact mixed_lift (mixed_param (cut_param h)) _

private lemma test_sum {ι : Type} {s : Finset ι} {K : ι → Cross}
    (h : ∀ i ∈ s, ContDiff ℝ ∞ (K i)) :
    testBoth (∑ i ∈ s, K i) = ∑ i ∈ s, testBoth (K i) := by
  have e : (fun u => mixed (fun v => (∑ i ∈ s, K i) ((0, u), (0, v)))) =
      (fun u => ∑ i ∈ s, mixed (fun v => K i ((0, u), (0, v)))) := by
    simp only [Finset.sum_apply]
    exact funext fun u => mixed_sum (fun i hi => cut_inner (h i hi) u)
  change mixed (fun u => mixed (fun v => (∑ i ∈ s, K i) ((0, u), (0, v)))) = _
  rw [e]
  exact mixed_sum fun i hi => mixed_param (cut_param (h i hi))

private lemma eye_stamp (z : ℂ) : eye (lift z stamp) = z := by
  have hc : ContDiff ℝ ∞ (fun u => stamp (0, u)) :=
    stamp_cd.comp (contDiff_const.prodMk contDiff_id)
  exact (mixed_lift hc z).trans (by rw [stamp_mixed, Complex.ofReal_one, mul_one])

private lemma stamp_cost (k : ℕ) : ∃ M, ∀ x, jnorm k stamp x ≤ M := by
  choose B hB using fun j : ℕ =>
    (stamp_compact.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
      (stamp_cd.continuous_iteratedFDeriv (finite_le_inf _))
  let s := Finset.range (k+1)
  exact ⟨s.sup' (by simp [s]) B, fun x => jnorm_le_iff.mpr fun j hj =>
    (hB j x).trans (Finset.le_sup' B (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩

private lemma regular_stamp {z : ℂ} {M F A : ℝ} (hz : ‖z‖ ≤ M)
    (hF : ∀ x, jnorm 6 stamp x ≤ F) (hA : M * F ≤ A) :
    Regular (lift z stamp) A := by
  refine ⟨SmoothB.of_compact (lift_cd stamp_cd z) (lift_compact stamp_compact z),
    fun x => ?_⟩
  exact (lift_jnorm stamp_cd z 6 x).trans
    ((mul_le_mul hz (hF x) (jnorm_nonneg ..) ((norm_nonneg _).trans hz)).trans hA)

/-! ## The precision and cost hypotheses -/

variable {n p : ℕ}

/-- A single good kernel, at the given precision and cost. -/
structure Grade (a : Tuner n p) (j : ℕ) (prec M : ℝ)
    (i s : UnitID) (e : ℕ) (g : ℝ) (K : Desk × Desk → ℝ) : Prop where
  cd : ContDiff ℝ ∞ K
  compact : HasCompactSupport K
  precision : |Signal.DD K * g - a.edge i s e| ≤ prec * (‖a.z‖/2)^e
  cost : ∀ x, jnorm j K x ≤ M * (‖a.z‖/2)^e

/-- Sufficient hypotheses for certification. Bare device test has unit negative
gain and tolerance controlled by width; arbitrary varying widths are allowed. -/
structure Setup (a : Tuner n p) (j : ℕ) (prec M tol : ℝ)
    (b : Cabinet UnitID) (k : Kernels UnitID) : Prop extends a.Pass where
  active : b.active = a.active
  pin : b.pin = a.pin
  anchor {i : UnitID} : b.pin = some i → b.gain i ≠ 0 ∧ |(b.gain i)⁻¹| ≤ M
  amplitude (i : UnitID) : i ∈ b.active → |b.h i| ≤ M
  width (i : UnitID) : i ∈ b.active → b.width i ∈ Set.Ioc 0 tol
  clock : Device.Duty b.beat
  bare (i : UnitID) : i ∈ b.active →
    (b.device i).Nice (b.width i) ∧ (b.device i).Test (-1) b.beat (b.width i)
  grade (i s : UnitID) : i ∈ b.active → s ∈ b.active → ∀ e,
    Grade a j prec M i s e (b.gain s) (k i s e)

private lemma geometric {M : ℝ} (hM : 0 ≤ M) (s : Finset ℕ) :
    ∑ e ∈ s, M * (1/2 : ℝ)^e ≤ 2*M := by
  rw [← Finset.mul_sum, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ hM
  have h := hasSum_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)
  refine (h.summable.sum_le_tsum s (fun _ _ => by positivity)).trans ?_
  rw [h.tsum_eq]
  norm_num

private lemma twist_norm {z : ℂ} (hz : z ≠ 0) (M : ℝ) (e : ℕ) :
    ‖(z^e)⁻¹‖ * (M * (‖z‖/2)^e) = M * (1/2)^e := by
  rw [mul_left_comm, norm_inv, norm_pow, ← inv_pow, ← mul_pow, ← mul_div_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

variable {a : Tuner n p} {j N : ℕ} {prec M tol : ℝ} {b : Cabinet UnitID}
  {k : Kernels UnitID}

namespace Setup

variable (h : Setup a j prec M tol b k)
include h

private lemma pinned {i : UnitID} (hp : b.pin = some i) : i ∈ b.active := by
  rw [h.active]
  exact h.toPass.pin (h.pin.symm.trans hp)

private lemma count : b.active.card ≤ (UnitID.roster n p).card := by
  rw [h.active]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-! ## Costs for smooth kernels -/

private lemma early_good (hM : 1 ≤ M) {i : UnitID} (hi : i ∈ b.active) :
    SmoothB (earlyKernel k i) ∧ ∀ x, jnorm j (earlyKernel k i) x ≤ 2*M := by
  have g := h.grade _ _ hi hi 0
  rw [show earlyKernel k i = lift 1 _ from (lift_one _).symm]
  refine ⟨SmoothB.of_compact (lift_cd g.cd _) (lift_compact g.compact _),
    fun x => (lift_jnorm g.cd _ _ x).trans ?_⟩
  rw [norm_one, one_mul]
  refine (g.cost x).trans ?_
  rw [pow_zero, mul_one]
  exact le_mul_of_one_le_left (zero_le_one.trans hM) (by norm_num)

private lemma cross_good (hM : 1 ≤ M) (N : ℕ) {i s : UnitID}
    (hi : i ∈ b.active) (hs : s ∈ b.active) :
    SmoothB (crossKernel k a.z N i s) ∧ ∀ x, jnorm j (crossKernel k a.z N i s) x ≤ 2*M := by
  have g := h.grade _ _ hi hs
  let F (e : ℕ) := lift ((a.z^e)⁻¹) (k i s e)
  let u := crossRange N i s
  have eq : crossKernel k a.z N i s = ∑ e ∈ u, F e := rfl
  rw [eq]
  have hc (e : ℕ) : ContDiff ℝ ∞ (F e) := lift_cd (g e).cd _
  constructor
  · apply SmoothB.of_compact
    · rw [show ∑ e ∈ u, F e = (fun x => ∑ e ∈ u, F e x) from
        funext fun x => Finset.sum_apply ..]
      exact ContDiff.sum fun e _ => hc e
    · exact HasCompactSupport.finset_sum (fun e _ => lift_compact (g e).compact _)
  · intro x
    refine (jnorm_sum (fun e _ => (hc e).contDiffAt.of_le (finite_le_inf _))).trans
      (le_trans (Finset.sum_le_sum ?_) (geometric (zero_le_one.trans hM) u))
    intro e _
    exact (lift_jnorm (g e).cd _ _ x).trans
      ((mul_le_mul_of_nonneg_left ((g e).cost x) (norm_nonneg _)).trans
        (twist_norm h.toPass.z_ne M e).le)

/-! ## Precision -/

private lemma bias {i : UnitID} (hi : i ∈ b.active) : ‖(b.jack k i).bias‖ ≤ prec := by
  have g := h.grade _ _ hi hi 0
  have hp := g.precision
  rw [Tuner.edge_self, sub_zero, pow_zero, mul_one] at hp
  change ‖testBoth (earlyKernel k i) * (b.gain i : ℂ)‖ ≤ _
  rwa [show earlyKernel k i = lift 1 _ from (lift_one _).symm, test_lift g.cd, one_mul,
    ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs]

private lemma weight_sum {i s : UnitID} (hi : i ∈ b.active) (hs : s ∈ b.active)
    (hN : 2 ≤ N) :
    a.model.weight i s = ∑ e ∈ crossRange N i s, (a.z^e)⁻¹ * (a.edge i s e : ℂ) := by
  rw [h.active] at hi hs
  let f : ℕ → ℂ := fun e => (a.z^e)⁻¹ * a.edge i s e
  have h₂ : a.model.weight i s = ∑ e ∈ Finset.range 2, f e := by
    simp [f, Tuner.model, Finset.sum_range_succ]
  have hu : a.model.weight i s = ∑ e ∈ Finset.range N, f e := by
    rw [h₂]
    apply Finset.sum_subset (Finset.range_mono hN)
    intro e _ he
    have hp : 2 ≤ e := not_lt.mp (mt Finset.mem_range.mpr he)
    dsimp only [f]
    rw [Tuner.edge_far ((Tuner.mem_active _).mp hi).1.2
      ((Tuner.mem_active _).mp hs).1.2 hp, Complex.ofReal_zero, mul_zero]
  rw [hu]
  symm
  refine Finset.sum_subset (fun _ he => Finset.mem_range.mpr (mem_crossRange.mp he).1) ?_
  intro e he hu
  obtain ⟨rfl, rfl⟩ : i = s ∧ e = 0 :=
    not_not.mp fun hn => hu (mem_crossRange.mpr ⟨Finset.mem_range.mp he, hn⟩)
  rw [Tuner.edge_self, Complex.ofReal_zero, mul_zero]

private lemma error (hp : 0 ≤ prec) {i s : UnitID} (hi : i ∈ b.active) (hs : s ∈ b.active)
    (hN : 2 ≤ N) :
    ‖testBoth (crossKernel k a.z N i s) * (b.gain s : ℂ) - a.model.weight i s‖ ≤ 2*prec := by
  have g := h.grade _ _ hi hs
  have eq : crossKernel k a.z N i s =
      ∑ e ∈ crossRange N i s, lift ((a.z^e)⁻¹) (k i s e) := rfl
  rw [eq, test_sum (fun e _ => lift_cd (g e).cd _), Finset.sum_mul,
    h.weight_sum hi hs hN, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le_of_le _ ?_) (geometric hp _)
  intro e _
  rw [test_lift (g e).cd, mul_assoc, ← mul_sub, norm_mul,
    ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (g e).precision (norm_nonneg _)).trans
    (twist_norm h.toPass.z_ne prec e).le

/-! ## State coupling -/

end Setup

private def coeff (b : Cabinet UnitID) (i : UnitID) : ℂ :=
  if b.pin = some i then -(b.gain i : ℂ)⁻¹ else 0

private lemma C_eq (z : ℂ) (N : ℕ) (i : UnitID) :
    (b.board k z N).C i () = lift (if b.pin = some i then 1 else 0) stamp := by
  funext l
  change (b.col i l : ℂ) = _
  by_cases hi : b.pin = some i
  · rw [Cabinet.col, ite_eq_left hi, ite_eq_left hi, lift_one]
  · rw [Cabinet.col, ite_eq_right hi, ite_eq_right hi, lift, zero_mul, Pi.zero_apply, Complex.ofReal_zero]

private lemma E_eq (z : ℂ) (N : ℕ) (i : UnitID) :
    (b.board k z N).E () i = lift (coeff b i) stamp := by
  funext l
  change -(b.gain i : ℂ)⁻¹ * (b.col i l : ℂ) = _
  rw [Cabinet.col, lift, coeff]
  by_cases hi : b.pin = some i
  · rw [ite_eq_left hi, ite_eq_left hi]
  · rw [ite_eq_right hi, ite_eq_right hi, zero_mul, Pi.zero_apply, Complex.ofReal_zero, mul_zero]

namespace Setup

variable (h : Setup a j prec M tol b k)
include h

private lemma coeff_bound (hM : 1 ≤ M) (i : UnitID) : ‖coeff b i‖ ≤ M := by
  unfold coeff
  split
  · next hi =>
    rw [norm_neg, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
    exact (h.anchor hi).2
  · rw [norm_zero]
    exact zero_le_one.trans hM

private lemma state (N : ℕ) (x : UnitID → ℂ) (q : Unit → ℂ) :
    (b.board k a.z N).row q () -
      (∑ i ∈ b.active, eye ((b.board k a.z N).E () i) * ((b.gain i : ℂ) * x i)) =
      a.model.observe x (q ()) := by
  simp only [E_eq, eye_stamp, Board.row, Fintype.sum_unique, Model.observe]
  rw [show a.model.pin = b.pin from h.pin.symm]
  cases he : b.pin with
  | none =>
    have hc (i : UnitID) : coeff b i = 0 := by rw [coeff, he, ite_eq_right]; simp
    simp only [hc, zero_mul, Finset.sum_const_zero, sub_zero]
    simp only [Cabinet.board, he, one_mul]
  | some i =>
    rw [Finset.sum_eq_single_of_mem i (h.pinned he)]
    · have hp : (b.gain i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.anchor he).1
      rw [coeff, ite_eq_left he, neg_mul, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
      simp only [Cabinet.board, he, zero_mul, sub_neg_eq_add, zero_add]
    · intro s _ hn
      rw [coeff, he, ite_eq_right, zero_mul]
      exact fun eq => hn (Option.some.inj eq).symm

private lemma matches_model (hp : 0 ≤ prec) {τ : ℝ} (ht : 2*prec ≤ τ) (hN : 2 ≤ N) :
    a.model.Match (b.board k a.z N) τ where
  active := h.active
  column i _ q := by
    rw [Model.feed, C_eq, eye_stamp]
    have e : a.model.pin = b.pin := h.pin.symm
    rw [e]
    by_cases hi : b.pin = some i
    · rw [ite_eq_left hi, ite_eq_left hi, one_mul]
    · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]
  state := h.state N
  error _ hi _ hs := (h.error hp hi hs hN).trans ht
  bias _ hi := (mul_le_mul_of_nonneg_left (h.bias hi) (by norm_num)).trans ht

/-! ## Smooth loop criterion -/

private lemma ready (N : ℕ) (hj : 6 ≤ j) (hp : prec ≤ 1/4) (hM : 1 ≤ M)
    {F A : ℝ} (hF : ∀ x, jnorm 6 stamp x ≤ F) (hAF : M*F ≤ A)
    (hA₂ : 2*M ≤ A) (hA₄ : M^4 ≤ A) {ε : ℝ}
    (ht : tol ≤ 1) (htε : tol ≤ ε) (hε : M^4*tol ≤ ε) :
    (b.board k a.z N).Ready A ε where
  jack i hi := by
    obtain ⟨hpos, hw⟩ := h.width _ hi
    obtain ⟨hn, hb⟩ := h.bare _ hi
    have hh : |b.h i ^ 4| ≤ M ^ 4 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.amplitude _ hi) _
    have hearly := h.early_good hM hi
    refine ⟨hn, hpos, hw.trans htε, hw.trans ht, ?_, h.clock, ?_,
      ⟨hearly.1, fun x => (jnorm_mono hj).trans ((hearly.2 x).trans hA₂)⟩, (h.bias hi).trans hp⟩
    · change |-(b.h i ^ 4)| ≤ _
      rw [abs_neg]
      exact hh.trans hA₄
    · have hu := hb.smul (b.h i ^ 4)
      rw [mul_neg_one] at hu
      exact hu.mono ((mul_le_mul hh hw hpos.le (by positivity)).trans hε)
  K _ hi _ hs :=
    have hu := h.cross_good hM N hi hs
    ⟨hu.1, fun x => (jnorm_mono hj).trans ((hu.2 x).trans hA₂)⟩
  C i _ _ := by
    rw [C_eq]
    apply regular_stamp _ hF hAF
    split
    · rwa [norm_one]
    · rw [norm_zero]; exact zero_le_one.trans hM
  E _ i _ := by
    rw [E_eq]
    exact regular_stamp (h.coeff_bound hM _) hF hAF

end Setup

/-- Uniform tuning threshold. Precision comes first; width tolerance and
certification cost may depend on all the actual kernel and amplitude costs.

In particular we can afford very high cost after detuning, as long as it's
bounded on one leg. -/
theorem criterion [Loop.API] (n p : ℕ) (H : ℝ) :
    ∃ prec : ℝ, 0 < prec ∧
    ∀ M : ℝ, 1 ≤ M → ∃ tol ∈ Set.Ioc (0 : ℝ) 1, ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : Tuner n p) (j : ℕ) (b : Cabinet UnitID) (k : Kernels UnitID),
        Setup a j prec M tol b k → a.D ≤ H → 6 ≤ j → ∀ N, 2 ≤ N →
          b.Cert k a.z N j C (Margin p a.D a.z) := by
  obtain ⟨τ, ⟨ht, ht₁⟩, stable⟩ := Tuner.exists_stable n p H
  have hp : 0 < τ/4 := by positivity
  have hp₁ : τ/4 ≤ 1/4 := by linarith only [ht₁]
  refine ⟨_, hp, fun M hM => ?_⟩
  obtain ⟨F, hF⟩ := stamp_cost 6
  let A := max (M*F) (max (2*M) (M^4))
  have hAF : M*F ≤ A := le_max_left _ _
  have hA₂ : 2*M ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA₄ : M^4 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hMA : M ≤ A := (le_mul_of_one_le_left (zero_le_one.trans hM) (by norm_num)).trans hA₂
  let r := (UnitID.roster n p).card
  obtain ⟨ε, B, he, he₁, _, threshold⟩ := Loop.API.threshold (r+1) (hM.trans hMA) ht ht

  have hM₄ : 1 ≤ M^4 := one_le_pow₀ hM
  have hpos : 0 < M^4 := zero_lt_one.trans_le hM₄
  let tol := ε / M^4
  have hte : tol ≤ ε := div_le_self he.le hM₄
  have ht1 : tol ≤ 1 := hte.trans he₁
  have htM : M^4 * tol ≤ ε := (mul_div_cancel₀ ε hpos.ne').le
  let C := max A (max (r : ℝ) |B|)
  have hac : A ≤ C := le_max_left _ _
  have hmc := hMA.trans hac
  refine ⟨tol, ⟨div_pos he hpos, ht1⟩, C, hM.trans hmc, fun a j b k h hd hj N hN => ?_⟩
  have mst := stable a h.toPass hd
  have mm : a.model.Match (b.board k a.z N) τ :=
    h.matches_model hp.le (by linarith only [ht]) hN
  have good : (b.board k a.z N).Good B τ := threshold _
    (h.count.trans (Nat.le_succ _)) (by simp)
    (h.ready N hj hp₁ hM hF hAF hA₂ hA₄ ht1 hte htM) (mst.strong mm)
  have hac₂ := hA₂.trans hac
  exact {
    card := (Nat.cast_le.mpr h.count).trans ((le_max_left _ _).trans (le_max_right _ _))
    pin := fun hi => ⟨h.pinned hi, (h.anchor hi).1, (h.anchor hi).2.trans hmc⟩
    h := fun _ hi => (h.amplitude _ hi).trans hmc
    ready := h.ready N hj hp₁ hM hF (hAF.trans hac) hac₂ (hA₄.trans hac) ht1 ht1
      (htM.trans he₁)
    early := fun _ hi x => ((h.early_good hM hi).2 x).trans hac₂
    cross := fun _ hi _ hs x => ((h.cross_good hM N hi hs).2 x).trans hac₂
    good := ⟨B, (le_max_right _ _).trans (le_max_right _ _), τ, good⟩
    margin := by
      intro he y q hy
      have hb : a.border := by
        by_contra hn
        exact he (h.pin.trans (ite_eq_right hn))
      have hq := mst.transfer mm good hy
      rwa [show a.model.target = _ from ite_eq_left hb] at hq }

end Tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit
