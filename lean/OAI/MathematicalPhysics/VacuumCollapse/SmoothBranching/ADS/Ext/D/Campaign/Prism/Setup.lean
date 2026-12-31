module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Cross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Match
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BWidthPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Conditions
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageRaw

/-!
# Schedule, grading and single-axis tools for timelike aiming

All lamps share a clerk and a clock. A round is given a stamp in that
clerk's palette; we populate them successively. Here we prepare:

* The clerk's slot prices (an auxiliary year), and the steps widening
  the angular rate as we move through the nonlinear corrections. Compare
  F B1, end of "Replacing a general small change…".
* Formal variables tagging the old perturbation as well as the new
  tones; grade-by-grade control will let a change pay even when it's
  far tinier than that perturbation. `balance` counts carrier charges.
* Expansion through a fresh plus-minus pair.

We also specialize optical theory for the application:

* Extract a single-axis certificate on a reduced frame ("alone").
* Also transfer through a deck/dilation/conjugation symmetry ("track").
* Angular grammar after demodulation, following precise widths.
* `Pad` helps represent the initial perturbation in the grammar: extend
  the symbol to a joint global factor while keeping its angular rate.
* Conclude with geometry of axial deck actions on quadratic symbols.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc
open scoped Matrix

variable [Request] [Design] [Forecast]

abbrev service (y : Year) : Year :=
  ⟨y.menu, y.x * c 167, by eprice [y.pos]⟩

variable (y : Year)

abbrev shelf := (service y).aim 0
abbrev stride := (service y).step
abbrev angle (i : ℕ) := shelf y 10000 + i * stride y
abbrev aperture (i : ℕ) := angle y i + stride y / 4
abbrev reach (i : ℕ) := start y + i * y.x
abbrev post := (service y).x * c 158

lemma service_x : (service y).x = y.x * c 167 := rfl

/-- Anchor bounds supplementing the single-page arithmetic of `widthprice`. -/
lemma spacing :
    0 < stride y ∧
    stride y * 10^8 < y.x ∧
    y.x * 10^8 < w y ∧
    w y * 10^8 < shelf y 0 ∧
    shelf y 1048575 * 10^8 < post y ∧
    post y * 10^8 < (service y).x * c 165 ∧
    ((service y).x * c 165) * 10^8 < width y ∧
    width y * 10^8 < pay y ∧
    pay y * 10^8 < start y ∧
    start y * 10^8 < finish y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · eprice [(service y).pos]
  · eprice [service_x y, y.pos]
  · eprice [y.pos]
  · exact lt_of_lt_of_le (by eprice [service_x y, y.pos])
      ((service y).width_bounds (Year.aimPage 0) 0).1
  · eprice [(service y).pos, ((service y).width_bounds (Year.aimPage 0) 1048575).2]
  · eprice [(service y).pos]
  · eprice [service_x y, y.pos]
  all_goals eprice [y.pos]

scoped macro "prismprice " y:term:max " [" hs:term,* "]" : tactic =>
  `(tactic| widthprice [spacing $y, $hs,*])

lemma schedule {i : ℕ} (hi : i ≤ y.steps) :
    shelf y 10000 ≤ angle y i ∧ aperture y i ≤ 2 * shelf y 10000 := by
  have hb : (i : ℝ) * stride y < (service y).x := by
    have hi' : i ≤ (service y).steps := hi
    eprice [(service y).pos, hi']
  have hB : (service y).x * 10 < shelf y 10000 :=
    lt_of_lt_of_le (by eprice [(service y).pos]) ((service y).width_bounds _ _).1
  prismprice y [hb, hB]

lemma earlier {i j : ℕ} (h : i < j) : aperture y i ≤ angle y j := by
  prismprice y [Nat.succ_le_iff.mpr h]

lemma reach_last : finish y ≤ reach y y.steps := by
  eprice [y.pos]

lemma degree : 2 ≤ y.depth := by eprice []

lemma ignored : finish y ≤ (pay y / 10) * ((y.depth : ℝ) + 1) := by
  eprice [y.pos]

/-- Support margin used after `i` rounds. -/
def time (i : ℕ) : ℝ := i / y.steps

lemma time_zero : time y 0 = 0 := by simp [time]
lemma steps_pos : 0 < y.steps := by eprice []

lemma time_final : time y y.steps = 1 :=
  div_self (Nat.cast_ne_zero.mpr (steps_pos y).ne')

lemma time_mono : StrictMono (time y) :=
  fun _ _ h => div_lt_div_of_pos_right (Nat.cast_lt.mpr h)
    (Nat.cast_pos.mpr (steps_pos y))

lemma time_mem {i : ℕ} (hi : i ≤ y.steps) : time y i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(time_zero y).ge.trans ((time_mono y).monotone (Nat.zero_le _)),
    ((time_mono y).monotone hi).trans (time_final y).le⟩

/-! ## Labeled perturbation

One variable for each stamp-sign pair; a variable also for the
(nonoscillatory) perturbation already present initially.
-/

abbrev Stamp := Fin y.steps
abbrev Tag := Option (Stamp y × Bool)
abbrev Grade := MI (Tag y)
abbrev run : Set (Grade y) := (MI.cap y.depth : Finset (Grade y))

def initial : Grade y := MI.basis none

variable {y}

def voice (i : Stamp y) (b : Bool) : Grade y := MI.basis (some (i, b))

def pair (i : Stamp y) : Grade y := voice i true + voice i false

variable (i : Stamp y)

def apart : Set (Grade y) := {n | ∀ b, n (some (i, b)) = 0}

/-- Excess of plus over minus at each stamp. -/
def balance (n : Grade y) (j : Stamp y) : ℤ :=
  n (some (j, true)) - (n (some (j, false)) : ℤ)

lemma balance_zero : balance (0 : Grade y) = 0 := by
  ext; simp [balance]

lemma balance_add (m n : Grade y) : balance (m+n) = balance m + balance n := by
  ext; simp only [balance, Pi.add_apply, Nat.cast_add]; abel

lemma balance_initial : balance (initial y) = 0 := by
  ext; simp [balance, initial, MI.basis_apply]

lemma pair_at (j : Stamp y) (b : Bool) :
    pair i (some (j, b)) = if j = i then 1 else 0 := by
  cases b <;> simp [pair, voice, MI.basis_apply]

lemma balance_pair : balance (pair i) = 0 := by
  ext; simp [balance, pair_at]

lemma apart_down : MI.Down (apart i) :=
  ⟨fun _ => rfl, fun hn h b => Nat.eq_zero_of_le_zero ((h _).trans_eq (hn b))⟩

lemma pair_le {n : Grade y} (hb : balance n = 0) (ha : n ∉ apart i) : pair i ≤ n := by
  obtain ⟨b, h⟩ := not_forall.mp ha
  have e := congrFun hb i
  rw [balance, Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at e
  rintro (_ | ⟨j, c⟩)
  · simp [pair, voice, MI.basis_apply]
  rw [pair_at]
  split
  · subst j
    have : n (some (i, c)) = n (some (i, b)) := by cases c <;> cases b <;> simp [e]
    rw [this]; exact Nat.pos_of_ne_zero h
  exact Nat.zero_le _

@[simp] lemma size_pair : MI.size (pair i) = 2 := by simp [pair, voice]

@[simp] lemma pair_ne_basis (j : Tag y) : pair i ≠ MI.basis j := by
  intro h; simpa using congrArg MI.size h

@[simp] lemma pair_ne_zero : pair i ≠ 0 := by
  intro h; simpa using congrArg MI.size h

@[simp] lemma pair_inj (j : Stamp y) : pair i = pair j ↔ i = j := by
  refine ⟨fun h => ?_, congrArg _⟩
  by_contra hn
  simpa [pair_at, hn] using congrFun h (some (i, true))

lemma run_down : MI.Down (run y) := MI.down_cap _

lemma run_pair : pair i ∈ run y := MI.mem_cap.mpr (by rw [size_pair]; exact degree y)

lemma run_basis (t : Tag y) : MI.basis t ∈ run y :=
  MI.mem_cap.mpr (by rw [MI.size_basis]; exact le_trans (by decide) (degree y))

/-- Price charged to a nonconstant letter. -/
def cost : Tag y → ℝ
  | none => pay y - 2 * post y
  | some (j, _) => reach y j / 2 - 2 * post y

def tariff (n : Grade y) : ℝ := MI.weight cost n + post y

lemma tariff_zero : tariff (0 : Grade y) = post y := by simp [tariff]

lemma tariff_size (n : Grade y) : MI.size n * (pay y / 2) + post y ≤ tariff n := by
  rw [tariff, add_le_add_iff_right]
  induction n using MI.induction with
  | zero => simp
  | step n t h =>
    rw [MI.size_add, MI.weight_add, MI.size_basis, MI.weight_basis, Nat.cast_add,
        add_mul, Nat.cast_one, one_mul]
    apply add_le_add h
    rcases t with _ | ⟨j, b⟩ <;> rw [cost] <;> prismprice y []

lemma tariff_initial : tariff (initial y) = pay y - post y := by
  rw [tariff, initial, MI.weight_basis, cost]; ring

lemma tariff_voice (b : Bool) :
    tariff (voice i b) = reach y i / 2 - post y := by
  rw [tariff, voice, MI.weight_basis, cost]; ring

lemma tariff_add (m n : Grade y) :
    tariff (m+n) = tariff m + tariff n - post y := by
  simp only [tariff, MI.weight_add]; ring

lemma tariff_pair :
    tariff (pair i) = reach y i - 3 * post y := by
  rw [pair, tariff_add, tariff_voice, tariff_voice]; ring

/-- Gain from the third and higher leaves. -/
lemma extra {n : Grade y} (hb : balance n = 0) (ha : n ∉ apart i) (hne : n ≠ pair i) :
    reach y (i.val+1) ≤ tariff n := by
  have he := tsub_add_cancel_of_le (pair_le i hb ha)
  generalize hm : n - pair i = m at he
  have hn : 0 < MI.size m := MI.size_pos.mpr (by rintro rfl; exact hne (by simpa using he.symm))
  have h : pay y / 2 + post y ≤ tariff m :=
    (add_le_add_left (le_mul_of_one_le_left (by prismprice y []) (by exact_mod_cast hn)) _).trans
      (tariff_size m)
  rw [← he, tariff_add, tariff_pair]
  prismprice y [h]

/-! ## Flipping charges -/

variable (y)

def swap (c : Bool) : Equiv.Perm (Tag y) :=
  Equiv.optionCongr (Equiv.prodCongr (.refl _) ⟨(· ^^ c), (· ^^ c), by decide +revert, by decide +revert⟩)

variable {y} (c : Bool)

lemma swap_voice (b : Bool) :
    Rotate.perm (swap y c) (voice i b) = voice i (b ^^ c) := by
  rw [voice, Rotate.perm_basis]
  rfl

lemma swap_initial :
    Rotate.perm (swap y c) (initial y) = initial y := by
  rw [initial, Rotate.perm_basis]
  rfl

lemma swap_pair :
    Rotate.perm (swap y c) (pair i) = pair i := by
  rw [pair, Rotate.perm_add, swap_voice, swap_voice]
  cases c
  · rfl
  · exact add_comm ..

lemma swap_run (n : Grade y) : Rotate.perm (swap y c) n ∈ run y ↔ n ∈ run y := by
  simp [run]

lemma swap_false : swap y false = Equiv.refl _ := by
  apply Equiv.ext; rintro (_ | ⟨j, _|_⟩) <;> rfl

/-! ## Sparse input -/

structure Rest (n : Grade y) : Prop where
  ne : n ≠ 0
  init : n ≠ initial y
  voice (i : Stamp y) (b : Bool) : n ≠ voice i b
  pair (i : Stamp y) : n ≠ pair i

lemma Rest.swap {n : Grade y} (h : Rest n) : Rest (Rotate.perm (swap y c) n) where
  ne := mt (Rotate.perm_eq_zero _).mp h.ne
  init := by rw [← swap_initial c, Ne, Rotate.perm_inj]; exact h.init
  voice j b := by
    have e := swap_voice j c (b ^^ c)
    rw [show ((b ^^ c) ^^ c) = b by cases b <;> cases c <;> rfl] at e
    rw [← e, Ne, Rotate.perm_inj]; exact h.voice _ _
  pair j := by rw [← swap_pair j c, Ne, Rotate.perm_inj]; exact h.pair _

@[elab_as_elim]
lemma casesGrade (n : Grade y) {p : Grade y → Prop} (zero : p 0) (init : p (initial y))
    (voice : ∀ i b, p (voice i b)) (pair : ∀ i, p (pair i))
    (other : ∀ n, Rest n → p n) : p n := by
  by_contra h
  exact h (other n
    ⟨fun e => h (e.symm ▸ zero), fun e => h (e.symm ▸ init),
     fun i b e => h (e.symm ▸ voice i b), fun i e => h (e.symm ▸ pair i)⟩)

variable {R : Type} [AddCommMonoid R] (Q P : R)
    (W : Stamp y → Bool → R) (B : Stamp y → R)

open Series

def score : Series (Tag y) R :=
  single 0 Q + single (initial y) P +
  ∑ j : Stamp y, (single (pair j) (B j) + ∑ b, single (voice j b) (W j b))

lemma score_eval :
    eval y.depth (score Q P W B) = Q + P + ∑ j, (B j + ∑ b, W j b) := by
  simp [score, eval_single, degree y, initial, voice,
    show 1 ≤ y.depth from le_trans (by decide) (degree y)]

private lemma zero_ne_basis (j : Tag y) : 0 ≠ MI.basis j := (MI.basis_ne_zero j).symm
private lemma basis_ne_pair (j : Tag y) : MI.basis j ≠ pair i := (pair_ne_basis i j).symm

lemma score_zero : score Q P W B 0 = Q := by
  simp [score, initial, voice, single_apply, zero_ne_basis, Ne.symm (pair_ne_zero _)]

lemma score_initial : score Q P W B (initial y) = P := by
  simp [score, initial, voice, single_apply, basis_ne_pair]

lemma score_pair : score Q P W B (pair i) = B i := by
  simp [score, initial, voice, single_apply]

lemma score_voice (b : Bool) : score Q P W B (voice i b) = W i b := by
  cases b <;> simp [score, initial, voice, single_apply, basis_ne_pair]

lemma score_rest {n : Grade y} (h : Rest n) : score Q P W B n = 0 := by
  simp [score, single_apply, h.ne, h.init, h.pair, h.voice]

/-! ### Splittings -/

lemma sum_voice (b : Bool) (f : Grade y × Grade y → R) :
    ∑ mn ∈ MI.split (voice i b), f mn = f (0, voice i b) + f (voice i b, 0) := by
  have h : MI.split (voice i b) = {(0, voice i b), (voice i b, 0)} := by
    ext ⟨m, n⟩
    simp only [MI.mem_split, Finset.mem_insert, Prod.mk.injEq, Finset.mem_singleton]
    constructor
    · intro e
      have he := congrArg MI.size e
      rw [MI.size_add, voice, MI.size_basis] at he
      by_cases h : m = 0
      · exact .inl ⟨h, by simpa [h] using e⟩
      · have hn : n = 0 := MI.size_eq_zero.mp (by have := MI.size_pos.mpr h; omega)
        exact .inr ⟨by simpa [hn] using e, hn⟩
    · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩) <;> simp
  rw [h, Finset.sum_insert (by simp [voice, zero_ne_basis]), Finset.sum_singleton]

lemma split_pair :
    MI.split (pair i) =
    {(0, pair i), (pair i, 0), (voice i true, voice i false), (voice i false, voice i true)} := by
  ext ⟨m, n⟩
  simp only [MI.mem_split, Finset.mem_insert, Prod.mk.injEq, Finset.mem_singleton]
  constructor
  · intro e
    by_cases hm : m = 0
    · exact .inl ⟨hm, by simpa [hm] using e⟩
    right
    by_cases hn : n = 0
    · exact .inl ⟨by simpa [hn] using e, hn⟩
    right
    have he := congrArg MI.size e
    rw [MI.size_add, size_pair] at he
    have hms := MI.size_pos.mpr hm
    have hns := MI.size_pos.mpr hn
    have h := congrFun e (some (i, true))
    rw [pair_at, ite_eq_left rfl, Pi.add_apply] at h
    by_cases hz : 0 < m (some (i, true))
    · have h' : voice i true = m := MI.eq_of_le_size (MI.basis_le_iff.mpr hz)
        (by rw [voice, MI.size_basis]; omega)
      exact .inl ⟨h'.symm, add_left_cancel (by rw [← h'] at e; exact e)⟩
    · have hz' : 0 < n (some (i, true)) := by omega
      have h' : voice i true = n := MI.eq_of_le_size (MI.basis_le_iff.mpr hz')
        (by rw [voice, MI.size_basis]; omega)
      exact .inr ⟨add_left_cancel (by rw [← h', add_comm m] at e; exact e), h'.symm⟩
  · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩) <;> simp [pair, add_comm]

lemma sum_pair (f : Grade y × Grade y → R) :
    ∑ mn ∈ MI.split (pair i), f mn =
      f (0, pair i) + (f (pair i, 0) + ∑ b, f (voice i b, voice i (!b))) := by
  rw [split_pair, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp
  · simp [voice]
  · simp [voice]
  · simp [voice, zero_ne_basis]

end

section
open ZoomCalc Avg Filter
open OpticK (Phase)

/-! ## Quadratic response algebra

Expand averaging at a pair. The result is its input mean plus
one half of the two crossed mean brackets, exactly the response
tested in `Tone`. Also record strict locality at points outside
the wave support.
-/

variable [Zoom] {k : Type}

section Bracket

variable {z : Phase 4} {θ : Clock k}

private lemma br_zero_right {f g : OP k}
    (h : ∀ᶠ z' in nhdsZ z, g (θ, z') = 0) :
    br f g (θ, z) = 0 := by
  have he (v) : difZ (freeze g θ) z v = 0 :=
    (difZ_congr h v).trans (difZ_const ..)
  unfold br OpticK.brC
  simp [OpticK.dp, OpticK.dx, he]

private lemma br_zero_left {f g : OP k}
    (h : ∀ᶠ z' in nhdsZ z, f (θ, z') = 0) :
    br f g (θ, z) = 0 :=
  (OpticK.brC_skew (freeze f θ) (freeze g θ) z).trans (neg_eq_zero.mpr (br_zero_right h))

private lemma br_neg [ArcTheory] {f g g' : OP k}
    (hg : HolAt (freeze g θ) z) (h : ∀ᶠ z' in nhdsZ z, g' (θ, z') = -g (θ, z')) :
    br f g' (θ, z) = -br f g (θ, z) := by
  have he (v) : difZ (freeze g' θ) z v = -difZ (freeze g θ) z v :=
    (difZ_congr h v).trans (hg.difZ_neg v)
  unfold br OpticK.brC
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [OpticK.dp, OpticK.dx, he, mul_neg]
    abel

end Bracket

variable [Finite k]

section

variable {σ : Type} [Finite σ] (D : Device k) (hD : D.M = 0) (H : Series σ (OP k))

include hD

lemma turn_eq : D.turn H = meanS H + gain H (D.gen H) := by
  rw [Device.turn_eq, Device.result,
      show (gain H (D.gen H)).map (Avg.trace D.M) = 0 by
        rw [hD]
        apply Series.ext; intro n; funext z
        simp [Avg.trace],
      sub_zero, one_mul]

/-- Where all inputs are constant in the clock on a neighborhood,
the output is simply the input. -/
lemma turn_flat {z : Phase 4}
    (flat : ∀ n θ, ∀ᶠ z' in nhdsZ z, Clock.osc (H n) (θ, z') = 0)
    (n : MI σ) (θ : Clock k) :
    D.turn H n z = H n (θ, z) := by
  let G := D.gen H
  have gain0 : gain H G n z = 0 := by
    simp only [gain]
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    have b (φ : Clock k) : brS (oscS H) (diff G ℓ) n (φ, z) = 0 := by
      simp only [brS]
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun _ _ => br_zero_left (flat ..)
    simp only [flux, Series.smul_apply, Pi.smul_apply, meanS, Series.map_apply]
    rw [Clock.mean_congr (g := 0) (y := z) b, Clock.mean_zero, Pi.zero_apply, smul_zero]
  rw [turn_eq D hD, Series.add_apply, Pi.add_apply, gain0, add_zero]
  have h := mem_of_mem_nhdsZ (S := {z' | Clock.osc (H n) (θ, z') = 0}) (flat n θ)
  exact (sub_eq_zero.mp h).symm

end

section

variable [Request] [Design] [Forecast] {y : Year}
    (i : Stamp y) (D : Device k) (H : Series (Tag y) (OP k))
    (G : ℕ → Series (Tag y) (OP k))

lemma fault_voice {Q : OH}
    (h : H 0 = inert Q) (b : Bool) {z : Phase 4}
    (hg : ∀ θ, ∀ᶠ z' in nhdsZ z, G 0 0 (θ, z') = 0) (χ : D.χ z = 1) (θ : Clock k) :
    D.fault H G 0 (voice i b) (θ, z) =
      br (inert Q) (G 0 (voice i b)) (θ, z) + Clock.osc (H (voice i b)) (θ, z) := by
  have ho (φ : Clock k) : brS (oscS H) (diff G 0) (voice i b) (φ, z) = 0 := by
    simp only [brS, oscS, diff, sum_voice, Series.map_apply, Pi.add_apply, h, Clock.osc_inert]
    exact add_eq_zero_iff_eq_neg.mpr <|
      (br_zero_left (Eventually.of_forall fun _ => rfl)).trans
        (neg_eq_zero.mpr (br_zero_right (hg φ))).symm
  have hoo : Clock.osc (brS (oscS H) (diff G 0) (voice i b)) (θ, z) = 0 := by
    unfold Clock.osc
    rw [Pi.sub_apply, ho]
    change 0 - Clock.mean _ z = 0
    rw [Clock.mean_congr (g := 0) (y := z) ho, Clock.mean_zero, Pi.zero_apply, sub_zero]
  simp only [Device.fault, Finset.range_zero, Finset.sum_empty, add_zero, ↓reduceIte,
    Series.add_apply, Series.map_apply, Pi.add_apply, Pi.mul_apply]
  apply congrArg₂ (· + ·)
  · simp only [brS, sum_voice, Series.map_apply, meanS, h, Clock.mean_inert, Pi.add_apply]
    exact add_eq_left.mpr (br_zero_right (hg θ))
  · change D.χ z * (_ + Clock.osc (brS (oscS H) (diff G 0) (voice i b)) (θ, z)) = _
    rw [χ, one_mul, hoo, add_zero]
    rfl

lemma gain_pair [ArcTheory]
    (h : Clock.osc (H 0) = 0) (hp : Clock.osc (H (pair i)) = 0) {z : Phase 4}
    (hol : ∀ b θ, HolAt (freeze (G 0 (voice i b)) θ) z)
    (hg : ∀ b θ, ∀ᶠ z' in nhdsZ z, G 1 (voice i b) (θ, z') = 0) :
    gain H G (pair i) z =
      Tone.crossed (fun b => H (voice i b)) (fun b => G 0 (voice i b)) z := by
  let F ℓ b := br (Clock.osc (H (voice i b))) (diff G ℓ (voice i (!b)))
  have b0 (g : OP k) : br 0 g = 0 := by
    funext ⟨θ, z⟩
    exact br_zero_left (Eventually.of_forall fun _ => rfl)
  have cross ℓ : brS (oscS H) (diff G ℓ) (pair i) = ∑ b, F ℓ b := by
    simp only [brS, sum_pair, oscS, Series.map_apply, h, hp, b0, zero_add]; rfl
  have drop b (θ : Clock k) : F 1 b (θ, z) = -F 0 b (θ, z) := by
    apply br_neg (hol (!b) θ)
    filter_upwards [hg (!b) θ] with z' hz
    rw [diff, Series.sub_apply, Pi.sub_apply, hz, zero_sub]
  let s := ∑ b, Clock.mean (F 0 b)
  have drop' : Clock.mean (∑ b, F 1 b) z = -s z := by
    rw [Clock.mean_congr (g := -(∑ b, F 0 b)) (y := z), Clock.mean_neg, Clock.mean_sum]
    · rfl
    intro θ
    simp only [Finset.sum_apply, drop, Finset.sum_neg_distrib, Pi.neg_apply]
  simp only [gain, size_pair, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, flux, Series.smul_apply,
    meanS, Series.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross, drop']
  rw [Clock.mean_sum]
  change ((0 : ℕ) + (1 : KC))⁻¹ * s z + ((1 : ℕ) + (1 : KC))⁻¹ * -s z =
    (2 : KC)⁻¹ * s z
  ring

end

end

/-!
# Single-axis tools for a tone clerk

Here we convert the grammar and primitives for an oscillator axis
within a stack to ones for that axis on its own, by restricting to
profiles on it alone. The primitives will be identical (not varying
with slower clocks).
-/

section
open ZoomCalc
open scoped Matrix

open Avg Lucid

variable [Zoom] {α β σ : Type} {ι : α → Type} (a : α)

def only (f : OP (ι a)) : GO ι := fun p => f (p.1 a, p.2)

variable (A : Frame β σ (Clocks ι))

def alone : Frame β σ (Clock (ι a)) where
  Ω := A.Ω
  degrees := A.degrees
  w := A.w
  ε := A.ε
  G n f := A.G n (fun b => only a (f b))

section
variable [LinearOrder α]

lemma only_free (f : OP (ι a)) : Clocks.Free (Set.Iio a) (only a f) := by
  intro c hc θ t z
  unfold only
  simp [ne_of_gt (show c < a from hc)]

lemma only_focus (f : OP (ι a)) (θ) : Clocks.focus a (only a f) θ = f := by
  funext z; simp [Clocks.focus, only]

lemma only_update (f : OP (ι a)) θ z : only a f (Function.update 0 a θ, z) = f (θ, z) :=
  congrFun (only_focus a f 0) (θ, z)

lemma only_J (d : Device (ι a)) (f : OP (ι a)) :
    primitive a (fun _ => d) (only a f) = only a (d.J f) := by
  funext z; simp [primitive, Clocks.act, only_focus]; rfl

lemma only_mean [∀ i, Finite (ι i)] (f : OP (ι a)) :
    Clocks.mean a (only a f) = only a (inert (Clock.mean f)) := by
  funext z; simp [Clocks.mean, only_focus]; rfl

def reel (t : Clock (ι a)) : Clocks ι := Function.update 0 a t
lemma reel_apply (t : Clock (ι a)) : reel a t a = t := Function.update_self ..

lemma reel_lifts [Finite α] [∀ i, Finite (ι i)] : Lifts (reel (ι := ι) a) := by
  refine LiftsOn.pi fun i => ?_
  by_cases h : i = a
  · subst i; simp only [reel_apply]; exact .id
  · simp only [reel, Function.update_of_ne h]; exact .const _

lemma reel_hol [Finite α] [∀ i, Finite (ι i)] : Hol (reel (ι := ι) a) Set.univ := by
  refine hol_pi_iff.mpr fun i => ?_
  by_cases h : i = a
  · subst i; simp only [reel_apply]; exact .id
  · simp only [reel, Function.update_of_ne h]; exact .const _

lemma reel_disc [Finite α] {t t' : Clock (ι a)} {w}
    (h : t ∈ disc w t') : reel a t ∈ disc w (reel a t') := by
  refine high_pi_iff.mpr fun i => ?_
  by_cases e : i = a
  · subst i; simpa only [Pi.sub_apply, reel_apply, mem_disc] using h
  · simp [reel, Function.update_of_ne e, High.zero]

variable [Finite α] [∀ i, Finite (ι i)] {A}

lemma master_alone (h : A.Master) : (alone a A).Master where
  ε_pos := h.ε_pos
  ε_le := h.ε_le
  down := h.down
  wide := h.wide
  zero hn := h.zero hn
  one := h.one
  add hn hf hg := h.add hn hf hg
  smul hn hf c := h.smul hn hf c
  mul hn hf hg := h.mul hn hf hg
  deriv_x hn hf j := h.deriv_x hn hf j
  deriv_p hn hf j := h.deriv_p hn hf j
  limit {n} {g} {f} hn hf hu := h.limit (f := fun k b => only a (f k b)) hn hf
    fun p => (hu p).mono fun _ h b z hz => @h b (z.1 a, z.2) hz
  bound {n f} hn hf := (h.bound hn hf).imp fun _ h b ⟨θ, z⟩ hz => by
    rw [← only_update a (f b)]
    exact h b (Function.update 0 a θ, z) hz
  well {n f} hn hf b := by
    have k := h.well hn hf b
    rw [show f b = (fun z => only a (f b) (reel a z.1, z.2)) from
      funext fun _ => (only_update ..).symm]
    exact ⟨k.lifts.comp ((LiftsOn.id.fst.post (reel_lifts a)).pair LiftsOn.id.snd) (fun _ hx => hx),
      fun x hx => (k.hol (reel a x.1, x.2) hx).comp
        (((reel_hol a).comp Hol.id.fst (Set.mapsTo_univ ..)).pair Hol.id.snd)
        fun _ hy => by rw [disc_prod]; exact ⟨reel_disc a (High.fst hy), High.snd hy⟩⟩

lemma single_alone (h : A.Master) {d : β → Device (ι a)} {B : β → Guard (ι a)} {Q : β → OH}
    (k : A.At a (fun b _ => d b) (fun b _ => B b) Q) :
    (alone a A).Single d B Q where
  master := master_alone a h
  secure b := k.secure b 0
  good {n f} hn hf b := by
    rw [← only_focus a (f b) 0]
    exact k.good hn hf (fun _ => only_free a _) b 0
  χ := k.χ
  M := k.M
  J {n f} hn hf := by
    have hh := k.J hn hf (fun _ => only_free a _)
    simp only [only_J] at hh
    exact hh
  mean {n f} hn hf := by
    have hh := k.mean hn hf (fun _ => only_free a _)
    simp only [only_mean] at hh
    exact hh

end

/-! ## Helpers for Hamiltonian coefficients -/

open scoped Matrix

def quad (g : KM) (p : K4) : KC :=
  let P : Fin 4 → KC := fun i => p i
  P ⬝ᵥ (g *ᵥ P)

section

variable [Finite α] [∀ i, Finite (ι i)]
    [LucidTheory] {ρ : Type} [Finite ρ]
    {E : Ether β ρ} {P : DSL.Sheet β ι ρ → Prop} {Ω : Panel β ρ → Port}
    {f : Panel β ρ → GO ι} {p : ℝ}

lemma tint_like (fluid : E.Fluid) (one : P 1) {c} (hc : E c)
    (e : ∀ b θ z, z ∈ Ω b → f b (θ, z) = c.slice b z)
    (hp : ∀ b, Raw.Above (Ω b) p (f b)) : tint E P Ω f := by
  let g : Panel β ρ → GO ι := fun b x => c.slice b x.2
  have hg : tint E P Ω g :=
    tint.of_backdrop fluid one hc (fun _ _ _ => rfl) (p := p)
      (fun b ⟨θ, z⟩ hz => show Price p (c.slice b z) from (e b θ z hz) ▸ hp b (θ, z) hz)
  exact hg.congr (fun b _ hx => (e b _ _ hx).symm)

lemma tint_quad (fluid : E.Fluid) (good : ∀ u, P u → Hull.Good u)
    (M : β → DSL.Site ι ρ → KM) (mem : ∀ i j, P (fun b z => M b z i j))
    (e : ∀ b θ z, f b (θ, z) = quad (M b.1 (θ, b.2, z.1)) z.2)
    (hp : ∀ b, Raw.Above (Ω b) p (f b)) : tint E P Ω f := by
  let u i j : DSL.Sheet β ι ρ := fun b z => M b z i j
  let c i j : Backdrop β ρ := Backdrop.momentum i * Backdrop.momentum j
  have hc i j : E (c i j) := fluid.mul (fluid.momentum _) (fluid.momentum _)
  have eq : Vista.gather f = ∑ i, ∑ j, (c i j).showOn * record (u i j) := by
    funext b ⟨θ, r, z⟩
    simp only [Vista.gather, e, Finset.sum_apply, quad, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Pi.mul_apply, c, u, Backdrop.showOn, Backdrop.momentum, record]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine tint.of_weave ?_ hp
  rw [eq]
  exact Hull.sum fun i _ => Hull.sum fun j _ =>
    simple (hc i j) (mem i j) (fluid.good (hc i j)) (good _ (mem i j))

end

end

/-!
# Equivariance on one oscillator axis
-/

section
open ZoomCalc
open scoped Matrix

open Rotate Avg

variable [Zoom] {i σ : Type} [Finite i] [Finite σ]

structure Track (φ : Map) (Y : Port) (c : K) (π : Equiv.Perm σ) (D : Set (MI σ))
    (d d' : Device i) (H H' : Series σ (OP i)) : Prop
    extends AxisSync φ Y c false π D d d' H H' where
  input : InSync π D (WaveMatch φ Y c (Mirror false) 2) H H'
  turn : InSync π D (PhaseMatch φ Y c 2) (d.turn H) (d'.turn H')

section

variable {α β : Type} [LinearOrder α] [Subsingleton α] [Finite α]
    {ι : α → Type} [∀ i, Finite (ι i)] {a : α}

lemma track [OpticsTheory]
    {A : Frame β σ (Clocks ι)} (h : A.Master)
    {d : β → Device (ι a)} {B : β → Guard (ι a)} {Q}
    (k : A.At a (fun b _ => d b) (fun b _ => B b) Q)
    {H} (s : (alone a A).Start Q H)
    {b b' : β} {φ Y c π D}
    (hd : Coverage π D A.degrees A.degrees)
    (hy : PhaseDomain φ Y c (A.Ω b) (A.Ω b'))
    (hm : DeviceMatch φ Y c false (A.Ω b) (A.Ω b') (B b) (B b') (d b) (d b'))
    (hh : InSync π D (WaveMatch φ Y c (Mirror false) 2) (H b) (H b')) :
    Track φ Y c π D (d b) (d b') (H b) (H b') := by
  let L (b) : Rig ι := ⟨fun a' _ => Subsingleton.elim a a' ▸ d b⟩

  let G (b) : Guards ι := fun a' _ => Subsingleton.elim a a' ▸ B b
  let F (b) : Series σ (GO ι) := ⟨fun n => only a (H b n)⟩
  have hA : A.Armed L G Q := by
    refine ⟨h, fun a' => ?_⟩
    rw [Subsingleton.elim a' a]; exact k
  have hS : A.Start Q F := ⟨s.ok, fun r x hx => @s.lead r (x.1 a, x.2) hx, s.price⟩
  have ht := OpticsTheory.sync (flip := fun _ => false)
    hA hS b hA hS b' hd hy
    (by intro a'; rw [Subsingleton.elim a' a]; exact fun _ _ _ => hm)
    (fun _ hn _ _ e => hh hn (e a))
  have e r : focusS a ((L r).cut (F r) (Set.Iio a)) 0 = H r := by
    have ha : Set.Iio a = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      ne_of_lt hx (Subsingleton.elim x a)
    rw [ha, Rig.cut_empty]
    exact Series.ext fun _ => only_focus ..
  refine ⟨?_, hh, ?_⟩
  · have ha := ht.axis a (Mirrors.zero _)
    rw [e, e] at ha
    exact ha
  · have ht' := ht.cut (isLowerSet_Iic a)
    rw [Rig.cut_Iic, Rig.cut_Iic] at ht'
    intro n hn z hz
    rw [← e b, ← e b']
    exact ht' hn (Mirrors.zero _) hz

end

lemma mean_eval (H : Series σ (OP i)) (r) :
    Clock.mean (H.eval r) = (meanS H).eval r := by
  rw [Series.eval, Clock.mean_sum]
  rfl

namespace Track

variable {φ : Map} {Y : Port} {c : K} {π : Equiv.Perm σ} {D : Set (MI σ)}
    {d d' : Device i} {H H' : Series σ (OP i)}
    (t : Track φ Y c π D d d' H H')

include t

lemma mean (h : d.M = 0) (h' : d'.M = 0) :
    InSync π D (PhaseMatch φ Y c 2) (meanS H) (meanS H') := by
  rw [eq_sub_of_add_eq (turn_eq d h H).symm,
    eq_sub_of_add_eq (turn_eq d' h' H').symm]
  exact AdditiveMatch.sub t.turn t.gain

lemma generator {r} (hr : ∀ ⦃n⦄, MI.size n ≤ r → n ∈ D) (s : K) :
    WaveMatch φ Y c (Mirror false) 1
      ((d.passage r H).gen s) ((d'.passage r H').gen s) := by
  refine AdditiveMatch.sum fun ℓ hℓ => WaveMatch.smul ?_ _
  have h : ℓ < r := Finset.mem_range.mp hℓ
  simpa only [Device.passage, h, ↓reduceIte] using (t.gen ℓ).eval hr

lemma ham (h : d.M = 0) (h' : d'.M = 0)
    {r} (hr : ∀ ⦃n⦄, MI.size n ≤ r → n ∈ D) (s : K) :
    WaveMatch φ Y c (Mirror false) 2
      ((d.passage r H).ham (H.eval r) s)
      ((d'.passage r H').ham (H'.eval r) s) := by
  have km : PhaseMatch φ Y c 2 (Clock.mean (H.eval r)) (Clock.mean (H'.eval r)) := by
    rw [mean_eval, mean_eval]; exact (t.mean h h').eval hr
  refine AdditiveMatch.add (AdditiveMatch.add km.inert
    (WaveMatch.smul (AdditiveMatch.sub (t.input.eval hr) km.inert) _))
    (PhaseMatch.inert (AdditiveMatch.sum fun ℓ hℓ => PhaseMatch.smul ?_ _))
  have h : ℓ < r := Finset.mem_range.mp hℓ
  simpa only [Device.passage, h, ↓reduceIte] using (t.flux ℓ).eval hr

end Track

end

/-!
# Ground grammar and ether for a single tone page
-/

section
open ZoomCalc
open scoped Matrix

open DSL Lucid Tuning

variable [Zoom]

section

variable {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

lemma uniform_dif [ArcTheory] [FilterTheory] [TransferTheory]
    {f : B → KC} {w} (hf : UniformZ w f) (v : B) :
    UniformZ w (fun b => difZ f b v) where
  lifts := by
    have h := hf.lifts.difZ_local (fun b _ => ⟨Set.subset_univ _, hf.hol b⟩)
    exact h.comp (f := fun b => (b, v)) (LiftsOn.id.pair (.const v)) (fun _ _ => ⟨trivial, trivial⟩)
  hol b := (hf.hol b).hol_difZ_const (.disc _ _) v

end

variable [Request] [Design] [Forecast] {β ρ σ : Type} [Finite ρ] {d : Page}

/-! ## Scalar foundation -/

def slow (d : Page) : GroundGrammar σ β ρ :=
  fun _ f => ∀ b, UniformZ (d.s 150000) (f b)

lemma foundation [ArcTheory] [HullTheory] [FilterTheory] [TransferTheory]
    {D : Set (MI σ)} (h : MI.Down D) : Foundation d D (slow (β := β) (ρ := ρ) d) where
  alg := {
    down := h
    stable := fun _ => Hull.stable_uniform _
    one := fun _ => ⟨.const _, fun _ => .const _⟩
    mul := fun _ hf hg b => ⟨(hf b).lifts.mul (hg b).lifts,
      fun z => ((hf b).hol z).mul ((hg b).hol z)⟩ }
  dx {n f} _ hf i b := by
    have e : Ground.dx i f b = fun z => difZ (f b) z (0, Pi.single i 1) := by
      funext z
      have hh : HolAt (f b) z := ⟨_, (hf b).hol z⟩
      exact (((HasDifZ.const z.1).pair (.id (x := z.2) (v := Pi.single i 1))).comp
        (g := f b) hh).difZ
    rw [e]
    exact uniform_dif (hf b) _
  uniform _ hf b := ⟨(hf b).lifts,
    fun z => ((hf b).hol z).mono (disc_anti (d.y.width_mono _ (by decide)))⟩
  admit _ hf _ := ⟨hf.lifts,
    fun z => (hf.hol z).mono (disc_anti (d.y.width_mono _ (by decide)))⟩

/-! ## Ether

Use exactly the angular class required by tuning. To see it's closed
under differentiation, use that the cone condition there is robust
under a small translation of the test curve.
-/

variable {m : (ρ → K) → Tuning.Scene} {a : ℝ}

def light (d : Page) (m : (ρ → K) → Tuning.Scene) (a : ℝ) : Ether β ρ :=
  fun f => ∀ b, KeyLight d m a (f b)

def cone (d : Page) (m : (ρ → K) → Tuning.Scene) : Set (Screen ρ) :=
  {z | ExactPrice 0 z.2.2 ∧ Price (d.s 18000) ((m z.1).quad z.2.1 z.2.2)}

lemma wide_cone [ArcTheory] {w : ℝ} (hw : 0 ≤ w)
    (hh : ∀ z, ExactPrice 0 z.2.2 →
      Hol (fun z : Screen ρ => (m z.1).quad z.2.1 z.2.2) (disc w z))
    (hp : ∀ z : Screen ρ, ExactPrice 0 z.2.2 → Price 0 ((m z.1).quad z.2.1 z.2.2)) :
    WideZ (cone d m) := by
  have hn : 0 < d.s 18000 := d.y.width_pos _ _
  refine ⟨w + d.s 18000, ?_⟩
  intro z hz y hy
  have h : ∀ u ∈ disc w z, ExactPrice 0 u.2.2 := by
    intro u hu
    zprice [hz.1, (show High w (u.2.2-z.2.2) from (High.snd hu).snd), hw]
  have he : y ∈ disc w z := disc_anti (by linarith) hy
  have hi := (hh _ hz.1).high_sub_disc (fun u hu => hp u (h u hu)) he (by simp) hy
  exact ⟨h _ he, by zprice [hi, hz.2]⟩

variable [ArcTheory] [FilterTheory] [TransferTheory]

lemma key_dif (hw : WideZ (cone d m)) {f} (h : KeyLight d m a f)
    (v : Screen ρ) : KeyLight d m a (fun z => difZ f z v) where
  global_width := uniform_dif h.global_width v
  along γ hγ h1 h2 h3 h4 h5 := by
    refine arc_of_hasDifZ (f := fun _ => f) (x := γ) (v := fun _ => v)
      (fun t _ => (HolAt.hasDifZ ⟨_, h.global_width.hol (γ t)⟩ v)) ?_
    obtain ⟨w, hw⟩ := hw
    obtain ⟨p, hp⟩ := exists_price v
    filter_upwards [disc_mem_nhdsZ (w-p)] with s hs
    have stay (t) (ht : t ∈ delta) : γ t + s • v ∈ cone d m := by
      apply hw (γ t) ⟨h4 t ht, h5 t ht⟩
      rw [mem_disc, add_sub_cancel_left]
      zprice [hs, hp]
    refine h.along (fun t => γ t + s • v) (hγ.add (.const _)) ?_ ?_ ?_
      (fun t ht => (stay t ht).1) (fun t ht => (stay t ht).2)
    all_goals simpa only [mem_disc, Prod.fst_add, Prod.snd_add,
      add_sub_add_right_eq_sub]

lemma key_slice (hw : WideZ (cone d m)) {f} (h : KeyLight d m a f)
    (v : OpticK.Phase 4) :
    KeyLight d m a (fun z => difZ (fun p => f (z.1, p)) z.2 v) := by
  have e : (fun z : Screen ρ => difZ (fun p => f (z.1, p)) z.2 v) =
      fun z => difZ f z (0, v) := by
    funext z
    have hh : HolAt f z := ⟨_, h.global_width.hol z⟩
    exact (((HasDifZ.const z.1).pair (.id (x := z.2) (v := v))).comp (g := f) hh).difZ
  rw [e]
  exact key_dif hw h _

lemma fluid (hw : WideZ (cone d m)) : (light (β := β) d m a).Fluid where
  one _ := ⟨⟨.const _, fun _ => .const _⟩, fun _ _ _ _ _ _ _ => .const _⟩
  momentum j _ := ⟨⟨(LiftsOn.id.snd.snd.apply j).ofK,
    fun _ _ h _ => (h.snd.snd.apply j).ofK⟩, fun _ h _ _ _ _ _ => (h.snd.snd.apply j).ofK⟩
  mul h k b := by
    have u := (h b).global_width
    have v := (k b).global_width
    exact ⟨⟨u.lifts.mul v.lifts, fun z => (u.hol z).mul (v.hol z)⟩,
      fun g i j l n o p => ((h b).along g i j l n o p).mul ((k b).along g i j l n o p)⟩
  dx h _ b := key_slice hw (h b) _
  dp h _ b := key_slice hw (h b) _
  width := ⟨_, fun _ h b => (h b).global_width⟩

omit [Finite ρ] [ArcTheory] [TransferTheory] [FilterTheory] in
lemma light_of_uniform {f} {w} (h : ∀ b, UniformZ w (f b))
    (hw : w ≤ d.s 130000) (ha : w ≤ a) :
    light (β := β) d m a f := by
  intro b
  refine ⟨⟨(h b).lifts, fun z => ((h b).hol z).mono (disc_anti hw)⟩, ?_⟩
  intro γ hγ i j k _ _
  refine (h b).hol (γ 0) hγ ?_
  intro t ht
  rw [disc_prod, disc_prod]
  exact ⟨disc_anti hw (i _ ht), disc_anti hw (j _ ht), disc_anti ha (k _ ht)⟩

omit [ArcTheory] [TransferTheory] [FilterTheory] in
lemma covers [LucidTheory] {Ω} {w} (hw : d.s 130000 ≤ w) :
    (light (β := β) d m a).Covers Ω w :=
  covers_of fun _ h b =>
    ⟨(h b).global_width.lifts, fun z => ((h b).global_width.hol z).mono (disc_anti hw)⟩

end

/-!
# Extending a quadratic-restricted symbol globally with controlled width
-/

section
open ZoomCalc
open scoped Matrix

namespace Pad

variable [Zoom] {n : ℕ} {p q : Fin n → K} {a b w : ℝ}

def rad (p : Fin n → K) := K.sqrt (p ⬝ᵥ p)

lemma dot_nn (p : Fin n → K) : 0 ≤ p ⬝ᵥ p :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma rad_nn (p : Fin n → K) : 0 ≤ rad p := K.sqrt_nonneg _

lemma sq_rad (p : Fin n → K) : rad p ^2 = p ⬝ᵥ p := K.sq_sqrt (dot_nn _)

lemma highback (h : High a (rad p)) : High a p := by
  have hk (i) : p i^2 ≤ rad p ^2 := by
    rw [sq_rad, sq]
    exact Finset.single_le_sum (f := fun i => p i * p i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ _)
  exact high_pi_iff.mpr fun i => by zprice +sign [hk i, h]

lemma exact_rad (hp : ExactPrice a p) : ExactPrice a (rad p) := by
  refine ⟨?_, fun h => hp.low (highback h)⟩
  zprice [hp, sq_rad p]

lemma exact_disc (hp : ExactPrice a p) (hq : q ∈ disc a p) : ExactPrice a q := by
  zprice [hp, hq]

lemma high_dot (hp : ExactPrice a p) (hq : q ∈ disc b p) (hab : a ≤ b) :
    High (a+b) ((q ⬝ᵥ q) - (p ⬝ᵥ p)) := by
  zprice [hp, hq, hab, dotProduct_sub p q p, sub_dotProduct q p q,
    sub_add_sub_cancel (q ⬝ᵥ q) (p ⬝ᵥ q) (p ⬝ᵥ p)]

lemma high_rad (hp : ExactPrice a p) (hq : q ∈ disc b p) (hab : a ≤ b) :
    High b (rad q - rad p) := by
  have hi : Low a (rad q + rad p) := by
    zprice +sign [rad_nn q, rad_nn p, exact_rad hp]
  have he : (rad q - rad p) * (rad q + rad p) = (q ⬝ᵥ q) - (p ⬝ᵥ p) := by
    rw [← sq_rad, ← sq_rad]; ring
  zprice [hi, he, high_dot hp hq hab]

lemma hol_rad [ElemTheory] (hp : ExactPrice a p) : Hol rad (disc a p) := by
  have h : Low (a+a) (p ⬝ᵥ p) := by zprice [sq_rad p, exact_rad hp]
  exact (hol_sqrt h).comp (Hol.sum fun i _ => (Hol.id.apply i).mul (Hol.id.apply i))
    (fun _ hq => high_dot hp hq le_rfl)

def norm (p : Fin n → K) := (rad p)⁻¹ • p

lemma norm_exact (h : p ≠ 0) : ExactPrice 0 (norm p) := by
  obtain ⟨a, ha⟩ := exists_exact h
  unfold norm; zprice [ha, exact_rad ha]

lemma high_norm (hp : ExactPrice a p) (hq : q ∈ disc b p) (hab : a ≤ b) :
    High (b-a) (norm q - norm p) := by
  have he := exact_disc hp (disc_anti hab hq)
  have e : rad q • (norm q - norm p) = (q - p) - (rad q - rad p) • norm p := by
    unfold norm
    rw [smul_sub, smul_inv_smul₀ (exact_rad he).ne_zero, sub_smul,
      smul_inv_smul₀ (exact_rad hp).ne_zero]
    abel
  zprice [e, hq, exact_rad he, high_rad hp hq hab, norm_exact hp.ne_zero]

lemma hol_norm [ElemTheory] [ArcTheory] (hp : ExactPrice a p) : Hol norm (disc a p) :=
  ((hol_rad hp).inv fun _ h => exact_rad (exact_disc hp h)).smul .id

/-! ## Extension -/

open Plate

abbrev F := K × Full K
abbrev V := Fin 4 → K
def proj (u : F) : F := (u.1, u.2.1, norm u.2.2)

def pad (w : ℝ) (P : F → K) (u : F) : K :=
  let r := rad u.2.2
  K.smoothTransition (mon (-w) * r) * r^2 * P (proj u)

variable {P : F → K} {u : F}

lemma pad_zero (h : High w u.2.2) : pad w P u = 0 := by
  have ht : High 0 (mon (-w) * rad u.2.2) := by
    zprice [h, sq_rad u.2.2]
  simp [pad, K.smoothTransition.zero_of_small ht]

lemma pad_lifts (hl : LiftsOn P familyFull) (w : ℝ) : Lifts (pad w P) := by
  have hq : Lifts (fun u : F => u.2.2) := LiftsOn.id.snd.snd
  refine LiftsOn.glue₂ (.high hq w) (.ne hq (.const 0)) ?_ ?_ ?_
  · intro u _
    exact or_iff_not_imp_left.mpr fun h => (show Low w u.2.2 from h).ne_zero
  · exact (LiftsOn.const 0).congr fun _ h => (pad_zero h.2).symm
  · let U := {u : F | u ∈ Set.univ ∧ u.2.2 ≠ 0}
    have hp := hq.restrict U
    have hr : LiftsOn (fun u => rad u.2.2) U :=
      (LiftsOn.sum fun i _ => (hp.apply i).mul (hp.apply i)).sqrt
    have hi := hr.inv (fun _ hu => let ⟨_, h⟩ := exists_exact hu.2; (exact_rad h).ne_zero)
    have hm : LiftsOn proj U := LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair (hi.smul hp))
    exact ((((LiftsOn.const _).mul hr).smoothTransition).mul (hr.pow 2)).mul
      (hl.comp hm (fun _ hu => norm_exact hu.2))

lemma pad_uniform [ElemTheory] [ArcTheory] (hw : 0 < w)
    (hl : LiftsOn P familyFull) (hh : ∀ u ∈ familyFull, Hol P (disc w u)) :
    UniformZ (2*w) (pad w P) := by
  refine ⟨pad_lifts hl w, fun u => ?_⟩
  let U := disc (2*w) u
  have dp : Set.MapsTo (fun u : F => u.2.2) U (disc (2*w) u.2.2) := fun _ h =>
    (High.snd h).snd
  by_cases h : High w u.2.2
  · exact (Hol.const 0).congr fun x hx => (pad_zero (by zprice [h, hw, dp hx])).symm
  change Low w u.2.2 at h
  obtain ⟨a, ha⟩ := exists_exact h.ne_zero
  have haw := ha.low_iff.mp h
  have hw' : w ≤ 2*w := by linarith
  have hab := haw.trans hw'
  have hm : Hol proj U := Hol.id.fst.pair (Hol.id.snd.fst.pair
    ((hol_norm ha).comp Hol.id.snd.snd (fun _ hx => disc_anti hab (dp hx))))
  have dm : Set.MapsTo proj U (disc w (proj u)) := by
    intro x hx
    have k := high_norm ha (dp hx) hab
    have g := disc_anti hw' hx
    rw [disc_prod, disc_prod]
    exact ⟨High.fst g, (High.snd g).fst, k.mono (by linarith)⟩
  have hr : Hol (fun u : F => rad u.2.2) U :=
    (hol_rad ha).comp Hol.id.snd.snd (fun _ hx => disc_anti hab (dp hx))
  refine (Hol.mul (Hol.mul ?_ (hr.pow _))
    ((hh (proj u) (norm_exact h.ne_zero)).comp hm dm))
  refine (hol_smoothTransition (mon (-w) * rad u.2.2)).comp ((Hol.const _).mul hr) ?_
  intro x hx
  change High 0 (mon (-w) * rad x.2.2 - _)
  rw [← mul_sub]
  zprice [high_rad ha (dp hx) hab, hw]

/-! ## Dilation by liftability -/

def Scales (P : F → K) : Prop :=
  ∀ v c x p, High 0 (c-1) → ExactPrice 0 p → P (v, x, c • p) = c^2 * P (v, x, p)

open Filter
variable [IntegrationTheory]

lemma Scales.global (hs : Scales P) (hl : LiftsOn P familyFull)
    (v x) {c} {p : V} (hc : ExactPrice 0 c) (hc' : 0 ≤ c) (hp : ExactPrice 0 p) :
    P (v, x, c • p) = c^2 * P (v, x, p) := by
  let f (t : K) := P (v, x, t • p) / t^2
  have ht : ∀ t ∈ Set.uIcc 1 c, ExactPrice 0 t := by
    intro t ht
    rcases Set.mem_uIcc.mp ht with ⟨h, g⟩|⟨h, g⟩ <;> zprice +sign [hc, hc', h, g]
  have tp {t : K} (h : ExactPrice 0 t) : ExactPrice 0 (t • p) := by zprice [hp, h]
  have hf : LiftsOn f (Set.uIcc 1 c) :=
    (hl.comp ((LiftsOn.const _).pair ((LiftsOn.const _).pair (.smul .id (.const p))))
      (fun _ h => tp (ht _ h))).div (.pow .id 2) (fun _ h => pow_ne_zero _ (ht _ h).ne_zero)
  have eq : f c = f 1 := by
    refine eq_of_hasDifZ_zero hf fun t h => ?_
    have h0 := ht t (Set.uIoo_subset_uIcc_self h)
    refine (HasDifZ.const (f t)).congr ?_
    filter_upwards [disc_mem_nhdsZ 0] with s h
    have hs' : ExactPrice 0 s := by zprice [h0, h]
    have hst : High 0 (s/t -1) := by
      rw [div_sub_one h0.ne_zero]
      zprice [h0, h]
    have k := hs v _ x _ hst (tp h0)
    rw [smul_smul, div_mul_cancel₀ _ h0.ne_zero] at k
    dsimp [f]
    rw [k]; field_simp [h0.ne_zero, hs'.ne_zero]
  simp only [f, one_smul, one_pow, div_one] at eq
  rw [mul_comm]
  exact (div_eq_iff (pow_ne_zero 2 hc.ne_zero)).mp eq

lemma pad_eq (hs : Scales P) (hl : LiftsOn P familyFull) (hw : 0 < w)
    (hu : u ∈ familyFull) : pad w P u = P u := by
  have hp : ExactPrice 0 u.2.2 := hu
  have hr := exact_rad hp
  have h := hs.global hl u.1 u.2.1 hr (rad_nn _) (norm_exact hp.ne_zero)
  rw [norm, smul_inv_smul₀ hr.ne_zero] at h
  have t : 1 ≤ mon (-w) * rad u.2.2 := by zprice +sign [hw, hr, rad_nn u.2.2]
  simp only [pad, K.smoothTransition.one_of_one_le t, one_mul]
  exact h.symm

end Pad
end

/-!
# Axial periods and reality of quadratic Hamiltonians
-/

open ZoomCalc
open scoped Matrix

open Plate
open Rotate

variable [Zoom]

section
variable (t ζ : K)

def r : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => M ζ i.succ j.succ

lemma ortho : (M ζ)ᵀ * M ζ = 1 := (A 0 ζ).orth

lemma m_time : M ζ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  rw [M, A, Iso.m_az, Iso.azMat_mulVec]
  funext i
  fin_cases i <;> simp

lemma time_pos (x) : X t ζ x 0 = x 0 + t := by
  rw [X, A, Iso.pos_az]
  rfl

lemma m_zero (i : Fin 3) : M ζ i.succ 0 = 0 ∧ M ζ 0 i.succ = 0 := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

lemma block (τ p) : M ζ *ᵥ ktx τ p = ktx τ (r ζ *ᵥ p) := by
  funext i
  cases i using Fin.cases
  · rw [M, A, Iso.m_az, Iso.azMat_mulVec]; rfl
  · simp only [ktx_succ, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_succ, (m_zero _ _).1]
    simp [r]

lemma ortho_sp : (r ζ)ᵀ * r ζ = 1 := by
  ext i j
  have h := congrArg (fun m => m i.succ j.succ) (ortho ζ)
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
  rw [Fin.sum_univ_succ, (m_zero _ _).2] at h
  simpa [Matrix.mul_apply, Matrix.one_apply, r] using h

lemma rot (p) : AxK.rot ζ p = M ζ *ᵥ p := by
  rw [M, A, Iso.m_az, Iso.azMat_mulVec]
  funext i; fin_cases i <;> rfl

lemma rigid_eq (z) : rigid t ζ z = (X t ζ z.1, r ζ *ᵥ z.2) := by
  have h : Pi.single 0 t = (A t ζ).a := by funext i; fin_cases i <;> rfl
  simp only [rigid, Function.comp_apply, Plate.rot, shift, rot, block, ksp_ktx, h]
  rfl

end

omit [Zoom] in
lemma dot_rot {R : Type} [CommRing R] {n : ℕ} {m : Matrix (Fin n) (Fin n) R}
    (ho : mᵀ * m = 1) (p q) :
    (m *ᵥ p) ⬝ᵥ (m *ᵥ q) = p ⬝ᵥ q := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, ho, Matrix.one_mulVec]

lemma exact_rot {n : ℕ} {m : Matrix (Fin n) (Fin n) K}
    (ho : mᵀ * m = 1) {p} (hp : ExactPrice 0 p) :
    ExactPrice 0 (m *ᵥ p) := by
  have e : Pad.rad (m *ᵥ p) = Pad.rad p := by rw [Pad.rad, dot_rot ho]; rfl
  have hn : m *ᵥ p ≠ 0 := by
    intro h
    exact (Pad.exact_rad hp).ne_zero (by rw [← e, h]; simp [Pad.rad])
  obtain ⟨_, h⟩ := exists_exact hn
  rwa [← (Pad.exact_rad h).uniq (show ExactPrice 0 _ from e.symm ▸ Pad.exact_rad hp)]

section
variable (t ζ : K)

lemma rigid_band {z : Pt K} (hz : z ∈ band) : rigid t ζ z ∈ band := by
  rw [rigid_eq]; exact exact_rot (ortho_sp ζ) hz

lemma rigid_len (z : Pt K) : len (rigid t ζ z) = len z := by
  simp [len, rigid_eq, dot_rot (ortho_sp ζ)]

lemma rigid_zoom (a) (z : Pt K) : rigid t ζ (zoom a z) = zoom a (rigid t ζ z) := by
  simp [rigid_eq, zoom, Matrix.mulVec_smul]

end

lemma len_mem {z : Pt K} (hz : z ∈ slit) :
    zoom (len z)⁻¹ z ∈ band :=
  Pad.norm_exact hz

lemma limitTo_like {t ζ : K} {E E' : Fn K} {J J' : FullFn K}
    (hs : ∀ z ∈ band, shell E z ∈ fullBand)
    (he : ∀ z ∈ band, E' (rigid t ζ z) = E z)
    (hj : ∀ u ∈ fullBand, J' (X t ζ u.1, M ζ *ᵥ u.2) = J u) :
    Like t ζ (limitTo E J) (limitTo E' J') := by
  intro z hz
  rw [limitTo, limitTo, rigid_len, ← rigid_zoom]
  congr 1
  rw [← hj _ (hs _ (len_mem hz)), shell, he _ (len_mem hz), rigid_eq]
  simp only [shell, hang, ← ktx.eq_def, block]

/-! ## Geometry of the phase coordinates -/

section
variable [ArcTheory]

lemma jac_eq {ψ : K4 → K4} {x} (h : HolAt ψ x) (v : K4) :
    difZ ψ x v = jac ψ x *ᵥ v := by
  have e : v = ∑ i, v i • (Pi.single i 1 : K4) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  nth_rw 1 [e]
  rw [h.difZ_dir_sum]
  funext j
  simp only [h.difZ_dir_smul, Finset.sum_apply, Matrix.mulVec, dotProduct,
    jac, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma Stage.Ready.deck_jac [Request] [Design] [Forecast]
    {s : Stage} (h : s.Ready) {v v' t ζ} (hj : s.group.Jump v v' t ζ) (x) :
    jac s.ψ (X t ζ x) * M ζ = jac s.ψ x := by
  have hh z : HolAt s.ψ z := ⟨_, h.map.hol _⟩
  apply Matrix.mulVec_injective
  funext d
  rw [← Matrix.mulVec_mulVec, ← jac_eq (hh _), ← jac_eq (hh _)]
  have hx : HasDifZ (X t ζ) x d (M ζ *ᵥ d) := by
    have k := ((HasDifZ.id (x := x) (v := d)).linear (M ζ).mulVecLin).add
      (.const (A t ζ).a)
    rw [add_zero] at k; exact k
  rw [← (hx.comp (hh _)).difZ, funext (h.deck_map hj),
    (((hh x).hasDifZ d).add (.const _)).difZ, add_zero]

end

/-! ## Quadratic symbols -/

def cx (g : RM) : KM := Matrix.of fun i j => g i j
def rx (m : KM) : RM := Matrix.of fun i j => (m i j).re

variable (m : KM) (p : K4)

lemma quad_score : quad m p = Score.form m p := by
  simp only [quad, Matrix.mulVec, dotProduct, Score.form, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma quad_cx (g : RM) :
    quad (cx g) p = (p ⬝ᵥ (g *ᵥ p) : K) := by
  simp [quad, cx, Matrix.mulVec, dotProduct, KC.ofK_sum]

lemma quad_rx :
    (quad m p).re = p ⬝ᵥ (rx m *ᵥ p) := by
  simp [quad, rx, Matrix.mulVec, dotProduct, KC.re_sum]

lemma quad_price {m : KM} {p : K4} {d} (h : Price d m) (hp : Price 0 p) :
    Price d (quad m p) := by
  have hv : Price 0 (fun i => (p i : KC)) := fun i => (hp.apply i).ofK
  simp only [quad]; zprice [hv, h]

lemma quad_zero : quad 0 p = 0 := by simp [quad]

lemma quad_add (n : KM) :
    quad (m+n) p = quad m p + quad n p := by
  simp [quad, Matrix.add_mulVec, dotProduct_add]

lemma quad_sum {I : Type} (s : Finset I) (f : I → KM) :
    quad (∑ i ∈ s, f i) p = ∑ i ∈ s, quad (f i) p := by
  classical
  induction s using Finset.induction_on <;> simp [*, quad_add, quad_zero]

lemma quad_smul (c : K) :
    quad m (c • p) = (c : KC)^2 * quad m p := by
  simp only [quad_score, Score.form, Pi.smul_apply, smul_eq_mul, KC.ofK_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Zoom] in
lemma dot_mat {R : Type} [CommRing R] {n : ℕ} {s : Matrix (Fin n) (Fin n) R}
    (ho : sᵀ * s = 1) (g : Matrix (Fin n) (Fin n) R) (p) :
    (s *ᵥ p) ⬝ᵥ ((s * g * sᵀ) *ᵥ (s *ᵥ p)) = p ⬝ᵥ (g *ᵥ p) := by
  rw [Matrix.mulVec_mulVec, mul_assoc, ho, mul_one,
    ← Matrix.mulVec_mulVec, dot_rot ho]

lemma quad_iso (a : Iso) :
    quad (a.mat m) (a.m *ᵥ p) = quad m p := by
  have e : (fun i => ((a.m *ᵥ p) i : KC)) = a.mc *ᵥ (fun i => (p i : KC)) := by
    funext i
    simp [Matrix.mulVec, dotProduct, KC.ofK_sum]
  unfold quad
  rw [e]
  exact dot_mat a.orth_mc _ _

lemma quad_map (φ : Map) (c : K) :
    quad (φ.mat m) (c • φ.iso.m.mulVec p) = (c : KC)^2 * φ.scalar (quad m p) := by
  rw [quad_smul, Map.mat_apply, quad_iso]
  simp [quad_score, Score.form]

lemma map_cx (φ : Map) (g : RM) :
    φ.mat (cx g) = cx (φ.iso.m * g * φ.iso.mᵀ) := by
  ext i j : 1
  simp [Map.mat_apply, Iso.mat, cx, Matrix.mul_apply, KC.ofK_sum]

lemma rx_iso (a : Iso) :
    rx (a.mat m) = a.m * rx m * a.mᵀ := by
  ext i j
  simp [Iso.mat, rx, Matrix.mul_apply, KC.re_sum]

lemma cx_inv (g : RM) (h : g.det ≠ 0) : (cx g)⁻¹ = cx (g⁻¹) := by
  apply Matrix.inv_eq_left_inv
  let φ := (algebraMap K KC).mapMatrix (m := Fin 4)
  change φ (g⁻¹) * φ g = _
  rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), map_one]

lemma score_Q (g : K4 → RM) (h : ∀ x, (g x).det ≠ 0) :
    Score.Q (cx ∘ g) = fun z => (quadForm (g z.1) z.2 : KC) := by
  funext z
  rw [Score.Q, Function.comp_apply, cx_inv _ (h _), ← quad_score, quad_cx]
  rfl

lemma inv_rot (a : Iso) (g : RM) : (a.m * g * a.mᵀ)⁻¹ = a.m * g⁻¹ * a.mᵀ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv a.orth, Matrix.inv_eq_left_inv a.orth', mul_assoc]

lemma q_rot (a : Iso) (g : RM) :
    quadForm (a.m * g * a.mᵀ) (a.m *ᵥ p) = quadForm g p := by
  rw [quadForm, inv_rot, dot_mat a.orth]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Prism
