module

public import Mathlib.Algebra.Order.Ring.Prod
public import OAI.MathematicalPhysics.NewtonianGravity.One.Many.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Trop.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Tracking by increasing budgets

We need trajectory estimates and an NC algorithm on the same trajectories,
including the analytic bounds ensuring convergence of the parallel solver
(Paper I §K). We organize the proof around a pair of **growing error
budgets**, one for positions and one for data. For step `j` in coordinates
giving the error relative to some nominal path, we bound the displacement in
each component on a patch (of radius eight times the budget), showing the
increment from budget `j` to budget `j+1` covers this cost.

Thus the budgets cover tracking errors, not only along the trajectory but on
blocks with perturbed starting points as well. And the simultaneous iteration
which takes a trial vector of block boundary errors within the patches, and
returns the cumulative sum of the computed displacements for blocks starting
with those errors, maps to within budget, with analytic estimates. So in
budget units this is a small map readily handled by Newton.

To afford the effects on position of accumulated data errors, we let the
position budget grow linearly, but keep the data budget nearly constant.
This corresponds to the changing-scale trajectory norms of §K; we'll use
such scaling all the way even when exterior margins deteriorate.

All bounds on parameter families are analytic sup bounds on unit balls,
expressed by `A` and `Box`.

After developing this principle (`Tracks`), we prove `Estimates`:

1. Track the isolated trajectory using the free line (`Family.tracks`).
   Hence clearance, and summable steps for its data component; then
   `Family.limit`: convergence with analytic tail estimate. Subtract
   the straight prediction using this limit, so that position errors
   grow only logarithmically (`Family.position`).
2. If in addition we have exterior clearance for straight prediction,
   zoom into the parameters by a factor B/n so it remains effective
   (`Tube.lift`).
3. Track the full flight relative to the isolated one, with new budgets
   to cover just the exterior perturbation and propagation of the error
   (`Tube.response` ensuring the latter is affordable). We check the
   exterior clearance on the new patches using `Family.position`. Then
   the exterior perturbation per step is controlled simply by constant
   times 1/B², sufficient since here B ≥ n^(3/4).
4. The new tracking bound gives the required estimates (`Setup.bounds`).

Also, for later NC use, both trackings enjoy strong clearance even over
the patches (`Family.safe`, `Family.point`, `Tube.point`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Many

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {U R D : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup D] [NormedSpace ℝ D]

abbrev A (f : U → D) (b : ℝ) := ABound 1 f 0 b

structure Box (f : U → R × D) (b : ℝ × ℝ) : Prop where
  fst : A (fun x => (f x).1) b.1
  snd : A (fun x => (f x).2) b.2

namespace Box

variable {f g : U → R × D} {a b : ℝ × ℝ}

theorem zero : Box (fun _ : U => (0 : R × D)) 0 := ⟨.zero, .zero⟩

theorem add (hf : Box f a) (hg : Box g b) :
    Box (fun x => f x + g x) (a + b) :=
  ⟨hf.fst.add hg.fst, hf.snd.add hg.snd⟩

theorem mono (hf : Box f a) (h : a ≤ b) : Box f b :=
  ⟨hf.fst.mono h.1, hf.snd.mono h.2⟩

theorem nonneg (hf : Box f a) : 0 ≤ a :=
  ⟨hf.fst.nonneg one_pos, hf.snd.nonneg one_pos⟩

end Box

def Positive (a : ℝ × ℝ) : Prop := 0 < a.1 ∧ 0 < a.2

lemma Positive.nonneg {a : ℝ × ℝ} (h : Positive a) : 0 ≤ a :=
  ⟨h.1.le, h.2.le⟩

/-- One-step tracking criterion. -/
structure Tracks (F : R × D → R × D) (n : ℕ) (b : ℕ → ℝ × ℝ)
    (y : ℕ → U → R × D) : Prop where
  pos (j : ℕ) (h : j ≤ n) : Positive (b j)
  step (j : ℕ) (h : j < n) {w} (hw : Box w (8 * b j)) :
    Box (fun x => F (y j x + w x) - y (j + 1) x - w x) (b (j + 1) - b j)

namespace Tracks

variable {F : R × D → R × D} {n : ℕ} {b : ℕ → ℝ × ℝ}
  {y : ℕ → U → R × D}

lemma block (h : Tracks F n b y) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ n)
    {w} (hw : Box w (8 * b i)) :
    Box (fun x => F^[j - i] (y i x + w x) - y j x - w x) (b j - b i) := by
  induction j, hi using Nat.le_induction with
  | base =>
    simpa only [Nat.sub_self, Function.iterate_zero_apply, add_sub_cancel_left, sub_self]
      using (Box.zero (R := R) (D := D) (U := U))
  | succ j hji ih =>
    specialize ih (Nat.le_of_succ_le hj)
    have hw' : Box (fun x => F^[j - i] (y i x + w x) - y j x) (8 * b j) := by
      have hb := ih.add hw
      simp only [sub_add_cancel] at hb
      apply hb.mono
      calc
        _ ≤ 8 * (b j - b i) + 8 * b i := add_le_add_left
          (le_mul_of_one_le_left ih.nonneg (by norm_num)) _
        _ = _ := by rw [← mul_add, sub_add_cancel]
    have hc := (h.step _ hj hw').add ih
    simpa only [Nat.succ_sub hji, Function.iterate_succ_apply', add_sub_cancel,
      sub_add_sub_cancel] using hc

lemma path (h : Tracks F n b y) {j : ℕ} (hj : j ≤ n) :
    Box (fun x => F^[j] (y 0 x) - y j x) (b j) := by
  have h₀ := (h.pos 0 (Nat.zero_le _)).nonneg
  have := h.block (Nat.zero_le _) hj (Box.zero.mono (mul_nonneg (by norm_num) h₀))
  simpa only [Nat.sub_zero, add_zero, sub_zero] using this.mono (sub_le_self _ h₀)

end Tracks

/-! ## Flight budgets -/

section

/-- Budgets. Data growth afforded partly by departure (`j / (s+j)`) and
partly by finite flight horizon (`j * γ`; `γ=0` for isolated flight). -/
def budget (s ρ γ : ℝ) (j : ℕ) : ℝ × ℝ :=
  (128 * ρ * (s + j), ρ * (1 + j / (s + j) + j * γ))

variable {s ρ γ : ℝ}

lemma budget_pos (hs : 0 < s) (hρ : 0 < ρ) (hγ : 0 ≤ γ) (j : ℕ) :
    Positive (budget s ρ γ j) := by
  unfold Positive budget; constructor <;> dsimp only <;> positivity

lemma budget_ge (hs : 1 ≤ s) (hρ : 0 < ρ) (hγ : 0 ≤ γ) (j : ℕ) :
    (ρ, ρ) ≤ budget s ρ γ j := by
  unfold budget
  rw [Prod.mk_le_mk]
  constructor <;> est [hs, hρ, hγ]

lemma budget_snd (hs : 0 < s) (hρ : 0 < ρ) {j : ℕ} (hj : j * γ ≤ 1) :
    (budget s ρ γ j).2 ≤ 3 * ρ := by
  dsimp only [budget]
  est [hs, hρ, hj]

private lemma budget_diff (hs : 0 < s) (j : ℕ) :
    budget s ρ γ (j + 1) - budget s ρ γ j =
      (128 * ρ, ρ * (s / (s + j) / (s + j + 1) + γ)) := by
  ext <;> simp only [budget, Prod.fst_sub, Prod.snd_sub, Nat.cast_add, Nat.cast_one,
    ← add_assoc]
  · vector
  · have hj : 0 < s + j := by positivity
    vector [hj, add_pos hj one_pos]

/-- Allowed step error relative to shear. -/
def allowed (s ρ γ : ℝ) (j : ℕ) : ℝ :=
  ρ * s / (s + j) / (s + j + 1) + ρ * γ

private lemma allowed_le (hs : 1 ≤ s) (hρ : 0 < ρ) (hγ : γ ≤ 1) (j : ℕ) :
    allowed s ρ γ j ≤ 4 * ρ := by
  unfold allowed
  est [hs, hρ, hγ]

variable {d : ℕ} {ι : Type} {M : Model R D d ι}

/-- Reduce tracking to errors relative to free shear. -/
lemma Tracks.of_free {F : R × D → R × D} {n : ℕ} {y : ℕ → U → R × D}
    (hW : ‖M.W‖ ≤ 1)
    (hs : 1 ≤ s) (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hn : n * γ ≤ 1)
    (he : ∀ j < n, ∀ w, Box w (8 * budget s ρ γ j) →
      A (fun x => F (y j x + w x) - y (j + 1) x - M.free (w x))
        (allowed s ρ γ j)) :
    Tracks F n (budget s ρ γ) y := by
  have hs' := zero_lt_one.trans_le hs
  refine ⟨fun j _ => budget_pos hs' hρ hγ j, fun j hj w hw => ?_⟩
  specialize he j hj w hw
  rw [budget_diff hs', mul_add, ← mul_div_assoc, ← mul_div_assoc]
  refine ⟨?_, he.snd⟩
  have hab := he.fst.add (hw.snd.clm M.W)
  simp only [Prod.fst_sub, Model.free, ← sub_sub, sub_add_cancel] at hab
  apply hab.mono
  change allowed s ρ γ j + ‖M.W‖ * (8 * (budget s ρ γ j).2) ≤ 128 * ρ
  have hjγ : j * γ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hγ).trans hn
  est [allowed_le hs hρ hγ₁ j, budget_snd hs' hρ hjγ, hW, hρ]

end

/-! ## Analytic bounds on the unit ball -/

section

variable {f g : U → D} {a b : ℝ}

lemma fit (h : A f a) (he : ∀ x, g x = f x) (hle : a ≤ b) : A g b :=
  (h.mono hle).congr (fun x _ => he x)

lemma post {L : D →L[ℝ] R} (hl : ‖L‖ ≤ b) (h : A f a) :
    A (fun x => L (f x)) (b * a) :=
  (h.clm L).mono (mul_le_mul_of_nonneg_right hl (h.nonneg one_pos))

lemma mulA {r : ℝ} (hr : 0 ≤ r) (h : A f a) : A (fun x => r • f x) (r * a) :=
  ((ABound.const r).smul h).mono (by rw [Real.norm_of_nonneg hr])

lemma unitA : A (fun x : U => x) 1 :=
  ABound.id.mono (by rw [norm_zero, zero_add])

@[elab_without_expected_type]
lemma pull {g : D → R} (hg : A g b) (hf : A f 1) (h₀ : f 0 = 0) :
    A (fun x => g (f x)) b :=
  ABound.comp (by simpa only [h₀]) (by simpa only [h₀, sub_zero]) one_pos

variable {u : U} {r : ℝ}

lemma unit_iff (hr : 0 < r) :
    ABound r f u a ↔ A (fun x => f (u + r • x)) a := by
  constructor
  · intro h
    refine ABound.comp (by simpa only [smul_zero, add_zero]) ?_ hr
    exact fit (mulA hr.le unitA) (fun _ => by vector) (by rw [mul_one])
  · intro h
    let g x := r⁻¹ • (x - u)
    have hu : g u = 0 := by simp only [g, sub_self, smul_zero]
    have hg : ABound r (fun x => f (u + r • g x)) u a := by
      refine ABound.comp (f := g) (by rw [hu]; exact h) ?_ one_pos
      simp only [hu, sub_zero]
      exact ((ABound.const _).smul .sub_center).mono (by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne'])
    apply hg.congr
    intro x _
    change f x = f (u + r • g x)
    simp only [g, smul_inv_smul₀ hr.ne', add_sub_cancel]

end

/-- Pointwise form of `Box`. -/
def Within (w : R × D) (b : ℝ × ℝ) : Prop := ‖w.1‖ ≤ b.1 ∧ ‖w.2‖ ≤ b.2

section
variable {w : U → R × D} {b : ℝ × ℝ}

lemma Within.box {w : R × D} (h : Within w b) : Box (fun _ : U => w) b :=
  ⟨(ABound.const _).mono h.1, (ABound.const _).mono h.2⟩

lemma Box.within (h : Box w b) : Within (w 0) b :=
  ⟨h.fst.norm_le one_pos, h.snd.norm_le one_pos⟩

lemma Box.eight (h : Box w b) : Box w (8 * b) :=
  h.mono (le_mul_of_one_le_left h.nonneg (by norm_num))

end

/-! ## Setup and isolated tracking -/

variable {d : ℕ} {ι : Type} {M : Model R D d ι}
  {K : Set D} {k Q c : ℝ} {p : R × D} {z : U → R × D}

/-- We use a generous auxiliary constant `Q` in our budgets. The cutoff
`c` for launches is assumed extremely large compared to `Q`. -/
structure Setup (M : Model R D d ι) (K : Set D) (k Q c : ℝ) : Prop
    extends StepBounds M K k where
  large : 64 * k ≤ Q
  cutoff : Q ^ (128 : ℕ) ≤ c

lemma Setup.nums (h : Setup M K k Q c) : 2 ≤ k ∧ 64 * k ≤ Q ∧ Q ^ (128 : ℕ) ≤ c :=
  ⟨h.two_le, h.large, h.cutoff⟩

structure Family (M : Model R D d ι) (K : Set D) (k Q c : ℝ)
    (p : R × D) (z : U → R × D) : Prop where
  H : Setup M K k Q c
  launch : Launch M K k c p
  data : A (fun x => (z x).2 - p.2) (1 / c)
  active : A (fun x => M.active (z x).1 - M.active p.1) (M.s p / c)

local notation "s" => M.s p

lemma Family.const (H : Setup M K k Q c) (hp : Launch M K k c p) :
    Family M K k Q c p (fun _ : U => p) := by
  refine ⟨H, hp, ?_, ?_⟩ <;> rw [sub_self] <;> exact ABound.zero.mono (by trop [H.nums, hp.far])

lemma Family.lift (H : Setup M K k Q c) {r : ℝ} {u : U} (hp : Launch M K k c (z u))
    (h : Variation M c r u z) :
    Family M K k Q c (z u) (fun x => z (u + r • x)) :=
  ⟨H, hp, (unit_iff h.pos).mp h.data, (unit_iff h.pos).mp h.active⟩

lemma Family.pull {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : Family M K k Q c p z) {f : X → U} (hf : A f 1) (h₀ : f 0 = 0) :
    Family M K k Q c p (fun x => z (f x)) :=
  ⟨h.H, h.launch, Many.pull h.data hf h₀, Many.pull h.active hf h₀⟩

/-- Nominal path for isolated tracking. -/
def Model.line (M : Model R D d ι) (j : ℕ) (z : R × D) : R × D :=
  (z.1 + (j : ℝ) • M.W z.2, z.2)

lemma Model.line_zero : M.line 0 p = p := by
  simp only [Model.line, Nat.cast_zero, zero_smul, add_zero, Prod.mk.eta]

lemma Model.free_add (x y : R × D) : M.free (x + y) = M.free x + M.free y := by
  unfold Model.free; vector

lemma Model.line_succ (j : ℕ) : M.line (j + 1) p = M.free (M.line j p) := by
  unfold Model.line Model.free
  rw [Nat.cast_add, Nat.cast_one]
  vector

/-- Active margin, with room to spare. -/
structure Safe (M : Model R D d ι) (k : ℝ) (p : R × D) (j : ℕ)
    (y : U → R × D) : Prop where
  data : A (fun x => (y x).2 - p.2) (1 / (2 * k))
  active : A (fun x => M.active (y x).1 - M.active (M.line j p).1)
    (‖M.active (M.line j p).1‖ / k)

lemma Safe.one {y : U → R × D} {j : ℕ} (hy : Safe M k p j y) (hk : 2 ≤ k) :
    A (fun x => (y x).2 - p.2) (1 / k) :=
  hy.data.mono (by trop [hk])

lemma half_gap {f : U → D} {b : D} (h : A (fun x => f x - b) (‖b‖ / k)) (hk : 2 ≤ k) :
    ‖b‖ / 2 ≤ ‖f 0‖ := by
  est [hk, h.norm_le one_pos]

local notation "ρ₁" => Q ^ (4 : ℕ) / s
local notation "β₁" => budget s (ρ₁) 0

namespace Family

variable (h : Family M K k Q c p z)
  {y : U → R × D} {j : ℕ}
include h

lemma nums : 2 ≤ k ∧ 64 * k ≤ Q ∧ Q ^ (128 : ℕ) ≤ c ∧ c ≤ s :=
  ⟨h.H.two_le, h.H.large, h.H.cutoff, h.launch.far⟩

lemma one_le : 1 ≤ s := by trop [h.nums]

lemma pos : 0 < (ρ₁) := by trop [h.nums]

lemma clear (j : ℕ) : (s + j) / k ≤ ‖M.active (M.line j p).1‖ :=
  h.launch.clear j

lemma far (j : ℕ) : k ≤ ‖M.active (M.line j p).1‖ := by
  trop [h.nums, h.clear j, Nat.cast_nonneg (α := ℝ) j]

lemma point (hy : Safe M k p j y) :
    ‖(y 0).2 - p.2‖ ≤ 1 / (2 * k) ∧ (s + j) / (2 * k) ≤ ‖M.active (y 0).1‖ := by
  refine ⟨hy.data.norm_le one_pos, le_trans ?_ (half_gap hy.active h.H.two_le)⟩
  trop [h.H.two_le, h.clear j, norm_nonneg (M.active (M.line j p).1)]

/-- We test safety on boxes larger still than the tracking patches; these
will accommodate the perturbations used in comparing full to isolated. -/
lemma safe_of_box
    (hy : Box (fun x => y x - M.line j (z x))
      ((s + j) / Q ^ (5 : ℕ), 1 / Q ^ (5 : ℕ))) : Safe M k p j y := by
  constructor
  · refine fit (h.data.add hy.snd) (fun x => ?_) ?_
    · unfold Model.line; vector
    · dsimp only; trop [h.nums]
  · have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hf := (mulA hj (post h.H.W h.data)).add hy.fst
    refine fit (h.active.add (post h.H.active hf)) (fun x => ?_) ?_
    · unfold Model.line; vector
    · dsimp only; trop [h.nums, h.clear j, hj]

lemma snd (j : ℕ) : (β₁ j).2 ≤ 3 * ρ₁ :=
  budget_snd (zero_lt_one.trans_le h.one_le) h.pos (by rw [mul_zero]; exact zero_le_one)

lemma safe (hy : Box (fun x => y x - M.line j (z x)) (8 * β₁ j)) : Safe M k p j y := by
  refine h.safe_of_box (hy.mono ⟨?_, ?_⟩)
  · change 8 * (128 * ρ₁ * (s + j)) ≤ (s + j) / _
    trop [h.nums, Nat.cast_nonneg (α := ℝ) j]
  · change 8 * (β₁ j).2 ≤ 1 / _
    trop [h.nums, h.snd j]

variable [FiniteDimensional ℝ U]

lemma move (hy : Safe M k p j y) :
    A (fun x => M.iso (y x) - M.free (y x))
      (Q ^ (4 : ℕ) / (s + j) / (s + j + 1)) := by
  refine (h.H.iso h.launch.data _ (h.far j) y (hy.one h.H.two_le) hy.active).mono ?_
  trop [h.nums, h.clear j, Nat.cast_nonneg (α := ℝ) j]

lemma tracks (n : ℕ) :
    Tracks M.iso n (β₁) (fun j x => M.line j (z x)) := by
  refine Tracks.of_free h.H.W h.one_le h.pos le_rfl zero_le_one (by simp) ?_
  intro j _ w hw
  rw [allowed, mul_zero, add_zero, div_mul_cancel₀ _ (by trop [h.nums])]
  have hy : Safe M k p j (fun x => M.line j (z x) + w x) :=
    h.safe (by simpa only [add_sub_cancel_left])
  refine (h.move hy).congr (fun x _ => ?_)
  simp only [Model.line_succ, Model.free_add, ← sub_sub]

lemma path (j : ℕ) : Box (fun x => M.iso^[j] (z x) - M.line j (z x)) (β₁ j) := by
  simpa only [Model.line_zero] using (h.tracks j).path le_rfl

lemma move_path (j : ℕ) :
    A (fun x => M.iso^[j + 1] (z x) - M.free (M.iso^[j] (z x)))
      (Q ^ (4 : ℕ) / (s + j) / (s + j + 1)) := by
  simp only [Function.iterate_succ_apply']
  exact h.move (h.safe (h.path j).eight)

end Family

/-! ## Isolated asymptotes -/

open Filter Metric
open scoped Topology

private lemma tail [CompleteSpace D] (f : ℕ → U → D) (d : ℕ → ℝ)
    (h : ∀ j, A (fun x => f (j + 1) x - f j x) (d j - d (j + 1)))
    (hd : Tendsto d atTop (𝓝 0)) (j : ℕ) :
    let L x := limUnder atTop fun i => f i x
    A (fun x => L x - f j x) (d j) ∧ Tendsto (fun i => f i 0) atTop (𝓝 (L 0)) := by
  intro L
  let e i := d (i + j)
  let g i := f (i + j)
  have he : Tendsto e atTop (𝓝 0) := (tendsto_add_atTop_iff_nat _).mpr hd
  have hg (i : ℕ) : A (fun x => g (i + 1) x - g i x) (e i - e (i + 1)) := by
    dsimp only [e, g]
    rw [Nat.add_right_comm i 1 j]
    apply h
  have hs : HasSum (fun i => e i - e (i + 1)) (d j) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => (hg i).nonneg one_pos) _).mpr
    simpa only [Finset.sum_range_sub', show e 0 = d j from congrArg d (zero_add j), sub_zero]
      using he.const_sub (e 0)
  let S x := ∑' i, (g (i + 1) x - g i x)
  have ht (x) (hx : x ∈ ball 0 1) : Tendsto (fun i => f i x) atTop (𝓝 (S x + f j x)) := by
    have hsum : Summable (fun i => g (i + 1) x - g i x) :=
      hs.summable.of_norm_bounded (fun i => (hg i).bound x hx)
    have ht : Tendsto (fun n => g n x - g 0 x) atTop (𝓝 (S x)) := by
      simpa only [Finset.sum_range_sub (fun i => g i x)] using hsum.hasSum.tendsto_sum_nat
    apply (tendsto_add_atTop_iff_nat j).mp
    simpa only [g, zero_add, sub_add_cancel] using ht.add_const (g 0 x)
  constructor
  · apply (ABound.tsum hs hg).congr
    exact fun x hx => sub_eq_iff_eq_add.mpr (ht x hx).limUnder_eq
  · specialize ht 0 (mem_ball_self one_pos)
    simpa only [L, ht.limUnder_eq] using ht

namespace Family

variable [FiniteDimensional ℝ U] [CompleteSpace D]
  (h : Family M K k Q c p z)
include h

lemma limit (j : ℕ) :
    A (fun x => M.limit (z x) - (M.iso^[j] (z x)).2) (Q ^ (4 : ℕ) / (s + j)) ∧
    Tendsto (fun i => (M.iso^[i] (z 0)).2) atTop (𝓝 (M.limit (z 0))) := by
  refine tail (fun j x => (M.iso^[j] (z x)).2) (fun j => Q ^ (4 : ℕ) / (s + j)) ?_ ?_ j
  · intro i
    refine (h.move_path i).snd.mono ?_
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    have hi : 0 < s + i := by est [h.one_le]
    exact le_of_eq (by vector [hi, add_pos hi one_pos])
  · exact (tendsto_atTop_add_const_left _ s tendsto_natCast_atTop_atTop).const_div_atTop _

lemma limit_small : A (fun x => M.limit (z x) - p.2) (1 / Q ^ (6 : ℕ)) := by
  have h₀ := (h.limit 0).1.add h.data
  simp only [Function.iterate_zero_apply, sub_add_sub_cancel, Nat.cast_zero, add_zero] at h₀
  exact h₀.mono (by trop [h.nums])

lemma limit_bound : A (fun x => M.limit (z x)) c := by
  have hb := h.limit_small.add ((ABound.const _).mono (h.H.bound _ h.launch.data))
  simp only [sub_add_cancel] at hb
  exact hb.mono (by trop [h.nums])

/-- The position error grows only logarithmically when compared to the
asymptotic rather than initial velocity prediction. -/
lemma position (j : ℕ) :
    A (fun x => (M.iso^[j] (z x)).1 - M.straight j (z x))
      (Q ^ (5 : ℕ) * Real.log (j + 1)) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, Model.straight, Nat.cast_zero, zero_smul, add_zero,
      sub_self, zero_add, Real.log_one, mul_zero]
    exact ABound.zero
  | succ j ih =>
    refine fit (ih.add ((h.move_path j).fst.sub (post h.H.W (h.limit j).1))) (fun x => ?_) ?_
    · unfold Model.free Model.straight
      rw [Nat.cast_add, Nat.cast_one]
      vector
    rw [Nat.cast_add, Nat.cast_one, ← le_sub_iff_add_le', ← mul_sub]
    have hj : 0 < (j : ℝ) + 1 := by positivity
    have hl : 1 / ((j : ℝ) + 1 + 1) ≤ Real.log (j + 1 + 1) - Real.log (j + 1) := by
      rw [← Real.log_div (add_pos hj one_pos).ne' hj.ne']
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
      est [hj]
    trop [h.nums, Nat.cast_nonneg (α := ℝ) j, hl]

end Family

/-! ## Tube for full flight

We take parameters already scaled down by `B / n`, and use the corresponding
movement bound for straight prediction.
-/

variable {n : ℕ} {B : ℝ}

structure Tube (M : Model R D d ι) (K : Set D) (k Q c : ℝ) (n : ℕ) (B : ℝ)
    (p : R × D) (z : U → R × D) : Prop where
  F : Family M K k Q c p z
  flight : Flight M K k c n B p
  gap (j : ℕ) (hj : j ≤ n) (i : ι) :
    A (fun x => M.gap i (M.straight j (z x)) - M.gap i (M.straight j p)) (B / Q ^ (2 : ℕ))

lemma Tube.const (H : Setup M K k Q c) (hp : Flight M K k c n B p) :
    Tube M K k Q c n B p (fun _ : U => p) := by
  refine ⟨.const H hp.toLaunch, hp, fun _ _ _ => ?_⟩
  rw [sub_self]
  exact ABound.zero.mono (by trop [H.nums, hp.pos])

lemma Flight.nums (h : Flight M K k c n B p) :
    c ≤ s ∧ s ≤ n ∧ 0 < B ∧ B ≤ n ∧ (n : ℝ) ^ (3 : ℕ) ≤ B ^ (4 : ℕ) :=
  ⟨h.far, h.long, h.pos, h.le, h.large⟩

lemma Tube.lift [FiniteDimensional ℝ U] [CompleteSpace D] (H : Setup M K k Q c)
    {r : ℝ} {u : U} (hp : Flight M K k c n B (z u)) (hz : Variation M c r u z)
    (hg : ∀ i, ABound r (fun x => M.gap i (z x).1 - M.gap i (z u).1) u ((n : ℝ) / c)) :
    Tube M K k Q c n B (z u) (fun x => z (u + (r * (B / n)) • x)) := by
  have hr : 0 < r * (B / n) := by trop [hz.pos, hp.pos, hp.le]
  have hr' : r * (B / n) ≤ r := by trop [hz.pos, hp.pos, hp.le]
  have hz' : Variation M c (r * (B / n)) u z :=
    ⟨hr, hz.data.shrink hr', hz.active.shrink hr'⟩
  refine ⟨.lift H hp.toLaunch hz', hp, fun j hj i => ?_⟩
  have hl := (Family.lift H hp.toLaunch hz).limit_small
  -- Large-scale estimate relative to a fixed offset.
  let a := M.gap i ((z u).1 + (j : ℝ) • M.W (z u).2)
  have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj₁ : (j : ℝ) ≤ n := Nat.cast_le.mpr hj
  have h : ABound r (fun x => M.gap i (M.straight j (z x)) - a) u (n / Q ^ (4 : ℕ)) := by
    rw [unit_iff hz.pos]
    have h₁ := (unit_iff hz.pos).mp (hg i)
    refine fit (h₁.add (post (H.gap i) (mulA hj₀ (post H.W hl)))) (fun x => ?_) ?_
    · unfold Model.straight a
      vector
    · trop [H.nums, hj₀, hj₁]
  refine fit ((unit_iff hr).mp (h.variation hr')) (fun x => ?_) ?_
  · vector
  · trop [H.nums, hp.pos, hp.le, hz.pos]

lemma Tube.pull {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : Tube M K k Q c n B p z) {f : X → U} (hf : A f 1) (h₀ : f 0 = 0) :
    Tube M K k Q c n B p (fun x => z (f x)) :=
  ⟨h.F.pull hf h₀, h.flight, fun j hj i => Many.pull (h.gap j hj i) hf h₀⟩

/-! ## Full tracking -/

local notation "ρ" => Q ^ (4 : ℕ) * (n / B ^ (2 : ℕ))
local notation "β" => budget s ρ (1 / n)
local notation "τ" => Q ^ (10 : ℕ) * ρ

namespace Tube

variable (h : Tube M K k Q c n B p z) {j : ℕ} {y : U → R × D}
include h

lemma nums :
    2 ≤ k ∧ 64 * k ≤ Q ∧ Q ^ (128 : ℕ) ≤ c ∧ c ≤ s ∧ s ≤ n ∧
    0 < B ∧ B ≤ n ∧ (n : ℝ) ^ (3 : ℕ) ≤ B ^ (4 : ℕ) :=
  ⟨h.F.H.two_le, h.F.H.large, h.F.H.cutoff, h.flight.nums⟩

lemma nums' (hj : j ≤ n) :
    (2 ≤ k ∧ 64 * k ≤ Q ∧ Q ^ (128 : ℕ) ≤ c ∧ c ≤ s ∧ s ≤ n ∧
      0 < B ∧ B ≤ n ∧ (n : ℝ) ^ (3 : ℕ) ≤ B ^ (4 : ℕ)) ∧
    0 ≤ (j : ℝ) ∧ (j : ℝ) ≤ n :=
  ⟨h.nums, Nat.cast_nonneg _, Nat.cast_le.mpr hj⟩

lemma pos : 0 < ρ := by trop [h.nums]

lemma time : 0 < τ ∧ τ < 1 := by trop [h.nums]

lemma snd (hj : j ≤ n) : (β j).2 ≤ 3 * ρ :=
  budget_snd (zero_lt_one.trans_le h.F.one_le) h.pos (by trop [h.nums' hj])

variable [FiniteDimensional ℝ U]

/-- Active safety even on amplifying perturbations by 1/τ. -/
lemma amplify (hj : j ≤ n) {w} (hw : Box w (8 * β j))
    {f : U → ℝ} (hf : A f (1 / τ))
    (he : ∀ x, y x - M.iso^[j] (z x) = f x • w x) : Safe M k p j y := by
  have hi := h.F.path j
  refine h.F.safe_of_box ⟨?_, ?_⟩
  · refine fit ((hf.smul hw.fst).add hi.fst) (fun x => ?_) ?_
    · vector [he x]
    · change _ * (8 * (128 * ρ * (s + j))) + 128 * ρ₁ * (s + j) ≤ (s + j) / _
      trop [h.nums' hj]
  · refine fit ((hf.smul hw.snd).add hi.snd) (fun x => ?_) ?_
    · vector [he x]
    · change _ * (8 * (β j).2) + (β₁ j).2 ≤ 1 / _
      trop [h.nums' hj, h.snd hj, h.F.snd j]

lemma safe (hj : j ≤ n) (hy : Box (fun x => y x - M.iso^[j] (z x)) (8 * β j)) :
    Safe M k p j y :=
  h.amplify hj hy ((ABound.const 1).mono (by rw [norm_one]; trop [h.time]))
    (fun _ => (one_smul _ _).symm)

/-- Isolated response to full-sized perturbations, via an auxiliary
scalar parameter and Schwarz. This gains a factor τ — we need the
full-flight data budget even when much smaller than 1/s. -/
lemma response (hj : j ≤ n) {w : U → R × D} (hw : Box w (8 * β j)) :
    A (fun x => M.iso (M.iso^[j] (z x) + w x) - M.iso^[j + 1] (z x) - M.free (w x))
      (ρ * s / (s + j) / (s + j + 1)) := by
  let y (x : ℝ × U) := M.iso^[j] (z x.2) + ((1 / τ) * x.1) • w x.2
  have hp := h.pull (unitA (U := ℝ × U)).snd rfl
  have hy : Safe M k p j y := by
    have hw' : Box (fun x : ℝ × U => w x.2) (8 * β j) :=
      ⟨Many.pull hw.fst unitA.snd rfl, Many.pull hw.snd unitA.snd rfl⟩
    have hf : A (fun x : ℝ × U => (1 / τ) * x.1) (1 / τ) :=
      (mulA (by trop [h.time]) unitA.fst).mono (by rw [mul_one])
    exact hp.amplify hj hw' hf (fun _ => add_sub_cancel_left _ _)
  have hd : dist τ 0 = τ := by rw [dist_zero_right, Real.norm_of_nonneg h.time.1.le]
  have hs := ABound.slice_sub («s» := (0 : ℝ)) (x := (0 : U)) (hp.F.move hy)
    (show τ ∈ ball 0 1 from hd.trans_lt h.time.2)
  simp only [hd, y, one_div_mul_cancel h.time.1.ne', one_smul, mul_zero, zero_smul, add_zero,
    Model.free_add] at hs
  refine fit hs (fun x => ?_) ?_
  · rw [Function.iterate_succ_apply']
    abel
  · trop [h.nums' hj]

omit h in
private lemma log_bounds {j n : ℝ} (hj : 0 ≤ j) (hjn : j ≤ n) (hn : 2 ≤ n) :
    Real.log (j + 1) ≤ 2 * Real.log n ∧
    0 ≤ Real.log n ∧ (Real.log n) ^ 2 ≤ 4 * n := by
  have hn' : 0 < n := by est [hn]
  have hl := Real.log_nonneg (show 1 ≤ n by est [hn])
  refine ⟨?_, hl, ?_⟩
  · have hle : j + 1 ≤ n ^ 2 := by est [hjn, hn]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hle
  · have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hn')
    rw [Real.log_sqrt hn'.le] at h
    est [hl, h, hn']

omit [FiniteDimensional ℝ U] in
lemma logs (hj : j ≤ n) :
    Real.log (j + 1) ≤ 2 * Real.log n ∧
    0 ≤ Real.log n ∧ (Real.log n) ^ 2 ≤ 4 * n :=
  log_bounds (Nat.cast_nonneg _) (Nat.cast_le.mpr hj) (by trop [h.nums])

variable [CompleteSpace D]

lemma position (hj : j ≤ n) (hy : Box (fun x => y x - M.iso^[j] (z x)) (8 * β j)) :
    A (fun x => (y x).1 - M.straight j (z x)) (Q ^ (10 : ℕ) * err n B) := by
  refine fit (hy.fst.add (h.F.position j)) (fun x => by vector) ?_
  change 8 * (128 * ρ * (s + j)) + _ ≤ _
  unfold err
  trop [h.nums' hj, h.logs hj]

lemma exterior (hj : j ≤ n) (hy : Box (fun x => y x - M.iso^[j] (z x)) (8 * β j)) (i : ι) :
    A (fun x => M.gap i (y x).1 - M.gap i (M.straight j p))
      (‖M.gap i (M.straight j p)‖ / k) := by
  refine fit ((post (h.F.H.gap i) (h.position hj hy)).add (h.gap j hj i))
    (fun x => by vector) ?_
  unfold err
  trop [h.nums, h.logs hj, h.flight.predicted j hj i]

lemma point (hj : j ≤ n) (hy : Box (fun x => y x - M.iso^[j] (z x)) (8 * β j)) :
    ‖(y 0).2 - p.2‖ ≤ 1 / (2 * k) ∧ (s + j) / (2 * k) ≤ ‖M.active (y 0).1‖ ∧
    ∀ i, ‖M.gap i (M.straight j p)‖ / 2 ≤ ‖M.gap i (y 0).1‖ := by
  obtain ⟨h₁, h₂⟩ := h.F.point (h.safe hj hy)
  exact ⟨h₁, h₂, fun i => half_gap (f := fun x => M.gap i (y x).1)
    (h.exterior hj hy i) h.F.H.two_le⟩

lemma tracks : Tracks M.step n β (fun j x => M.iso^[j] (z x)) := by
  refine Tracks.of_free h.F.H.W h.F.one_le h.pos
    (by trop [h.nums]) (by trop [h.nums]) (by trop [h.nums]) ?_
  intro j hj w hw
  let y x := M.iso^[j] (z x) + w x
  have hy : Box (fun x => y x - M.iso^[j] (z x)) (8 * β j) := by
    simpa only [y, add_sub_cancel_left]
  have ha := h.safe hj.le hy
  have he := h.F.H.step h.flight.data _ (h.F.far j)
    (fun i => M.gap i (M.straight j p)) B (by trop [h.nums]) (h.flight.predicted j hj.le)
    y (ha.one h.F.H.two_le) ha.active (h.exterior hj.le hy)
  refine fit ((h.response hj.le hw).add he) (fun x => ?_) ?_
  · unfold y; vector
  · rw [allowed]
    exact add_le_add le_rfl (by trop [h.nums])

lemma path (hj : j ≤ n) :
    Box (fun x => M.step^[j] (z x) - M.iso^[j] (z x)) (β j) :=
  h.tracks.path hj

lemma pos_error (hj : j ≤ n) :
    A (fun x => (M.step^[j] (z x)).1 - M.straight j (z x)) (c * err n B) := by
  refine (h.position hj (h.path hj).eight).mono ?_
  unfold err
  trop [h.nums, h.logs hj]

lemma data_error :
    A (fun x => (M.step^[n] (z x)).2 - M.limit (z x)) (c * (n / B ^ (2 : ℕ))) := by
  refine fit ((h.path le_rfl).snd.sub (h.F.limit n).1) (fun x => by vector) ?_
  trop [h.nums, h.snd le_rfl]

end Tube

/-! ## Conclusion -/

lemma Setup.bounds [CompleteSpace D] (H : Setup M K k Q c) : Bounds M K k c := by
  constructor
  · intro p hp
    exact ((Family.const (U := ℝ) H hp).limit 0).2
  · intro p hp j
    have h := Family.const (U := ℝ) H hp
    obtain ⟨h₁, h₂⟩ := h.point (h.safe (h.path j).eight)
    exact ⟨h₁.trans (by trop [H.two_le]), h₂⟩
  · intro n B p hp j hj
    have h := Tube.const (U := ℝ) H hp
    obtain ⟨h₁, h₂, h₃⟩ := h.point hj (h.path hj).eight
    exact ⟨h₁.trans (by trop [H.two_le]), h₂,
      fun i => (div_le_div_of_nonneg_right (hp.predicted j hj i) (by norm_num)).trans (h₃ i),
      (h.pos_error hj).norm_le one_pos⟩
  · intro U _ _ _ r u z hp hz
    exact (unit_iff hz.pos).mpr (Family.lift H hp hz).limit_bound
  · intro U _ _ _ r u z n B hp hz hg
    have hr : 0 < r * (B / n) := by trop [hz.pos, hp.pos, hp.le]
    have h := Tube.lift H hp hz hg
    exact ⟨(unit_iff hr).mpr h.data_error, (unit_iff hr).mpr (h.pos_error le_rfl)⟩

lemma StepBounds.eventually_setup (h : StepBounds M K k) :
    ∃ q : ℕ, ∀ᶠ c in atTop, Setup M K k q c := by
  obtain ⟨q, hq⟩ := exists_nat_gt (64 * k)
  exact ⟨q, (eventually_ge_atTop _).mono fun _ hc => ⟨h, hq.le, hc⟩⟩

theorem estimates : Estimates := by
  intro R D _ _ _ _ _ _ d ι _ M K k h
  obtain ⟨q, hq⟩ := h.eventually_setup
  have : CompleteSpace D := FiniteDimensional.complete ℝ D
  exact hq.mono fun _ H => H.bounds

end OAI.MathematicalPhysics.NewtonianGravity.One.Many
