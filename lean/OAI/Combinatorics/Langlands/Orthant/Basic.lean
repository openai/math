module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Notation.Support
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.Choose

/-!
# Eventually linearly recurrent orthant sums

Elementary theory for functions of several integer variables. Designed especially
for use with nonarchimedean Iwasawa/Cartan decompositions.
-/

@[expose] public section
noncomputable section
namespace OAI.Combinatorics.Langlands.Orthant

open Function

variable {ι : Type*}

def step (i : ι) : ι → ℤ := by
  classical
  exact Pi.single i 1

theorem step_eq_single [DecidableEq ι] (i : ι) : step i = Pi.single i 1 := by
  unfold step
  congr
  exact Subsingleton.elim _ _

@[simp] theorem step_self (i : ι) : step i i = 1 := by
  classical
  rw [step_eq_single, Pi.single_eq_same]

theorem step_other {i j : ι} (h : j ≠ i) : step i j = 0 := by
  classical
  rw [step_eq_single, Pi.single_eq_of_ne h]

/-- Forward finite difference. -/
def diff (i : ι) (a : ℂ) (f : (ι → ℤ) → ℂ) (x : ι → ℤ) :=
  f (x + step i) - a * f x

variable {f g : (ι → ℤ) → ℂ}

theorem diff_add (i : ι) (a : ℂ) (f g : (ι → ℤ) → ℂ) :
    diff i a (f + g) = diff i a f + diff i a g := by
  funext x
  simp only [diff, Pi.add_apply]
  ring


theorem diff_comm (i : ι) (a : ℂ) (j : ι) (b : ℂ) (f : (ι → ℤ) → ℂ) :
    diff i a (diff j b f) = diff j b (diff i a f) := by
  funext x
  simp only [diff]
  rw [add_right_comm x (step i)]
  ring

def Tail (i : ι) (f : (ι → ℤ) → ℂ) : Prop :=
  ∃ N : ℤ, ∀ x, N ≤ x i → f x = 0

/-- Support bounded below in each coordinate. -/
def Lower (f : (ι → ℤ) → ℂ) : Prop :=
  ∀ i, ∃ N : ℤ, ∀ x, x i ≤ N → f x = 0

/-- Eventually linearly recurrent in axis `i` (both coefficients and starting exponent
uniform in all other axes!), all roots in `R`. -/
inductive Rec (i : ι) (R : Set ℂ) : ((ι → ℤ) → ℂ) → Prop
  | tail {f : (ι → ℤ) → ℂ} : Tail i f → Rec i R f
  | step {a : ℂ} {f : (ι → ℤ) → ℂ} : a ∈ R → Rec i R (diff i a f) → Rec i R f

variable {i : ι} {R S : Set ℂ}

theorem Tail.diff (hf : Tail i f) (j : ι) (a : ℂ) : Tail i (diff j a f) := by
  obtain ⟨N, h⟩ := hf
  refine ⟨N, fun x hx => ?_⟩
  have hj : 0 ≤ step j i := by
    by_cases hij : i = j
    · rw [hij, step_self]
      decide
    rw [step_other hij]
  rw [Orthant.diff, h x hx, h _ (le_add_of_le_of_nonneg hx hj), mul_zero, sub_zero]


theorem Lower.diff (hf : Lower f) (j : ι) (a : ℂ) : Lower (diff j a f) := by
  intro i
  obtain ⟨N, h⟩ := hf i
  refine ⟨min N (N - step j i), fun x hx => ?_⟩
  rcases le_min_iff.mp hx with ⟨h₁, h₂⟩
  have hle : (x + step j) i ≤ N := le_sub_iff_add_le.mp h₂
  rw [Orthant.diff, h x h₁, h _ hle, mul_zero, sub_zero]

theorem Tail.add (hf : Tail i f) (hg : Tail i g) : Tail i (f + g) := by
  obtain ⟨N, hn⟩ := hf
  obtain ⟨M, hm⟩ := hg
  exact ⟨max N M, fun x hx => by
    rw [Pi.add_apply, hn x (max_le_iff.mp hx).1, hm x (max_le_iff.mp hx).2, add_zero]⟩

theorem Tail.mul (hf : Tail i f) (g : (ι → ℤ) → ℂ) : Tail i (f * g) := by
  obtain ⟨N, hn⟩ := hf
  exact ⟨N, fun x hx => by rw [Pi.mul_apply, hn x hx, zero_mul]⟩

theorem Rec.mono (hf : Rec i R f) (h : R ⊆ S) : Rec i S f := by
  induction hf with
  | tail hf => exact .tail hf
  | step ha _ ih => exact .step (h ha) ih

theorem Rec.diff (hf : Rec i R f) (j : ι) (a : ℂ) : Rec i R (diff j a f) := by
  induction hf with
  | tail hf => exact .tail (hf.diff _ _)
  | step ha _ ih =>
    apply Rec.step ha
    rw [diff_comm]
    exact ih

theorem Rec.add_tail (hf : Rec i R f) (hg : Tail i g) : Rec i R (f + g) := by
  induction hf generalizing g with
  | tail hf => exact .tail (hf.add hg)
  | step ha _ ih =>
    apply Rec.step ha
    rw [diff_add]
    exact ih (hg.diff _ _)

theorem Rec.add (hf : Rec i R f) (hg : Rec i R g) : Rec i R (f + g) := by
  induction hf generalizing g with
  | tail hf => rw [add_comm]; exact hg.add_tail hf
  | step ha _ ih =>
    apply Rec.step ha
    rw [diff_add]
    exact ih (hg.diff _ _)

theorem Rec.const_mul (hf : Rec i R f) (b : ℂ) : Rec i R fun x => b * f x := by
  induction hf with
  | tail hf =>
    obtain ⟨N, hn⟩ := hf
    exact .tail ⟨N, fun x hx => by dsimp; rw [hn x hx, mul_zero]⟩
  | @step a f ha _ ih =>
    apply Rec.step ha
    convert ih using 1
    funext x
    simp only [Orthant.diff]
    ring

theorem Rec.mul {T : Set ℂ} (hf : Rec i R f) (hg : Rec i S g)
    (h : ∀ a ∈ R, ∀ b ∈ S, a * b ∈ T) : Rec i T (f * g) := by
  induction hf generalizing g with
  | tail hf => exact .tail (hf.mul g)
  | @step a f ha _ ih =>
    induction hg with
    | tail hg => rw [mul_comm]; exact .tail (hg.mul f)
    | @step b g hb hg ih' =>
      apply Rec.step (h _ ha _ hb)
      convert ((((ih (.step hb hg)).const_mul b).add (ih'.const_mul a)).add (ih hg)) using 1
      funext x
      simp only [Orthant.diff, Pi.mul_apply, Pi.add_apply]
      ring

theorem rec_of_eventually {a : ℂ} (ha : a ∈ R) (N : ℤ)
    (h : ∀ x, N ≤ x i → f (x + step i) = a * f x) : Rec i R f :=
  .step ha (.tail ⟨N, fun x hx => sub_eq_zero.mpr (h x hx)⟩)

theorem rec_of_step {a : ℂ} (ha : a ∈ R)
    (h : ∀ x, f (x + step i) = a * f x) : Rec i R f :=
  rec_of_eventually ha 0 fun x _ => h x

theorem finite_support [Finite ι] (hl : Lower f) (hu : ∀ i, Tail i f) :
    (support f).Finite := by
  classical
  let := Fintype.ofFinite ι
  choose l hl using hl
  choose u hu using hu
  refine (Set.finite_Icc l u).subset fun x hx => ⟨fun i => ?_, fun i => ?_⟩
  · exact le_of_not_ge fun h => hx (hl i x h)
  · exact le_of_not_ge fun h => hx (hu i x h)

/-- Reduction to finite support by taking finite differences. -/
theorem induction [Finite ι] (R : ι → Set ℂ) (P : ((ι → ℤ) → ℂ) → Prop)
    (fin : ∀ f, (support f).Finite → P f)
    (step : ∀ i, ∀ a ∈ R i, ∀ f, Lower f → (∀ j, Rec j (R j) f) →
      P (diff i a f) → P f)
    (hl : Lower f) (hr : ∀ i, Rec i (R i) f) : P f := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∀ g, Lower g → (∀ i, Rec i (R i) g) →
      (∀ i ∉ s, Tail i g) → P g from
    this Finset.univ f hl hr (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun g hl _ ht => fin g (finite_support hl (by simpa using ht))
  | @insert i s _ ih =>
    intro g hl hr ht
    induction hr i with
    | tail hg =>
      apply ih _ hl hr
      intro j hj
      by_cases h : j = i
      · exact h.symm ▸ hg
      · exact ht j (by simp [h, hj])
    | step ha _ ih' =>
      exact step _ _ ha _ hl hr (ih' (hl.diff _ _) (fun j => (hr j).diff _ _)
        fun j hj => (ht j hj).diff _ _)

end OAI.Combinatorics.Langlands.Orthant
