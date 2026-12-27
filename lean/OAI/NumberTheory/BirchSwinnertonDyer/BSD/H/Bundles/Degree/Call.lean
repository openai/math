module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Max
import Mathlib.Topology.Algebra.Group.ContinuousDiv


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open BSD.SharedCat Filter Topology Set
open scoped NNReal

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]

namespace Degree

variable (D : Degree X) {x : X} {s t : ℝ}

def call (s : ℝ) :=
  sSup {v | ∃ x, D.Rat x ∧ v = D.val x - s * size x}

def put (s : ℝ) :=
  D.call s - (D.val ⊤ - s * size (⊤ : X))

def Wins (s : ℝ) (x : X) : Prop :=
  D.Rat x ∧ D.val x - s * size x = D.call s

/-- Inclusive slope prefix. -/
def level (s : ℝ) : X :=
  Classical.epsilon fun x ↦ IsGreatest {y | D.Wins s y} x

/-- Strict slope prefix. -/
def strict (s : ℝ) : X :=
  Classical.epsilon fun x ↦ IsLeast {y | D.Wins s y} x

variable {D} in
theorem le_call (hx : D.Rat x) (s : ℝ) : D.val x - s * size x ≤ D.call s := by
  obtain ⟨b,hb⟩ := D.bounded
  refine le_csSup ⟨b + |s| * size (⊤ : X), ?_⟩ ⟨x,hx,rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [sub_eq_add_neg, ← neg_mul]
  exact add_le_add (hy.ge_iff.mp (hb y))
    (mul_le_mul (neg_le_abs s) (size_mono le_top) (size_nonneg _) (abs_nonneg _))


variable {D} in
theorem call_le {v : ℝ} (h : ∀ x, D.Rat x → D.val x - s * size x ≤ v) :
    D.call s ≤ v := csSup_le ⟨_,⊥,D.rat_bot,rfl⟩ (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)

theorem call_nonneg (s : ℝ) : 0 ≤ D.call s := by simpa using le_call D.rat_bot s

theorem put_nonneg (s : ℝ) : 0 ≤ D.put s := sub_nonneg.mpr (le_call D.rat_top s)

theorem call_anti : Antitone D.call := by
  intro s t h
  apply call_le
  exact fun x hx ↦ (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h (size_nonneg x))).trans
    (le_call hx s)

theorem call_sub_le (h : s ≤ t) : D.call s - D.call t ≤ (t-s) * size (⊤ : X) := by
  rw [sub_le_iff_le_add]
  apply call_le
  intro x hx
  linarith only [le_call hx t, mul_le_mul_of_nonneg_left
    (size_mono (le_top : x ≤ ⊤)) (sub_nonneg.mpr h)]

theorem put_mono : Monotone D.put := by
  intro s t h
  unfold put
  linarith only [D.call_sub_le h]

theorem call_lipschitz :
    LipschitzWith ⟨_,size_nonneg (⊤ : X)⟩ D.call := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change _ ≤ size (⊤ : X) * _
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm,dist_comm s t]; exact this _ _ (not_le.mp h).le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (D.call_anti h)), dist_comm,
    Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h), mul_comm]
  exact D.call_sub_le h

section
variable {D}

theorem Wins.rat (hx : D.Wins s x) : D.Rat x := hx.1

theorem Wins.subgradient (hx : D.Wins s x) (t : ℝ) :
    (t-s) * -size x ≤ D.call t - D.call s := by
  linarith only [le_call hx.rat t,hx.2]

theorem wins_of_ge (hx : D.Rat x) (h : D.call s ≤ D.val x - s * size x) :
    D.Wins s x := ⟨hx,(le_call hx s).antisymm h⟩

end

omit [LengthLattice X] in
private def problem : P2.MaxProblem X where
  dom := {x | D.Rat x}
  deg := D.val
  nonempty := ⟨⊥,D.rat_bot⟩
  bounded := by
    obtain ⟨b,hb⟩ := D.bounded
    exact ⟨b, fun x hx ↦ Rat.ge_iff hx |>.mp (hb x)⟩
  closed t := by simpa only [coe_le_iff, _root_.Set.mem_ofPred_eq] using D.closed t
  inf_mem := fun _ _ ↦ Rat.inf
  sup_mem := fun _ _ ↦ Rat.sup
  supermodular := fun _ _ ↦ val_super

variable [CompleteSpace X]

-- use induced complete lattice
attribute [local instance] LengthLattice.completeLattice

private theorem transform (s : ℝ) : D.problem.transform s = D.call s := by
  refine le_antisymm ((D.problem.price s).value_le ?_) (call_le ?_)
  · intro x hx
    change D.val x + -s * size x ≤ D.call s
    rw [neg_mul, ← sub_eq_add_neg]
    exact le_call hx s
  · intro x hx
    rw [sub_eq_add_neg, ← neg_mul]
    exact D.problem.le_transform hx s

private theorem win_eq : D.problem.Wins s x ↔ D.Wins s x := by
  rw [P2.MaxProblem.Wins, transform, neg_mul, ← sub_eq_add_neg]
  rfl

private theorem pLevel (s : ℝ) :
    IsGreatest {x | D.Wins s x} (D.problem.level s) :=
  ⟨D.win_eq.mp (D.problem.wins_level s), fun _ h ↦ (D.win_eq.mpr h).le_level⟩

private theorem pStrict (s : ℝ) :
    IsLeast {x | D.Wins s x} (D.problem.strict s) :=
  ⟨D.win_eq.mp (D.problem.wins_strict s), fun _ h ↦ (D.win_eq.mpr h).strict_le⟩

private theorem greatest (s : ℝ) :
    IsGreatest {x | D.Wins s x} (D.level s) := Classical.epsilon_spec ⟨_,D.pLevel s⟩

private theorem least (s : ℝ) :
    IsLeast {x | D.Wins s x} (D.strict s) := Classical.epsilon_spec ⟨_,D.pStrict s⟩

theorem wins_level (s : ℝ) : D.Wins s (D.level s) := (D.greatest s).1

theorem wins_strict (s : ℝ) : D.Wins s (D.strict s) := (D.least s).1

@[simp] theorem rat_level (s : ℝ) : D.Rat (D.level s) := (D.wins_level s).rat

@[simp] theorem rat_strict (s : ℝ) : D.Rat (D.strict s) := (D.wins_strict s).rat

variable {D} in
theorem Wins.le_level (hx : D.Wins s x) : x ≤ D.level s := (D.greatest s).2 hx

variable {D} in
theorem Wins.strict_le (hx : D.Wins s x) : D.strict s ≤ x := (D.least s).2 hx

theorem level_le_strict (h : s < t) : D.level t ≤ D.strict s :=
  D.problem.winner_le h (D.win_eq.mpr (D.wins_strict s)) (D.win_eq.mpr (D.wins_level t))

theorem strict_le_level (s : ℝ) : D.strict s ≤ D.level s := (D.wins_strict s).le_level

theorem level_anti : Antitone D.level :=
  D.problem.wins_antitone fun s ↦ D.win_eq.mpr (D.wins_level s)

theorem strict_anti : Antitone D.strict :=
  D.problem.wins_antitone fun s ↦ D.win_eq.mpr (D.wins_strict s)

theorem lim_call : Tendsto D.call atTop (𝓝 0) := by
  simpa only [size_bot,mul_zero,add_zero,transform,D.val_bot,
    show D.problem.deg = D.val from rfl] using
    D.problem.transform_atTop D.rat_bot (fun _ _ ↦ bot_le)

theorem lim_put : Tendsto D.put atBot (𝓝 0) := by
  have h := (D.problem.transform_atBot D.rat_top (fun _ _ ↦ le_top)).sub_const
    (D.problem.deg ⊤)
  rw [sub_self] at h
  refine h.congr fun s ↦ ?_
  rw [put,transform,show D.problem.deg = D.val from rfl]; ring

section
variable {D} {f : ℝ → X} (hf : ∀ s, D.Wins s (f s))
include hf

theorem lim_left (s : ℝ) : Tendsto f (𝓝[<] s) (𝓝 (D.level s)) := by
  rw [(D.greatest s).unique (D.pLevel s)]
  exact D.problem.tendsto_level (fun s ↦ D.win_eq.mpr (hf s)) s

theorem lim_right (s : ℝ) : Tendsto f (𝓝[>] s) (𝓝 (D.strict s)) := by
  rw [(D.least s).unique (D.pStrict s)]
  exact D.problem.tendsto_strict (fun s ↦ D.win_eq.mpr (hf s)) s

theorem lim_high : Tendsto f atTop (𝓝 ⊥) :=
  D.problem.wins_atTop D.rat_bot (fun _ _ ↦ bot_le) (fun s ↦ D.win_eq.mpr (hf s))

theorem lim_low : Tendsto f atBot (𝓝 ⊤) :=
  D.problem.wins_atBot D.rat_top (fun _ _ ↦ le_top) (fun s ↦ D.win_eq.mpr (hf s))

end
end Degree
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
