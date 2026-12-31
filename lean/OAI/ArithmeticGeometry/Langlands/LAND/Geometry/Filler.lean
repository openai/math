module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens
import Mathlib.Tactic.Module

/-!
# Reservoir: negligible tails balancing marginals
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

variable {E ι : Type}

def readRow (m : Multiset (ι → E)) (i : ι) : Multiset E :=
  m.map (fun x => x i)
def readPair (m : Multiset (ι → E)) (i j : ι) : Profile E :=
  m.map (fun x => (x i, x j))

@[simp] theorem readRow_add (m t : Multiset (ι → E)) (i : ι) :
    readRow (m+t) i = readRow m i + readRow t i := by simp [readRow]
@[simp] theorem readPair_add (m t : Multiset (ι → E)) (i j : ι) :
    readPair (m+t) i j = readPair m i j + readPair t i j := by simp [readPair]

variable [NormedAddCommGroup E]

theorem energy_add (m t : Profile E) : energy (m+t) = energy m + energy t :=
  mass_add _ _ _

private def Rel (x y : ι → E) (e : ℝ) : Prop :=
  ∃ (m : Multiset E) (t : Multiset (ι → E)),
    (∀ i, ({x i} : Multiset E) + readRow t i = {y i} + m) ∧
    ∀ i j, energy (readPair t i j) ≤ e

private theorem Rel.join {x y z : ι → E} {e f g : ℝ}
    (h : Rel x y e) (k : Rel y z f) (l : e+f ≤ g) : Rel x z g := by
  obtain ⟨m,t,hx,ht⟩ := h
  obtain ⟨n,u,hy,hu⟩ := k
  refine ⟨n+m, t+u, fun i => ?_, fun i j => ?_⟩
  · rw [readRow_add, ← add_assoc, hx, add_right_comm, hy, add_assoc]
  · rw [readPair_add, energy_add]
    exact (add_le_add (ht i j) (hu i j)).trans l

variable [NormedSpace ℝ E]

private theorem dyadic (n : ℕ) {x y : ι → E} (i : ι) (h : ∀ j, j ≠ i → x j = y j) :
    Rel x y (‖y i - x i‖^2 / 2^n) := by
  classical
  induction n generalizing x y with
  | zero =>
    refine ⟨{x i}, {fun j => if j = i then y i else x i}, fun j => ?_, fun j k => ?_⟩
    · by_cases he : j = i
      · simp only [readRow, he, Multiset.map_singleton, ↓reduceIte]
        exact add_comm _ _
      · simp [readRow, he, h j he]
    · by_cases h' : j = i <;> by_cases h'' : k = i <;>
        simp [readPair, h', h'', energy, mass, norm_sub_rev]
  | succ n ih =>
    let b := (1/2 : ℝ) • (y i - x i)
    let z := Function.update x i (x i + b)
    have h₁ : ∀ j, j ≠ i → x j = z j := fun j hj => by simp [z,hj]
    refine (ih h₁).join (ih (fun j hj => (h₁ j hj).symm.trans (h j hj))) ?_
    rw [show z i = x i + b by simp [z], add_sub_cancel_left,
      show y i - (x i + b) = b by unfold b; module]
    unfold b
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), pow_succ]
    apply le_of_eq
    ring

private theorem every (s : Finset ι) {x y : ι → E} (h : ∀ j ∉ s, x j = y j)
    {e : ℝ} (he : 0 < e) : Rel x y e := by
  classical
  induction s using Finset.induction_on generalizing x e with
  | empty =>
    have : x = y := funext fun i => h i (by simp)
    exact ⟨0, 0, by simp [this, readRow], by simp [readPair,energy,he.le]⟩
  | @insert i s _ ih =>
    let z := Function.update x i (y i)
    have h₁ : ∀ j, j ≠ i → x j = z j := fun j hj => by simp [z,hj]
    have h₂ : ∀ j ∉ s, z j = y j := by
      intro j hj
      by_cases ne : j = i
      · simp [z, ne]
      · rw [← h₁ j ne, h j (by simp [hj, ne])]
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖z i-x i‖^2 / (e/2)) (by norm_num : (1:ℝ)<2)
    refine (dyadic n i h₁).join (ih h₂ (half_pos he)) ?_
    have : ‖z i-x i‖^2 / 2^n < e/2 := by
      rw [div_lt_iff₀ (by positivity), mul_comm]
      exact (div_lt_iff₀ (by positivity)).mp hn
    linarith

variable [Finite ι]

private theorem balance (m : Multiset (ι → E)) {e : ℝ} (he : 0 < e) :
    ∃ (p : Multiset E) (t : Multiset (ι → E)), (∀ i, readRow (m+t) i = p) ∧
    ∀ i j, energy (readPair t i j) ≤ e := by
  let := Fintype.ofFinite ι
  induction m using Multiset.induction generalizing e with
  | empty =>
    exact ⟨0,0, by simp [readRow], by simp [readPair,energy,he.le]⟩
  | cons x m ih =>
    obtain ⟨p,t,hp,ht⟩ := ih (half_pos he)
    obtain ⟨q,u,hq,hu⟩ :=
      every Finset.univ (x := x) (y := fun _ => 0) (by simp) (half_pos he)
    refine ⟨({0} + q) + p, t+u, fun i => ?_, fun i j => ?_⟩
    · rw [← Multiset.singleton_add, add_assoc, ← add_assoc m, add_comm (m+t),
        ← add_assoc, readRow_add, readRow_add, hp]
      rw [show readRow {x} i = {x i} by simp [readRow], hq]
    · rw [readPair_add, energy_add]
      exact (add_le_add (ht i j) (hu i j)).trans (by linarith)

open Filter

theorem filler (m : Multiset (ι → E)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ p in (atTop : Filter (Multiset E)), ∃ t : Multiset (ι → E),
      (∀ i, readRow (m+t) i = p) ∧ ∀ i j, energy (readPair t i j) ≤ e := by
  obtain ⟨q,t,hq,ht⟩ := balance m he
  filter_upwards [eventually_ge_atTop q] with p hp
  obtain ⟨u,rfl⟩ := exists_add_of_le hp
  refine ⟨t + u.map (fun a _ => a), fun i => ?_, fun i j => ?_⟩
  · rw [← add_assoc, readRow_add, hq]
    simp [readRow]
  · rw [readPair_add, energy_add]
    simpa [readPair, energy, mass] using ht i j

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
