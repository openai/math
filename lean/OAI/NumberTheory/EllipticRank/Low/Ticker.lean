module
public import OAI.NumberTheory.EllipticRank.Low.Shoot

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Shoot

variable {r : Reel} {q : Cold r.C} (s : Shoot q) {a b : r.sig.Wire}

@[internal] def prev {n : ℕˢ} (i : HFin n) : HFin n :=
  ★(⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩)

@[internal] def tick {n : ℕˢ} (i : HFin n) : ℝˢ := ★((i.val : ℝ))

section
variable {n : ℕˢ}

theorem bounds (i : HFin n) : 0 ≤ tick i ∧ tick i ≤ n := by
  standardize
  exact ⟨by positivity, by exact_mod_cast i.isLt.le⟩

theorem tick_prev {i : HFin n} (h : tick i ≠ 0) : tick (prev i) + 1 = tick i := by
  standardize with h
  replace h : i.val ≠ 0 := by exact_mod_cast h
  simp [h,Nat.cast_sub (show 1 ≤ i.val by omega)]

theorem prev_bij : Function.Bijective (@prev n) := by
  suffices (∀ i j : HFin n, prev i = prev j → i = j) ∧ (∀ j : HFin n, ∃ i, prev i = j) from
    ⟨fun _ _ => this.1 _ _, this.2⟩
  standardize
  constructor
  · simp only [Fin.ext_iff]; intros; split_ifs at * <;> omega
  · intro j
    refine ⟨⟨if j.val + 1 = n then 0 else j.val + 1,by split <;> omega⟩,?_⟩
    rw [Fin.ext_iff]
    simp only; by_cases e : j.val + 1 = n
    · simp [e]; omega
    · simp [e]

theorem tick_zero (h : 0 < n) : ∃ i : HFin n, ∀ j, tick j = 0 ↔ i = j := by
  standardize with h
  exact ⟨⟨0,h⟩,fun j => by simp [Fin.ext_iff,eq_comm]⟩

@[legal] theorem legal_prev : Legal (@prev n) := (show IsInternal _ from by is_internal).legal
@[legal] theorem legal_tick : Legal (@tick n) := (show IsInternal _ from by is_internal).legal
end

def budget (j : s.J) := s.start + 16 + 64 * tick j

theorem old {i j : s.J} (h : tick i ≤ tick j) : s.budget i ≤ s.budget j := by
  unfold budget
  linarith

theorem pos_budget (j) : 0 ≤ s.budget j := by
  unfold budget; linarith [s.nonneg,(bounds j).1]

@[legal] theorem legal_budget : Legal s.budget := by unfold budget; legal

theorem budget_ok (j) : s.budget j ≼ q.A := by
  have : 1 ≼ (s.n : ℝˢ) := by trop [s.long]
  unfold budget; trop [s.start_ok,s.short,(bounds j).1,(bounds j).2]

theorem edge_fast {U : r.C.Zone r.tape.wire} (hU : Quick q.toCompiler s.start U)
    {P : Probe} {A : P → r.sig.Wire} (hA : Legal A) :
    q.Fast (fun _ => s.start + 4 + 4) (fun p => edge (A p) U) :=
  (q.toCompiler.fast_pi (fun p => p)
    (fun p (_ : Cable.J (A p)) => r.tape.wire) (fun _ _ => U) (fun _ => s.nonneg)
    (fun _ _ _ _ => hU.fast)).image (fun p => p) _ (fun p => core (A p)) (fun p => plug (A p))

theorem wall {P : Probe} {A : P → r.sig.Wire} (hA : Legal A) :
    Rush q.toCompiler s.budget (fun p => (⊥ : Film s.hall (A p))) ∧
    Rush q.toCompiler s.budget (fun p => (⊤ : Film s.hall (A p))) := by
  have easy (j) : s.start + 4 + 4 ≤ s.budget j := by
    unfold budget; linarith [(bounds j).1]
  exact ⟨fun _ g hg _ _ => ((s.edge_fast s.den hA).pull g hg).relax (fun _ => easy _),
    fun _ g hg _ _ => ((s.edge_fast s.num hA).pull g hg).relax (fun _ => easy _)⟩

open Classical in
theorem lag_sum {f g : s.hall.J → r.G.R} (hf : Legal f) (hg : Legal g)
    (law : ∀ j, g j = if tick j = 0 then 0 else f (prev j)) :
    ∃ k, Scale.sum g + f k = Scale.sum f := by
  obtain ⟨i,e⟩ := tick_zero s.npos
  refine ⟨prev i,?_⟩
  have l : Legal (fun j => if i = j then f (prev i) else 0) := by legal
  rw [← Scale.sum_spike i (f (prev i)), ← Scale.sum_add hg l]
  refine Scale.sum_bij prev (by legal) prev_bij hf (fun j => ?_)
  rw [law]
  by_cases h : tick j = 0
  · rw [ite_eq_left h,ite_eq_left ((e j).mp h), (e j).mp h,zero_add]
  · rw [ite_eq_right h,ite_eq_right ((e j).not.mp h),add_zero]

end Shoot
