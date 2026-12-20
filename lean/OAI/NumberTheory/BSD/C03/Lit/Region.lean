module

public import OAI.NumberTheory.BSD.C03.Lit.Defs

/-!
# Regions and regional bounds

To streamline local actions of literal matrices, we use localization on
an arbitrary finite nonempty set of places of a number field in `Ω`. We call this
set (more precisely, the induced set of absolute places) a *region*. It
gives a single bare place of the coordinate structure via the budget which
is its indicator. This covers both `Spot`s over arbitrary fields and the
rational places.

Local cost here is then a bound valid throughout the region — the entries
may even require a larger number field.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD
namespace Lit

structure Region (Ω : Amb) where
  budget : Budget Ω
  bits (w : World) : budget w = 0 ∨ budget w = 1
  exists_one : ∃ w, budget w = 1

variable {Ω Ω' : Amb}

namespace Region

theorem budget_injective : Function.Injective (budget (Ω := Ω)) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl
  rfl

instance : PartialOrder (Region Ω) := PartialOrder.lift budget budget_injective

instance : Membership World (Region Ω) := ⟨fun r w => r.budget w = 1⟩

variable {r s : Region Ω} {w : World}

theorem mem_def : w ∈ r ↔ r.budget w = 1 := Iff.rfl

theorem budget_mem (h : w ∈ r) : r.budget w = 1 := h

theorem budget_notMem (h : w ∉ r) : r.budget w = 0 := (r.bits w).resolve_right h

theorem nonneg (r : Region Ω) : 0 ≤ r.budget := by
  intro w
  change 0 ≤ r.budget w
  rcases r.bits w with h|h <;> simp [h]

theorem pos (r : Region Ω) : 0 < r.budget := by
  refine lt_of_le_of_ne r.nonneg ?_
  intro h
  obtain ⟨w,hw⟩ := r.exists_one
  rw [← h] at hw
  exact zero_ne_one hw

theorem le_iff : r ≤ s ↔ ∀ ⦃w⦄, w ∈ r → w ∈ s := by
  constructor
  · intro h w hw
    have hh : r.budget w ≤ s.budget w := (show r.budget ≤ s.budget from h) w
    by_contra hn
    rw [budget_mem hw,budget_notMem hn] at hh
    exact not_le_of_gt zero_lt_one hh
  · intro h w
    change r.budget w ≤ s.budget w
    by_cases hw : w ∈ r
    · rw [budget_mem hw,budget_mem (h hw)]
    rw [budget_notMem hw]
    exact s.nonneg w

@[ext] theorem ext (h : ∀ w, w ∈ r ↔ w ∈ s) : r = s :=
  le_antisymm (le_iff.mpr (fun w => (h w).mp)) (le_iff.mpr (fun w => (h w).mpr))

def extend (r : Region Ω) (h : Ω ≤ Ω') : Region Ω' where
  budget := r.budget.extend h
  bits := r.bits
  exists_one := r.exists_one

@[simp] theorem mem_extend (r : Region Ω) (h : Ω ≤ Ω') : w ∈ r.extend h ↔ w ∈ r := Iff.rfl

@[simp] theorem budget_extend (r : Region Ω) (h : Ω ≤ Ω') :
    (r.extend h).budget = r.budget.extend h := rfl

def rat (p : Option Nat.Primes) : Region Ω where
  budget := .rat p
  bits w := by rw [Budget.rat_apply]; split <;> simp
  exists_one := by
    obtain ⟨v⟩ : Nonempty (Spot ⊥ p) := inferInstance
    exact ⟨v.world,by simp⟩

@[simp] theorem budget_rat (p) : (rat (Ω := Ω) p).budget = .rat p := rfl

@[simp] theorem mem_rat (p) : w ∈ rat (Ω := Ω) p ↔ w.base = p := by simp [mem_def]

end Region

namespace Space.Mat

/-- Local cost on a region (`localCost` is instead the special case with
a Spot and the number field specified). -/
structure LocalCost {X Y : Space} (f : X.Mat Y) (r : Region Ω) (s : ℝ) : Prop where
  over_nf : ∃ F ≤ Ω, NumberField F ∧ f.Over F
  bound (w) : w ∈ r → f.localBound w.v s

end Space.Mat
end Lit

namespace Spot
open Lit
variable {Ω F : Amb} [NumberField F] {p : Option Nat.Primes}

def region (v : Spot F p) (h : F ≤ Ω) : Region Ω where
  budget := v.budget h
  bits w := by rw [budget_apply, ind]; split <;> simp
  exists_one := ⟨v.world, by simp [ind]⟩

@[simp] theorem budget_region (v : Spot F p) (h : F ≤ Ω) :
    (v.region h).budget = v.budget h := rfl

theorem mem_region (v : Spot F p) (h : F ≤ Ω) (w : World) :
    w ∈ v.region h ↔ ∀ x : F, v.abs x = w.v x := by
  simp [Region.mem_def,ind]

@[simp] theorem world_mem_region (v : Spot F p) (h : F ≤ Ω) : v.world ∈ v.region h := by
  simp [mem_region]

theorem region_le_rat (v : Spot F p) (h : F ≤ Ω) :
    v.region h ≤ Region.rat p := Region.le_iff.mpr fun _ hw =>
  (Region.mem_rat _).mpr <| (base_eq_of_matches ((mem_region ..).mp hw)).symm

end Spot
end OAI.NumberTheory.BSD
