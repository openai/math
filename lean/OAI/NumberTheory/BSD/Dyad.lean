module

public import OAI.NumberTheory.RankCircuits.EC.Torus

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD

/-- The subgroup of dyadic point labels. -/
def dyad : AddSubgroup Pt where
  carrier := {x | ∃ n : ℕ, x ∈ grid (2 ^ n)}
  zero_mem' := ⟨0, (grid _).zero_mem⟩
  add_mem' := by
    rintro x y ⟨m, hx⟩ ⟨n, hy⟩
    exact ⟨max m n, (grid _).add_mem
      (grid_mono (pow_dvd_pow 2 (le_max_left ..)) hx)
      (grid_mono (pow_dvd_pow 2 (le_max_right ..)) hy)⟩
  neg_mem' := by
    rintro x ⟨m, hx⟩; exact ⟨m, (grid _).neg_mem hx⟩

lemma mem_dyad {x : Pt} : x ∈ dyad ↔ ∃ n : ℕ, x ∈ grid (2 ^ n) := Iff.rfl

lemma grid_le_dyad (n : ℕ) : grid (2 ^ n) ≤ dyad := fun _ h => ⟨n, h⟩

abbrev Dyad := ↥dyad

namespace Dyad

lemma exists_mem_grid (x : Dyad) : ∃ n : ℕ, (x : Pt) ∈ grid (2 ^ n) :=
  x.prop

lemma eventually_mem_grid (x : Dyad) : ∀ᶠ n : ℕ in Filter.atTop, (x : Pt) ∈ grid (2 ^ n) := by
  obtain ⟨m, hm⟩ := x.exists_mem_grid
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  exact grid_mono (pow_dvd_pow 2 hn) hm

def ofGrid (n : ℕ) : Grid (2 ^ n) →+ Dyad :=
  AddSubgroup.inclusion (grid_le_dyad n)

@[simp] lemma coe_ofGrid (n : ℕ) (x : Grid (2 ^ n)) : (ofGrid n x : Pt) = x := rfl

lemma ofGrid_injective (n : ℕ) : Function.Injective (ofGrid n) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : Dyad => (x : Pt)) h)

instance : Countable Dyad := by
  let f : (Σ n : ℕ, Grid (2 ^ n)) → Dyad := fun x => ofGrid x.1 x.2
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨n, hn⟩ := x.exists_mem_grid
    exact ⟨⟨n, x, hn⟩, rfl⟩
  exact hf.countable

instance : Infinite Dyad where
  not_finite := by
    intro h
    let := Fintype.ofFinite Dyad
    let n := Fintype.card Dyad
    have hle : 2 ^ n ≤ n := calc
      _ ≤ (2 ^ n) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by positivity)
      _ = Fintype.card (Grid (2 ^ n)) := Grid.card.symm
      _ ≤ n := Fintype.card_le_of_injective _ (ofGrid_injective n)
    exact Nat.lt_two_pow_self.not_ge hle

lemma grid_iff_smul (n : ℕ) (x : Dyad) : (x : Pt) ∈ grid n ↔ n • x = 0 := by
  rw [mem_grid]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg (fun x : Dyad => (x : Pt)) h⟩

lemma pow_two_smul_surjective (n : ℕ) :
    Function.Surjective (fun x : Dyad => (2 ^ n : ℕ) • x) := by
  intro x
  obtain ⟨m, hm⟩ := x.exists_mem_grid
  let y := DivisibleBy.div (x : Pt) (2 ^ n : ℕ)
  have hy : (2 ^ n : ℕ) • y = x := DivisibleBy.div_cancel _ (by positivity)
  have : y ∈ dyad := by
    refine ⟨m + n, ?_⟩
    rw [mem_grid, pow_add, mul_smul, hy]
    exact hm
  exact ⟨⟨y, this⟩, Subtype.ext hy⟩

lemma fiber_card (n : ℕ) (x : Dyad) :
    Nat.card {y : Dyad // (2 ^ n : ℕ) • y = x} = (2 ^ n) ^ 2 := by
  obtain ⟨y, hy⟩ := pow_two_smul_surjective n x
  subst x
  let e : {z : Dyad // (2 ^ n : ℕ) • z = (2 ^ n : ℕ) • y} ≃ Grid (2 ^ n) :=
    { toFun := fun z => ⟨(z.val - y : Dyad), by rw [grid_iff_smul, smul_sub, z.prop, sub_self]⟩
      invFun := fun g => ⟨ofGrid n g + y, by
        have hg : (2 ^ n : ℕ) • ofGrid n g = 0 := (grid_iff_smul _ _).mp g.prop
        rw [smul_add, hg, zero_add]⟩
      left_inv := fun z => Subtype.ext (sub_add_cancel z.val y)
      right_inv := fun g => Subtype.ext (add_sub_cancel_right (g : Pt) y) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Grid.card]

end BSD.Dyad
