module

public import OAI.NumberTheory.RankCircuits.EC.Torus
public import Mathlib.GroupTheory.Torsion

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open Function RankCircuits.EC

/-- Torsion arguments in the auxiliary elliptic curve. -/
def Tors : Type := AddCommGroup.torsion Pt

namespace Tors

instance : AddCommGroup Tors :=
  inferInstanceAs (AddCommGroup (AddCommGroup.torsion Pt))

/-- Include into uniformization coordinates. -/
def toPt : Tors →+ Pt := (AddCommGroup.torsion Pt).subtype

theorem toPt_injective : Injective toPt := Subtype.val_injective

theorem mem_range_toPt {x : Pt} : x ∈ toPt.range ↔ IsOfFinAddOrder x :=
  ⟨fun ⟨t,e⟩ => e ▸ t.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem isOfFinAddOrder (t : Tors) : IsOfFinAddOrder t :=
  toPt_injective.isOfFinAddOrder_iff.mp t.property

/-- Finite level. -/
def grid (n : ℕ) : AddSubgroup Tors := (nsmulAddMonoidHom n).ker

variable {n : ℕ}

theorem mem_grid {t : Tors} : t ∈ grid n ↔ n • t = 0 := Iff.rfl

theorem exists_grid (t : Tors) : ∃ n, 0 < n ∧ t ∈ grid n :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder t)

theorem grid_le_grid {m : ℕ} (h : m ∣ n) : grid m ≤ grid n := by
  obtain ⟨k, rfl⟩ := h
  intro t ht
  rw [mem_grid, mul_comm, mul_smul, mem_grid.mp ht, smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Compare finite levels. -/
def gridEquiv (n : ℕ) [NeZero n] : grid n ≃+ RankCircuits.EC.Grid n where
  toFun t := ⟨toPt t, RankCircuits.EC.mem_grid.mpr
    (by rw [← map_nsmul, mem_grid.mp t.2, map_zero])⟩
  invFun x := ⟨⟨x,isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, NeZero.pos _, x.property⟩⟩,
    mem_grid.mpr (toPt_injective (by rw [map_nsmul, map_zero]; exact x.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

instance [NeZero n] : Fintype (grid n) :=
  have : Finite (grid n) := Finite.of_equiv _ (gridEquiv n).symm.toEquiv
  Fintype.ofFinite _

theorem card_grid (n : ℕ) [NeZero n] : Fintype.card (grid n) = n ^ 2 := by
  rw [Fintype.card_congr (gridEquiv n).toEquiv, RankCircuits.EC.Grid.card]

instance : Countable Tors := by
  let f : (Σ n : ℕ, grid (n+1)) → Tors := fun x => x.2
  refine Surjective.countable (f := f) fun t => ?_
  obtain ⟨_|n, hn, h⟩ := exists_grid t
  · omega
  exact ⟨⟨n,t,h⟩,rfl⟩

instance : Infinite Tors := by
  refine ⟨fun h => ?_⟩
  let := Fintype.ofFinite Tors
  let n := Fintype.card Tors + 1
  have h' := Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun t => t ∈ grid n))
  rw [card_grid, sq] at h'
  exact (Nat.lt_succ_self _).not_ge ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h')

set_option backward.isDefEq.respectTransparency false in
theorem surjective_nsmul (hn : n ≠ 0) : Surjective (fun t : Tors => n • t) := by
  intro t
  have h := DivisibleBy.div_cancel (toPt t) hn
  refine ⟨⟨DivisibleBy.div (toPt t) n, IsOfFinAddOrder.of_nsmul ?_ hn⟩, toPt_injective ?_⟩
  · rw [h]; exact t.2
  dsimp only
  rw [map_nsmul]
  exact h

/-- One choice of lift through multiplication by n. -/
def lift (n : ℕ) (t : Tors) : Tors :=
  if h : n ≠ 0 then (surjective_nsmul h t).choose else 0

theorem nsmul_lift (hn : n ≠ 0) (t : Tors) : n • lift n t = t := by
  rw [lift, dite_eq_left hn]; exact (surjective_nsmul hn t).choose_spec

/-- Full finite inverse image. -/
def fiber (n : ℕ) (t : Tors) : Finset Tors :=
  if h : n ≠ 0 then
    letI : NeZero n := ⟨h⟩
    Finset.univ.map ⟨fun u : grid n => lift n t + u,
      fun _ _ e => Subtype.ext (add_left_cancel e)⟩
  else ∅

theorem mem_fiber (hn : n ≠ 0) {x t : Tors} : x ∈ fiber n t ↔ n • x = t := by
  let : NeZero n := ⟨hn⟩
  rw [fiber, dite_eq_left hn, Finset.mem_map]
  constructor
  · rintro ⟨u,-,rfl⟩
    change n • (lift n t + u) = t
    rw [smul_add, nsmul_lift hn, mem_grid.mp u.2, add_zero]
  · intro h
    exact ⟨⟨x-lift n t,mem_grid.mpr (by rw [smul_sub, h, nsmul_lift hn, sub_self])⟩,
      Finset.mem_univ _, add_sub_cancel _ _⟩

theorem card_fiber (n : ℕ) (t : Tors) : (fiber n t).card = n ^ 2 := by
  by_cases h : n = 0
  · simp [fiber,h]
  let : NeZero n := ⟨h⟩
  rw [fiber, dite_eq_left h, Finset.card_map, Finset.card_univ, card_grid]

end Tors
end OAI.NumberTheory.BSD.C11
