module

public import OAI.CategoryTheory.Langlands.Fishing.Buoy.Beacon
public import OAI.NumberTheory.Langlands.Meter.Finite

/-!
# Unary tests on beacons
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Fishing

open NumberTheory.Langlands

open scoped Ac

open WireSys Filter Topology

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}

open Meter Sample

namespace Buoy.Beacon

variable {s : Buoy S X} (b : Beacon s)

theorem upper_bare (x) (h : s.p ≤ S.ten.cyl _ x) : b.p ≤ x := by
  have hd : (bare x).D s.yes ≤ (bare x).avg - s.yes.avg := by
    rw [bare_D, bare_avg, err, avg, div_le_iff₀ s.yes.pos, sub_mul, div_mul_cancel₀ _ s.yes.pos.ne',
      ← S.rk_cyl, dist_le_iff]
    exact h
  exact (S.cyl_le_cyl_iff (bare x).pos ..).mp (b.upper _ hd)

theorem reads_bare (x) (h : Binary s.p s.q (S.ten.cyl _ x)) : Binary b.p b.q x := by
  have hd : s.Reads (bare x) := by
    rw [Reads, bare_D, bare_D, err, err, ← add_div, div_le_iff₀ s.yes.pos, ← mass_tensor]
    exact (add_dist_iff s.compl).mpr h
  set Y := (bare x).Y
  have hc : IsCompl (S.ten.cyl Y b.p) (S.ten.cyl Y b.q) := by
    rw [← dist_max_iff, S.dist_cyl, mass_tensor]
    exact mul_le_mul_of_nonneg_right (dist_max_iff.mpr b.compl) (S.mass_nonneg _)
  have := (add_dist_iff hc).mpr (b.reads _ hd)
  change dist (S.ten.cyl Y x) _ + dist (S.ten.cyl Y x) _ ≤ _ at this
  rw [S.dist_cyl, S.dist_cyl, ← add_mul, mass_tensor,
    mul_le_mul_iff_of_pos_right (bare x).pos, add_dist_iff b.compl] at this
  exact this

def signal : Meter (S.pred X) Bool :=
  bit _ _ b.compl.symm

theorem cell_true : b.signal.cell {true} = b.p := cell_bit_true ..
theorem cell_false : b.signal.cell {false} = b.q := cell_bit_false ..

end Buoy.Beacon

theorem splits_bool {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {m : Meter α Bool} {x} (h : Binary (m.cell {true}) (m.cell {false}) x) : m.Splits x := by
  intro B _
  have : B = ∅ ∨ B = {true} ∨ B = {false} ∨ B = Set.univ := by
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B
    · right; right; right; ext (_|_) <;> simp [*]
    · right; left; ext (_|_) <;> simp [*]
    · right; right; left; ext (_|_) <;> simp [*]
    · left; ext (_|_) <;> simp [*]
  have eq : ({true} : Set Bool)ᶜ = {false} := by ext (_|_) <;> simp
  rcases this with rfl|rfl|rfl|rfl
  · rw [Set.compl_empty, cell_univ, inf_top_eq, sup_eq_right.mpr inf_le_left]
  · rw [eq]; exact h
  · rw [← eq, compl_compl, eq]; exact h.symm
  · rw [cell_univ, inf_top_eq, sup_eq_left.mpr inf_le_left]

end OAI.CategoryTheory.Langlands.Fishing
