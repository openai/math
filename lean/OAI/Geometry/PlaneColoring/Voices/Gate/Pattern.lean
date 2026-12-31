module

public import OAI.Geometry.PlaneColoring.Voices.Gate
import Mathlib.Tactic.FinCases

/-! Gate moves and the good/bad triple pattern. -/

public section
namespace OAI.Geometry.PlaneColoring.Voices.Gate

open Side

variable (g : Gate)

theorem ne' (i) : g.link i ≠ g.base := (g.ne i).symm

theorem exists_link {c} (h : c ≠ g.base) : ∃ i, g.link i = c := by
  have hu : insert g.base (Finset.univ.image g.link) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [g.ne']), Finset.card_image_of_injective _ g.inj]
    simp
  have hc := Finset.mem_univ c
  rw [← hu] at hc
  simpa [h] using hc

theorem shift_base (i) : (g.shift i).base = g.base := rfl

theorem shift_link (i j) : (g.shift i).link j = g.link (i + j) := rfl

theorem shift_shift (i j) : (g.shift i).shift j = g.shift (i + j) := by
  refine Gate.ext rfl (funext fun k => ?_)
  simp only [shift_link, add_assoc]

@[simp]
theorem shift_zero : g.shift 0 = g := by
  refine Gate.ext rfl (funext fun k => ?_)
  simp only [shift_link, zero_add]

@[simp] theorem R_base : g.R.base = g.base := rfl
@[simp] theorem L_base : g.L.base = g.base := rfl
theorem R_link (i) : g.R.link i = g.link (1 + i) := rfl
theorem L_link (i) : g.L.link i = g.link (4 + i) := rfl

@[simp] theorem A_base : g.A.base = g.link 0 := rfl
@[simp] theorem A_target : g.A.link 0 = g.base := rfl

@[simp]
theorem A_A : g.A.A = g := by
  refine Gate.ext rfl (funext fun k => ?_)
  fin_cases k <;> rfl

theorem hex : g.R.A.R = g.A.L.A := by
  refine Gate.ext rfl (funext fun k => ?_)
  fin_cases k <;> rfl

@[simp]
theorem R_L : g.L.R = g := (g.shift_shift 4 1).trans g.shift_zero

@[simp]
theorem L_R : g.R.L = g := (g.shift_shift 1 4).trans g.shift_zero

theorem R_iterate (n) : R^[n] g = g.shift (Fin.ofNat 5 n) := by
  induction n with
  | zero => exact g.shift_zero.symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, R, shift_shift, Fin.ofNat_add]
    rfl

theorem R_five : R^[5] g = g := (g.R_iterate 5).trans g.shift_zero

theorem A_tri (s) : g.A.tri s.flip = g.tri s := by
  cases s <;> exact Finset.insert_comm _ _ _

theorem R_tri : g.R.tri minus = g.tri plus := by
  change ({g.base, g.link 1, g.link 0} : Finset _) = {_, _, _}
  rw [Finset.pair_comm]

theorem L_tri : g.L.tri plus = g.tri minus := by
  simpa using g.L.R_tri.symm

theorem shift_bad (j T) : (g.shift j).Bad T ↔ g.Bad T := by
  simp only [Bad, shift_base, shift_link, ← add_assoc]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨j + i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨-j + i, by simpa using hi⟩

theorem R_bad (T) : g.R.Bad T ↔ g.Bad T := g.shift_bad _ _
theorem L_bad (T) : g.L.Bad T ↔ g.Bad T := g.shift_bad _ _

private theorem A_bad_imp {T} : g.A.Bad T → g.Bad T := by
  let C := Fin 6
  have tail {a b c : C} : ({a, b, c} : Finset C) = {a, c, b} := by rw [Finset.pair_comm]
  have rev {a b c : C} : ({a, b, c} : Finset C) = {c, b, a} := by
    rw [tail, Finset.insert_comm, tail]
  have cycle {a b c : C} : ({a, b, c} : Finset C) = {b, c, a} := by
    rw [Finset.insert_comm, tail]
  rintro ⟨i, rfl | rfl⟩
  · fin_cases i
    · exact ⟨0, .inl (Finset.insert_comm _ _ _)⟩
    · exact ⟨3, .inr rev⟩
    · exact ⟨0, .inr tail⟩
    · exact ⟨3, .inl rev⟩
    · exact ⟨4, .inr cycle.symm⟩
  · fin_cases i
    · exact ⟨2, .inl tail⟩
    · exact ⟨2, .inr cycle⟩
    · exact ⟨1, .inr cycle.symm⟩
    · exact ⟨1, .inl rev⟩
    · exact ⟨4, .inl cycle⟩

theorem A_bad (T) : g.A.Bad T ↔ g.Bad T :=
  ⟨g.A_bad_imp, by simpa only [A_A] using g.A.A_bad_imp (T := T)⟩

private theorem plus_good : ¬g.Bad (g.tri plus) := by
  rintro ⟨i, h | h⟩
  · have hi : g.link i ∈ g.tri plus := by rw [h]; simp
    have hj : g.link (i + 2) ∈ g.tri plus := by rw [h]; simp
    simp [tri, g.ne', g.inj.eq_iff] at hi hj
    exact (by decide : ∀ i : Fin 5, (i = 0 ∨ i = 1) → ¬(i + 2 = 0 ∨ i + 2 = 1)) i hi hj
  · have hm : g.base ∈ g.tri plus := by simp [tri]
    rw [h] at hm
    simp [g.ne] at hm

theorem not_bad_tri (s) : ¬g.Bad (g.tri s) := by
  cases s with
  | plus => exact g.plus_good
  | minus =>
    rw [← g.L_tri, ← g.L_bad]
    exact g.L.plus_good

theorem tri_or_bad (c) (h : c ≠ g.base) (h0 : c ≠ g.link 0) :
    c = g.link 1 ∨ c = g.link 4 ∨ g.Bad {g.base, g.link 0, c} := by
  obtain ⟨i, rfl⟩ := g.exists_link h
  fin_cases i
  · contradiction
  · exact .inl rfl
  · exact .inr (.inr ⟨0, .inl rfl⟩)
  · right; right
    exact ⟨3, .inl (by rw [Finset.pair_comm]; rfl)⟩
  · exact .inr (.inl rfl)

/-- If a non-polar bad triple starts at 0 (contains 0 but not its
predecessor), it must run 0, 1, 2. -/
theorem bad_start {T} (hb : g.Bad T) (hn : g.base ∉ T)
    (h0 : g.link 0 ∈ T) (h4 : g.link 4 ∉ T) :
    g.link 1 ∈ T ∧ g.link 2 ∈ T := by
  rcases hb with ⟨i, rfl | rfl⟩
  · simp at hn
  · clear hn
    revert h0 h4
    simp only [Finset.mem_insert, Finset.mem_singleton, g.inj.eq_iff]
    revert i
    decide

theorem tri_card (s) : (g.tri s).card = 3 := by
  cases s <;> simp [tri, g.ne, g.inj.eq_iff]

theorem tri_ne : g.tri plus ≠ g.tri minus := by
  intro h
  have hm : g.link 1 ∈ g.tri plus := by simp [tri]
  rw [h] at hm
  simp [tri, g.ne', g.inj.eq_iff] at hm

end OAI.Geometry.PlaneColoring.Voices.Gate
