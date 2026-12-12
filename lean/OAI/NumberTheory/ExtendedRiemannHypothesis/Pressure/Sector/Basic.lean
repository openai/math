module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Defs

/-!
# Sector rates and optimizing over sectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} (a : Graded K L X I)
    {n : ℕ} {d : Deg X I}

theorem sector_apply [CommMonoid K] (z : (Fin n → L) × Word n d) :
    a.sector n d z = ∏ i, a.coeff (z.1 i) (z.2 i) := rfl

/-- Scalar change for all sectors (e.g., extension or reduction). -/
theorem sector_map {K' : Type} [CommMonoid K] [CommMonoid K']
    {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (b : Graded K' L X I) (φ : F)
    (h : ∀ l d, b.coeff l d = φ (a.coeff l d))
    (z : (Fin n → L) × Word n d) :
    b.sector n d z = φ (a.sector n d z) := by
  simp only [sector_apply, h, map_prod]

variable [Finite X] [Finite I]

theorem degreeView_separates : a.degreeView.Separates := by
  intro d e h
  exact Prod.ext (Finsupp.ext fun x => (h (a.row x)).1 x rfl)
    (Finsupp.ext fun i => (h (a.tap i)).2 i rfl)

theorem sectorView_separates (n : ℕ) (d : Deg X I) :
    (a.sectorView n d).Separates := by
  intro x y h
  exact Prod.ext
    (funext fun i => ((h 0).1 i).2 rfl)
    (Word.ext fun i => a.degreeView_separates (fun s => (h s).2 i))

variable [Field K] [Finite L] {v : AbsoluteValue K ℝ}

/-- Upper bound from a bound on all nonzero sectors. -/
theorem pressure_le {p : PlanePrice v} {e : EReal}
    (h : ∀ n, 0 < n → ∀ d, a.sector n d ≠ 0 → (a.rate p n d : EReal) ≤ e) :
    a.pressure p ≤ e := by
  simpa only [pressure, iSup_le_iff] using h

theorem lt_pressure_iff {p : PlanePrice v} {e : EReal} :
    e < a.pressure p ↔
    ∃ n : ℕ, 0 < n ∧ ∃ d : Deg X I, a.sector n d ≠ 0 ∧ e < a.rate p n d := by
  simp only [pressure, lt_iSup_iff, exists_prop]

theorem rate_le_pressure (p : PlanePrice v) (hn : 0 < n) (h : a.sector n d ≠ 0) :
    (a.rate p n d : EReal) ≤ a.pressure p := by
  exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le d (le_iSup_of_le h le_rfl)))

theorem pressure_eq_bot (p : PlanePrice v) :
    a.pressure p = ⊥ ↔ a.coeff = 0 := by
  constructor
  · intro h
    funext l d
    have hs : a.sector 1 d = 0 := by
      by_contra hne
      have := a.rate_le_pressure p (by decide) hne
      rw [h, le_bot_iff] at this
      exact EReal.coe_ne_bot _ this
    simpa [sector_apply] using congrFun hs (fun _ => l, ⟨fun _ => d, by simp⟩)
  · intro h
    apply le_bot_iff.mp
    apply pressure_le
    intro n hn d hs
    exfalso
    apply hs
    funext z
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (by rw [h]; rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
