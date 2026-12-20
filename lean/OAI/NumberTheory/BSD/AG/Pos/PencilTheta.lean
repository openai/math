module
public import OAI.NumberTheory.BSD.AG.Pos.GeneratedTheta

/-! Expose the pencil used for generation in degree three. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)

variable (E : Geo)

open Classical in
@[irreducible]
def pencilThree : Line.Pencil ((3 : ℕ) • θ E) :=
  if h : CoordAPI ∧ ThetaSpec (θ E) (Z E) (X E) (Y E) then
    { s := Z E ^ 3
      t := Y E
      hs := h.2.section_z.pow 3
      ht := h.2.section_y
      gen x := by
        have := h.1
        by_cases hz : IsUnit (Z E x)
        · exact Or.inl (hz.pow 3)
        · right
          obtain ⟨hx,e⟩ := (coord x).nonunit hz
          rw [e]
          exact hx.neg }
  else
    have hθ : θ E = 0 := (θ_cases E).resolve_left h
    { s := 1
      t := 1
      hs := by rw [hθ, smul_zero]; exact .one
      ht := by rw [hθ, smul_zero]; exact .one
      gen _ := Or.inl isUnit_one }

theorem pencilThree_s [CoordAPI] [ThetaAPI] : (pencilThree E).s = Z E ^ 3 := by
  rw [pencilThree, dite_eq_left ⟨‹_›, ThetaAPI.spec E⟩]

theorem pencilThree_t [CoordAPI] [ThetaAPI] : (pencilThree E).t = Y E := by
  rw [pencilThree, dite_eq_left ⟨‹_›, ThetaAPI.spec E⟩]

theorem generated_nsmul {n : ℕ} (hn : 2 ≤ n) : (n • θ E).Generated := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl|rfl|h
    · exact generated_two E
    · exact generated_three E
    · rw [← Nat.sub_add_cancel hn, add_nsmul]
      exact (ih _ (by omega) (by omega)).add (generated_two E)

end OAI.NumberTheory.BSD.AG.Curve
