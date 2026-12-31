module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star.Buffer

/-!
# A full star supplies surjectivity of `polar`
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Supply

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

theorem star_surjective (s : c.Star) (i : ℕ) (t : c.Color)
    (fc : Col → c.Color) (h : ∀ j, fc (i,s.name j) = s.color t j) :
    Function.Surjective (c.polar (fun a : s.face i => fc a)) := by
  intro v
  let z (j) := v j / c.len t j
  let f (a : Col) := s.correction z (s.idx a.2)
  refine ⟨fun a => f a.1, ?_⟩
  funext j
  let term (a : Col) := f a * c.len (fc a) j
  change ∑ a ∈ (s.face i).attach, term a = v j
  rw [Finset.sum_attach _ term, s.sum_face]
  calc
    _ = c.polar (s.color t) (s.correction z) j := by
      simp [term, f, h, ClockData.polar]
    _ = v j := by
      rw [s.polar_correction]
      exact div_mul_cancel₀ _ (c.len_pos t j).ne'

omit [Fintype Leg] in
theorem larger {G H : Face} {fc : Col → c.Color} (sub : G ⊆ H)
    (h : Function.Surjective (c.polar (fun a : G => fc a))) :
    Function.Surjective (c.polar (fun a : H => fc a)) := by
  classical
  intro v
  obtain ⟨u,rfl⟩ := h v
  let f (a : Col) := if ha : a ∈ G then u ⟨a,ha⟩ else 0
  refine ⟨fun a => f a, ?_⟩
  funext j
  let L (a : Col) := c.len (fc a) j
  let term (a : Col) := f a * L a
  change ∑ a ∈ H.attach, term a = ∑ a ∈ G.attach, u a * L a
  have zero : ∀ a ∈ H, a ∉ G → term a = 0 := by
    intro a ha hx
    simp [term, f, hx]
  rw [Finset.sum_attach _ term, ← Finset.sum_subset sub zero, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [term, f, a.2]

theorem hasStar {s : c.Star} {i : ℕ} (t : c.Color)
    {fc : Col → c.Color} {G : Face}
    (sub : s.face i ⊆ G)
    (h : ∀ j, fc (i,s.name j) = s.color t j) :
    Function.Surjective (c.polar (fun a : G => fc a)) :=
  larger sub (star_surjective _ _ t _ h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
