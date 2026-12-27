module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Rings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window.Realization

/-! Existence of the Glow coefficient rings. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open BSD.Common.Hodge

theorem disc_exists {p : Nat.Primes} (K : Base p) (b : K) (hb : b ≠ 0) (hb' : ‖b‖ < 1) :
    Nonempty (ColumnDisc K b) := by
  exact Window.exists_disc K b hb hb'

theorem screen_for {p : Nat.Primes} {K : Base p} {b : K} (D : ColumnDisc K b) (h : ℕ) :
    ∃ s : Screen K h b, s.D = D := by
  exact Window.exists_square D h

theorem screen_exists {p : Nat.Primes} (K : Base p) (h : ℕ) (b : K)
    (hb : b ≠ 0) (hb' : ‖b‖ < 1) : Nonempty (Screen K h b) := by
  obtain ⟨D⟩ := disc_exists K b hb hb'
  obtain ⟨s, -⟩ := screen_for D h
  exact ⟨s⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
