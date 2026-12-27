module

public import Mathlib
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticSymphony

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

/-- Every finite abelian p-group occurs as the full p-primary component
of the Tate–Shafarevich group of an abelian variety over ℚ.
The quotient Z/B is the group of everywhere locally trivial continuous
1-cocycles modulo coboundaries. -/
theorem prescribed_sha (p : Nat.Primes) (D : Type) [AddCommGroup D] [Finite D]
    (hD : ∃ n : ℕ, Nat.card D = p.val ^ n) :
    ∃ A : Points ℚ, A.IsAV ∧ Nonempty (Completions ℚ) ∧
      ∀ C : Completions ℚ, ∃ (Z : AddSubgroup (Galois ℚ → A.geom)) (B : AddSubgroup Z),
        (∀ z, z ∈ Z ↔ LocallySplit A C z) ∧
        (∀ z : Z, z ∈ B ↔ ∃ x : A.geom, ∀ σ, z.val σ = A.act σ x - x) ∧
        Nonempty (D ≃+ AddCommGroup.primaryComponent (Z ⧸ B) p.val) := by
  obtain ⟨_, h⟩ := Quintic.symphony
  obtain ⟨_, _, A, _, _, _, hA, _, iso⟩ := h.norm.realization p D hD
  refine ⟨A, hA, Completions.nonempty ℚ, fun C =>
    ⟨Sel.cocycles A C ⊤, Sel.boundaries A C ⊤, ?_, ?_, iso C⟩⟩
  · exact fun _ => ⟨fun hz => hz.1, fun hz => ⟨hz, fun _ => trivial⟩⟩
  · exact fun _ => ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, trivial, hx⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
