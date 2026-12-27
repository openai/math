module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PencilDefs

/-!
# A small universe of pencils

Capture a set of isomorphism-class representatives, by specifying a small collection
of allowed field types. Any pencil can be coded up to equivalence: the generator set
is finite and the point set countably infinite.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Pencil

open scoped PowerSeries

local notation "𝕂" => AlgebraicClosure ℚ

/-- Supported small universe of generator and point sets. -/
@[expose] def Coded (P : Pencil) : Prop :=
  (P.Gen = Unit ∨ ∃ n, P.Gen = Fin n) ∧ P.Point = Option 𝕂

private def alphabet : Option ℕ → Type
  | none => Unit
  | some n => Fin n

private structure Code where
  size : Option ℕ
  fin : Fintype (alphabet size)
  unit : alphabet size
  start : alphabet size → ℕ
  table : alphabet size → alphabet size → PencilMon (alphabet size) →₀ 𝕂
  tGen : Option 𝕂 → alphabet size → 𝕂⟦X⟧
  tX : Option 𝕂 → 𝕂⟦X⟧
  tY : Option 𝕂 → 𝕂⟦X⟧

private def Code.data (c : Code) : PencilData :=
  @PencilData.mk (alphabet c.size) c.fin c.unit c.start c.table (Option 𝕂) c.tGen c.tX c.tY
    inferInstance

private def decode : {c : Code // c.data.Good} → {P : Pencil // P.Coded} :=
  fun ⟨c, gc⟩ => ⟨⟨c.data, gc⟩, by
    refine ⟨?_, rfl⟩
    change alphabet c.size = Unit ∨ ∃ n, alphabet c.size = Fin n
    cases c.size with
    | none => exact Or.inl rfl
    | some n => exact Or.inr ⟨n, rfl⟩⟩

instance : Small.{0} {P : Pencil // P.Coded} := by
  apply small_of_surjective (f := decode)
  rintro ⟨⟨@⟨G, fin, e, s, m, X, g, x, y, ne⟩, h⟩, hc⟩
  obtain ⟨n, hn⟩ : ∃ n, G = alphabet n := by
    rcases hc.1 with h' | ⟨n, h'⟩
    · exact ⟨none, h'⟩
    · exact ⟨some n, h'⟩
  have hX : X = Option 𝕂 := hc.2
  subst G
  subst X
  exact ⟨⟨⟨n, fin, e, s, m, g, x, y⟩, h⟩, rfl⟩

end Pencil

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
