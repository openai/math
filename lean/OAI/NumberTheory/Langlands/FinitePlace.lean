module

public import OAI.NumberTheory.Langlands.FiniteUnits
public import OAI.NumberTheory.Langlands.Uniformizer

/-!
# Finite places and integral units
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

theorem FinPlace.mem_ringUnits_iff_ordInt (v : FinPlace K) (x : v.Compˣ) :
    x ∈ v.toPlace.ringUnits ↔ ordInt x.val = 0 := by
  rw [v.mem_ringUnits, ← ord_eq_zero, ← coe_ordInt x.ne_zero]
  exact WithTop.coe_eq_zero

theorem FinPlace.mem_ringUnits_iff_ordHom (v : FinPlace K) (x : v.Compˣ) :
    x ∈ v.toPlace.ringUnits ↔ ordHom _ x = 1 :=
  v.mem_ringUnits_iff_ordInt x

theorem Idele.single_mem_finiteUnits (v : FinPlace K) (x : v.Compˣ) :
    Idele.single v.toPlace x ∈ Idele.finiteUnits K ↔ x ∈ v.toPlace.ringUnits := by
  rw [Idele.mem_finiteUnits]
  constructor
  · intro h
    simpa using h.1 v
  · intro h
    constructor
    · intro w
      rcases eq_or_ne w v with rfl | hw
      · simpa using h
      · have : w.toPlace ≠ v.toPlace := mt Place.finite.inj hw
        simp [this]
    · exact fun _ => Idele.single_of_ne (by intro h; cases h) _

end OAI.NumberTheory.Langlands
