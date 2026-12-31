module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Motion
public import OAI.NumberTheory.Langlands.FiniteUnits
import OAI.NumberTheory.Langlands.ProductFormula

/-! Veil in the Picard group: finite units away from banned primes. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

variable (E : Type) [Field E] [NumberField E] (S : Finset Nat.Primes)

@[expose]
noncomputable def veil : Subgroup (IdeleClass E) :=
  (Idele.finiteUnitsOutside ({v : FinPlace E | v.p ∈ S}.image FinPlace.toPlace)).map
    (IdeleClass.mk E)

lemma compact_veil : IsCompact (veil E S : Set (IdeleClass E)) :=
  (Idele.isCompact_finiteUnitsOutside _).image (IdeleClass.mk E).continuous

variable {E S} {z : IdeleClass E}

lemma mem_veil : z ∈ veil E S ↔ ∃ x, Quiet S x ∧ IdeleClass.mk E x = z := by
  constructor
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    exact ⟨x, ⟨hx, fun v hv => h _ (not_not.mpr ⟨v,hv,rfl⟩)⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ⟨hx.unit, ?_⟩, rfl⟩
    intro p hp
    obtain ⟨v,hv,rfl⟩ := Set.notMem_compl_iff.mp hp
    exact hx.bad v hv

lemma time_veil (hz : z ∈ veil E S) : IdeleClass.time E z = 1 := by
  obtain ⟨x,hx,rfl⟩ := mem_veil.mp hz
  rw [IdeleClass.time_mk, ← Idele.mem_modOne_iff_time]
  exact Idele.finiteUnits_le_modOne E hx.unit


lemma single_mem_veil (v : FinPlace E) (hv : v.p ∉ S) (x : v.Compˣ)
    (h : IdeleClass.time E (IdeleClass.single v.toPlace x) = 1) :
    IdeleClass.single v.toPlace x ∈ veil E S := by
  rw [← IdeleClass.mk_single] at *
  rw [IdeleClass.time_mk, ← Idele.mem_modOne_iff_time, Idele.mem_modOne,
    Idele.modulus_single] at h
  refine mem_veil.mpr ⟨_, ⟨Idele.mem_finiteUnits.mpr ⟨?_,?_⟩, ?_⟩, rfl⟩
  · intro u
    by_cases e : u.toPlace = v.toPlace
    · cases e
      rw [Idele.single_same]
      exact (v.mem_ringUnits_iff_modulusUnits _).mpr h
    · rw [Idele.single_of_ne e]
      exact one_mem _
  · intro u
    exact Idele.single_of_ne (by intro e; cases e) _
  · intro u hu
    exact Idele.single_of_ne (by intro e; cases e; contradiction) _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
