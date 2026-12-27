module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Sharp

/-!
# Valuation on the residue field of a coarsening
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open IsLocalRing

namespace BSD.P4.Disk.Pairs

variable {F : Type} [Field F] {U R : ValuationSubring F}

/-- Residue of a coarsening, restricted to finer integers. -/
def red (h : U ≤ R) : U →+* ResidueField R := (residue R).comp (U.inclusion R h)

def induced (h : U ≤ R) : ValuationSubring (ResidueField R) where
  toSubring := (red h).range
  mem_or_inv_mem' x := by
    obtain ⟨x,rfl⟩ := residue_surjective x
    by_cases hx : (x : F) ∈ U
    · exact .inl ⟨⟨_,hx⟩,rfl⟩
    right
    have h0 : (x : F) ≠ 0 := fun e => hx (by rw [e]; exact U.zero_mem)
    let y : U := ⟨_,(U.mem_or_inv_mem _).resolve_left hx⟩
    have e : x * U.inclusion R h y = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    have e' := congrArg (residue R) e
    rw [map_mul, map_one] at e'
    exact ⟨y,(inv_eq_of_mul_eq_one_right e').symm⟩

lemma mem_induced (h : U ≤ R) (x : R) : residue R x ∈ induced h ↔ (x : F) ∈ U := by
  refine ⟨?_, fun hx => ⟨⟨_,hx⟩,rfl⟩⟩
  rintro ⟨y,hy⟩
  have hm : x - U.inclusion R h y ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hy.symm
  have hm' : (x : F) - y ∈ U := ValuationSubring.nonunits_subset
    (ValuationSubring.nonunits_le_nonunits.mpr h
      (ValuationSubring.coe_mem_nonunits_iff.mpr hm))
  simpa using add_mem hm' y.property

lemma contained_field (h : U ≤ R) (P : Subring U)
    (hp : ∀ z ∈ P, z ∈ maximalIdeal U → red h z = 0) :
    ∃ L : Subfield (ResidueField R),
      (∀ z ∈ P, red h z ∈ L) ∧ (∀ z ∈ L, z ∈ induced h) := by
  let Q := P.map (red h)
  refine ⟨Subfield.closure (Q : Set _), fun z hz => Subfield.subset_closure (show _ ∈ Q from ⟨z,hz,rfl⟩), ?_⟩
  intro z hz
  rw [Subfield.mem_closure_iff, Subring.closure_eq] at hz
  rcases hz with ⟨_,⟨x,_,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  by_cases yu : IsUnit y
  · obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp yu
    refine ⟨x*w, ?_⟩
    have e := congrArg (red h) hw
    rw [map_mul, map_one] at e
    rw [map_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right e]
  · rw [hp _ hy yu, div_zero]
    exact (induced h).zero_mem

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
