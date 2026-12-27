module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Arithmetic
public import Mathlib.Order.Filter.FilterProduct

/-!
# Valuation rings in ultrapowers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter IsLocalRing

namespace BSD.P4.Disk.Pairs

variable {C K : Type} [Field C] [Field K]
variable {R S : Type} [CommRing R] [CommRing S]
variable {J : Type} (u : Ultrafilter J)

/-- Ultrapower. -/
abbrev Up (A : Type) := Germ u.toFilter A

def diag : R →+* Up u R where
  toFun := Germ.const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def upMap (f : R →+* S) : Up u R →+* Up u S where
  toFun := Germ.map f
  map_zero' := congrArg (diag u) (map_zero f)
  map_one' := congrArg (diag u) (map_one f)
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i => map_add f (x i) (y i))
  map_mul' := by
    rintro ⟨x⟩ ⟨y⟩
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i => map_mul f (x i) (y i))

lemma upMap_diag (f : R →+* S) (x : R) : upMap u f (diag u x) = diag u (f x) := rfl

lemma upMap_inj (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (upMap u f) := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact Germ.coe_eq.mpr ((Germ.coe_eq.mp h).mono fun _ hi => hf hi)

section
variable (O : ValuationSubring C)

private lemma memUp (x : J → C) :
    (x : Up u C) ∈ Set.range (upMap u (incl O)) ↔ ∀ᶠ i in u.toFilter, x i ∈ O := by
  classical
  constructor
  · rintro ⟨⟨y⟩,h⟩
    exact (Germ.coe_eq.mp h).mono fun i hi => hi ▸ (y i).property
  · intro h
    let y (i : J) : O := if hi : x i ∈ O then ⟨_,hi⟩ else 0
    exact ⟨y, Germ.coe_eq.mpr (h.mono fun i hi => by simp [y,hi])⟩

/-- Valuation ring in an ultrapower. -/
def upVal : ValuationSubring (Up u C) where
  toSubring := (upMap u (incl O)).range
  mem_or_inv_mem' := by
    rintro ⟨x⟩
    exact (or_congr (memUp u O x) (memUp u O x⁻¹)).mpr
      (Ultrafilter.eventually_or.mp (Eventually.of_forall fun i => O.mem_or_inv_mem _))

lemma mem_up (x : J → C) :
    (x : Up u C) ∈ upVal u O ↔ ∀ᶠ i in u.toFilter, x i ∈ O :=
  memUp ..

lemma mem_upVal (x : Up u C) :
    x ∈ upVal u O ↔ x ∈ Set.range (upMap u (incl O)) := Iff.rfl

lemma diag_mem (x : C) : diag u x ∈ upVal u O ↔ x ∈ O :=
  (mem_up ..).trans eventually_const

end

lemma upMap_mem {O : ValuationSubring C} {V : ValuationSubring K}
    (f : C →+* K) (hf : ∀ x ∈ O, f x ∈ V) (x : Up u C)
    (hx : x ∈ upVal u O) : upMap u f x ∈ upVal u V := by
  obtain ⟨x⟩ := x
  exact (mem_up ..).mpr (((mem_up ..).mp hx).mono fun _ => hf _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
