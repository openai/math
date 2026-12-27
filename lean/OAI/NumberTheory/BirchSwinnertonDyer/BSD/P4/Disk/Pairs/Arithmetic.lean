module

public import OAI.NumberTheory.BirchSwinnertonDyer.Descends
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Witt vectors, lattices and valuation rings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

variable {p : ℕ} [Fact p.Prime]
variable {C K : Type} [Field C] [Field K]
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Bundled inclusion. -/
abbrev incl (O : ValuationSubring C) : O →+* C := O.subtype

abbrev W := WittVector
abbrev wm (f : R →+* S) : W p R →+* W p S := WittVector.map f
abbrev wi (O : ValuationSubring C) : W p O →+* W p C := wm (incl O)

lemma wm_coeff (f : R →+* S) (x : W p R) (n : ℕ) :
    (wm f x).coeff n = f (x.coeff n) := rfl

lemma wm_comp (f : R →+* S) (g : S →+* T) :
    (wm (p := p) g).comp (wm f) = wm (g.comp f) := rfl

lemma mem_wm (f : R →+* S) (x : W p S) :
    x ∈ Set.range (wm f) ↔ ∀ n, x.coeff n ∈ Set.range f := by
  constructor
  · rintro ⟨y,rfl⟩ n
    exact ⟨y.coeff n,rfl⟩
  · intro h
    choose y hy using h
    exact ⟨WittVector.mk p y, WittVector.ext hy⟩

lemma mem_wi (O : ValuationSubring C) (x : W p C) :
    x ∈ Set.range (wi O) ↔ ∀ n, x.coeff n ∈ O := by
  refine (mem_wm ..).trans (forall_congr' fun n => ⟨?_, fun h => ⟨⟨_,h⟩,rfl⟩⟩)
  rintro ⟨y,hy⟩
  rw [← hy]
  exact y.property

lemma wi_inj (O : ValuationSubring C) : Function.Injective (wi (p := p) O) :=
  WittVector.map_injective _ Subtype.val_injective

lemma wUnit [CharP R p] (x : W p R) :
    IsUnit x ↔ IsUnit (x.coeff 0) :=
  ⟨fun h => h.map WittVector.constantCoeff, fun h =>
    (WittVector.mkUnit (A := x) (a := h.unit) rfl).isUnit⟩

variable {ι : Type}

lemma descW (O : ValuationSubring C) (M : Matrix ι ι (W p C)) :
    M.Descends (wi O) ↔ ∀ i j n, (M i j).coeff n ∈ O :=
  ⟨fun h i j => (mem_wi ..).mp (h.entry i j),
   fun h => Matrix.Descends.of_entry fun i j => (mem_wi ..).mpr (h i j)⟩

lemma descW_map {O : ValuationSubring C} {V : ValuationSubring K}
    (f : C →+* K) (hf : ∀ x ∈ O, f x ∈ V) {M : Matrix ι ι (W p C)}
    (h : M.Descends (wi O)) : (M.map (wm f)).Descends (wi V) :=
  (descW ..).mpr fun i j n => hf _ ((descW ..).mp h i j n)

lemma descW_reflect {O : ValuationSubring C} {V : ValuationSubring K}
    (f : C →+* K) (hf : ∀ x, f x ∈ V → x ∈ O) {M : Matrix ι ι (W p C)}
    (h : (M.map (wm f)).Descends (wi V)) : M.Descends (wi O) :=
  (descW ..).mpr fun i j n => hf _ ((descW ..).mp h i j n)

variable [Fintype ι] [DecidableEq ι]

lemma sameW (O : ValuationSubring C) {A B : MIso ι ι (W p C)}
    (h : (A.inv * B.val).Descends (wi O))
    (k : (B.inv * A.val).Descends (wi O)) : A.SameLattice (wi O) B :=
  MIso.Descends.of_injective (wi_inj _) h k

lemma sameW_map {O : ValuationSubring C} {V : ValuationSubring K}
    (f : C →+* K) (hf : ∀ x ∈ O, f x ∈ V) {A B : MIso ι ι (W p C)}
    (h : A.SameLattice (wi O) B) :
    (A.map (wm f)).SameLattice (wi V) (B.map (wm f)) := by
  apply sameW
  · simpa only [MIso.inv_map, MIso.val_map, Matrix.map_mul] using descW_map f hf h.val
  · simpa only [MIso.inv_map, MIso.val_map, Matrix.map_mul] using descW_map f hf h.symm.val

lemma sameW_reflect {O : ValuationSubring C} {V : ValuationSubring K}
    (f : C →+* K) (hf : ∀ x, f x ∈ V → x ∈ O) {A B : MIso ι ι (W p C)}
    (h : (A.map (wm f)).SameLattice (wi V) (B.map (wm f))) :
    A.SameLattice (wi O) B := by
  apply sameW
  · apply descW_reflect f hf
    rw [Matrix.map_mul]; exact h.val
  · apply descW_reflect f hf
    rw [Matrix.map_mul]; exact h.symm.val

/-- Extending the coefficient field reflects invertibility. -/
lemma descW_iso [CharP C p] (f : C →+* K) (A : MIso ι ι (W p K))
    (h : A.val.Descends (wm f)) : A.Descends (wm f) := by
  obtain ⟨M,hM⟩ := h
  suffices IsUnit M from ⟨MIso.ofIsUnit M this, MIso.ext hM⟩
  rw [Matrix.isUnit_iff_isUnit_det, wUnit]
  have hd : IsUnit (wm f M.det) := by
    rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
    exact show IsUnit (M.map (wm f)) from hM.symm ▸ A.isUnit_val
  have hn : f (M.det.coeff 0) ≠ 0 := (hd.map WittVector.constantCoeff).ne_zero
  exact isUnit_iff_ne_zero.mpr (ne_zero_of_map hn)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
