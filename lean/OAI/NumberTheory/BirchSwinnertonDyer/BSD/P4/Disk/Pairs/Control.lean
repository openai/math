module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Reduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Orbit.Orbit
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Control through coarsening
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open IsLocalRing

namespace BSD.P4.Disk.Pairs

lemma scaleMap {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (d : R) (M : Matrix ι ι R) :
    (d • M).map f = f d • M.map f :=
  Matrix.ext fun _ _ => map_mul f ..

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

section
variable {R S : Type} [CommRing R] [CommRing S]

omit [Fact p.Prime] in
def Strong (d : W p R) : Prop := ∃ n, IsUnit (d.coeff n)

lemma Strong.map (f : R →+* S) {d : W p R} (h : Strong d) : Strong (wm f d) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn.map f⟩

lemma Strong.ne [Nontrivial R] {d : W p R} (h : Strong d) : d ≠ 0 := by
  rintro rfl
  obtain ⟨n,hn⟩ := h
  exact hn.ne_zero (WittVector.zero_coeff ..)

/-- A Frobenius equation on T. -/
def Equation (d : W p R) (A T B : Matrix ι ι (W p R)) : Prop :=
  d • T.map phi = A * T * B

variable {d : W p R} {A T B : Matrix ι ι (W p R)}

lemma Equation.map (f : R →+* S) (h : Equation d A T B) :
    Equation (wm f d) (A.map (wm f)) (T.map (wm f)) (B.map (wm f)) := by
  unfold Equation
  rw [← wm_phi_matrix, ← scaleMap, ← Matrix.map_mul, ← Matrix.map_mul, h]

lemma Equation.reflect (f : R →+* S) (hf : Function.Injective f)
    (h : Equation (wm f d) (A.map (wm f)) (T.map (wm f)) (B.map (wm f))) :
    Equation d A T B := by
  apply Matrix.map_injective (WittVector.map_injective _ hf)
  change (_ : Matrix ι ι (W p R)).map (wm f) = Matrix.map _ (wm f)
  rw [scaleMap, wm_phi_matrix, Matrix.map_mul, Matrix.map_mul]
  exact h

end

private lemma integral_mem {E : Type} [Field E] (U : ValuationSubring E)
    (L : Subfield E) (h : ∀ z ∈ L, z ∈ U) {z : E} (hz : IsIntegral L z) : z ∈ U := by
  let := ((algebraMap (↥L) E).codRestrict U fun x => h x x.property).toAlgebra
  have : IsScalarTower L U E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hz.tower_top (A := U))
  exact y.property

variable {F V : Type} [Field F] [CommRing V] [CharP F p]
    {U R : ValuationSubring F}

lemma control (h : U ≤ R) (L : Subfield (ResidueField R))
    (hl : ∀ z ∈ L, z ∈ induced h)
    (x y : V →+* U) (hx : ∀ z, red h (x z) ∈ L) (hy : ∀ z, red h (y z) ∈ L)
    (d : W p V) (hd : Strong d) (A B : Matrix ι ι (W p V))
    (T : Matrix ι ι (W p F)) (coarse : T.Descends (wi R))
    (eqn : Equation (wm ((incl U).comp x) d)
      (A.map (wm ((incl U).comp x))) T (B.map (wm ((incl U).comp y)))) :
    T.Descends (wi U) := by
  let x' := (U.inclusion R h).comp x
  let y' := (U.inclusion R h).comp y
  obtain ⟨T,rfl⟩ := coarse
  have e : Equation (wm x' d) (A.map (wm x')) T (B.map (wm y')) :=
    Equation.reflect (incl R) Subtype.val_injective eqn
  have r : Equation (wm ((red h).comp x) d)
      (A.map (wm ((red h).comp x))) (T.map (wm (residue R))) (B.map (wm ((red h).comp y))) :=
    e.map (residue R)
  have : CharP R p := (incl R).charP Subtype.val_injective _
  have : CharP (ResidueField R) p :=
    CharP.of_ringHom_of_ne_zero (residue R) p (Fact.out (p := p.Prime)).ne_zero
  let X := ((red h).comp x).codRestrict L hx
  let Y := ((red h).comp y).codRestrict L hy
  refine (descW ..).mpr fun i j n => (mem_induced h ((T i j).coeff n)).mp ?_
  apply integral_mem _ L hl
  exact Orbit.algebraic _ _ _ _ (hd.map _).ne r ⟨A.map (wm X),rfl⟩
    ⟨B.map (wm Y),rfl⟩ ⟨wm X d,rfl⟩ i j n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
