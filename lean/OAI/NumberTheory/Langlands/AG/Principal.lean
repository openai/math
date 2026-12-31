module

public import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.Catenary
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Cut by one equation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

lemma principal_cut {R : Type*} [CommRing R] [IsNoetherianRing R]
    {p q : PrimeSpectrum R} (h : p ≤ q) {a : R}
    (hp : a ∉ p.asIdeal) (hq : a ∈ q.asIdeal) :
    ∃ z, p ⋖ z ∧ z ≤ q ∧ a ∈ z.asIdeal := by
  let S : Set R := p.asIdeal
  have hi : Ideal.span (insert a S) ≤ q.asIdeal :=
    Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨hq, h⟩)
  obtain ⟨P, hP, hPq⟩ := Ideal.exists_minimalPrimes_le hi
  obtain ⟨ha, hps⟩ := Set.insert_subset_iff.mp (Ideal.span_le.mp hP.le)
  refine ⟨⟨P, hP.isPrime⟩, ⟨show p.asIdeal < P from ?_, ?_⟩, hPq, ha⟩
  · exact lt_of_le_not_ge hps (fun e => hp (e ha))
  · intro r hr hr'
    have hy := Ideal.mem_minimalPrimes_span_of_mem_minimalPrimes_span_insert
      (show r.asIdeal < P from hr') a S hP S hr.le
      (fun _ h => Ideal.le_radical (Ideal.subset_span (.inr h)))
    exact hr.not_ge (hy.2 ⟨p.isPrime, Ideal.span_le.mpr le_rfl⟩ hr.le)

variable {k : Type} [Field k] {X : Space k} {A : CommAlgCat.{0} k}

lemma LocallyFiniteType.cut (hf : LocallyFiniteType (toPt X))
    {x y : X.Pt} (h : x ≤ y) {Z : Set X.Pt} (hx : x ∉ Z) (hy : y ∈ Z)
    {s : X A} (hs : IsChart s) (hs' : y ∈ Set.range (point s))
    (a : A) (ha : ∀ p, point s p ∈ Z ↔ a ∈ p.asIdeal) :
    ∃ z ∈ Z, x ≤ z ∧ z ≤ y ∧ dimCl x = dimCl z + 1 := by
  have := hf.finiteType_chart hs
  have := Algebra.FiniteType.isNoetherianRing k A
  have ho : IsOpen (Set.range (point s)) := by
    rw [← range_ptMap_ofPoint]
    exact hs.isOpen
  obtain ⟨p, rfl⟩ := Specializes.mem_open h ho hs'
  obtain ⟨q, rfl⟩ := hs'
  have e {p q} : point s p ≤ point s q ↔ p ≤ q :=
    (chart_ptEmbedding hs).isInducing.specializes_iff.trans
      (PrimeSpectrum.le_iff_specializes _ _).symm
  rw [ha] at hx hy
  obtain ⟨z, c, hz, haz⟩ := principal_cut (e.mp h) hx hy
  refine ⟨point s z, (ha z).mpr haz, e.mpr c.lt.le, e.mpr hz, ?_⟩
  have dim := hf.locallyFiniteExpansion.toBase.chart_dimCl (Field.toIsField k) hs
  rw [dim, dim]
  exact (Algebra.FiniteType.finiteExpansion k A).coheight_of_covBy c

end OAI.NumberTheory.Langlands.AG
