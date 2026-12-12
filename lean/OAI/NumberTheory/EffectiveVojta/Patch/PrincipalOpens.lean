module

public import OAI.NumberTheory.EffectiveVojta.AffinePatchCover
public import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Principal opens on an affine patch

The nonvanishing loci of coded polynomials form a basis on the patch. Testing
all those that contain the generic point therefore detects genericity.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Patch

variable {X : Scheme.{0}}

/-- Finite polynomial test for membership in a closed set on a patch. -/
lemma exists_equations {R : Type} [CommRing R] {π : X ⟶ Sp R} (P : Patch π)
    [TopologicalSpace.NoetherianSpace X] (Z : Set X) (hZ : IsClosed Z) :
    ∃ B : List (MvPolynomial (Fin P.n) R), ∀ x ∈ P.U,
      x ∈ Z ↔ ∀ b ∈ B, ¬ IsUnit (P.eval b x) := by
  let V : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  let ι := {p // P.U ⊓ X.unitOpen (P.eval p) ≤ V}
  have hk := TopologicalSpace.NoetherianSpace.isCompact ((P.U ⊓ V : X.Opens) : Set X)
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover
    (fun i : ι => (X.unitOpen (P.eval i.1) : Set X))
    (fun i => (X.unitOpen (P.eval i.1)).isOpen) (by
      intro x hx
      obtain ⟨p, hp, hp'⟩ := P.chart.exists_eval_unitOpen hx.1 V hx.2
      exact Set.mem_iUnion.mpr ⟨⟨p, hp'⟩, hp⟩)
  refine ⟨s.toList.map (fun i => i.1), fun x hx => ⟨?_, ?_⟩⟩
  · intro hz p hp h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    exact i.2 ⟨hx, (P.chart.reg_eval _ _ hx).mem_unitOpen.mpr h⟩ hz
  · intro h
    by_contra hz
    obtain ⟨i, hi, him⟩ := Set.mem_iUnion₂.mp (hs ⟨hx, hz⟩)
    exact h _ (List.mem_map_of_mem (Finset.mem_toList.mpr hi))
      (Scheme.isUnit_of_mem_unitOpen him)

variable {K : Type} [Field K] {π : X ⟶ Sp K} (P : Patch π)

lemma isUnit_eval (α : K) (p : Poly) {F : Type} [Field F] [Algebra K F]
    {x : X.pt F} (h : π.pt x = Sp.pt (algebraMap K F)) :
    IsUnit (P.eval (p.val α P.n) x.support) ↔
      p.eval (algebraMap K F α) (P.coord x) ≠ 0 := by
  rw [coord, p.eval_ofFn, ← P.eval_ev h, Scheme.pt.eval_def,
    ← isUnit_iff_ne_zero, isUnit_map_iff]

lemma mem_outside (α : K) (p : Poly) {F : Type} [Field F] [Algebra K F]
    {x : X.pt F} (h : π.pt x = Sp.pt (algebraMap K F)) :
    x.support ∈ P.outside α p ↔
    x.support ∈ P.U ∧ p.eval (algebraMap K F α) (P.coord x) ≠ 0 := by
  exact and_congr_right fun hx =>
    (P.chart.reg_eval _ _ hx).mem_unitOpen.trans (P.isUnit_eval α p h)

variable [NumberField K] {k : Coeff} {α : K}

lemma exists_outside_le (hα : k.Represents α)
    {x : X} (hx : x ∈ P.U) {V : X.Opens} (hv : x ∈ V) :
    ∃ p : Poly, x ∈ P.outside α p ∧ P.outside α p ≤ V := by
  obtain ⟨q, hu, h⟩ := P.chart.exists_eval_unitOpen hx V hv
  obtain ⟨p, rfl⟩ := Poly.val_surjective hα P.n q
  exact ⟨p, ⟨hx, hu⟩, h⟩

lemma eq_genericPoint [IrreducibleSpace X] (hα : k.Represents α)
    (hU : genericPoint X ∈ P.U) {x : X}
    (h : ∀ p, genericPoint X ∈ P.outside α p → x ∈ P.outside α p) :
    x = genericPoint X := by
  have h' : x ⤳ genericPoint X := specializes_iff_forall_open.mpr fun s hs hx => by
    obtain ⟨p, hp, hp'⟩ := P.exists_outside_le hα hU (V := ⟨s, hs⟩) hx
    exact hp' (h p hp)
  exact (h'.antisymm (genericPoint_specializes x)).eq

lemma exists_equations_code [LocallyOfFiniteType π] [QuasiCompact π]
    (hα : k.Represents α) (Z : Set X) (hZ : IsClosed Z) :
    ∃ ps : List Poly, ∀ {F : Type} [Field F] [Algebra K F]
      (x : X.pt F), π.pt x = Sp.pt (algebraMap K F) → x.support ∈ P.U →
      (x.support ∈ Z ↔ ∀ p ∈ ps, p.eval (algebraMap K F α) (P.coord x) = 0) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : AlgebraicGeometry.IsNoetherian X := {}
  obtain ⟨B, hB⟩ := P.exists_equations Z hZ
  obtain ⟨ps, rfl⟩ := (Poly.val_surjective hα P.n).list_map B
  refine ⟨ps, fun x h hx => ?_⟩
  rw [hB _ hx, List.forall_mem_map]
  simp only [P.isUnit_eval _ _ h, not_ne_iff]

end OAI.NumberTheory.EffectiveVojta.Patch
