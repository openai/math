module

public import OAI.NumberTheory.Langlands.AG.Fiber
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.SpaceBase
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import OAI.NumberTheory.Langlands.Catenary

/-!
# Dimension equals transcendence degree

For schemes locally of finite expansion over a field.
-/

@[expose] public section
noncomputable section

open CategoryTheory Topology Order

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k] {X : Space k}
variable {K A B : CommAlgCat.{0} k}

/-- Transcendence degree along an algebra morphism as an extended natural. -/
def tdim (φ : A ⟶ B) : ℕ∞ :=
  letI := φ.hom.toRingHom.toAlgebra
  Cardinal.toENat (Algebra.trdeg A B)

lemma tdim_fromBase (A : CommAlgCat.{0} k) :
    tdim (fromBase A) = Cardinal.toENat (Algebra.trdeg k A) := by
  unfold tdim
  change Cardinal.toENat (@Algebra.trdeg k A _ _ (algebraMap k A).toAlgebra) = _
  rw [toAlgebra_algebraMap]

lemma tdim_zero_integral [Nontrivial A] (φ : A ⟶ B) (h : φ.hom.toRingHom.IsIntegral) :
    tdim φ = 0 := by
  let := φ.hom.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B := ⟨h⟩
  change Cardinal.toENat (Algebra.trdeg A B) = 0
  rw [trdeg_eq_zero, map_zero]

lemma tdim_zero_iso [Nontrivial A] (φ : A ⟶ B) [IsIso φ] : tdim φ = 0 :=
  tdim_zero_integral _ (RingHom.isIntegral_of_surjective _
    (CommAlgCat.algEquivOfIso (asIso φ)).surjective)

lemma tdim_add (φ : K ⟶ A) (ψ : A ⟶ B) (hK : IsField K)
    (hA : IsField A) (hB : IsField B) :
    tdim φ + tdim ψ = tdim (φ ≫ ψ) := by
  let := hK.toField
  let := hA.toField
  let := hB.toField
  let := φ.hom.toRingHom.toAlgebra
  let := ψ.hom.toRingHom.toAlgebra
  let := (φ ≫ ψ).hom.toRingHom.toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq (fun _ => rfl)
  change Cardinal.toENat (Algebra.trdeg K A) + Cardinal.toENat (Algebra.trdeg A B) =
    Cardinal.toENat (Algebra.trdeg K B)
  rw [← map_add, trdeg_add_eq]


private lemma coheight_formula (φ : K ⟶ A) (hK : IsField K)
    (h : φ.hom.toRingHom.FiniteExpansion) (p : PrimeSpectrum A) :
    coheight p = tdim (φ ≫ toResidue p) := by
  let := hK.toField
  let := φ.hom.toRingHom.toAlgebra
  change Algebra.FiniteExpansion K A at h
  rw [h.coheight_eq_trdeg p]
  have e : (φ ≫ toResidue p).hom.toRingHom = algebraMap K p.asIdeal.ResidueField :=
    (IsScalarTower.algebraMap_eq K A p.asIdeal.ResidueField).symm
  change _ = Cardinal.toENat (@Algebra.trdeg K p.asIdeal.ResidueField _ _
    (φ ≫ toResidue p).hom.toRingHom.toAlgebra)
  rw [e, toAlgebra_algebraMap]

/-- Coheight is at most any strictly decreasing rank function. -/
lemma coheight_le_of_strictAnti {α : Type*} [Preorder α] (d : α → ℕ∞)
    (h : StrictAnti d) (x : α) : coheight x ≤ d x := by
  suffices ∀ n, ∀ x : α, d x = n → coheight x ≤ n by exact this _ x rfl
  intro n
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    intro x hx
    cases n with
    | top => exact le_top
    | coe n =>
      apply coheight_le_coe_iff.mpr
      intro y hy
      exact (ih (d y) ((h hy).trans_eq hx) y rfl).trans_lt ((h hy).trans_eq hx)

private lemma chart_lt {s : X A} (hs : IsChart s) {p q} :
    point s p < point s q ↔ p < q := by
  have e {p q} : point s p ≤ point s q ↔ p ≤ q :=
    (chart_ptEmbedding hs).isInducing.specializes_iff.trans
      (PrimeSpectrum.le_iff_specializes _ _).symm
  rw [lt_iff_le_not_ge, e, e, ← lt_iff_le_not_ge]

/-- Residue algebra over the base. -/
def residueFrom (f : X ⟶ Spec K) (x : X.Pt) : K ⟶ residue x :=
  f.app (residuePoint x)

namespace LocallyFiniteExpansion

variable {f : X ⟶ Spec K}

private lemma chart_fe (h : LocallyFiniteExpansion f) {s : X A} (hs : IsChart s) :
    (show K ⟶ A from f.app s).hom.toRingHom.FiniteExpansion :=
  h.charts.here s hs

lemma chartRing_lt_top (h : LocallyFiniteExpansion f) (hK : IsField K)
    {s : X A} (hs : IsChart s) : ringKrullDim A < ⊤ := by
  let := hK.toField
  let := (show K ⟶ A from f.app s).hom.toRingHom.toAlgebra
  exact (show Algebra.FiniteExpansion K A from chart_fe h hs).ringKrullDim_lt_top

private lemma chart_td (h : LocallyFiniteExpansion f) (hK : IsField K)
    {s : X A} (hs : IsChart s) (p : PrimeSpectrum A) :
    tdim (residueFrom f (point s p)) = coheight p := by
  have : IsScheme X := h.representable.here
  have e : residueFrom f (point s p) ≫ (hs.residueIso p).hom =
      (show K ⟶ A from f.app s) ≫ toResidue p := by
    change (Spec K).map _ (f.app (residuePoint _)) = (Spec K).map _ (f.app s)
    rw [← f.naturality, ← f.naturality, hs.map_residueIso_hom]
  rw [coheight_formula _ hK (chart_fe h hs) p, ← e,
    ← tdim_add _ _ hK (Field.toIsField _) (Field.toIsField _),
    tdim_zero_iso (hs.residueIso p).hom, add_zero]

private lemma chart_pair [IsScheme X] {x y : X.Pt} (he : x ≤ y) :
    ∃ (A : _) (s : X A), IsChart s ∧ ∃ p q, point s p = x ∧ point s q = y := by
  obtain ⟨A, s, hs, q, rfl⟩ := IsScheme.exists_chart y
  obtain ⟨p, rfl⟩ := Specializes.mem_open he hs.isOpen_range (Set.mem_range_self q)
  exact ⟨_, s, hs, p, q, rfl, rfl⟩

private lemma chart_coheight_lt_top (h : LocallyFiniteExpansion f) (hK : IsField K)
    {s : X A} (hs : IsChart s) (p : PrimeSpectrum A) :
    coheight p < ⊤ :=
  WithBot.coe_lt_coe.mp ((coheight_le_krullDim p).trans_lt (h.chartRing_lt_top hK hs))

/-- Over a field, dimension of a point is the transcendence degree of
its residue field. -/
lemma dimCl_eq_tdim (h : LocallyFiniteExpansion f) (hK : IsField K)
    (x : X.Pt) : dimCl x = tdim (residueFrom f x) := by
  have : IsScheme X := h.representable.here
  apply le_antisymm
  · refine coheight_le_of_strictAnti (fun x => tdim (residueFrom f x)) ?_ x
    intro x y he
    obtain ⟨A, s, hs, p, q, rfl, rfl⟩ := chart_pair he.le
    dsimp only
    rw [chart_td h hK hs, chart_td h hK hs]
    exact lt_of_lt_of_le
      ((ENat.lt_add_one_iff (chart_coheight_lt_top h hK hs q).ne).mpr le_rfl)
      (coheight_add_one_le ((chart_lt hs).mp he))
  · obtain ⟨A, s, hs, p, rfl⟩ := IsScheme.exists_chart x
    rw [chart_td h hK hs]
    exact coheight_le_coheight_apply_of_strictMono (point s) (fun _ _ => (chart_lt hs).mpr) _

lemma chart_dimCl (h : LocallyFiniteExpansion f) (hK : IsField K)
    {s : X A} (hs : IsChart s) (p : PrimeSpectrum A) :
    dimCl (point s p) = coheight p := by
  rw [h.dimCl_eq_tdim hK, chart_td h hK hs]

lemma dimCl_lt_top' (h : LocallyFiniteExpansion f) (hK : IsField K)
    (x : X.Pt) : dimCl x < ⊤ := by
  have : IsScheme X := h.representable.here
  obtain ⟨A, s, hs, p, rfl⟩ := IsScheme.exists_chart x
  rw [h.chart_dimCl hK hs]
  exact chart_coheight_lt_top h hK hs p

lemma dimCl_covBy' (h : LocallyFiniteExpansion f) (hK : IsField K)
    {x y : X.Pt} (he : x ⋖ y) :
    dimCl x = dimCl y + 1 := by
  have : IsScheme X := h.representable.here
  obtain ⟨A, s, hs, p, q, rfl, rfl⟩ := chart_pair he.lt.le
  rw [h.chart_dimCl hK hs, h.chart_dimCl hK hs]
  let := hK.toField
  let := (show K ⟶ A from f.app s).hom.toRingHom.toAlgebra
  apply (show Algebra.FiniteExpansion K A from chart_fe h hs).coheight_of_covBy
  exact ⟨(chart_lt hs).mp he.lt, fun _ h₁ h₂ => he.2 ((chart_lt hs).mpr h₁) ((chart_lt hs).mpr h₂)⟩

lemma dimSet_lt_top' (h : LocallyFiniteExpansion f) (hK : IsField K)
    {s : Set X.Pt} (hc : IsCompact s) : dimSet s < ⊤ := by
  have : IsScheme X := h.representable.here
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover Chart.range Chart.isOpen_range
    (fun x _ => Set.mem_iUnion.mpr (Chart.cover x))
  have e : t.sup (fun c => ringKrullDim c.A) < ⊤ :=
    (Finset.sup_lt_iff bot_lt_top).mpr fun c _ => h.chartRing_lt_top hK c.isChart
  apply lt_of_le_of_lt _ e
  apply dimSet_le_iff.mpr
  intro x hx
  obtain ⟨c, hc', p, rfl⟩ := Set.mem_iUnion₂.mp (ht hx)
  rw [h.chart_dimCl hK c.isChart]
  exact (coheight_le_krullDim p).trans (Finset.le_sup (f := fun c : Chart X => ringKrullDim c.A) hc')

lemma dim_lt_top' [CompactSpace X.Pt] (h : LocallyFiniteExpansion f) (hK : IsField K) :
    dim X < ⊤ :=
  (dimSet_univ (X := X)) ▸ h.dimSet_lt_top' hK isCompact_univ

lemma toBase (h : LocallyFiniteExpansion (toPt X)) :
    LocallyFiniteExpansion (toPt X ≫ (ptIso k).hom) := by
  have sq : IsPullback (𝟙 X) (toPt X ≫ (ptIso k).hom) (toPt X) (ptIso k).inv :=
    .of_horiz_isIso ⟨rfl⟩
  exact ⟨h.representable.base sq, h.charts.base sq⟩

lemma scheme (h : LocallyFiniteExpansion (toPt X)) :
    IsScheme X :=
  h.toBase.representable.here

end LocallyFiniteExpansion

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG.LocallyFiniteExpansion
open Space

variable {k : Type} [Field k] {X : Space k}

lemma dimCl_eq_trdeg (h : LocallyFiniteExpansion (toPt X)) (x : X.Pt) :
    dimCl x = Cardinal.toENat (Algebra.trdeg k (residue x)) :=
  (h.toBase.dimCl_eq_tdim (Field.toIsField k) x).trans (tdim_fromBase (residue x))

lemma dimCl_lt_top (h : LocallyFiniteExpansion (toPt X))
    (x : X.Pt) : dimCl x < ⊤ :=
  h.toBase.dimCl_lt_top' (Field.toIsField k) _

lemma dimCl_covBy (h : LocallyFiniteExpansion (toPt X))
    {x y : X.Pt} (he : x ⋖ y) : dimCl x = dimCl y + 1 :=
  h.toBase.dimCl_covBy' (Field.toIsField k) he

lemma dimSet_lt_top (h : LocallyFiniteExpansion (toPt X))
    {s : Set X.Pt} (hc : IsCompact s) : dimSet s < ⊤ :=
  h.toBase.dimSet_lt_top' (Field.toIsField k) hc

lemma dim_lt_top [CompactSpace X.Pt] (h : LocallyFiniteExpansion (toPt X)) :
    dim X < ⊤ :=
  h.toBase.dim_lt_top' (Field.toIsField k)

end OAI.NumberTheory.Langlands.AG.LocallyFiniteExpansion
