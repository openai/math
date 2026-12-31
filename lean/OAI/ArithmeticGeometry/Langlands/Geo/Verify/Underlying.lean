module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GeoFrobenius
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FRep.IsContinuous.FiniteModel
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.LocBasic
import OAI.NumberTheory.Langlands.FRep.ResBasic

/-!
# Dictionary: continuity, finite models, localization and Frobenius
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Geo.Verify

open NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime]

section

variable {G : Type} [Group G] [TopologicalSpace G]
  (X : FRep (QpBar p) G)

/-- Continuity as in the manuscripts: in any basis, matrix entries are continuous. -/
theorem continuity (b : Module.Basis (Fin X.dim) (QpBar p) X) :
    X.IsContinuous ↔ ∀ i j, Continuous fun g => b.repr (X.ρ g (b j)) i :=
  FRep.isContinuous_iff_matrix_coeff b

variable [CompactSpace G] [IsTopologicalGroup G]

/-- Continuous representations exist over finite coefficients;
one may require containment of any given finite extension. -/
theorem models (h : X.IsContinuous)
    (K : IntermediateField ℚ_[p] (QpBar p)) [FiniteDimensional ℚ_[p] K] :
    ∃ E : IntermediateField ℚ_[p] (QpBar p), FiniteDimensional ℚ_[p] E ∧ K ≤ E ∧
      ∃ Y : FRep E G, Y.IsContinuous ∧ (Y.baseChange (QpBar p)).Iso X := by
  obtain ⟨L, _, m⟩ := h.eventually_model ℚ_[p]
  exact ⟨K ⊔ L, inferInstance, le_sup_left, m _ le_sup_right⟩

end

/-- Model existence without requesting any particular extension, for global applications. -/
theorem global_models (X : FRep (QpBar p) (AbsGal F)) (h : X.IsContinuous) :
    ∃ E : IntermediateField ℚ_[p] (QpBar p), FiniteDimensional ℚ_[p] E ∧
      ∃ Y : FRep E (AbsGal F), Y.IsContinuous ∧ (Y.baseChange (QpBar p)).Iso X :=
  h.exists_finite_model ℚ_[p]

variable (X : FRep (QpBar p) (AbsGal F)) (v : FinPlace F)

/-- Restriction along *any* lift of the localization map to algebraic closures
is isomorphic to the selected one, with unramifiedness independent of that choice.
Global continuity implies the local one automatically. -/
theorem loc (i : ClosureHom F v.Comp) (hi : i.base = algebraMap _ _) :
    (X.loc v).Iso (X.galRes i) ∧ (X.UnramifiedAt v ↔ (X.galRes i).Unramified) ∧
      (X.IsContinuous → (X.loc v).IsContinuous) := by
  have e : (X.loc v).Iso (X.galRes i) := X.galRes_iso_of_base hi.symm
  exact ⟨e, e.unramified_iff, fun h => h.loc v⟩

theorem good (h : X.FinitelyRamified) : {w | ¬ X.Good w}.Finite :=
  h.eventually_good

private lemma roots_change (h : X.UnramifiedAt v) (i : ClosureHom F v.Comp)
    (hi : i.base = algebraMap _ _) (g g' : AbsGal v.Comp)
    (he : AbsGal.degree _ g = AbsGal.degree _ g') :
    X.roots (i.galMap g) = (X.loc v).roots g' := by
  change (X.galRes i).roots g = _
  rw [← (loc X v i hi).1.roots]
  unfold FRep.roots FRep.charpoly
  rw [h.unramified.eq_of_degree he]

/-- Frobenius roots with multiplicities, independent of the two choices whenever
unramified (geometric = inverse of arithmetic). -/
theorem frobenius (h : X.UnramifiedAt v) (i : ClosureHom F v.Comp)
    (hi : i.base = algebraMap _ _) (g : AbsGal v.Comp) :
    (AbsGal.degree _ g = Multiplicative.ofAdd 1 → X.roots (i.galMap g) = X.aFrobRoots v) ∧
    (AbsGal.degree _ g = Multiplicative.ofAdd (-1) → X.roots (i.galMap g) = X.gFrobRoots v) :=
  ⟨fun d => roots_change X v h i hi g (AbsGal.aFrob _) (d.trans (AbsGal.degree_aFrob _).symm),
   fun d => roots_change X v h i hi g (AbsGal.gFrob _) (d.trans (AbsGal.degree_gFrob _).symm)⟩

omit [NumberField F] in
/-- Multiplicity and sum normalization (specialize e.g. at `v.aFrob`).
In particular these are eigenvalues with full algebraic multiplicity. -/
theorem multiplicity (g : AbsGal F) :
    X.charpoly g = ((X.roots g).map (Polynomial.X - Polynomial.C ·)).prod ∧
    (X.roots g).card = X.dim ∧ (X.roots g).sum = X.char g ∧ 0 ∉ X.roots g :=
  ⟨X.charpoly_eq g, X.card_roots g, X.sum_roots g, X.zero_notMem_roots g⟩

end OAI.ArithmeticGeometry.Langlands.Geo.Verify
