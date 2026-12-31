module

public import OAI.NumberTheory.Langlands.FRep.GeomBasic
public import OAI.NumberTheory.Langlands.FRep.GlobalRes

import OAI.NumberTheory.Langlands.PlacesCenter

/-!
# Geometric representations: global restriction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands

variable [PeriodRings] [GeoAPI] {p : ℕ} [Fact p.Prime]
  {F : Type} [Field F] [NumberField F]
  {L : Type} [Field L] [NumberField L]
  {X : FRep (QpBar p) (AbsGal F)} (f : ClosureHom F L)

lemma localGeometric_loc_galRes_iff {v : FinPlace F} {w : FinPlace L}
    (hw : w.restrict f.base = v) :
    ((X.galRes f).loc w).LocalGeometric ↔ (X.loc v).LocalGeometric :=
  (X.loc_galRes f hw).localGeometric_iff.trans
    (localGeometric_galRes_iff _ (FinPlace.mapBar_isometry _ hw))

lemma Geometric.galRes (h : X.Geometric) : (X.galRes f).Geometric :=
  ⟨h.isContinuous.galRes f, h.finitelyRamified.galRes f,
    fun _ => (localGeometric_loc_galRes_iff f rfl).mpr (h.loc _)⟩

lemma Geometric.ht_galRes (h : X.Geometric) (τ : L →+* QpBar p) :
    (X.galRes f).ht τ = X.ht (τ.comp f.base) := by
  induction τ using pEmbedding_induction with
  | localize w τ =>
    have hw : w.restrict f.base = _ := rfl
    rw [ht_local, (X.loc_galRes f hw).localHT,
      (h.loc _).localHT_galRes _ (FinPlace.mapBar_isometry _ hw), ← ht_local]
    exact congrArg X.ht (RingHom.ext fun x =>
      congrArg τ.val (FinPlace.map_algebraMap _ hw x))

/-! ### Specialization to a local field -/

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

omit [PeriodRings] [GeoAPI] in
lemma galRes_factors_loc {E : Type} [Field E] (X : FRep E (AbsGal F))
    (f : ClosureHom F K) :
    ∃ (v : FinPlace F) (g : ClosureHom v.Comp K), Isometry g.base ∧
      (∀ x, g.base (algebraMap F _ x) = f.base x) ∧
      (X.galRes f).Iso ((X.loc v).galRes g) := by
  obtain ⟨v,_,hv⟩ := FinPlace.exists_of_hom f.base (resChar K) (norm_resChar _)
  refine ⟨v, .of (v.toPlace.extend f.base hv), v.toPlace.isometry_extend _ _,
    v.toPlace.extend_algebraMap _ _, ?_⟩
  rw [loc, galRes_galRes]
  exact X.galRes_iso_of_base (RingHom.ext (v.toPlace.extend_algebraMap _ _)).symm

lemma Geometric.localGalRes (h : X.Geometric) (f : ClosureHom F K) :
    (X.galRes f).LocalGeometric := by
  obtain ⟨v,g,hg,_,e⟩ := X.galRes_factors_loc f
  exact e.localGeometric_iff.mpr ((h.loc v).galRes g hg)

lemma Geometric.localHT_galRes (h : X.Geometric) (f : ClosureHom F K)
    (τ : PEmbedding p K) :
    (X.galRes f).localHT τ = X.ht (τ.val.comp f.base) := by
  obtain ⟨v,g,hg,he,e⟩ := X.galRes_factors_loc f
  rw [e.localHT, (h.loc v).localHT_galRes g hg τ, ← ht_local]
  exact congrArg X.ht (RingHom.ext fun x => congrArg τ.val (he x))

end OAI.NumberTheory.Langlands.FRep
