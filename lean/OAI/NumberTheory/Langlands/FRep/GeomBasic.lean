module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.TateRamification
public import OAI.NumberTheory.Langlands.FRep.LocalBasic
public import OAI.NumberTheory.Langlands.FRep.HT
import OAI.NumberTheory.Langlands.FRep.IsContinuous.ContinuousTensor
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic

/-!
# Global geometricity and labels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep


variable [PeriodRings] [GeoAPI] {p : ℕ} [Fact p.Prime]
  {F : Type} [Field F] [NumberField F]
  {ι : Type} [Finite ι] {X Y Z : FRep (QpBar p) (AbsGal F)}

lemma Geometric.tensorGenerated (h : X.Geometric) (i : X.TensorGenerated Y) : Y.Geometric :=
  ⟨h.isContinuous.tensorGenerated i,
    h.finitelyRamified.tensorGenerated i,
    fun v => (h.loc v).tensorGenerated (i.comp _)⟩

lemma geometric_one : (1 : FRep (QpBar p) (AbsGal F)).Geometric :=
  ⟨isContinuous_one, finitelyRamified_one, fun _ => localGeometric_one⟩

lemma Geometric.prod (h : X.Geometric) (i : Y.Geometric) : (X.prod Y).Geometric :=
  ⟨h.isContinuous.prod i.isContinuous, h.finitelyRamified.prod i.finitelyRamified,
    fun v => (h.loc v).prod (i.loc v)⟩

lemma Geometric.of_subquotient (h : Y.Geometric) (s : X.IsSubquotient Y) : X.Geometric :=
  h.tensorGenerated (.isSubquotient .self s)

lemma Geometric.of_embeds (h : Y.Geometric) (i : X.Embeds Y) : X.Geometric :=
  h.of_subquotient i.isSubquotient

lemma SES.geometric (e : X.SES Y Z) (h : Y.Geometric) :
    X.Geometric ∧ Z.Geometric :=
  ⟨h.of_subquotient e.isSubquotient_left, h.of_subquotient e.isSubquotient_right⟩

lemma Geometric.sub (h : X.Geometric) (S : X.Subrep) : (X.sub S).Geometric :=
  ((X.ses_sub_quot S).geometric h).1

lemma Geometric.quot (h : X.Geometric) (S : X.Subrep) : (X.quot S).Geometric :=
  ((X.ses_sub_quot S).geometric h).2

lemma Iso.geometric_iff (e : X.Iso Y) : X.Geometric ↔ Y.Geometric :=
  ⟨fun h => h.of_embeds e.symm.embeds, fun h => h.of_embeds e.embeds⟩

lemma geometric_prod_iff : (X.prod Y).Geometric ↔ X.Geometric ∧ Y.Geometric :=
  ⟨(X.ses_prod Y).geometric, fun ⟨h, i⟩ => h.prod i⟩

lemma Geometric.tensor (h : X.Geometric) (i : Y.Geometric) :
    (X.tensor Y).Geometric :=
  (h.prod i).tensorGenerated (tensorGenerated_tensor X Y)

lemma Geometric.dual (h : X.Geometric) : X.dual.Geometric :=
  h.tensorGenerated (.dual .self)

lemma geometric_dual_iff : X.dual.Geometric ↔ X.Geometric :=
  ⟨fun h => X.dual_dual.geometric_iff.mp h.dual, fun h => h.dual⟩

lemma Geometric.linHom (h : X.Geometric) (i : Y.Geometric) :
    (X.linHom Y).Geometric :=
  (X.dual_tensor_hom Y).geometric_iff.mp (h.dual.tensor i)

lemma geometric_zero : (0 : FRep (QpBar p) (AbsGal F)).Geometric :=
  geometric_one.tensorGenerated .zero

lemma geometric_pi_iff {V : ι → FRep (QpBar p) (AbsGal F)} :
    (pi V).Geometric ↔ ∀ i, (V i).Geometric :=
  pred_pi_iff (P := fun X => X.Geometric) geometric_zero
    Iso.geometric_iff geometric_prod_iff

lemma Geometric.map (h : X.Geometric) (σ : Gp p) : (X.map σ.toRingHom).Geometric :=
  ⟨h.isContinuous.map _ (isometry_of_isAlgebraic σ.toAlgHom).continuous,
    (finitelyRamified_map_iff _).mpr h.finitelyRamified,
    fun v => (h.loc v).map σ⟩

omit [GeoAPI] in
lemma Geometric.eventually_good (h : X.Geometric) :
    ∀ᶠ v in Filter.cofinite, X.Good v :=
  h.finitelyRamified.eventually_good

lemma geometric_tateLine (n : ℤ) : (tateLine F p n).Geometric :=
  ⟨isContinuous_tateLine _ _ _, finitelyRamified_tateLine _, fun v => by
    rw [loc_tateLine]; exact localGeometric_tateLine n⟩

lemma Geometric.tate (h : X.Geometric) (n : ℤ) : (X.tate n).Geometric :=
  (X.tensor_tateLine n).geometric_iff.mp (h.tensor (geometric_tateLine _))

lemma geometric_tate_iff (n : ℤ) : (X.tate n).Geometric ↔ X.Geometric := by
  refine ⟨fun h => ?_, fun h => h.tate n⟩
  simpa only [tate_tate, add_neg_cancel, tate_zero] using h.tate (-n)

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands


variable [PeriodRings] [GeoAPI] {p : ℕ} [Fact p.Prime]
  {F : Type} [Field F] [NumberField F]
  {X Y Z : FRep (QpBar p) (AbsGal F)}

lemma Iso.ht (e : X.Iso Y) : X.ht = Y.ht := by
  funext τ
  induction τ using pEmbedding_induction with
  | localize v τ => rw [ht_local, ht_local, (e.loc v).localHT]

lemma Geometric.ht_card (h : X.Geometric) (τ : F →+* QpBar p) : (X.ht τ).card = X.dim := by
  induction τ using pEmbedding_induction with
  | localize v τ => rw [ht_local, (h.loc v).localHT_card, dim_loc]

lemma Geometric.ht_tensor (h : X.Geometric) (i : Y.Geometric) (τ : F →+* QpBar p) :
    (X.tensor Y).ht τ = (X.ht τ).bind fun x => (Y.ht τ).map (x + ·) := by
  induction τ using pEmbedding_induction with
  | localize v τ => simp only [ht_local, loc_tensor, (h.loc v).localHT_tensor (i.loc v)]

lemma Geometric.ht_dual (h : X.Geometric) (τ : F →+* QpBar p) :
    X.dual.ht τ = (X.ht τ).map (-·) := by
  induction τ using pEmbedding_induction with
  | localize v τ => rw [ht_local, ht_local, loc_dual, (h.loc v).localHT_dual]

lemma SES.ht (e : X.SES Y Z) (h : Y.Geometric) (τ : F →+* QpBar p) :
    Y.ht τ = X.ht τ + Z.ht τ := by
  induction τ using pEmbedding_induction with
  | localize v τ => rw [ht_local, ht_local, ht_local, (e.loc v).localHT (h.loc v)]

lemma IsSubquotient.ht_le (e : X.IsSubquotient Y) (h : Y.Geometric) (τ : F →+* QpBar p) :
    X.ht τ ≤ Y.ht τ := by
  induction τ using pEmbedding_induction with
  | localize v τ =>
    rw [ht_local, ht_local]
    exact (e.loc v).localHT_le (h.loc v) τ

lemma Geometric.ht_prod (h : X.Geometric) (i : Y.Geometric) (τ : F →+* QpBar p) :
    (X.prod Y).ht τ = X.ht τ + Y.ht τ := by
  induction τ using pEmbedding_induction with
  | localize v τ => rw [ht_local, ht_local, ht_local, loc_prod, (h.loc v).localHT_prod (i.loc v)]

lemma ht_zero (τ : F →+* QpBar p) :
    (0 : FRep (QpBar p) (AbsGal F)).ht τ = 0 := by
  induction τ using pEmbedding_induction with
  | localize v τ => rw [ht_local, loc_zero, localHT_zero]

lemma ht_one (τ : F →+* QpBar p) :
    (1 : FRep (QpBar p) (AbsGal F)).ht τ = {0} := by
  induction τ using pEmbedding_induction with
  | localize v τ => rw [ht_local, loc_one, localHT_one]

lemma ht_tateLine (n : ℤ) (τ : F →+* QpBar p) : (tateLine F p n).ht τ = {n} := by
  induction τ using pEmbedding_induction with
  | localize v τ => rw [ht_local, loc_tateLine, localHT_tateLine]

lemma Geometric.ht_tate (h : X.Geometric) (n : ℤ) (τ : F →+* QpBar p) :
    (X.tate n).ht τ = (X.ht τ).map (· + n) := by
  induction τ using pEmbedding_induction with
  | localize v τ => rw [ht_local, ht_local, loc_tate, (h.loc v).localHT_tate]

lemma ht_pi {ι : Type} [Fintype ι] {V : ι → FRep (QpBar p) (AbsGal F)}
    (h : ∀ i, (V i).Geometric) (τ : F →+* QpBar p) :
    (pi V).ht τ = ∑ i, (V i).ht τ := by
  induction τ using pEmbedding_induction with
  | localize v τ =>
    simp only [ht_local, loc_pi]
    exact localHT_pi (fun i => (h i).loc v) τ

lemma Geometric.ht_map (h : X.Geometric) (σ : Gp p) (τ : F →+* QpBar p) :
    (X.map σ.toRingHom).ht (σ.toRingHom.comp τ) = X.ht τ := by
  induction τ using pEmbedding_induction with
  | localize v τ =>
    change (X.map _).ht ((τ.map σ).1.comp (algebraMap _ _)) = _
    rw [ht_local, ht_local, loc_map]
    exact (h.loc v).localHT_map σ τ

lemma OpenKer.ht_eq (h : X.OpenKer) (τ : F →+* QpBar p) :
    X.ht τ = Multiset.replicate X.dim 0 := by
  induction τ using pEmbedding_induction with
  | localize v τ => rw [ht_local, (h.loc v).localHT_eq, dim_loc]

end OAI.NumberTheory.Langlands.FRep
