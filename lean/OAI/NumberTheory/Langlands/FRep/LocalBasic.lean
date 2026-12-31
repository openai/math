module

public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.FRep.UnramifiedBasic
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# Local geometricity and labels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep


variable [PeriodRings]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]
  [GeoLocalClosure K p]
  {ι : Type} [Finite ι] {X Y Z : FRep (QpBar p) (AbsGal K)}

lemma localGeometric_one : (1 : FRep (QpBar p) (AbsGal K)).LocalGeometric :=
  tateLine_zero K p ▸ localGeometric_tateLine 0

lemma LocalGeometric.of_subquotient (h : Y.LocalGeometric) (s : X.IsSubquotient Y) : X.LocalGeometric :=
  h.tensorGenerated (.isSubquotient .self s)

lemma LocalGeometric.of_embeds (h : Y.LocalGeometric) (i : X.Embeds Y) : X.LocalGeometric :=
  h.of_subquotient i.isSubquotient

lemma SES.localGeometric (e : X.SES Y Z) (h : Y.LocalGeometric) :
    X.LocalGeometric ∧ Z.LocalGeometric :=
  ⟨h.of_subquotient e.isSubquotient_left, h.of_subquotient e.isSubquotient_right⟩

lemma LocalGeometric.sub (h : X.LocalGeometric) (S : X.Subrep) : (X.sub S).LocalGeometric :=
  ((X.ses_sub_quot S).localGeometric h).1

lemma LocalGeometric.quot (h : X.LocalGeometric) (S : X.Subrep) : (X.quot S).LocalGeometric :=
  ((X.ses_sub_quot S).localGeometric h).2

lemma Iso.localGeometric_iff (e : X.Iso Y) : X.LocalGeometric ↔ Y.LocalGeometric :=
  ⟨fun h => h.of_embeds e.symm.embeds, fun h => h.of_embeds e.embeds⟩

lemma localGeometric_prod_iff : (X.prod Y).LocalGeometric ↔ X.LocalGeometric ∧ Y.LocalGeometric :=
  ⟨(X.ses_prod Y).localGeometric, fun ⟨h, i⟩ => h.prod i⟩

lemma LocalGeometric.tensor (h : X.LocalGeometric) (i : Y.LocalGeometric) :
    (X.tensor Y).LocalGeometric :=
  (h.prod i).tensorGenerated (tensorGenerated_tensor X Y)

lemma LocalGeometric.dual (h : X.LocalGeometric) : X.dual.LocalGeometric :=
  h.tensorGenerated (.dual .self)

lemma localGeometric_dual_iff : X.dual.LocalGeometric ↔ X.LocalGeometric :=
  ⟨fun h => X.dual_dual.localGeometric_iff.mp h.dual, fun h => h.dual⟩

lemma LocalGeometric.linHom (h : X.LocalGeometric) (i : Y.LocalGeometric) :
    (X.linHom Y).LocalGeometric :=
  (X.dual_tensor_hom Y).localGeometric_iff.mp (h.dual.tensor i)

lemma localGeometric_zero : (0 : FRep (QpBar p) (AbsGal K)).LocalGeometric :=
  localGeometric_one.tensorGenerated .zero

lemma localGeometric_pi_iff {V : ι → FRep (QpBar p) (AbsGal K)} :
    (pi V).LocalGeometric ↔ ∀ i, (V i).LocalGeometric :=
  pred_pi_iff (P := fun X => X.LocalGeometric) localGeometric_zero
    Iso.localGeometric_iff localGeometric_prod_iff

lemma LocalGeometric.tate (h : X.LocalGeometric) (n : ℤ) : (X.tate n).LocalGeometric :=
  (X.tensor_tateLine n).localGeometric_iff.mp (h.tensor (localGeometric_tateLine _))

lemma localGeometric_tate_iff (n : ℤ) : (X.tate n).LocalGeometric ↔ X.LocalGeometric := by
  refine ⟨fun h => ?_, fun h => h.tate n⟩
  simpa only [tate_tate, add_neg_cancel, tate_zero] using h.tate (-n)

lemma LocalGeometric.galRes (h : X.LocalGeometric)
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (f : ClosureHom K L) (hf : Isometry f.base) :
    (X.galRes f).LocalGeometric :=
  (localGeometric_galRes_iff f hf).mpr h

omit [GeoLocalClosure K p] in
lemma localGeometric_iff_of_ne (hne : (resChar K).val ≠ p) :
    X.LocalGeometric ↔ X.IsContinuous :=
  ⟨LocalGeometric.isContinuous, fun h => ⟨h, fun e => (hne e).elim⟩⟩

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.FRep

open ArithmeticGeometry.Langlands


variable [PeriodRings]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]
  [GeoLocalAPI K p] {X Y : FRep (QpBar p) (AbsGal K)}

lemma localHT_zero (τ : PEmbedding p K) :
    (0 : FRep (QpBar p) (AbsGal K)).localHT τ = 0 :=
  Multiset.card_eq_zero.mp ((localGeometric_zero.localHT_card τ).trans (by simp))

lemma localHT_one (τ : PEmbedding p K) :
    (1 : FRep (QpBar p) (AbsGal K)).localHT τ = {0} := by
  rw [← tateLine_zero, localHT_tateLine]

lemma LocalGeometric.localHT_prod (h : X.LocalGeometric) (i : Y.LocalGeometric)
    (τ : PEmbedding p K) :
    (X.prod Y).localHT τ = X.localHT τ + Y.localHT τ :=
  (X.ses_prod Y).localHT (h.prod i) τ

lemma LocalGeometric.localHT_tate (h : X.LocalGeometric) (n : ℤ) (τ : PEmbedding p K) :
    (X.tate n).localHT τ = (X.localHT τ).map (· + n) := by
  rw [← (X.tensor_tateLine n).localHT, h.localHT_tensor (localGeometric_tateLine n), localHT_tateLine]
  simp

lemma localHT_pi {ι : Type} [Fintype ι] {V : ι → FRep (QpBar p) (AbsGal K)}
    (h : ∀ i, (V i).LocalGeometric) (τ : PEmbedding p K) :
    (pi V).localHT τ = ∑ i, (V i).localHT τ := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ V : ι → FRep (QpBar p) (AbsGal K),
      (∀ i, (V i).LocalGeometric) → (pi V).localHT τ = ∑ i, (V i).localHT τ) ?_ ?_ ?_ ι V h
  · intro α β _ e ih V h
    let := Fintype.ofEquiv _ e.symm
    rw [(pi_reindex V e).localHT, ih _ (fun _ => h _)]
    exact Equiv.sum_comp e (fun i => (V i).localHT τ)
  · intro V _
    rw [(pi_empty V).localHT, localHT_zero, Fintype.sum_empty]
  · intro α _ ih V h
    rw [(pi_option V).localHT,
      (h none).localHT_prod (localGeometric_pi_iff.mpr fun i => h (some i)),
      ih _ (fun i => h (some i)), Fintype.sum_option]

lemma IsSubquotient.localHT_le (e : X.IsSubquotient Y) (h : Y.LocalGeometric)
    (τ : PEmbedding p K) : X.localHT τ ≤ Y.localHT τ := by
  obtain ⟨S, f, hf⟩ := e
  rw [(Y.ses_sub_quot S).localHT h]
  have e' : ((Y.sub S).sub f.ker).SES (Y.sub S) X :=
    ⟨_, _, f.shortExact_ker hf⟩
  rw [e'.localHT (h.sub S)]
  exact le_add_of_le_of_nonneg le_add_self zero_le

end OAI.NumberTheory.Langlands.FRep
