module

public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.FRep.UnramifiedBasic
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.NumberTheory.Langlands.FinPlace.OverPrime

/-!
# Closure properties of finite ramification and goodness
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep


open Filter

variable {F : Type} [Field F] [NumberField F] {v : FinPlace F}
  {ι : Type} [Finite ι]

section

variable {k l : Type} [Field k] [Field l]
  {X Y Z : FRep k (AbsGal F)}

lemma UnramifiedAt.unramified (h : X.UnramifiedAt v) : (X.loc v).Unramified := h

lemma UnramifiedAt.of_ker_le (h : X.UnramifiedAt v)
    {V : FRep l (AbsGal F)} (i : X.ρ.ker ≤ V.ρ.ker) : V.UnramifiedAt v :=
  fun _ hg => i (h _ hg)

lemma UnramifiedAt.prod (h : X.UnramifiedAt v) (i : Y.UnramifiedAt v) :
    (X.prod Y).UnramifiedAt v :=
  h.unramified.prod i.unramified

lemma unramifiedAt_one : (1 : FRep k (AbsGal F)).UnramifiedAt v := unramified_one

lemma UnramifiedAt.tensorGenerated (h : X.UnramifiedAt v) (i : X.TensorGenerated Y) :
    Y.UnramifiedAt v :=
  h.of_ker_le i.ker_le

lemma UnramifiedAt.det (h : X.UnramifiedAt v) : (line X.det).UnramifiedAt v :=
  h.of_ker_le (ker_le_det X)

lemma UnramifiedAt.of_subquotient (h : Y.UnramifiedAt v) (s : X.IsSubquotient Y) : X.UnramifiedAt v :=
  h.tensorGenerated (.isSubquotient .self s)

lemma UnramifiedAt.of_embeds (h : Y.UnramifiedAt v) (i : X.Embeds Y) : X.UnramifiedAt v :=
  h.of_subquotient i.isSubquotient

lemma SES.unramifiedAt (e : X.SES Y Z) (h : Y.UnramifiedAt v) :
    X.UnramifiedAt v ∧ Z.UnramifiedAt v :=
  ⟨h.of_subquotient e.isSubquotient_left, h.of_subquotient e.isSubquotient_right⟩

lemma UnramifiedAt.sub (h : X.UnramifiedAt v) (S : X.Subrep) : (X.sub S).UnramifiedAt v :=
  ((X.ses_sub_quot S).unramifiedAt h).1

lemma UnramifiedAt.quot (h : X.UnramifiedAt v) (S : X.Subrep) : (X.quot S).UnramifiedAt v :=
  ((X.ses_sub_quot S).unramifiedAt h).2

lemma Iso.unramifiedAt_iff (e : X.Iso Y) : X.UnramifiedAt v ↔ Y.UnramifiedAt v :=
  ⟨fun h => h.of_embeds e.symm.embeds, fun h => h.of_embeds e.embeds⟩

lemma unramifiedAt_prod_iff : (X.prod Y).UnramifiedAt v ↔ X.UnramifiedAt v ∧ Y.UnramifiedAt v :=
  ⟨(X.ses_prod Y).unramifiedAt, fun ⟨h, i⟩ => h.prod i⟩

lemma UnramifiedAt.tensor (h : X.UnramifiedAt v) (i : Y.UnramifiedAt v) :
    (X.tensor Y).UnramifiedAt v :=
  (h.prod i).tensorGenerated (tensorGenerated_tensor X Y)

lemma UnramifiedAt.dual (h : X.UnramifiedAt v) : X.dual.UnramifiedAt v :=
  h.tensorGenerated (.dual .self)

lemma unramifiedAt_dual_iff : X.dual.UnramifiedAt v ↔ X.UnramifiedAt v :=
  ⟨fun h => X.dual_dual.unramifiedAt_iff.mp h.dual, fun h => h.dual⟩

lemma UnramifiedAt.linHom (h : X.UnramifiedAt v) (i : Y.UnramifiedAt v) :
    (X.linHom Y).UnramifiedAt v :=
  (X.dual_tensor_hom Y).unramifiedAt_iff.mp (h.dual.tensor i)

lemma unramifiedAt_zero : (0 : FRep k (AbsGal F)).UnramifiedAt v :=
  unramifiedAt_one.tensorGenerated .zero

lemma unramifiedAt_pi_iff {V : ι → FRep k (AbsGal F)} :
    (pi V).UnramifiedAt v ↔ ∀ i, (V i).UnramifiedAt v :=
  pred_pi_iff (P := fun X => X.UnramifiedAt v) unramifiedAt_zero
    Iso.unramifiedAt_iff unramifiedAt_prod_iff

lemma unramifiedAt_map_iff (f : k →+* l) : (X.map f).UnramifiedAt v ↔ X.UnramifiedAt v :=
  ⟨fun h => h.of_ker_le (ker_map ..).le, fun h => h.of_ker_le (ker_map ..).ge⟩

variable (l) in
lemma unramifiedAt_baseChange_iff [Algebra k l] :
    (X.baseChange l).UnramifiedAt v ↔ X.UnramifiedAt v :=
  ⟨fun h => h.of_ker_le (ker_baseChange ..).le,
    fun h => h.of_ker_le (ker_baseChange ..).ge⟩

lemma FinitelyRamified.of_ker_le (h : X.FinitelyRamified)
    {V : FRep l (AbsGal F)} (i : X.ρ.ker ≤ V.ρ.ker) : V.FinitelyRamified :=
  h.mono (fun _ hx => hx.of_ker_le i)

lemma FinitelyRamified.prod (h : X.FinitelyRamified) (i : Y.FinitelyRamified) :
    (X.prod Y).FinitelyRamified :=
  (h.and i).mono (fun _ ⟨hx, hy⟩ => hx.prod hy)

lemma finitelyRamified_one : (1 : FRep k (AbsGal F)).FinitelyRamified :=
  .of_forall fun _ => unramifiedAt_one

lemma FinitelyRamified.tensorGenerated (h : X.FinitelyRamified) (i : X.TensorGenerated Y) :
    Y.FinitelyRamified :=
  h.of_ker_le i.ker_le

lemma FinitelyRamified.det (h : X.FinitelyRamified) : (line X.det).FinitelyRamified :=
  h.of_ker_le (ker_le_det X)

lemma FinitelyRamified.of_subquotient (h : Y.FinitelyRamified) (s : X.IsSubquotient Y) : X.FinitelyRamified :=
  h.tensorGenerated (.isSubquotient .self s)

lemma FinitelyRamified.of_embeds (h : Y.FinitelyRamified) (i : X.Embeds Y) : X.FinitelyRamified :=
  h.of_subquotient i.isSubquotient

lemma SES.finitelyRamified (e : X.SES Y Z) (h : Y.FinitelyRamified) :
    X.FinitelyRamified ∧ Z.FinitelyRamified :=
  ⟨h.of_subquotient e.isSubquotient_left, h.of_subquotient e.isSubquotient_right⟩

lemma FinitelyRamified.sub (h : X.FinitelyRamified) (S : X.Subrep) : (X.sub S).FinitelyRamified :=
  ((X.ses_sub_quot S).finitelyRamified h).1

lemma FinitelyRamified.quot (h : X.FinitelyRamified) (S : X.Subrep) : (X.quot S).FinitelyRamified :=
  ((X.ses_sub_quot S).finitelyRamified h).2

lemma Iso.finitelyRamified_iff (e : X.Iso Y) : X.FinitelyRamified ↔ Y.FinitelyRamified :=
  ⟨fun h => h.of_embeds e.symm.embeds, fun h => h.of_embeds e.embeds⟩

lemma finitelyRamified_prod_iff : (X.prod Y).FinitelyRamified ↔ X.FinitelyRamified ∧ Y.FinitelyRamified :=
  ⟨(X.ses_prod Y).finitelyRamified, fun ⟨h, i⟩ => h.prod i⟩

lemma FinitelyRamified.tensor (h : X.FinitelyRamified) (i : Y.FinitelyRamified) :
    (X.tensor Y).FinitelyRamified :=
  (h.prod i).tensorGenerated (tensorGenerated_tensor X Y)

lemma FinitelyRamified.dual (h : X.FinitelyRamified) : X.dual.FinitelyRamified :=
  h.tensorGenerated (.dual .self)

lemma finitelyRamified_dual_iff : X.dual.FinitelyRamified ↔ X.FinitelyRamified :=
  ⟨fun h => X.dual_dual.finitelyRamified_iff.mp h.dual, fun h => h.dual⟩

lemma FinitelyRamified.linHom (h : X.FinitelyRamified) (i : Y.FinitelyRamified) :
    (X.linHom Y).FinitelyRamified :=
  (X.dual_tensor_hom Y).finitelyRamified_iff.mp (h.dual.tensor i)

lemma finitelyRamified_zero : (0 : FRep k (AbsGal F)).FinitelyRamified :=
  finitelyRamified_one.tensorGenerated .zero

lemma finitelyRamified_pi_iff {V : ι → FRep k (AbsGal F)} :
    (pi V).FinitelyRamified ↔ ∀ i, (V i).FinitelyRamified :=
  pred_pi_iff (P := fun X => X.FinitelyRamified) finitelyRamified_zero
    Iso.finitelyRamified_iff finitelyRamified_prod_iff

lemma finitelyRamified_map_iff (f : k →+* l) : (X.map f).FinitelyRamified ↔ X.FinitelyRamified :=
  ⟨fun h => h.of_ker_le (ker_map ..).le, fun h => h.of_ker_le (ker_map ..).ge⟩

variable (l) in
lemma finitelyRamified_baseChange_iff [Algebra k l] :
    (X.baseChange l).FinitelyRamified ↔ X.FinitelyRamified :=
  ⟨fun h => h.of_ker_le (ker_baseChange ..).le,
    fun h => h.of_ker_le (ker_baseChange ..).ge⟩

end

variable {p : ℕ} [Fact p.Prime]
  {X Y Z : FRep (QpBar p) (AbsGal F)}

lemma Good.ne (h : X.Good v) : v.p.val ≠ p := h.1

lemma Good.unramifiedAt (h : X.Good v) : X.UnramifiedAt v := h.2

lemma Good.unramified (h : X.Good v) : (X.loc v).Unramified := h.2

lemma good_one_iff : (1 : FRep (QpBar p) (AbsGal F)).Good v ↔ v.p.val ≠ p :=
  ⟨Good.ne, fun h => ⟨h, unramifiedAt_one⟩⟩

lemma Good.of_ker_le (h : X.Good v) (i : X.ρ.ker ≤ Y.ρ.ker) : Y.Good v :=
  ⟨h.1, h.2.of_ker_le i⟩

lemma Good.prod (h : X.Good v) (i : Y.Good v) : (X.prod Y).Good v :=
  ⟨h.1, h.2.prod i.2⟩

lemma Good.tensorGenerated (h : X.Good v) (i : X.TensorGenerated Y) :
    Y.Good v :=
  h.of_ker_le i.ker_le

lemma Good.det (h : X.Good v) : (line X.det).Good v :=
  h.of_ker_le (ker_le_det X)

lemma Good.of_subquotient (h : Y.Good v) (s : X.IsSubquotient Y) : X.Good v :=
  h.tensorGenerated (.isSubquotient .self s)

lemma Good.of_embeds (h : Y.Good v) (i : X.Embeds Y) : X.Good v :=
  h.of_subquotient i.isSubquotient

lemma SES.good (e : X.SES Y Z) (h : Y.Good v) :
    X.Good v ∧ Z.Good v :=
  ⟨h.of_subquotient e.isSubquotient_left, h.of_subquotient e.isSubquotient_right⟩

lemma Good.sub (h : X.Good v) (S : X.Subrep) : (X.sub S).Good v :=
  ((X.ses_sub_quot S).good h).1

lemma Good.quot (h : X.Good v) (S : X.Subrep) : (X.quot S).Good v :=
  ((X.ses_sub_quot S).good h).2

lemma Iso.good_iff (e : X.Iso Y) : X.Good v ↔ Y.Good v :=
  ⟨fun h => h.of_embeds e.symm.embeds, fun h => h.of_embeds e.embeds⟩

lemma good_prod_iff : (X.prod Y).Good v ↔ X.Good v ∧ Y.Good v :=
  ⟨(X.ses_prod Y).good, fun ⟨h, i⟩ => h.prod i⟩

lemma Good.tensor (h : X.Good v) (i : Y.Good v) :
    (X.tensor Y).Good v :=
  (h.prod i).tensorGenerated (tensorGenerated_tensor X Y)

lemma Good.dual (h : X.Good v) : X.dual.Good v :=
  h.tensorGenerated (.dual .self)

lemma good_dual_iff : X.dual.Good v ↔ X.Good v :=
  ⟨fun h => X.dual_dual.good_iff.mp h.dual, fun h => h.dual⟩

lemma Good.linHom (h : X.Good v) (i : Y.Good v) :
    (X.linHom Y).Good v :=
  (X.dual_tensor_hom Y).good_iff.mp (h.dual.tensor i)

lemma good_pi_iff {V : ι → FRep (QpBar p) (AbsGal F)} :
    (pi V).Good v ↔ v.p.val ≠ p ∧ ∀ i, (V i).Good v := by
  simp only [Good, unramifiedAt_pi_iff]
  grind

lemma good_map_iff (f : QpBar p →+* QpBar p) : (X.map f).Good v ↔ X.Good v :=
  and_congr_right fun _ => unramifiedAt_map_iff _

lemma FinitelyRamified.eventually_good (h : X.FinitelyRamified) :
    ∀ᶠ v in cofinite, X.Good v := by
  refine Eventually.and ?_ h
  rw [eventually_cofinite]
  exact (FinPlace.finite_over F ⟨p, Fact.out⟩).subset (fun v hv => Subtype.ext (not_ne_iff.mp hv))

end OAI.NumberTheory.Langlands.FRep
