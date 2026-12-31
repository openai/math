module

public import OAI.NumberTheory.Langlands.FRep.Unramified
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import OAI.NumberTheory.Langlands.FRep.ScalarExact

/-!
# Closure properties of unramified representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep


variable {k l : Type} [Field k] [Field l] {G : Type*} [Group G]
  {ι : Type} [Finite ι]

lemma pred_pi_iff {P : FRep k G → Prop} (zero : P 0)
    (iso : ∀ {X Y : FRep k G}, X.Iso Y → (P X ↔ P Y))
    (prod : ∀ {X Y : FRep k G}, P (X.prod Y) ↔ P X ∧ P Y)
    {V : ι → FRep k G} : P (pi V) ↔ ∀ i, P (V i) := by
  refine Finite.induction_empty_option
    (P := fun ι => ∀ [Finite ι] (V : ι → FRep k G), P (pi V) ↔ ∀ i, P (V i)) ?_ ?_ ?_ ι V
  · intro α β e ih _ V
    have := Finite.of_equiv _ e.symm
    rw [iso (pi_reindex V e), ih, ← e.forall_congr_right]
  · intro _ V
    rw [iso (pi_empty V)]
    exact iff_of_true zero fun i => isEmptyElim i
  · intro α _ ih _ V
    rw [iso (pi_option V), prod, ih, Option.forall]

lemma tensorGenerated_tensor (X Y : FRep k G) : (X.prod Y).TensorGenerated (X.tensor Y) :=
  let h := tensorGenerated_prod_iff.mp (.self (X := X.prod Y))
  h.1.tensor h.2

lemma ker_le_det (X : FRep k G) : X.ρ.ker ≤ (line X.det).ρ.ker := by
  intro g hg
  have : X.det g = 1 := by
    change X.ρ g = 1 at hg
    change LinearMap.det (X.ρ g) = _
    rw [hg, map_one]
  exact LinearMap.ext fun x => (ρ_line_apply _ _ _).trans (by rw [this, one_mul]; rfl)

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {X Y Z : FRep k (AbsGal K)}

lemma Unramified.of_ker_le (h : X.Unramified)
    {V : FRep l (AbsGal K)} (i : X.ρ.ker ≤ V.ρ.ker) : V.Unramified :=
  fun _ hg => i (h _ hg)

lemma unramified_one : (1 : FRep k (AbsGal K)).Unramified := fun _ _ => rfl

lemma Unramified.prod (h : X.Unramified) (i : Y.Unramified) : (X.prod Y).Unramified := by
  intro g hg
  rw [ρ_prod, h g hg, i g hg]
  rfl

lemma Unramified.tensorGenerated (h : X.Unramified) (i : X.TensorGenerated Y) :
    Y.Unramified :=
  h.of_ker_le i.ker_le

lemma Unramified.det (h : X.Unramified) : (line X.det).Unramified :=
  h.of_ker_le (ker_le_det X)

lemma Unramified.of_subquotient (h : Y.Unramified) (s : X.IsSubquotient Y) : X.Unramified :=
  h.tensorGenerated (.isSubquotient .self s)

lemma Unramified.of_embeds (h : Y.Unramified) (i : X.Embeds Y) : X.Unramified :=
  h.of_subquotient i.isSubquotient

lemma SES.unramified (e : X.SES Y Z) (h : Y.Unramified) :
    X.Unramified ∧ Z.Unramified :=
  ⟨h.of_subquotient e.isSubquotient_left, h.of_subquotient e.isSubquotient_right⟩

lemma Unramified.sub (h : X.Unramified) (S : X.Subrep) : (X.sub S).Unramified :=
  ((X.ses_sub_quot S).unramified h).1

lemma Unramified.quot (h : X.Unramified) (S : X.Subrep) : (X.quot S).Unramified :=
  ((X.ses_sub_quot S).unramified h).2

lemma Iso.unramified_iff (e : X.Iso Y) : X.Unramified ↔ Y.Unramified :=
  ⟨fun h => h.of_embeds e.symm.embeds, fun h => h.of_embeds e.embeds⟩

lemma unramified_prod_iff : (X.prod Y).Unramified ↔ X.Unramified ∧ Y.Unramified :=
  ⟨(X.ses_prod Y).unramified, fun ⟨h, i⟩ => h.prod i⟩

lemma Unramified.tensor (h : X.Unramified) (i : Y.Unramified) :
    (X.tensor Y).Unramified :=
  (h.prod i).tensorGenerated (tensorGenerated_tensor X Y)

lemma Unramified.dual (h : X.Unramified) : X.dual.Unramified :=
  h.tensorGenerated (.dual .self)

lemma unramified_dual_iff : X.dual.Unramified ↔ X.Unramified :=
  ⟨fun h => X.dual_dual.unramified_iff.mp h.dual, fun h => h.dual⟩

lemma Unramified.linHom (h : X.Unramified) (i : Y.Unramified) :
    (X.linHom Y).Unramified :=
  (X.dual_tensor_hom Y).unramified_iff.mp (h.dual.tensor i)

lemma unramified_zero : (0 : FRep k (AbsGal K)).Unramified :=
  unramified_one.tensorGenerated .zero

lemma unramified_pi_iff {V : ι → FRep k (AbsGal K)} :
    (pi V).Unramified ↔ ∀ i, (V i).Unramified :=
  pred_pi_iff (P := fun X => X.Unramified) unramified_zero
    Iso.unramified_iff unramified_prod_iff

lemma unramified_map_iff (f : k →+* l) : (X.map f).Unramified ↔ X.Unramified :=
  ⟨fun h => h.of_ker_le (ker_map ..).le, fun h => h.of_ker_le (ker_map ..).ge⟩

variable (l) in
lemma unramified_baseChange_iff [Algebra k l] :
    (X.baseChange l).Unramified ↔ X.Unramified :=
  ⟨fun h => h.of_ker_le (ker_baseChange ..).le,
    fun h => h.of_ker_le (ker_baseChange ..).ge⟩

lemma Unramified.eq_of_degree (h : X.Unramified) {g g' : AbsGal K}
    (e : AbsGal.degree K g = AbsGal.degree K g') : X.ρ g = X.ρ g' :=
  X.ρ.eq_iff.mpr (h _ ((AbsGal.degree K).toMonoidHom.eq_iff.mp e))

end OAI.NumberTheory.Langlands.FRep
