module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilCores
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES

/-!
# Cyclic permutation resolution and the exact symbol sequence

The explicit carry cocycle realizes a double boundary for
`0 → U → P → P → U → 0`, where `P` consists of vectors of `U` indexed by
labels from the cyclic image of the character. The splitting field
stabilizer gives `H(P)` by Shapiro. This identifies both kernels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br

open _root_.CategoryTheory CategoryTheory Function Topology

variable {F E : Type} [Field F] [Field E]

namespace Char
variable [PerfectField F] (χ : Char F)

instance : MulAction (GalAbs F) χ.Label where
  smul g t := t - χ.label g
  one_smul t := by change t - χ.label 1 = _; rw [label_one, sub_zero]
  mul_smul g h t := by
    change t - χ.label (g * h) = t - χ.label h - χ.label g
    rw [label_mul]
    abel

lemma smul_label (g : GalAbs F) (t : χ.Label) :
    g • t = t - χ.label g := rfl

instance : IsDiscreteAction (GalAbs F) χ.Label where
  eventual t g := by
    filter_upwards [χ.eventual g] with g' hg
    have he : χ.label g' = χ.label g := χ.weight_injective hg
    rw [smul_label, smul_label, he]

instance : MulAction.IsPretransitive (GalAbs F) χ.Label where
  exists_smul_eq t u := by
    obtain ⟨g,hg⟩ := χ.label_surjective (t-u)
    exact ⟨g, by rw [smul_label, hg, sub_sub_cancel]⟩

lemma stabilizer_zero :
    MulAction.stabilizer (GalAbs F) (0 : χ.Label) = χ.hom.ker := by
  ext g
  rw [MulAction.mem_stabilizer_iff, smul_label, zero_sub, neg_eq_zero, mem_ker,
    ← χ.weight_injective.eq_iff, map_zero, weight_label]

abbrev perm := (unitsRep F).perm χ.Label

lemma perm_action (g : GalAbs F) (x : χ.perm) (t : χ.Label) :
    χ.perm.ρ g x t = (unitsRep F).ρ g (x (t + χ.label g)) := by
  rw [CRep.perm_ρ, smul_label, label_inv, sub_neg_eq_add]

lemma discrete : DiscreteTopology χ.perm :=
  inferInstanceAs (DiscreteTopology (χ.Label → _))

def diag : unitsRep F ⟶ χ.perm where
  hom := LinearMap.pi (fun _ => LinearMap.id)
  comm _ _ := rfl
  cont := continuous_of_discreteTopology

def augmentation : χ.perm ⟶ unitsRep F := (unitsRep F).permSum χ.Label

attribute [local instance] discrete

def diff : χ.perm ⟶ χ.perm where
  hom :=
    let p (t : χ.Label) : χ.perm →ₗ[ℤ] unitsRep F := LinearMap.proj t
    LinearMap.pi fun t => p (t+χ.gen) - p t
  comm g x := by
    funext t
    change χ.perm.ρ g x (t+χ.gen) - χ.perm.ρ g x t = χ.perm.ρ g (fun t => x (t+χ.gen)-x t) t
    rw [perm_action, perm_action, perm_action, map_sub, add_right_comm]
  cont := continuous_of_discreteTopology

lemma diff_mem (x : χ.perm) : χ.augmentation (χ.diff x) = 0 := by
  change ∑ t, (x (t+χ.gen) - x t) = 0
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight χ.gen) x

def diff' : χ.perm ⟶ χ.augmentation.ker where
  hom := χ.diff.hom.codRestrict _ χ.diff_mem
  comm g x := Subtype.ext (χ.diff.comm g x)
  cont := continuous_of_discreteTopology

private lemma const_of_period {α : Type} (f : χ.Label → α)
    (h : ∀ t, f (t + χ.gen) = f t) (t : χ.Label) : f t = f 0 := by
  obtain ⟨m,rfl⟩ := χ.gen_spans t
  induction m using Int.induction_on with
  | zero => rw [zero_smul]
  | succ n ih => rw [add_zsmul, one_smul, h, ih]
  | pred n ih => rw [← h, sub_zsmul, one_smul, neg_add_cancel_right, ih]

lemma diff_surjective : Surjective χ.diff' := by
  classical
  let q := (LinearMap.range χ.diff.hom).mkQ
  let s (t : χ.Label) : unitsRep F →ₗ[ℤ] χ.perm :=
    LinearMap.single ℤ (fun _ => unitsRep F) t
  have h (x : unitsRep F) (t : χ.Label) : q (s t x) = q (s 0 x) := by
    refine χ.const_of_period (fun i => q (s i x)) (fun i => ?_) t
    symm
    rw [← sub_eq_zero, ← map_sub]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨s (i+χ.gen) x, ?_⟩
    funext u
    change Pi.single (M := fun _ => unitsRep F) (i+χ.gen) x (u+χ.gen) - _ =
      Pi.single (M := fun _ => unitsRep F) i x u - _
    rw [Pi.single_apply, add_left_inj, Pi.single_apply i]
    rfl
  rintro ⟨x,hx⟩
  change ∑ i, x i = 0 at hx
  have e : ∑ i, s i (x i) = x := Finset.univ_sum_single _
  have he : q x = 0 := by
    rw [← e, map_sum, Finset.sum_congr rfl (fun i _ => h (x i) i),
      ← map_sum, ← map_sum, hx, map_zero, map_zero]
  obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
  exact ⟨y, Subtype.ext hy⟩

lemma sesDiff : CRep.StrictSES χ.diag χ.diff' := by
  have : DiscreteTopology χ.augmentation.ker :=
    inferInstanceAs (DiscreteTopology (LinearMap.ker χ.augmentation.hom))
  refine .of_discrete (fun x y h => congrFun h 0) (fun y => ?_) χ.diff_surjective
  constructor
  · intro h
    refine ⟨y 0, ?_⟩
    funext t
    symm
    exact χ.const_of_period y (fun u =>
      sub_eq_zero.mp (congrFun (congrArg Subtype.val h) u)) t
  · rintro ⟨x,rfl⟩
    exact Subtype.ext (funext fun _ => sub_self x)

def notchLift (x : unitsRep F) : χ.perm :=
  fun t => χ.notch t • x

lemma augmentation_notchLift (x : unitsRep F) :
    χ.augmentation (χ.notchLift x) = x := by
  let f : ℤ →+ unitsRep F := ⟨⟨(· • x), zero_smul _ _⟩, add_zsmul x⟩
  change ∑ t, f (χ.notch t) = _
  rw [← map_sum, sum_notch]
  exact one_smul ℤ x

lemma sesAug : CRep.StrictSES χ.augmentation.kerι χ.augmentation :=
  χ.augmentation.strictSES_ker fun x => ⟨_, χ.augmentation_notchLift x⟩

open unitsRep

private def carryLift (x : Fˣ) : χ.perm.cochains.X 1 :=
  (⟨fun g t => carry (χ.weight t) (χ.val (g 0)) • includeBase (.ofMul x),
    continuous_eventual fun g => by
      filter_upwards [(continuous_apply (0 : Fin 1)).continuousAt.eventually (χ.eventual (g 0))]
        with h hh
      funext t
      rw [hh]⟩ : χ.perm.Cochain 1)

private lemma diff_carryLift (x : Fˣ) :
    χ.augmentation.kerι.cochains.f 1 (χ.diff'.cochains.f 1 (χ.carryLift x)) =
      χ.perm.cochains.d 0 1 (χ.perm.to0 (χ.notchLift (includeBase (.ofMul x)))) := by
  rw [CRep.d_to0]
  refine ContinuousMap.ext fun g => funext fun t => ?_
  let u := includeBase (.ofMul x)
  change carry (χ.weight (t+χ.gen)) (χ.val (g 0)) • u -
    carry (χ.weight t) (χ.val (g 0)) • u =
    χ.perm.ρ (g 0) (χ.notchLift u) t - χ.notch t • u
  rw [sub_eq_add_neg, ← sub_zsmul, notch_diff, sub_zsmul, perm_action]
  unfold notchLift u
  rw [map_zsmul, fixed_includeBase, sub_eq_add_neg]

private lemma diag_cycle (x : Fˣ) :
    χ.diag.cochains.f 2 (χ.cycle x) =
      χ.perm.cochains.d 1 2 (χ.carryLift x) := by
  rw [show χ.perm.cochains.d 1 2 = ModuleCat.ofHom (χ.perm.d 1) from χ.perm.cochains_d 1]
  symm
  refine ContinuousMap.ext fun g => (CRep.d_one _ g).trans (funext fun t => ?_)
  let u := includeBase (.ofMul x)
  change χ.perm.ρ (g 0) (fun s => carry (χ.weight s) (χ.val (g 1)) • u) t -
    carry (χ.weight t) (χ.val (g 0 * g 1)) • u +
    carry (χ.weight t) (χ.val (g 0)) • u = carry (χ.val (g 0)) (χ.val (g 1)) • u
  unfold u
  rw [perm_action, map_add, weight_label, map_zsmul, fixed_includeBase, val_mul,
      sub_eq_add_neg, ← sub_zsmul, ← add_zsmul]
  congr 1
  rw [← carry_cocycle (χ.weight t) (χ.val (g 0)) (χ.val (g 1))]
  abel

private lemma δδ (x : Fˣ) :
    χ.sesDiff.δ 1 (χ.sesAug.δ 0 ((unitsRep F).h0Equiv.symm (baseInv F (.ofMul x)))) =
      χ.symbol x := by
  rw [CRep.h0Equiv_symm_apply, χ.sesAug.cochains.δ_cls 0 _ _ _ _ _ (χ.diff_carryLift x)]
  · exact χ.sesDiff.cochains.δ_cls 1 _ _ (χ.carryLift x) rfl _ (χ.diag_cycle x)
  · exact ContinuousMap.ext fun _ => χ.augmentation_notchLift _

variable [PerfectField E] [Algebra F E] [FiniteDimensional F E]
  (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
  (hi : (GalAbs.restrict i).range = χ.hom.ker)

private def comparison (j : ℤ) : χ.perm.H j ⟶ (unitsRep E).H j :=
  CRep.mapH (GalAbs.restrict i)
    ((unitsRep F).permEval (GalAbs.restrict i) 0 (χ.stabilizer_zero.trans hi.symm)) j ≫
    (along i).H j

private lemma comparison_bijective (j : ℤ) :
    Bijective (χ.comparison i hi j) := by
  let φ := GalAbs.restrict i
  have he : IsOpenEmbedding φ := GalAbs.restrict_isOpenEmbedding i
  let e := (unitsRep F).permCoind φ he (0 : χ.Label) (χ.stabilizer_zero.trans hi.symm)
  unfold comparison
  rw [← CRep.coindLift_shapiroH _ he]
  exact ConcreteCategory.bijective_of_isIso
    ((((CRep.HFunctor _ _ j).mapIso e ≪≫ CRep.shapiroH φ he _ j) ≪≫
       (CRep.HFunctor _ _ j).mapIso (asIso (along i))).hom)

include hi in
private lemma subsingleton_perm : Subsingleton (χ.perm.H 1) :=
  ⟨fun _ _ => (χ.comparison_bijective i hi 1).1 ((unitsRep E).h1Equiv.injective
    (Subsingleton.elim _ _))⟩

omit [PerfectField E] [FiniteDimensional F E] in
private lemma comparison_diag (b : Br F) :
    χ.comparison i hi 2 (χ.diag.H 2 b) = res i b := by
  rw [comparison, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (χ.diag.H 2),
      ← CRep.mapH_pre]
  let φ := GalAbs.restrict i
  have he : χ.diag.res φ ≫ (unitsRep F).permEval φ 0 (χ.stabilizer_zero.trans hi.symm) =
      𝟙 _ := CRep.hom_ext fun _ => rfl
  rw [he]
  rfl

/-- Restriction kernel for an extension cut out by a character. -/
theorem res_eq_zero_iff_symbol
    (he : (GalAbs.restrict i).range = χ.hom.ker) (b : Br F) :
    res i b = 0 ↔ ∃ x : Fˣ, χ.symbol x = b := by
  rw [← χ.comparison_diag i he,
      map_eq_zero_iff _ (χ.comparison_bijective i he 2).1]
  refine ((χ.sesDiff.exact₁ 1).ex b).trans ?_
  constructor
  · rintro ⟨y,rfl⟩
    have : Subsingleton (χ.perm.H (0+1)) := χ.subsingleton_perm i he
    obtain ⟨z,rfl⟩ := ((χ.sesAug.exact₁ 0).ex y).mp (Subsingleton.elim ..)
    obtain ⟨a,rfl⟩ := (unitsRep F).h0Equiv.symm.surjective z
    obtain ⟨x,rfl⟩ := baseInv_surjective a
    exact ⟨x.toMul, (χ.δδ x.toMul).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_, χ.δδ x⟩

private lemma labels_of_quotient (H : Subgroup (GalAbs F))
    (h : MulAction.stabilizer (GalAbs F) (0 : χ.Label) = H) :
    ∃ e : GalAbs F ⧸ H ≃ χ.Label, ∀ g : GalAbs F, e ↑g = g • (0 : χ.Label) := by
  subst H
  exact ⟨Equiv.ofBijective _ ⟨MulAction.injective_ofQuotientStabilizer _ _, fun t => by
      obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq (GalAbs F) 0 t
      exact ⟨↑g,rfl⟩⟩, fun _ => rfl⟩

omit [PerfectField E] in
private lemma norm_sum (a : χ.perm.invariants) (x : Eˣ)
    (hx : along i (a.val 0) = includeBase (.ofMul x))
    (he : (GalAbs.restrict i).range = χ.hom.ker) :
    χ.augmentation a.val =
      includeBase (.ofMul (Units.map (Algebra.norm F) x)) := by
  obtain ⟨e,hoe⟩ := χ.labels_of_quotient _ (χ.stabilizer_zero.trans he.symm)
  let v := a.val
  have hv : unitsRep.val (v 0) = GalAbs.embedding i (x : E) := by
    apply i.injective
    exact (congrArg unitsRep.val hx).trans (GalAbs.embedding_commutes i _).symm
  have heval (q) : unitsRep.val (v (e q)) = GalAbs.cosetEquiv i q (x : E) := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [hoe, GalAbs.cosetEquiv_mk]
      have h : v (g • 0) = (unitsRep F).ρ g (v 0) := by
        have h0 : χ.perm.ρ g v = v := a.prop g
        exact (congrFun h0.symm _).trans (by rw [CRep.perm_ρ, inv_smul_smul])
      rw [h, val_ρ, hv]
      rfl
  apply unitsRep.ext
  change unitsRep.val (∑ t : χ.Label, v t) =
    algebraMap F _ (Algebra.norm F (x : E))
  have sum (s : Finset χ.Label) : unitsRep.val (∑ t ∈ s, v t) =
      ∏ t ∈ s, unitsRep.val (v t) := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, val_zero]
    | insert t s ht ih => rw [Finset.sum_insert ht, Finset.prod_insert ht, val_add, ih]
  let := Fintype.ofEquiv _ e.symm
  rw [sum, Algebra.norm_eq_prod_embeddings,
    ← Equiv.prod_comp e (fun t => unitsRep.val (v t)),
    Finset.prod_congr rfl (fun q _ => heval q)]
  exact Equiv.prod_comp (GalAbs.cosetEquiv i) (fun σ => σ (x : E))

omit [PerfectField E] in
private lemma augmentation_norm (z : χ.perm.H 0) (x : Eˣ)
    (h : (unitsRep E).h0Equiv (χ.comparison i hi 0 z) = baseInv E (.ofMul x)) :
    χ.augmentation.H 0 z =
      (unitsRep F).h0Equiv.symm (baseInv F (.ofMul (Units.map (Algebra.norm F) x))) := by
  rw [comparison, ConcreteCategory.comp_apply, CRep.h0Equiv_natural,
    CRep.h0Equiv_map] at h
  apply (unitsRep F).h0Equiv.injective
  rw [CRep.h0Equiv_natural, LinearEquiv.apply_symm_apply]
  exact Subtype.ext (χ.norm_sum i _ x (congrArg Subtype.val h) hi)

/-- The symbol detects norms. -/
theorem symbol_eq_zero_iff_norm
    (he : (GalAbs.restrict i).range = χ.hom.ker) (x : Fˣ) :
    χ.symbol x = 0 ↔ ∃ y : Eˣ, Units.map (Algebra.norm F) y = x := by
  rw [← χ.δδ x]
  have hδ (w) : χ.sesDiff.δ 1 w = 0 ↔ w = 0 := by
    constructor
    · intro hw
      obtain ⟨t,rfl⟩ := ((χ.sesDiff.exact₃ 1).ex _).mp hw
      have := χ.subsingleton_perm i he
      rw [Subsingleton.elim t 0, map_zero]
    · rintro rfl
      exact map_zero _
  refine (hδ _).trans (((χ.sesAug.exact₃ 0).ex _).trans ?_)
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,hy⟩ := baseInv_surjective ((unitsRep E).h0Equiv (χ.comparison i he 0 z))
    refine ⟨y.toMul, Additive.ofMul.injective (baseInv_injective
      ((unitsRep F).h0Equiv.symm.injective ?_))⟩
    exact (χ.augmentation_norm i he z y.toMul hy.symm).symm.trans hz
  · rintro ⟨y,rfl⟩
    obtain ⟨t,ht⟩ := (unitsRep E).h0Equiv.surjective (baseInv E (.ofMul y))
    obtain ⟨z,rfl⟩ := (χ.comparison_bijective i he 0).2 t
    exact ⟨z, χ.augmentation_norm i he z y ht⟩

end Char
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br
