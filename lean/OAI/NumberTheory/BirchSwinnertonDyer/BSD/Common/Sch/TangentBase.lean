module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadHom
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-!
# Tangent module of a smooth scheme

For a smooth scheme, the tangent module at any A-point is finite projective,
commutes with any base change and, tensored with M, classifies split square-zero
liftings with coefficients M. We first establish compatibility of tangent vectors
with localization for schemes locally of finite presentation.
-/

@[expose] public section

noncomputable section


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory TensorProduct

namespace BSD.Common.Sch

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {X : Sch R} {f : R →+* A} {g : R →+* B}
  {M : Type} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  {N : Type} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]

section Localization

namespace Split

section

variable (s : A) (L : M →ₗ[A] N) [IsLocalizedModule (.powers s) L]

-- Write L/s^n


omit [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] in
include L in
private lemma powBij (n : ℕ) : Function.Bijective fun y : N => s^n • y :=
  (Module.End.isUnit_iff _).mp
    (IsLocalizedModule.map_units (S := .powers s) L ⟨s^n,n,rfl⟩)

private def divide (n : ℕ) : M →ₗ[A] N :=
  ((LinearEquiv.ofBijective (s^n • LinearMap.id : N →ₗ[A] N) (powBij s L n)).symm.toLinearMap).comp L

omit [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] in
private lemma smul_divide (n : ℕ) (m : M) : s^n • divide s L n m = L m := by
  let e := LinearEquiv.ofBijective (s^n • LinearMap.id : N →ₗ[A] N) (powBij s L n)
  exact e.apply_symm_apply (L m)

@[instance_reducible]
private def net : RingNet ℕ (TrivSqZeroExt A N) where
  obj _ := TrivSqZeroExt A M
  map {i j} _ := SplitSq.map (s^(j-i) • LinearMap.id)
  ι i := SplitSq.map (divide s L i)
  map_refl i := by rw [Nat.sub_self, pow_zero, one_smul]; rfl
  map_trans {i j k} h h' := by
    ext x
    · rfl
    · change s^(k-j) • (s^(j-i) • x.snd) = s^(k-i) • x.snd
      rw [← mul_smul, ← pow_add, show k-j+(j-i) = k-i by omega]
  ι_map {i j} h := by
    ext x
    · rfl
    · change divide s L j (s^(j-i) • x.snd) = divide s L i x.snd
      apply (powBij s L i).1
      dsimp only
      rw [map_smul, ← mul_smul, ← pow_add, Nat.add_sub_of_le h, smul_divide, smul_divide]
  surj y := by
    obtain ⟨⟨m,_,i,rfl⟩,hm⟩ := IsLocalizedModule.surj (.powers s) L y.snd
    refine ⟨i, ⟨y.fst,m⟩, TrivSqZeroExt.ext rfl ?_⟩
    change divide s L i m = y.snd
    exact (powBij s L i).1 ((smul_divide s L i m).trans hm.symm)
  inj {i x y} h := by
    have h₁ := congrArg TrivSqZeroExt.fst h
    have h₂ : L x.snd = L y.snd := by
      have k := congrArg TrivSqZeroExt.snd h
      rw [← smul_divide s L i, ← smul_divide s L i y.snd]
      exact congrArg _ k
    obtain ⟨⟨_,n,rfl⟩,hn⟩ := IsLocalizedModule.exists_of_eq (S := .powers s) h₂
    refine ⟨i+n, Nat.le_add_right .., TrivSqZeroExt.ext h₁ ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact hn

@[instance_reducible]
private def netBase (f : R →+* A) :
    (net s L).Base ((SplitSq.incl A N).comp f) where
  of _ := (SplitSq.incl A M).comp f
  map_of _ := SplitSq.map_comp rfl _
  ι_of _ := SplitSq.map_comp rfl _

lemma isLocalizedModule_post [LocallyOfFinitePresentation X.scheme.hom] (x : X.pt f) :
    IsLocalizedModule (.powers s) (postLinear X x L) where
  map_units := by
    rintro ⟨_,n,rfl⟩
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (post (x := x) (s^n • LinearMap.id : N →ₗ[A] N))
    exact bijective_map (x := x) _ _ (X.map_id _) _ (powBij s L n)
  surj v := by
    obtain ⟨n,w,e⟩ := (netBase s L f).exists_pt v.val
    have h := congrArg (X.map (SplitSq.proj A N) (g := f) rfl) e
    rw [X.map_map, v.reduce] at h
    let w' : X.Split x M := ⟨w,h⟩
    have e' : post (divide s L n) w' = v := ext e
    refine ⟨⟨w',s^n,n,rfl⟩, ?_⟩
    change s^n • v = post L w'
    rw [← e', ← post_smul_coeff, show s^n • divide s L n = L from LinearMap.ext (smul_divide s L n)]
  exists_of_eq {v w} h := by
    have e : post (divide s L 0) v = post (divide s L 0) w := by
      have e : divide s L 0 = L := LinearMap.ext fun _ => by simpa using smul_divide s L 0 _
      rw [e]; exact h
    have e' := congrArg val e
    obtain ⟨n,_,hn⟩ := (netBase s L f).exists_pt_eq (i := 0) (X := X) (x := v.val) (y := w.val) e'
    exact ⟨⟨s^n,n,rfl⟩, ext hn⟩

end

lemma exists_right (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] :
    ∃ _ : Module Aᵐᵒᵖ M, IsCentralScalar A M := by
  let i : Aᵐᵒᵖ →+* A :=
    { toFun := MulOpposite.unop, map_zero' := rfl, map_one' := rfl
      map_add' := fun _ _ => rfl, map_mul' := fun _ _ => mul_comm .. }
  let := Module.compHom M i
  exact ⟨Module.compHom M i, ⟨fun _ _ => rfl⟩⟩

variable [Algebra A B] [Module B M] [IsScalarTower A B M] [Module Bᵐᵒᵖ M]
  [IsCentralScalar B M]
  {x : X.pt f} {y : X.pt g}

def towerId (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] :
    M →ₛₗ[algebraMap A B] M :=
  ⟨⟨id, fun _ _ => rfl⟩, fun a m => (IsScalarTower.algebraMap_smul B a m).symm⟩

/-- Changing scalars but not the coefficient module. -/
def extendEquiv (hg : (algebraMap A B).comp f = g) (hy : X.map _ hg x = y) :
    X.Split x M ≃ₗ[A] X.Split y M :=
  LinearEquiv.ofBijective
    (show X.Split x M →ₗ[A] X.Split y M from
    { toFun := map _ hg hy (towerId A B M)
      map_add' := map_add_vec _ _ _ _
      map_smul' := map_smul_vec _ _ _ _ })
    (bijective_map _ hg hy (towerId A B M) Function.bijective_id)

lemma extendEquiv_apply (hg : (algebraMap A B).comp f = g)
    (hy : X.map _ hg x = y) (v : X.Split x M) :
    extendEquiv hg hy v = map _ hg hy (towerId A B M) v := rfl

end Split

variable [Algebra A B] {x : X.pt f} {y : X.pt g}

/-- Linear tangent extension. -/
def tangentExtend (X : Sch R) {x : X.pt f} {y : X.pt g}
    (hg : (algebraMap A B).comp f = g) (hy : X.map _ hg x = y) :
    X.Tangent x →ₗ[A] X.Tangent y where
  toFun := X.tangentMap _ hg hy
  map_add' := map_add _
  map_smul' := (X.tangentMap _ hg hy).map_smulₛₗ

variable (hg : (algebraMap A B).comp f = g) (hy : X.map _ hg x = y)

lemma tangentExtend_factor [Module Aᵐᵒᵖ B] [IsCentralScalar A B] :
    X.tangentExtend hg hy = (Split.extendEquiv hg hy).toLinearMap.comp
      (Split.postLinear X x (Algebra.linearMap A B)) := by
  refine LinearMap.ext fun v => Eq.symm ?_
  exact Split.map_post _ hg hy (Split.towerId A B B) (Algebra.linearMap A B) v

lemma isLocalizedModule_tangentExtend [LocallyOfFinitePresentation X.scheme.hom]
    (s : A) [IsLocalization.Away s B] :
    IsLocalizedModule (.powers s) (X.tangentExtend hg hy) := by
  obtain ⟨_,_⟩ := Split.exists_right A B
  rw [tangentExtend_factor]
  have := Split.isLocalizedModule_post s (Algebra.linearMap A B) x
  exact IsLocalizedModule.of_linearEquiv _ _ _

end Localization

section Tensor

variable {x : X.pt f}

/-- Comparison map giving tangents with coefficients as a tensor product. -/
def tangentTensor (X : Sch R) (x : X.pt f) (M : Type) [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    M ⊗[A] X.Tangent x →ₗ[A] X.Split x M :=
  TensorProduct.lift ((Split.postLinear X x).comp (LinearMap.lsmul A M).flip)

lemma tangentTensor_tmul (m : M) (v : X.Tangent x) :
    X.tangentTensor x M (m ⊗ₜ v) =
      Split.post (LinearMap.toSpanSingleton A M m) v := by
  rw [tangentTensor, lift.tmul]
  rfl

lemma tangentTensor_rTensor (L : M →ₗ[A] N) (t : M ⊗[A] X.Tangent x) :
    X.tangentTensor x N (L.rTensor _ t) = Split.post L (X.tangentTensor x M t) := by
  induction t with
  | add _ _ h k => simp [h,k]
  | tmul m v =>
    rw [LinearMap.rTensor_tmul, tangentTensor_tmul, tangentTensor_tmul, Split.post_post]
    congr 1
    ext
    simp

variable (M) in
lemma AffChart.bijective_tangentTensor {ι : Type} [Finite ι]
    (c : X.AffChart) (hx : c.contains x) (u : ι → c.S)
    (het : Etale (c.toAffine u).scheme.left) :
    Function.Bijective (X.tangentTensor x M) := by
  classical
  let := Fintype.ofFinite ι
  let e := TensorProduct.congr (LinearEquiv.refl A M) (c.etaleEquiv hx u het A) ≪≫ₗ
    piScalarRight A A M ι
  suffices (c.etaleEquiv hx u het M) ∘ X.tangentTensor x M = ⇑e from
    (Function.Bijective.of_comp_iff' (c.etaleEquiv hx u het M).bijective _).mp
      (this.symm ▸ e.bijective)
  funext t
  change c.etaleEquiv hx u het M (X.tangentTensor x M t) = e t
  induction t with
  | add _ _ h k => simp [h,k]
  | tmul m v =>
    ext j
    simp [e, tangentTensor_tmul, etaleEquiv_apply, c.dsplit_post hx]

lemma bijective_tangentTensor_of_extend [Algebra A B] [Module B M] [IsScalarTower A B M]
    [Module Bᵐᵒᵖ M] [IsCentralScalar B M] {y : X.pt g}
    (hg : (algebraMap A B).comp f = g) (hy : X.map _ hg x = y)
    (hbc : IsBaseChange B (X.tangentExtend hg hy))
    (h : Function.Bijective (X.tangentTensor y M)) :
    Function.Bijective (X.tangentTensor x M) := by
  let e := (AlgebraTensorModule.cancelBaseChange A B B M (X.Tangent x)).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl B M) hbc.equiv
  refine (Function.Bijective.of_comp_iff' (Split.extendEquiv hg hy (M := M)).bijective _).mp ?_
  suffices Split.extendEquiv hg hy ∘ X.tangentTensor x M = X.tangentTensor y M ∘ e from
    this.symm ▸ h.comp e.bijective
  funext t
  change Split.extendEquiv hg hy (X.tangentTensor x M t) = X.tangentTensor y M (e t)
  induction t with
  | add _ _ h k => simp [h,k]
  | tmul m v =>
    have he : e (m ⊗ₜ v) = m ⊗ₜ (Split.map _ hg hy (algebraMap A B).toSemilinearMap v) := by
      simp [e, hbc.equiv_tmul]
      rfl
    rw [he, tangentTensor_tmul, tangentTensor_tmul, Split.extendEquiv_apply, Split.map_post,
      Split.post_map]
    congr 1
    apply LinearMap.ext
    intro a
    exact (IsScalarTower.algebraMap_smul B a m).symm

end Tensor

/-- Cover probe by localizations admitting étale charts. -/
lemma etale_chart_cover (X : Sch R) [Smooth X.scheme.hom] (x : X.pt f) :
    ∃ t : Set A, Ideal.span t = ⊤ ∧ ∀ s ∈ t,
      ∃ (c : X.AffChart) (n : ℕ) (v : Fin n → c.S),
        c.contains (X.atLoc s x) ∧ Etale (c.toAffine v).scheme.left := by
  refine ⟨{s | ∃ (c : X.AffChart) (n : ℕ) (v : Fin n → c.S),
        c.contains (X.atLoc s x) ∧ Etale (c.toAffine v).scheme.left}, ?_, fun _ => id⟩
  by_contra hn
  obtain ⟨p,hp,h⟩ := Ideal.exists_le_maximal _ hn
  let m : PrimeSpectrum A := ⟨p,hp.isPrime⟩
  obtain ⟨K,_,_,y,hy⟩ := exists_support_field (X.probe x m)
  obtain ⟨c,n,v,hc,e⟩ := X.exists_etale_chart y
  rw [c.contains_iff, hy] at hc
  obtain ⟨s,hs,k⟩ := c.exists_contains_atLoc x m hc
  exact hs (h (Ideal.subset_span ⟨c,n,v,k,e⟩))

variable (X) [Smooth X.scheme.hom]

lemma tangent_finitePresentation (x : X.pt f) :
    Module.FinitePresentation A (X.Tangent x) := by
  obtain ⟨t,ht,h⟩ := X.etale_chart_cover x
  let L (s : t) : X.Tangent x →ₗ[A] X.Tangent (X.atLoc s.1 x) := X.tangentExtend rfl rfl
  have hl (s : t) : IsLocalizedModule (.powers s.val) (L s) :=
    isLocalizedModule_tangentExtend ..
  apply Module.FinitePresentation.of_localizationSpan' t ht
    (Rₚ := fun s => Localization.Away s.val) L
  intro s
  obtain ⟨c,n,v,hc,het⟩ := h _ s.property
  exact Module.FinitePresentation.of_equiv (c.etaleEquiv hc v het _).symm

lemma bijective_tangentTensor (x : X.pt f) (M : Type) [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] :
    Function.Bijective (X.tangentTensor x M) := by
  obtain ⟨t,ht,h⟩ := X.etale_chart_cover x
  apply bijective_of_localized_span t ht
  rintro ⟨s,hs⟩
  obtain ⟨c,n,v,hc,het⟩ := h _ hs
  let B := Localization.Away s
  let N := B ⊗[A] M
  let L : M →ₗ[A] N := TensorProduct.mk A B M 1
  obtain ⟨_,_⟩ := Split.exists_right A N
  obtain ⟨_,_⟩ := Split.exists_right B N
  let k : X.Tangent x →ₗ[A] X.Tangent (X.atLoc s x) := X.tangentExtend rfl rfl
  have hk : IsLocalizedModule (.powers s) k := isLocalizedModule_tangentExtend ..
  have ht' : Function.Bijective (X.tangentTensor x N) :=
    bijective_tangentTensor_of_extend rfl rfl (hk.isBaseChange (.powers s) B k)
      (c.bijective_tangentTensor _ hc v het)
  have := Split.isLocalizedModule_post s L x
  have : IsLocalizedModule (.powers s) (L.rTensor (X.Tangent x)) :=
    IsLocalizedModule.rTensor A _ L
  apply (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
    (L.rTensor _) (Split.postLinear X x L)).mp
  convert ht' using 2
  apply IsLocalizedModule.linearMap_ext (.powers s) (L.rTensor _) (Split.postLinear X x L)
  refine LinearMap.ext fun t => ?_
  rw [LinearMap.comp_apply, IsLocalizedModule.map_apply]
  exact (tangentTensor_rTensor L t).symm

lemma isBaseChange_tangentExtend [Algebra A B] {x : X.pt f} {y : X.pt g}
    (hg : (algebraMap A B).comp f = g) (hy : X.map _ hg x = y) :
    IsBaseChange B (X.tangentExtend hg hy) := by
  obtain ⟨_,_⟩ := Split.exists_right A B
  let e := (X.tangentExtend hg hy).liftBaseChange B
  suffices Function.Bijective e from
    IsBaseChange.of_equiv (LinearEquiv.ofBijective e this) (fun v => by simp [e])
  suffices ⇑e = Split.extendEquiv hg hy ∘ X.tangentTensor x B by
    rw [this]
    exact (Split.extendEquiv hg hy).bijective.comp (X.bijective_tangentTensor x B)
  funext t
  change e t = Split.extendEquiv hg hy (X.tangentTensor x B t)
  induction t with
  | add _ _ h k => simp [h,k]
  | tmul b v =>
    rw [show e (b ⊗ₜ v) = b • Split.map _ hg hy (algebraMap A B).toSemilinearMap v from
      LinearMap.liftBaseChange_tmul ..]
    rw [tangentTensor_tmul, Split.extendEquiv_apply, Split.map_post, Split.smul_eq_post,
      Split.post_map]
    congr 1
    apply LinearMap.ext
    intro a
    exact (mul_comm _ _).trans (Algebra.smul_def a b).symm

lemma tangent_finite_projective (x : X.pt f) :
    Module.Finite A (X.Tangent x) ∧ Module.Projective A (X.Tangent x) := by
  have := X.tangent_finitePresentation x
  refine ⟨inferInstance, ?_⟩
  let y (p : Ideal A) [p.IsMaximal] :=
    X.map (algebraMap A (Localization.AtPrime p)) rfl x
  let L (p : Ideal A) [p.IsMaximal] : X.Tangent x →ₗ[A] X.Tangent (y p) :=
    X.tangentExtend rfl rfl
  have hl (p : Ideal A) [p.IsMaximal] : IsLocalizedModule p.primeCompl (L p) :=
    (isLocalizedModule_iff_isBaseChange _ (Localization.AtPrime p) _).mpr
      (X.isBaseChange_tangentExtend ..)
  apply Module.projective_of_localization_maximal'
    (fun p => Localization.AtPrime p) (fun p => X.Tangent (y p)) L (inst := hl)
  intro p _
  obtain ⟨c,n,v,hc,het⟩ := X.exists_etale_chart (y p)
  exact Module.Projective.of_equiv (c.etaleEquiv hc v het _).symm

lemma surjective_post (x : X.pt f) (L : M →ₗ[A] N) (h : Function.Surjective L) :
    Function.Surjective (Split.post (x := x) L) := by
  intro v
  obtain ⟨t,rfl⟩ := (X.bijective_tangentTensor _ _).2 v
  obtain ⟨t,rfl⟩ := LinearMap.rTensor_surjective _ h t
  exact ⟨_,(tangentTensor_rTensor L t).symm⟩

lemma surjective_split_map
    {Q : Type} [AddCommGroup Q] [Module B Q] [Module Bᵐᵒᵖ Q] [IsCentralScalar B Q]
    {x : X.pt f} {y : X.pt g} (i : A →+* B) (hi : i.comp f = g)
    (e : X.map i hi x = y) (L : M →ₛₗ[i] Q) (h : Function.Surjective L) :
    Function.Surjective (Split.map i hi e L) := by
  let := Module.compHom Q i
  obtain ⟨_,_⟩ := Split.exists_right A Q
  let l : M →ₗ[A] Q :=
    { toFun := L, map_add' := map_add _, map_smul' := L.map_smulₛₗ }
  let j : Q →ₛₗ[i] Q := ⟨⟨id,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  intro w
  obtain ⟨w,rfl⟩ := (Split.bijective_map i hi e j Function.bijective_id).2 w
  obtain ⟨v,rfl⟩ := X.surjective_post x l h w
  exact ⟨v,(Split.map_post i hi e j l v).symm⟩

omit [Smooth X.scheme.hom] in
lemma tangentTensor_naturality {Y : Sch R} (u : X ⟶ Y)
    {x : X.pt f} {y : Y.pt f} (e : u.app f x = y) (t : M ⊗[A] X.Tangent x) :
    u.splitTo e M (X.tangentTensor x M t) =
      Y.tangentTensor y M ((u.tangentTo e).lTensor M t) := by
  induction t with
  | add _ _ h k => simp [h,k]
  | tmul m v =>
    rw [LinearMap.lTensor_tmul, tangentTensor_tmul, tangentTensor_tmul, u.splitTo_post]

variable {X}

variable (M) in
lemma NatHom.bijective_splitTo_of_tangent {Y : Sch R} [Smooth Y.scheme.hom]
    (u : X ⟶ Y) {x : X.pt f} {y : Y.pt f}
    (e : u.app f x = y) (h : Function.Bijective (u.tangentTo e)) :
    Function.Bijective (u.splitTo e M) := by
  apply (Function.Bijective.of_comp_iff _ (X.bijective_tangentTensor x M)).mp
  have he : u.splitTo e M ∘ X.tangentTensor x M =
      Y.tangentTensor y M ∘ (u.tangentTo e).lTensor M :=
    funext (X.tangentTensor_naturality u e)
  rw [he]
  exact (Y.bijective_tangentTensor y M).comp ((LinearEquiv.ofBijective _ h).lTensor M).bijective

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
