module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.Rational

/-!
# Rational frames: spans and lifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight
open Function

open Module hiding Finite
variable {p : Nat.Primes}
  {M N : Type} [AddCommGroup M] [Module ℤ_[p] M]
    [AddCommGroup N] [Module ℤ_[p] N]
  {E F : Type} [AddCommGroup E] [Module ℚ_[p] E]
    [AddCommGroup F] [Module ℚ_[p] F]
  {ι κ : Type}
  {f : M →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] E} {b : ι → E}

local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]


lemma based [Module.Finite R M] (hf : InvertsP f) (b : Basis ι K E) :
    Based p f b where
  fg := inferInstance
  card := (finrank_eq_nat_card_basis b).symm.trans hf.finrank
  indep := b.linearIndependent
  spans _ := by rw [hf.span]; trivial

lemma mem_span_comp_iff (i : E →ₗ[K] F) (hi : Injective i) {x : E} :
    i x ∈ Submodule.span K (Set.range (i.comp f)) ↔
      x ∈ Submodule.span K (Set.range f) := by
  rw [LinearMap.coe_comp,Set.range_comp,← Submodule.map_span]
  exact hi.mem_set_image

lemma based_comp_iff (i : E →ₗ[K] F) (hi : Injective i) :
    Based p (i.comp f) (i ∘ b) ↔ Based p f b := by
  constructor
  · intro h
    exact ⟨h.fg,h.card,h.indep.of_comp i,fun j => (mem_span_comp_iff i hi).mp (h.spans j)⟩
  · intro h
    exact ⟨h.fg,h.card,h.indep.map' i (LinearMap.ker_eq_bot.mpr hi),
      fun j => (mem_span_comp_iff i hi).mpr (h.spans j)⟩

lemma Based.comp (h : Based p f b) (i : E →ₗ[K] F) (hi : Injective i) :
    Based p (i.comp f) (i ∘ b) :=
  (based_comp_iff i hi).mpr h

lemma liftWeight_comp_iff (i : E →ₗ[K] F) (hi : Injective i) {w : ℤ} :
    LiftWeight p (i.comp f) (i ∘ b) w ↔ LiftWeight p f b w := by
  simp only [LiftWeight,LinearMap.comp_apply,comp_apply,← map_smul,hi.eq_iff]


abbrev ambient (f : M →ₛₗ[toK] E) := Submodule.span K (Set.range f)

abbrev tight (f : M →ₛₗ[toK] E) : M →ₛₗ[toK] ambient f :=
  f.codRestrict _ fun _ => Submodule.subset_span (Set.mem_range_self _)

lemma tight_span (f : M →ₛₗ[toK] E) :
    Submodule.span K (Set.range (tight f)) = ⊤ :=
  top_unique fun x _ =>
    (mem_span_comp_iff (ambient f).subtype Subtype.val_injective).mp x.prop

abbrev Based.columns (h : Based p f b) (i : ι) : ambient f := ⟨b i,h.spans i⟩

lemma Based.tight' (h : Based p f b) : Based p (tight f) h.columns :=
  (based_comp_iff (ambient f).subtype Subtype.val_injective).mp h

open Filter

lemma eventually_lift {e} (he : e ∈ ambient f) :
    ∀ᶠ n : ℕ in atTop, ∃ x, f x = (p : K)^n • e := by
  obtain ⟨m,x,hx⟩ := InvertsP.surj_of_span (tight_span f) ⟨e,he⟩
  replace hx : f x = (p.val ^ m : ℕ) • e := congrArg Subtype.val hx
  filter_upwards [eventually_ge_atTop m] with n hn
  refine ⟨p.val ^ (n-m) • x, ?_⟩
  rw [map_nsmul,hx,← mul_smul,← pow_add,Nat.sub_add_cancel hn,← Nat.cast_pow,Nat.cast_smul_eq_nsmul]

lemma Based.eventually_lifts [Finite ι] (h : Based p f b) :
    ∀ᶠ n : ℕ in atTop, ∃ x : ι → M, ∀ i, f (x i) = (p : K)^n • b i := by
  filter_upwards [eventually_all.mpr (fun i => eventually_lift (h.spans i))] with n hn
  choose x hx using hn
  exact ⟨x,hx⟩

lemma Based.lifts [Finite ι] (h : Based p f b) :
    ∃ (r : K) (_ : r ≠ 0) (x : ι → M), ∀ i, f (x i) = r • b i := by
  obtain ⟨n,x,hx⟩ := h.eventually_lifts.exists
  exact ⟨_,pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero),x,hx⟩

lemma Based.spec [Finite ι] (h : Based p f b) : LiftWeight p f b (weight p f b) := by
  obtain ⟨r,hr,x,hx⟩ := h.lifts
  exact weight_spec p f b ⟨_,r,hr,x,hx,rfl⟩

section
variable [Finite ι] (h : Based p f b)
  {r : ℚ_[p]} (hr : r ≠ 0) {x : ι → M} (hx : ∀ i, f (x i) = r • b i)

include h hr hx

omit [Finite ι] in
lemma Based.lift_vanish [Fintype ι] (c : ι → R) (hc : f (∑ i, c i • x i) = 0) (i) :
    c i = 0 := by
  simp only [map_sum,map_smulₛₗ,hx,← mul_smul] at hc
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).mp
    ((mul_eq_zero.mp (Fintype.linearIndependent_iff.mp h.indep _ hc i)).resolve_right hr)

lemma Based.lift_indep : LinearIndependent R x := by
  let := Fintype.ofFinite ι
  exact Fintype.linearIndependent_iff.mpr fun c hc =>
    h.lift_vanish hr hx c (by rw [hc,map_zero])

omit [Finite ι] in
lemma Based.lift_inj [Fintype ι] : Injective (Fintype.linearCombination R x) := by
  rw [injective_iff_map_eq_zero]
  exact fun c hc => funext (Fintype.linearIndependent_iff.mp (h.lift_indep hr hx) c hc)

lemma Based.lift_finite : Finite (M ⧸ Submodule.span R (Set.range x)) := by
  have := h.fg
  let := Fintype.ofFinite ι
  apply (FGP.finite_iff p _).mpr
  have eq := (Submodule.span R (Set.range x)).finrank_quotient_add_finrank
  rwa [finrank_span_eq_card (h.lift_indep hr hx),← Nat.card_eq_fintype_card,
    h.card,add_eq_right] at eq

end

lemma Based.p_tors [Finite ι] (h : Based p f b) {y : M} (hy : f y = 0) :
    ∃ n : ℕ, p.val ^ n • y = 0 := by
  let := Fintype.ofFinite ι
  obtain ⟨r,hr,x,hx⟩ := h.lifts
  let G := Submodule.span R (Set.range x)
  let n := alog p (M ⧸ G)
  have : Finite (M ⧸ G) := h.lift_finite hr hx
  have hG : p.val ^ n • y ∈ G := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change G.mkQ _ = 0
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
    exact FGP.pow_alog_smul p _
  obtain ⟨c,hc⟩ : p.val ^ n • y ∈ (Fintype.linearCombination R x).range := by
    rw [Fintype.range_linearCombination]; exact hG
  have hc0 : c = 0 := funext
    (h.lift_vanish hr hx c (by rw [← Fintype.linearCombination_apply,hc,map_nsmul,hy,smul_zero]))
  exact ⟨n,by rw [← hc,hc0,map_zero]⟩

lemma Based.invertsP [Finite ι] (h : Based p f b)
    (span : Submodule.span K (Set.range f) = ⊤) : InvertsP f :=
  ⟨InvertsP.surj_of_span span,fun h' => h.p_tors h'⟩

lemma Based.tight_invertsP [Finite ι] (h : Based p f b) :
    InvertsP (tight f) :=
  h.tight'.invertsP (tight_span f)


lemma Based.span [Finite ι] (h : Based p f b) :
    Submodule.span K (Set.range b) = ambient f := by
  have := h.fg
  have := h.tight_invertsP.finite
  let := Fintype.ofFinite ι
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h.spans i)
  · rw [finrank_span_eq_card h.indep,h.tight_invertsP.finrank,← h.card,
      Nat.card_eq_fintype_card]

def Based.basis [Finite ι] (h : Based p f b) : Basis ι K (ambient f) :=
  Basis.mk h.tight'.indep (by rw [h.tight'.span]; exact (tight_span f).ge)

lemma Based.basis_apply [Finite ι] (h : Based p f b) (i) :
    (h.basis i : E) = b i := by simp [Based.basis,Based.columns]


/-- Map with finite kernel/cokernel, with given length index
(cokernel minus kernel). -/
structure Index (a : M →ₗ[R] N) (i : ℤ) : Prop where
  ker : Finite a.ker
  coker : Finite (N ⧸ a.range)
  val : alog p (N ⧸ a.range) - (alog p a.ker : ℤ) = i

lemma Index.uniq {a : M →ₗ[R] N} {i j : ℤ}
    (ha : Index a i) (hb : Index a j) : i = j :=
  ha.val.symm.trans hb.val

lemma Index.of_bijective {a : M →ₗ[R] N} (ha : Bijective a) :
    Index a 0 := by
  constructor
  · rw [LinearMap.ker_eq_bot.mpr ha.injective]
    infer_instance
  · rw [LinearMap.range_eq_top.mpr ha.surjective]
    infer_instance
  · rw [LinearMap.ker_eq_bot.mpr ha.injective,LinearMap.range_eq_top.mpr ha.surjective,
      alog_unique,alog_unique,sub_self]

lemma Index.mkQ (S : Submodule R M) [Finite S] :
    Index S.mkQ (-alog p S) := by
  constructor
  · rw [Submodule.ker_mkQ]; infer_instance
  · rw [Submodule.range_mkQ]; infer_instance
  · rw [Submodule.ker_mkQ,Submodule.range_mkQ,alog_unique]; omega

lemma Index.of_quotients (a : M →ₗ[R] N) (S : Submodule R M) (T : Submodule R N)
    (hi : Set.InjOn a S) (h : S.map a = T)
    (hs : Finite (M ⧸ S)) (ht : Finite (N ⧸ T)) :
    Index a (alog p (N ⧸ T) - alog p (M ⧸ S)) := by
  let i := S.mkQ.comp a.ker.subtype
  have hii : Injective i := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (hi ((Submodule.Quotient.mk_eq_zero ..).mp hx) (S.zero_mem)
      ((LinearMap.mem_ker.mp x.prop).trans (map_zero a).symm))
  let u := S.mapQ T a (Submodule.map_le_iff_le_comap.mp h.le)
  have hu (x : M) : u (S.mkQ x) = T.mkQ (a x) := rfl
  let v := T.liftQ a.range.mkQ (by
    rw [Submodule.ker_mkQ,← h]
    rintro _ ⟨x,_,rfl⟩; exact ⟨_,rfl⟩)
  have hv (x : N) : v (T.mkQ x) = a.range.mkQ x := rfl
  have hvs : Surjective v := by
    intro y
    obtain ⟨x,rfl⟩ := a.range.mkQ_surjective y
    exact ⟨_,hv x⟩
  have e : Exact i u.rangeRestrict := by
    intro x
    rw [Subtype.ext_iff]
    change u x = 0 ↔ _
    constructor
    · obtain ⟨x,rfl⟩ := S.mkQ_surjective x
      rw [hu,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      intro hx
      obtain ⟨y,hy,ey⟩ := h.ge hx
      refine ⟨⟨x-y,LinearMap.mem_ker.mpr (by rw [map_sub,ey,sub_self])⟩,?_⟩
      change S.mkQ (x-y) = _
      have : S.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero ..).mpr hy
      rw [map_sub,this,sub_zero]
    · rintro ⟨x,rfl⟩
      change u (S.mkQ x) = _
      rw [hu,LinearMap.mem_ker.mp x.prop,map_zero]
  have e' : Exact u.range.subtype v := by
    intro y
    change _ ↔ y ∈ u.range.subtype.range
    rw [Submodule.range_subtype]
    constructor
    · obtain ⟨y,rfl⟩ := T.mkQ_surjective y
      rw [hv,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      rintro ⟨x,rfl⟩; exact ⟨_,hu x⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := S.mkQ_surjective x
      rw [hu,hv,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact ⟨_,rfl⟩
  have hk := Finite.of_injective _ hii
  have hc := Finite.of_surjective _ hvs
  refine ⟨hk,hc,?_⟩
  rw [alog_exact p e hii u.surjective_rangeRestrict,
    alog_exact p e' Subtype.val_injective hvs]
  omega

lemma Based.index_of_lifts [Finite ι] (h : Based p f b) {g : N →ₛₗ[toK] F}
    {c : ι → F} (k : Based p g c) (a : M →ₗ[R] N)
    {r s : K} (hr : r ≠ 0) (hs : s ≠ 0)
    {x : ι → M} (hx : ∀ i, f (x i) = r • b i)
    (hy : ∀ i, g ((a ∘ x) i) = s • c i) :
    Index a (alog p (N ⧸ Submodule.span R (Set.range (a ∘ x))) -
      alog p (M ⧸ Submodule.span R (Set.range x))) := by
  refine .of_quotients _ _ _ ?_ (by rw [Submodule.map_span,Set.range_comp])
    (h.lift_finite hr hx) (k.lift_finite hs hy)
  let := Fintype.ofFinite ι
  rw [← Fintype.range_linearCombination]
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ eq
  have : u = v := k.lift_inj hs hy (by
    simpa only [Fintype.linearCombination_apply,map_sum,map_smul,comp_apply] using eq)
  rw [this]

lemma Based.index_for_liftWeight [Finite ι] (h : Based p f b) {g : N →ₛₗ[toK] F}
    (a : M →ₗ[R] N) (u : E →ₗ[K] F) (hu : ∀ x, g (a x) = u (f x))
    (k : Based p g (u ∘ b)) {w} (hw : LiftWeight p f b w) :
    ∃ v, LiftWeight p g (u ∘ b) v ∧ Index a (v - w) := by
  obtain ⟨r,hr,x,hx,rfl⟩ := hw
  have hy (i) : g ((a ∘ x) i) = r • (u ∘ b) i := by rw [comp_apply,hu,hx,map_smul]; rfl
  refine ⟨_,⟨r,hr,_,hy,rfl⟩,?_⟩
  rw [sub_sub_sub_cancel_right]
  exact h.index_of_lifts k a hr hr hx hy


abbrev clean (p : Nat.Primes) (M : Type) [AddCommGroup M] [Module ℤ_[p] M] :=
  M ⧸ Submodule.torsion ℤ_[p] M

lemma torsion_le_ker (f : M →ₛₗ[toK] E) : Submodule.torsion R M ≤ f.ker := by
  intro x hx
  obtain ⟨r,hr⟩ := (Submodule.mem_torsion_iff x).mp hx
  replace hr : f ((r : R) • x) = 0 := (congrArg f hr).trans (map_zero f)
  rw [map_smulₛₗ,smul_eq_zero] at hr
  exact hr.resolve_left ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).mpr
    (nonZeroDivisors.ne_zero r.prop))

def washed (f : M →ₛₗ[toK] E) : clean p M →ₛₗ[toK] E :=
  (Submodule.torsion R M).liftQ f (torsion_le_ker f)

lemma washed_mk (x : M) : washed f (Submodule.Quotient.mk x) = f x := rfl

lemma washed_invertsP (hf : InvertsP f) : InvertsP (washed f) where
  surj y := by
    obtain ⟨n,x,hx⟩ := hf.surj y
    exact ⟨n,_,(washed_mk x).trans hx⟩
  ker {z} hz := by
    obtain ⟨x,rfl⟩ := (Submodule.torsion R M).mkQ_surjective z
    obtain ⟨n,hn⟩ := hf.ker (x := x) hz
    exact ⟨n,by rw [← map_nsmul,hn,map_zero]⟩

lemma clean_free [Module.Finite R M] : Module.Free R (clean p M) :=
  inferInstance

lemma finrank_clean [Module.Finite R M] : finrank R (clean p M) = finrank R M := by
  have h := (Submodule.torsion R M).finrank_quotient_add_finrank
  rwa [(FGP.finite_iff p (Submodule.torsion R M)).mp inferInstance,add_zero] at h

abbrev CleanBasis (p : Nat.Primes) (M : Type) [AddCommGroup M] [Module ℤ_[p] M] (ι : Type) :=
  Basis ι ℤ_[p] (clean p M)

lemma Based.exists_cleanBasis [Finite ι] (h : Based p f b) : Nonempty (CleanBasis p M ι) := by
  let := Fintype.ofFinite ι
  have := h.fg
  exact ⟨(finBasis R (clean p M)).reindex
    (Fintype.equivFinOfCardEq (by rw [finrank_clean,← h.card,Nat.card_eq_fintype_card])).symm⟩

/-- Basis induced by a basis modulo torsion. -/
def washedBasis (hf : InvertsP f) (t : CleanBasis p M ι) : Basis ι K E :=
  (washed_invertsP hf).basis t

lemma washedBasis_apply (hf : InvertsP f) (t : CleanBasis p M ι) (i) :
    washedBasis hf t i = washed f (t i) :=
  (washed_invertsP hf).basis_apply t i

lemma washedBasis_repr (hf : InvertsP f) (t : CleanBasis p M ι) (x) (i) :
    (washedBasis hf t).repr (f x) i = toK (t.repr (Submodule.Quotient.mk x) i) :=
  (washed_invertsP hf).basis_repr t (Submodule.Quotient.mk x) i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight
