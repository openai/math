module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.Weight
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Exact operations on weights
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


variable {P : Type} [AddCommGroup P] [Module ℤ_[p] P]
  {G : Type} [AddCommGroup G] [Module ℚ_[p] G]
  {g : N →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] F} {h : P →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] G}
  {a : M →ₗ[ℤ_[p]] N} {q : N →ₗ[ℤ_[p]] P}

lemma alog_quotient (he : Exact a q) (hq : Surjective q)
    (S : Submodule R M) (T : Submodule R N) (U : Submodule R P)
    (hs : T.comap a = S) (hu : T.map q = U)
    (hfs : Finite (M ⧸ S)) (hfu : Finite (P ⧸ U)) :
    alog p (N ⧸ T) = alog p (M ⧸ S) + alog p (P ⧸ U) := by
  let i := S.mapQ T a hs.ge
  let j := T.mapQ U q (Submodule.map_le_iff_le_comap.mp hu.le)
  have im (x) : i (S.mkQ x) = T.mkQ (a x) := rfl
  have jm (x) : j (T.mkQ x) = U.mkQ (q x) := rfl
  apply alog_exact p (f := i) (g := j)
  · intro z
    constructor
    · obtain ⟨z,rfl⟩ := T.mkQ_surjective z
      rw [jm,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      intro hz
      obtain ⟨y,hy,ey⟩ := hu.ge hz
      obtain ⟨x,hx⟩ := (he (z-y)).mp (by rw [map_sub,ey,sub_self])
      have : T.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero ..).mpr hy
      exact ⟨S.mkQ x,by rw [im,hx,map_sub,this,sub_zero]⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := S.mkQ_surjective x
      rw [im,jm,he.apply_apply_eq_zero,map_zero]
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := S.mkQ_surjective x
    rw [im]
    simp only [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact fun hx => hs.le hx
  · intro z
    obtain ⟨z,rfl⟩ := U.mkQ_surjective z
    obtain ⟨z,rfl⟩ := hq z
    exact ⟨_,jm z⟩

abbrev net (p : Nat.Primes) {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (x : ι → M) :=
  Submodule.span ℤ_[p] (Set.range x)

lemma alog_quotient_net [Finite κ]
    (ha : Injective a) (he : Exact a q) (hq : Surjective q)
    (x : ι → M) (y : κ → N)
    (hy : LinearIndependent R (q ∘ y))
    (hfs : Finite (M ⧸ net p x)) (hfu : Finite (P ⧸ net p (q ∘ y))) :
    alog p (N ⧸ net p (Sum.elim (a ∘ x) y)) =
      alog p (M ⧸ net p x) + alog p (P ⧸ net p (q ∘ y)) := by
  rw [show net p (Sum.elim (a ∘ x) y) =
      (net p x).map a ⊔ net p y by
    simp only [net,Submodule.map_span,← Set.range_comp,← Submodule.span_union]
    congr 1
    ext
    simp]
  refine alog_quotient he hq _ _ _ ?_ ?_ hfs hfu
  · apply le_antisymm _ (Submodule.map_le_iff_le_comap.mp le_sup_left)
    let := Fintype.ofFinite κ
    intro z hz
    obtain ⟨_,⟨t,ht,rfl⟩,u,hu,eq⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c,rfl⟩ : u ∈ (Fintype.linearCombination R y).range := by
      rw [Fintype.range_linearCombination]; exact hu
    have hc := congrArg q eq
    rw [map_add,he.apply_apply_eq_zero,he.apply_apply_eq_zero,zero_add,
      Fintype.linearCombination_apply,map_sum] at hc
    simp only [map_smul] at hc
    have : c = 0 := funext (Fintype.linearIndependent_iff.mp hy c hc)
    rw [this,map_zero,add_zero,ha.eq_iff] at eq
    rwa [← eq]
  · have ve : ((net p x).map a).map q = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨_,⟨_,_,rfl⟩,rfl⟩
      exact he.apply_apply_eq_zero _
    rw [Submodule.map_sup,ve,bot_sup_eq]
    simp only [net,Submodule.map_span,Set.range_comp]

lemma weight_exact [Finite ι] [Finite κ]
    (ha : Injective a) (he : Exact a q) (hq : Surjective q)
    (u : E →ₗ[K] F) (v : F →ₗ[K] G)
    (hu : ∀ x, g (a x) = u (f x)) (hv : ∀ y, h (q y) = v (g y))
    {c : κ → F}
    (bf : Based p f b) (bg : Based p g (Sum.elim (u ∘ b) c))
    (bh : Based p h (v ∘ c)) :
    weight p g (Sum.elim (u ∘ b) c) =
      weight p f b + weight p h (v ∘ c) := by
  obtain ⟨n,⟨x,hx⟩,z,hz⟩ := (bf.eventually_lifts.and bg.eventually_lifts).exists
  let y := z ∘ Sum.inr
  have hx' (i) : g (Sum.elim (a ∘ x) y i) = (p : K)^n • Sum.elim (u ∘ b) c i := by
    cases i with
    | inl i => rw [Sum.elim_inl,comp_apply,hu,hx,map_smul]; rfl
    | inr j => exact hz _
  have hy (j) : h ((q ∘ y) j) = (p : K)^n • (v ∘ c) j := by
    rw [comp_apply,hv,show g (y j) = _ from hz (.inr j),map_smul]
    rfl
  have hn : (p : K)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  have eq := alog_quotient_net ha he hq x y (bh.lift_indep hn hy)
    (bf.lift_finite hn hx) (bh.lift_finite hn hy)
  unfold net at eq
  rw [bf.weight_of_lifts hn hx,bg.weight_of_lifts hn hx',bh.weight_of_lifts hn hy,
    eq,Nat.card_sum,Nat.cast_add,Nat.cast_add,add_mul]
  abel

lemma independent_sum [Finite ι] [Finite κ] {c : κ → E}
    (v : E →ₗ[K] F) (hb : LinearIndependent K b) (hv : ∀ i, v (b i) = 0)
    (hc : LinearIndependent K (v ∘ c)) :
    LinearIndependent K (Sum.elim b c) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff]
  intro x hx
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at hx
  have e := congrArg v hx
  simp only [map_add,map_sum,map_smul,hv,smul_zero,Finset.sum_const_zero,
    zero_add,map_zero] at e
  have right := Fintype.linearIndependent_iff.mp hc _ e
  simp only [right,zero_smul,Finset.sum_const_zero,add_zero] at hx
  rintro (i|j)
  · exact Fintype.linearIndependent_iff.mp hb _ hx i
  · exact right j

lemma independent_sum_iff [Finite ι] [Finite κ] {c : κ → E}
    (v : E →ₗ[K] F) (hb : LinearIndependent K b)
    (hv : v.ker = Submodule.span K (Set.range b)) :
    LinearIndependent K (Sum.elim b c) ↔ LinearIndependent K (v ∘ c) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  refine ⟨?_, independent_sum v hb (fun i =>
    hv.ge (Submodule.subset_span (Set.mem_range_self i)))⟩
  simp only [Fintype.linearIndependent_iff]
  intro li x hx j
  have hm : -(∑ j, x j • c j) ∈ v.ker := by
    rw [LinearMap.mem_ker,map_neg,map_sum,neg_eq_zero]
    simp only [map_smul]; exact hx
  obtain ⟨y,hy⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hv.le hm)
  exact li (Sum.elim y x) (by simp [Fintype.sum_sum_type,hy]) (.inr j)

lemma finrank_add [Module.Finite R N]
    (ha : Injective a) (he : Exact a q) (hq : Surjective q) :
    finrank R M + finrank R P = finrank R N := by
  rw [add_comm,← LinearMap.finrank_range_of_inj ha,
    ← (he.linearEquivOfSurjective hq).finrank_eq,
    Submodule.finrank_quotient_add_finrank]

lemma map_mem_ambient (u : E →ₗ[K] F)
    (hu : ∀ x, g (a x) = u (f x)) {x} (hx : x ∈ ambient f) :
    u x ∈ ambient g := by
  suffices ambient f ≤ (ambient g).comap u from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact Submodule.subset_span ⟨_,hu x⟩

/-- Quotient by a lattice block. -/
lemma weight_trim [Finite ι] [Finite κ] {c : κ → E}
    (y : ι → M) (j : M →ₗ[R] N) (v : E →ₗ[K] F)
    (hj : Surjective j) (hk : j.ker = net p y)
    (hv : ∀ x, g (j x) = v (f x)) (hy : f ∘ y = b)
    (hf : Based p f (Sum.elim b c)) (hg : Based p g (v ∘ c)) :
    weight p g (v ∘ c) = weight p f (Sum.elim b c) := by
  have := hf.fg
  let i := j.ker.subtype
  let y' (t) : j.ker := ⟨y t,hk.ge (Submodule.subset_span (Set.mem_range_self _))⟩
  let f' := f.comp i
  have hy' (t) : f' (y' t) = b t := congrFun hy t
  have he : Exact i j := by
    intro x
    change x ∈ j.ker ↔ x ∈ j.ker.subtype.range
    rw [Submodule.range_subtype]
  have bf : Based p f' b := by
    refine ⟨inferInstance, ?_, hf.indep.comp Sum.inl Sum.inl_injective,
      fun t => Submodule.subset_span ⟨_,hy' t⟩⟩
    have e : Nat.card ι + Nat.card κ = finrank R j.ker + Nat.card κ := by
      rw [← Nat.card_sum,hf.card,hg.card,finrank_add Subtype.val_injective he hj]
    exact Nat.add_right_cancel e
  have eq : net p y' = ⊤ := by
    have : (net p y').map j.ker.subtype = j.ker := by
      rw [net,Submodule.map_span,← Set.range_comp]
      exact hk.symm
    rw [← Submodule.map_injective_of_injective j.ker.injective_subtype |>.eq_iff,
      this,Submodule.map_top,Submodule.range_subtype]
  have zero : weight p f' b = 0 := by
    unfold net at eq
    rw [bf.weight_of_lifts_one hy', eq, alog_unique,Nat.cast_zero]
  simpa only [zero,zero_add] using!
    (weight_exact Subtype.val_injective he hj LinearMap.id v
      (fun _ => rfl) hv bf hf hg).symm

def duo (f : M →ₛₗ[toK] E) (g : N →ₛₗ[toK] F) :
    M × N →ₛₗ[toK] E × F where
  toFun x := (f x.1,g x.2)
  map_add' _ _ := Prod.ext (map_add ..) (map_add ..)
  map_smul' _ _ := Prod.ext (map_smulₛₗ ..) (map_smulₛₗ ..)

lemma duo_inl (x : M) :
    duo f g (LinearMap.inl R M N x) = LinearMap.inl K E F (f x) :=
  Prod.ext rfl (map_zero g)

lemma duo_inr (x : N) :
    duo f g (LinearMap.inr R M N x) = LinearMap.inr K E F (g x) :=
  Prod.ext (map_zero f) rfl

abbrev adjoin (b : ι → E) (c : κ → F) : ι ⊕ κ → E × F :=
  Sum.elim (fun i => (b i,0)) (fun j => (0,c j))

lemma exact_inl_snd : Exact (LinearMap.inl R M N) (LinearMap.snd R M N) := by
  rintro ⟨x,y⟩
  change y = 0 ↔ ∃ z, (z,0) = (x,y)
  simp [eq_comm]

lemma Based.adjoin' [Finite ι] [Finite κ] {c : κ → F}
    (hf : Based p f b) (hg : Based p g c) :
    Based p (duo f g) (adjoin b c) := by
  have := hf.fg
  have := hg.fg
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [Nat.card_sum, hf.card,hg.card]
    exact finrank_add LinearMap.inl_injective exact_inl_snd LinearMap.snd_surjective
  · exact independent_sum (b := LinearMap.inl K E F ∘ b)
      (c := LinearMap.inr K E F ∘ c) (LinearMap.snd K E F)
      (hf.indep.map' (LinearMap.inl K E F) (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective))
      (fun _ => rfl) hg.indep
  · rintro (i|j)
    · exact map_mem_ambient (LinearMap.inl K E F) (duo_inl (f:=f) (g:=g)) (hf.spans i)
    · exact map_mem_ambient (LinearMap.inr K E F) (duo_inr (f:=f) (g:=g)) (hg.spans j)

lemma Based.weight_adjoin [Finite ι] [Finite κ] {c : κ → F}
    (hf : Based p f b) (hg : Based p g c) :
    weight p (duo f g) (adjoin b c) = weight p f b + weight p g c :=
  weight_exact (f := f) (g := duo f g) (h := g) (b := b) (c := LinearMap.inr K E F ∘ c)
    (a := LinearMap.inl R M N) (q := LinearMap.snd R M N)
    LinearMap.inl_injective exact_inl_snd LinearMap.snd_surjective
    (LinearMap.inl K E F) (LinearMap.snd K E F) duo_inl (fun _ => rfl) hf
    (hf.adjoin' hg) hg


lemma Based.of_submodule (hf : Based p f b) (S : Submodule R M)
    (hs : Finite (M ⧸ S)) :
    Based p (f.comp S.subtype) b := by
  have := hf.fg
  refine ⟨inferInstance, ?_, hf.indep, ?_⟩
  · rw [hf.card, ← S.finrank_quotient_add_finrank, (FGP.finite_iff p _).mp hs, zero_add]
  · suffices ambient f ≤ ambient (f.comp S.subtype) from fun i => this (hf.spans i)
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    let r : R := (p : R) ^ alog p (M ⧸ S)
    have hr : r • x ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change S.mkQ (r • x) = 0
      rw [map_smul]
      exact FGP.pow_alog_smul p _
    have hn : toK r ≠ 0 := by
      rw [show r = _ from rfl, map_pow,map_natCast]
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)
    rw [← inv_smul_smul₀ hn (f x), ← map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_,hr⟩,rfl⟩)

lemma Based.weight_submodule [Finite ι] (hf : Based p f b) (S : Submodule R M)
    (hs : Finite (M ⧸ S)) :
    weight p (f.comp S.subtype) b = weight p f b - alog p (M ⧸ S) := by
  have ix : Index S.subtype (weight p f b - weight p (f.comp S.subtype) b) :=
    (hf.of_submodule S hs).index _ LinearMap.id (fun _ => rfl) hf
  have e := ix.val
  rw [Submodule.range_subtype,Submodule.ker_subtype,
    alog_unique p (⊥ : Submodule R S)] at e
  omega

lemma weight_exact_coker [Finite ι] [Finite κ]
    (ha : Injective a) (he : Exact a q) (hq : Finite (P ⧸ q.range))
    (u : E →ₗ[K] F) (v : F →ₗ[K] G)
    (hu : ∀ x, g (a x) = u (f x)) (hv : ∀ y, h (q y) = v (g y))
    {c : κ → F}
    (bf : Based p f b) (bg : Based p g (Sum.elim (u ∘ b) c))
    (bh : Based p h (v ∘ c)) :
    weight p g (Sum.elim (u ∘ b) c) =
      weight p f b + weight p h (v ∘ c) - alog p (P ⧸ q.range) := by
  have he' : Exact a q.rangeRestrict := by
    intro x
    rw [Subtype.ext_iff]; exact he x
  rw [add_sub_assoc,← bh.weight_submodule _ hq]
  exact weight_exact ha he' q.surjective_rangeRestrict u v hu hv bf bg (bh.of_submodule _ hq)

section Gram
variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma washed_lift (hf : InvertsP f) (s : CleanBasis p M ι) (i : ι) :
    ∃ x, f x = washedBasis hf s i ∧ Submodule.Quotient.mk x = s i := by
  obtain ⟨x,hx⟩ := (Submodule.torsion R M).mkQ_surjective (s i)
  rw [washedBasis_apply,← hx]
  exact ⟨x,rfl,rfl⟩

private lemma unit_gram (hf : InvertsP f) (hg : InvertsP g)
    (pair : M →ₗ[R] N →ₗ[R] R) (Q : E →ₗ[K] F →ₗ[K] K)
    (w : ∀ x y, Q (f x) (g y) = toK (pair x y))
    (surj : Surjective pair) (s : CleanBasis p M ι) (t : CleanBasis p N ι) :
    ∃ u : R, IsUnit u ∧
      (LinearMap.toMatrix₂ (washedBasis hf s) (washedBasis hg t) Q).det = toK u := by
  choose x hx _ using washed_lift hf s
  choose y hy hy' using washed_lift hg t
  let b := washedBasis hf s
  let c := washedBasis hg t
  let D := LinearMap.toMatrix₂ b c Q
  let D₀ := Matrix.of fun i j => pair (x i) (y j)
  have he : D = (toK).mapMatrix D₀ := by
    ext i j
    change LinearMap.toMatrix₂ _ _ _ i j = toK (pair _ _)
    rw [LinearMap.toMatrix₂_apply, ← w,hx,hy]
  refine ⟨D₀.det, ?_, by rw [RingHom.map_det, ← he]⟩
  choose z hz using fun i =>
    surj ((t.coord i).comp (Submodule.torsion R N).mkQ)
  let B₀ := Matrix.of fun i k => s.repr (Submodule.Quotient.mk (z i)) k
  have hbd : (toK).mapMatrix B₀ * D = 1 := by
    ext i j
    calc
      _ = ∑ k, b.repr (f (z i)) k • Q (b k) (c j) := by
        apply Finset.sum_congr rfl
        intro k _
        change toK (B₀ _ _) * LinearMap.toMatrix₂ _ _ _ k j = _
        rw [LinearMap.toMatrix₂_apply]
        exact congrArg (· * _) (washedBasis_repr hf s _ _).symm
      _ = Q.flip (c j) (∑ k, b.repr (f (z i)) k • b k) := by
        simp only [map_sum,map_smul,LinearMap.flip_apply]
      _ = _ := by
        rw [b.sum_repr, LinearMap.flip_apply, show c j = _ from (hy j).symm, w, hz,
          LinearMap.comp_apply, Submodule.mkQ_apply, hy', Basis.coord_apply, t.repr_self]
        by_cases i = j <;> simp [*,Matrix.one_apply]
  refine isUnit_iff_dvd_one.mpr ⟨B₀.det,?_⟩
  symm
  rw [mul_comm]
  apply FaithfulSMul.algebraMap_injective R K
  rw [map_mul,RingHom.map_det,RingHom.map_det, ← he, ← Matrix.det_mul,
    hbd,Matrix.det_one,map_one]

lemma gram [Module.Finite R M] [Module.Finite R N]
    (hf : InvertsP f) (hg : InvertsP g)
    (pair : M →ₗ[R] N →ₗ[R] R) (Q : E →ₗ[K] F →ₗ[K] K)
    (w : ∀ x y, Q (f x) (g y) = toK (pair x y))
    (surj : Surjective pair) (b : Basis ι K E) (c : Basis ι K F) :
    (LinearMap.toMatrix₂ b c Q).det ≠ 0 ∧
      (LinearMap.toMatrix₂ b c Q).det.valuation =
        weight p f b + weight p g c - tors p M - tors p N := by
  obtain ⟨s⟩ := (based hf b).exists_cleanBasis
  obtain ⟨t⟩ := (based hg c).exists_cleanBasis
  obtain ⟨u,hu,he⟩ := unit_gram hf hg pair Q w surj s t
  rw [weight_det hf s,weight_det hg t,
    ← LinearMap.toMatrix₂_mul_basis_toMatrix (washedBasis hf s) (washedBasis hg t),
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,← Basis.det_apply,← Basis.det_apply,he]
  have hune := (hu.map (toK)).ne_zero
  have h₁ := ((washedBasis hf s).isUnit_det b).ne_zero
  have h₂ := ((washedBasis hg t).isUnit_det c).ne_zero
  refine ⟨mul_ne_zero (mul_ne_zero h₁ hune) h₂, ?_⟩
  rw [Padic.valuation_mul (mul_ne_zero h₁ hune) h₂, Padic.valuation_mul h₁ hune,
    valuation_associated (associated_one_iff_isUnit.mpr hu),map_one,Padic.valuation_one]
  abel


/-- Isotropic half of a perfect symmetric pairing. Blocks ordered
isotropic first. No assumption on the self-pairing of the second block. -/
lemma gram_half [Module.Finite R M] (hf : InvertsP f)
    (pair : M →ₗ[R] M →ₗ[R] R) (Q : E →ₗ[K] E →ₗ[K] K)
    (w : ∀ x y, Q (f x) (f y) = toK (pair x y))
    (surj : Surjective pair)
    (symm : ∀ x y, Q x y = Q y x)
    (b : Basis (ι ⊕ ι) K E)
    (isotr : ∀ i j, Q (b (.inl i)) (b (.inl j)) = 0)
    (H : Matrix ι ι K) (hH : ∀ i j, H i j = Q (b (.inr i)) (b (.inl j))) :
    H.det ≠ 0 ∧ weight p f b = tors p M + H.det.valuation := by
  let B := Matrix.of fun i j => Q (b (.inr i)) (b (.inr j))
  let e := Equiv.sumComm ι ι
  have eq : LinearMap.toMatrix₂ (b.reindex e) b Q =
      Matrix.fromBlocks H B 0 H.transpose := by
    apply Matrix.ext; intro i j
    rw [LinearMap.toMatrix₂_apply,Basis.coe_reindex]
    cases i <;> cases j
    · exact (hH _ _).symm
    · rfl
    · exact isotr _ _
    · exact (symm _ _).trans (hH _ _).symm
  have g := gram hf hf pair Q w surj (b.reindex e) b
  rw [eq,Matrix.det_fromBlocks_zero₂₁,Matrix.det_transpose,Basis.coe_reindex,
    (based hf b).weight_reindex] at g
  have hn := left_ne_zero_of_mul g.1
  rw [Padic.valuation_mul hn hn] at g
  exact ⟨hn,by omega⟩

end Gram

lemma invert_duo (hf : InvertsP f) (hg : InvertsP g) :
    InvertsP (duo f g) where
  surj z := by
    obtain ⟨n,x,hx⟩ := hf.surj z.1
    obtain ⟨m,y,hy⟩ := hg.surj z.2
    refine ⟨n+m,(p.val ^ m • x,p.val ^ n • y),Prod.ext ?_ ?_⟩
    · change f (p.val ^ m • x) = p.val ^ (n+m) • z.1
      rw [map_nsmul,hx,pow_add,mul_smul,smul_comm]
    · change g (p.val ^ n • y) = p.val ^ (n+m) • z.2
      rw [map_nsmul,hy,pow_add,mul_smul]
  ker {z} hz := by
    obtain ⟨n,hn⟩ := hf.ker (x := z.1) (congrArg Prod.fst hz)
    obtain ⟨m,hm⟩ := hg.ker (x := z.2) (congrArg Prod.snd hz)
    refine ⟨n+m,Prod.ext ?_ ?_⟩
    · rw [Prod.smul_fst,pow_add,mul_smul,smul_comm,hn,smul_zero]; rfl
    · rw [Prod.smul_snd,pow_add,mul_smul,hm,smul_zero]; rfl

lemma invert_quotient (hf : InvertsP f)
    (u : E →ₗ[K] F) (hu : ∀ x, g (a x) = u (f x))
    (ha : Surjective a) (hs : Surjective u)
    (hk : u.ker ≤ ambient (f.comp a.ker.subtype)) :
    InvertsP g where
  surj z := by
    obtain ⟨y,rfl⟩ := hs z
    obtain ⟨n,x,hx⟩ := hf.surj y
    exact ⟨n,a x,by rw [hu,hx,map_nsmul]⟩
  ker {z} hz := by
    obtain ⟨x,rfl⟩ := ha z
    rw [hu] at hz
    obtain ⟨n,y,hy⟩ := (eventually_lift
      (hk (LinearMap.mem_ker.mpr hz))).exists
    rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul] at hy
    obtain ⟨m,hm⟩ := hf.ker (x := p.val ^ n • x - y.val)
      (by rw [map_sub,map_nsmul,← hy]; exact sub_self _)
    use m+n
    replace hm := congrArg a hm
    rw [pow_add,mul_smul]
    rwa [map_nsmul,map_sub,map_nsmul,LinearMap.mem_ker.mp y.prop,sub_zero,map_zero] at hm

private lemma p_kills [Finite M] (x : M) : p.val ^ alog p M • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul R,Nat.cast_pow]
  exact FGP.pow_alog_smul p x

lemma Index.bijective (hf : InvertsP f) (hg : InvertsP g)
    (u : E →ₗ[K] F) (hu : ∀ x, g (a x) = u (f x))
    {w} (hi : Index a w) : Bijective u := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨n,x,hx⟩ := hf.surj y
    obtain ⟨m,hm⟩ := hg.ker (x := a x) (by rw [hu,hx,map_nsmul,hy,smul_zero])
    rw [← map_nsmul] at hm
    have := hi.ker
    have : p.val ^ alog p a.ker • (p.val ^ m • x) = 0 :=
      congrArg Subtype.val (p_kills (p := p) (M := a.ker) ⟨_,hm⟩)
    replace this := congrArg f this
    rw [map_nsmul,map_nsmul,map_zero,hx,← mul_smul,← mul_smul,
      ← pow_add,← pow_add,← Nat.cast_smul_eq_nsmul K] at this
    exact (smul_eq_zero.mp this).resolve_left (InvertsP.p_pow_ne_zero p _)
  · intro y
    obtain ⟨n,z,hz⟩ := hg.surj y
    have := hi.coker
    let m := alog p (N ⧸ a.range)
    have : p.val ^ m • z ∈ a.range := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change a.range.mkQ _ = 0
      rw [map_nsmul]
      exact p_kills _
    obtain ⟨x,hx⟩ := this
    refine ⟨(↑(p.val ^ (m+n)) : K)⁻¹ • f x, ?_⟩
    rw [map_smul,← hu,hx,map_nsmul,hz,← mul_smul,← pow_add,
      ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (InvertsP.p_pow_ne_zero p _)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight
