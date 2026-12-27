module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-! # Function fields of frames, unramified valuations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

variable {R K A B Q : Type} [CommRing R] [Field K] [Algebra R K]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Field Q] [Algebra R Q]
    {G : GS K}

/-- The image generates Q as a field. -/
def DenseFrac (i : A →ₐ[R] Q) : Prop :=
  ∀ x : Q, ∃ a b, i b ≠ 0 ∧ x * i b = i a

namespace DenseFrac

lemma of_comp {i : A →ₐ[R] B} {j : B →ₐ[R] Q} (h : DenseFrac (j.comp i)) :
    DenseFrac j :=
  fun x => let ⟨a,b,hn,he⟩ := h x; ⟨i a,i b,hn,he⟩

lemma loc [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    {i : B →ₐ[R] Q} (h : DenseFrac i) :
    DenseFrac (i.comp (alg R A B)) := by
  intro x
  obtain ⟨a,b,hb,he⟩ := h x
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite M ![a,b]
  obtain ⟨u,hu⟩ := hd 0
  obtain ⟨v,hv⟩ := hd 1
  refine ⟨u,v,?_⟩
  change i (algebraMap A B v) ≠ 0 ∧ x * i (algebraMap A B v) = i (algebraMap A B u)
  rw [hv,hu]
  simp only [Algebra.smul_def,map_mul,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact ⟨mul_ne_zero ((IsLocalization.map_units _ d).map i).ne_zero hb,
    by rw [mul_left_comm,he]⟩

lemma fraction [Algebra A Q] [IsScalarTower R A Q] (h : DenseFrac (alg R A Q))
    (hi : Function.Injective (algebraMap A Q)) : IsFractionRing A Q := by
  have := (faithfulSMul_iff_algebraMap_injective A Q).mpr hi
  exact IsFractionRing.of_field _ _ (fun x =>
    let ⟨a,b,hn,he⟩ := h x; ⟨a,b,(eq_div_iff hn).mpr he⟩)

end DenseFrac

lemma lift_inj [Algebra A B] [IsScalarTower R A B]
    (M : Submonoid A) [IsLocalization M B]
    (f : B →ₐ[R] Q) (hf : Function.Injective (f.comp (alg R A B))) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj M x
  dsimp at he
  have : a = 0 := hf (by
    rw [map_zero]
    change f (algebraMap A B a) = 0
    rw [← he,map_mul,hx,zero_mul])
  rw [this,map_zero] at he
  exact (IsLocalization.map_units B b).mul_left_eq_zero.mp he

variable [IsDomain R] [IsDiscreteValuationRing R]

structure FunctionField (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] (G : GS K) where
  Q : Type
  [field : Field Q]
  [algebra : Algebra R Q]
  eta : J R G Q
  unit : IsUnit (varpi R Q)
  affine : ∀ (c : G.space.AffChart) [Nontrivial c.S],
    letI := affAlg R c
    ∃ i : c.S →ₐ[R] Q, J.map i (aff R c) = eta ∧ Function.Injective i ∧ DenseFrac i

attribute [instance] FunctionField.field FunctionField.algebra

namespace FunctionField

variable [IsFractionRing R K]

variable (R G) in
lemma nonempty [AlgebraicGeometry.IsIntegral G.space.scheme.left] :
    Nonempty (FunctionField R G) := by
  let F := G.space.ff
  let := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  let b : GBase R K F := ⟨algebraMap K F,rfl⟩
  refine ⟨⟨F,b.value.symm G.space.eta,b.unit,?_⟩⟩
  intro c _
  let := affAlg R c
  let := c.toFF.toAlgebra
  have := c.isFractionRing
  let i : c.S →ₐ[R] F :=
    { c.toFF with commutes' := fun r => DFunLike.congr_fun c.toFF_a (algebraMap R K r) }
  refine ⟨i,b.value.injective ?_,c.toFF_injective,?_⟩
  · rw [aff_map,AddEquiv.apply_symm_apply]
    exact c.map_toFF
  intro x
  obtain ⟨⟨u,v⟩,h⟩ := IsLocalization.surj (nonZeroDivisors c.S) x
  exact ⟨u,v,(IsLocalization.map_units F v).ne_zero,h⟩

variable (L : FunctionField R G)

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma extend_loc (p : Ideal A) [p.IsPrime] (i : A →ₐ[R] Q) (hi : Function.Injective i) :
    ∃ j : Localization.AtPrime p →ₐ[R] Q, j.comp (alg _ _ _) = i := by
  have hu (x : p.primeCompl) : IsUnit (i x) :=
    isUnit_iff_ne_zero.mpr (fun he => x.2 ((hi (he.trans (map_zero i).symm)).symm ▸ p.zero_mem))
  exact ⟨IsLocalization.liftAlgHom hu,
    AlgHom.ext (IsLocalization.lift_eq (S := Localization.AtPrime p) hu)⟩

private lemma birational_local [IsLocalRing A] (ha : IsUnit (varpi R A))
    (x : J R G A) (hx : x.Open) :
    ∃ i : A →ₐ[R] L.Q, J.map i x = L.eta ∧ Function.Injective i ∧ DenseFrac i := by
  obtain ⟨c,hc⟩ := exists_aff ha x
  let := affAlg R c
  obtain ⟨f,hf⟩ := hc
  have : Nontrivial c.S := f.toRingHom.domain_nontrivial
  let p := center f
  let T := Localization.AtPrime p
  let a := alg R c.S T
  let g := atLift p f rfl
  let w := J.map a (aff R c)
  have ht := unit_of_map a (affBase R c).unit
  have hg : J.map g w = x := by
    unfold w; rw [← J.map_comp]
    exact ((congrArg (fun f => J.map f (aff R c)) (atLift_comp p f rfl)).trans hf)
  obtain ⟨u,hu⟩ := hx.generic ht g w ⟨.id _ _,hg.symm⟩
  have gu : g.comp u = AlgHom.id R A := hx.mono ha (by rw [J.map_comp,hu,hg]; rfl)
  obtain ⟨i,hi,hm,hd⟩ := L.affine c
  obtain ⟨j,rfl⟩ := extend_loc p i hm
  have hj : J.map (j.comp u) x = L.eta := by rw [J.map_comp,hu]; exact hi
  have he : (j.comp u).comp f = j.comp a :=
    (open_aff R c).mono L.unit (by rw [J.map_comp,hf,hj]; exact hi.symm)
  exact ⟨_,hj,(lift_inj p.primeCompl j hm).comp
    (Function.Injective.of_comp (f := g) (show Function.Injective (g.comp u) from by
      rw [gu]; exact Function.injective_id)),
    DenseFrac.of_comp (i := f) (by rw [he]; exact hd)⟩

private lemma birational_unit [Nontrivial A] (ha : IsUnit (varpi R A))
    (x : J R G A) (hx : x.Open) :
    ∃ i : A →ₐ[R] L.Q, J.map i x = L.eta ∧ Function.Injective i ∧ DenseFrac i := by
  have H (p : Ideal A) [p.IsPrime] :=
    L.birational_local (unit_of_map (alg R A (Localization.AtPrime p)) ha)
      (x.extend _) (hx.localize p.primeCompl)
  obtain ⟨p,_⟩ := Ideal.exists_maximal A
  obtain ⟨j,hj,-,hd⟩ := H p
  let i := j.comp (alg R A (Localization.AtPrime p))
  refine ⟨i,hj,?_,hd.loc p.primeCompl⟩
  intro a b he
  refine Module.eq_of_localization_maximal
    (fun p : Ideal A => Localization.AtPrime p)
    (fun p _ => Algebra.linearMap A _) a b ?_
  intro q _
  obtain ⟨g,hg,hm,-⟩ := H q
  have : i = g.comp (alg R A (Localization.AtPrime q)) :=
    hx.mono L.unit (hj.trans hg.symm)
  rw [this] at he
  exact hm he

lemma birational [Module.IsTorsionFree R A] [Nontrivial A]
    (x : J R G A) (hx : x.Open) :
    ∃ i : A →ₐ[R] L.Q, J.map i x = L.eta ∧ Function.Injective i ∧ DenseFrac i := by
  have := (toFF_injective (R := R) (A := A)).nontrivial
  obtain ⟨j,hj,hm,hd⟩ := L.birational_unit unit_ff (x.extend (FF R A)) (hx.localize (den R A))
  exact ⟨j.comp (toFF R A),hj,hm.comp toFF_injective,hd.loc (den R A)⟩

instance : Module.IsTorsionFree R L.Q :=
  by
    obtain ⟨k⟩ := GBase.of_unit K L.unit
    constructor
    intro r hr a b h
    dsimp only at h
    rw [Algebra.smul_def,Algebra.smul_def,← k.eq] at h
    exact (generic_unit k.a (isRegular_iff_mem_nonZeroDivisors.mp hr)).mul_right_inj.mp h

end FunctionField

lemma valuation_lift [IsFractionRing R K] [AlgebraicGeometry.UniversallyClosed G.space.scheme.hom]
    [IsDomain A] [ValuationRing A] [Module.IsTorsionFree R A]
    (i : A →ₐ[R] Q) (hi : Function.Injective i) (hd : DenseFrac i)
    (hq : IsUnit (varpi R Q)) :
    Function.Surjective (J.map i : J R G A →+ J R G Q) := by
  intro x
  let S := FF R A
  obtain ⟨j,hj⟩ := exists_factor hq i
  have hj' : Function.Injective j := lift_inj (den R A) _ (by
    change Function.Injective (j.comp (toFF R A)); rwa [hj])
  have hd' : DenseFrac j := DenseFrac.of_comp (i := toFF R A) (by rwa [hj])
  let := j.toRingHom.toAlgebra
  have : IsScalarTower R S Q := .of_algebraMap_eq (fun r => (j.commutes r).symm)
  have : IsFractionRing S Q := DenseFrac.fraction (R := R) hd' hj'
  have : IsDomain S := ff_domain
  have : ValuationRing S := ff_val
  obtain ⟨k⟩ := GBase.of_unit K (unit_ff (R := R) (A := A))
  obtain ⟨e⟩ := GBase.of_unit K hq
  have he : (algebraMap S Q).comp k.a = e.a := k.comp e j
  obtain ⟨y,hy⟩ := G.space.map_surjective_valuation he (e.value x)
  obtain ⟨z,hz⟩ := (J.map_loc (A := A) (B := S)).surjective (k.value.symm y)
  refine ⟨z,e.value.injective ?_⟩
  rw [← hj,J.map_comp]
  change J.map (toFF R A) z = _ at hz
  rw [hz,k.value_map,AddEquiv.apply_symm_apply]
  exact hy

open IsLocalRing

/-- Predicate on subalgebras of Q: a valuation with closed point generated by π. -/
structure Val (S : Subalgebra R Q) : Prop where
  nonunit : (varpi R Q)⁻¹ ∉ S
  inv_div : ∀ x ∉ S, x⁻¹ / varpi R Q ∈ S

namespace Val

variable {S : Subalgebra R Q} (h : Val S)
include h

lemma ne : varpi R Q ≠ 0 := by
  intro e
  exact h.nonunit (by rw [e,inv_zero]; exact S.zero_mem)

lemma inv_mem (x : Q) (hx : x ∉ S) : x⁻¹ ∈ S := by
  rw [← div_mul_cancel₀ x⁻¹ h.ne]
  exact S.mul_mem (h.inv_div x hx) (S.algebraMap_mem _)

lemma dense : DenseFrac S.val := by
  intro x
  by_cases hx : x ∈ S
  · exact ⟨⟨x,hx⟩,1,by simp⟩
  · have : x ≠ 0 := by rintro rfl; exact hx S.zero_mem
    exact ⟨1,⟨_,h.inv_mem x hx⟩,inv_ne_zero this, by simp [this]⟩

lemma fraction : IsFractionRing S Q :=
  DenseFrac.fraction (R := R) h.dense Subtype.val_injective

lemma valuation : ValuationRing S := by
  have := h.fraction
  rw [ValuationRing.iff_isInteger_or_isInteger S Q]
  intro x
  by_cases hx : x ∈ S
  · exact .inl ⟨⟨x,hx⟩,rfl⟩
  · exact .inr ⟨⟨_,h.inv_mem x hx⟩,rfl⟩

lemma maximal [IsLocalRing S] : maximalIdeal S = Ideal.span {varpi R S} := by
  apply le_antisymm
  · intro x hx
    have : (x : Q) / varpi R Q ∈ S := by
      by_contra hn
      have hz : (x : Q) ≠ 0 := fun e => hn (by rw [e,zero_div]; exact S.zero_mem)
      have he := h.inv_div _ hn
      rw [_root_.inv_div,div_right_comm,div_self h.ne,one_div] at he
      exact hx (isUnit_iff_exists_inv.mpr ⟨⟨_,he⟩,Subtype.ext (mul_inv_cancel₀ hz)⟩)
    exact Ideal.mem_span_singleton.mpr
      ⟨⟨_,this⟩,Subtype.ext (mul_div_cancel₀ _ h.ne).symm⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    intro hu
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
    have : (varpi R Q)⁻¹ = (y : Q) :=
      inv_eq_of_mul_eq_one_right (congrArg Subtype.val hy)
    exact h.nonunit (this.symm ▸ y.prop)

lemma maximal_val {T : Subalgebra R Q} (g : Val T) (hst : S ≤ T) : S = T := by
  refine le_antisymm hst (fun x hx => ?_)
  by_contra hn
  have : x ≠ 0 := by rintro rfl; exact hn S.zero_mem
  exact g.nonunit (by
    simpa [← mul_div_assoc,this] using T.mul_mem hx (hst (h.inv_div _ hn)))

omit h in
lemma of_range [IsDomain A] [ValuationRing A] (i : A →ₐ[R] Q)
    (hi : Function.Injective i) (hd : DenseFrac i)
    (hq : varpi R Q ≠ 0) (hm : maximalIdeal A = Ideal.span {varpi R A}) :
    Val i.range := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower R A Q := .of_algebraMap_eq (fun r => (i.commutes r).symm)
  have : IsFractionRing A Q := DenseFrac.fraction (R := R) hd hi
  constructor
  · rintro ⟨x,hx⟩
    have hn : varpi R A ∈ maximalIdeal A := hm.ge (Ideal.mem_span_singleton_self _)
    change i x = _ at hx
    exact hn (isUnit_iff_exists_inv.mpr ⟨x,hi (by rw [map_mul,map_varpi,hx,mul_inv_cancel₀ hq,map_one])⟩)
  intro x hx
  obtain ⟨a,ha⟩ := ((ValuationRing.iff_isInteger_or_isInteger A Q).mp inferInstance x).resolve_left hx
  change i a = _ at ha
  have : a ∈ maximalIdeal A := by
    intro hu
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
    apply_fun i at hb
    rw [map_mul,map_one,ha] at hb
    exact hx ⟨b,by simpa using (inv_eq_of_mul_eq_one_right hb).symm⟩
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (hm.le this)
  rw [← ha,map_mul,map_varpi]
  exact ⟨b,by change i b = _; field_simp⟩

end Val

open Filter

/-- Compactness: finite subcovers for covers by the constraints of containing
a given finitely generated algebra. -/
lemma Val.finite_cover {ι : Type*} (A : ι → Subalgebra R Q)
    (fg : ∀ i, (A i).FG) (cov : ∀ S, Val S → ∃ i, A i ≤ S) :
    ∃ s : Finset ι, ∀ S, Val S → ∃ i ∈ s, A i ≤ S := by
  classical
  by_contra! h
  choose S hv he using h
  let U := Ultrafilter.of (atTop (α := Finset ι))
  let T : Subalgebra R Q := {
    carrier := {x | ∀ᶠ s in U.toFilter, x ∈ S s}
    algebraMap_mem' := fun _ => Eventually.of_forall (fun s => (S s).algebraMap_mem _)
    add_mem' := fun ha hb => Eventually.mp (Eventually.and ha hb)
      (Eventually.of_forall (fun s h => (S s).add_mem h.1 h.2))
    mul_mem' := fun ha hb => Eventually.mp (Eventually.and ha hb)
      (Eventually.of_forall (fun s h => (S s).mul_mem h.1 h.2))
  }
  have : Val T := by
    constructor
    · intro hh
      change ∀ᶠ s in U.toFilter, _ ∈ S s at hh
      obtain ⟨s,hs⟩ := hh.exists
      exact (hv s).nonunit hs
    · intro x hx
      have : ∀ᶠ s in U.toFilter, x ∉ S s :=
        Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hx)
      exact this.mono (fun s hs => (hv s).inv_div _ hs)
  obtain ⟨i,hi⟩ := cov _ this
  obtain ⟨t,ht⟩ := fg i
  rw [← ht, Algebra.adjoin_le_iff] at hi
  have : ∀ᶠ s in U.toFilter, ∀ x ∈ t, x ∈ S s :=
    (eventually_all_finset t).mpr (fun x hx => hi hx)
  obtain ⟨s,hs,hle⟩ := (this.and ((eventually_ge_atTop {i}).filter_mono
    (Ultrafilter.of_le _))).exists
  apply he s i (hle (Finset.mem_singleton_self _))
  rw [← ht, Algebra.adjoin_le_iff]
  exact fun x => hs x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
