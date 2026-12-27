module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.MPS
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The plane chart for vertex drop

Scale two pairs of variables cubically (crosswise) and quadratically,
respectively, on a formal plane over the center's field. Pass to a
valuation ring where the specialization constraint vanishes but the
plane's maximal ideal times the ring is principal nonzero. This gives the
leading coefficients for the rank calculation; the chart is also constant
through first order, crucial for the reciprocity row.

We also give a dimension comparison tool across the valuation ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Edge

open MvPowerSeries IsLocalRing

variable {R B σ τ k O : Type} [CommRing R] [CommRing B] [Field k]
    [CommRing O] [IsDomain O] [ValuationRing O]

/-- Output of chart construction. The original coefficient ring is B,
x are the two main variables, f are remote variables up to higher terms.
The leading coefficients in O are c for x and d for f. We have a nonvanishing cross pair. -/
structure Chart (π : B →+* k) (x f : Bool → B) (P : Ideal B)
    (O : Type) [CommRing O] where
  φ : B →+* O
  ι : k →+* O
  kill : P ≤ RingHom.ker φ
  u : O
  nz : u ≠ 0
  small : ¬ IsUnit u
  agree (z : B) : u ^ 2 ∣ φ z - ι (π z)
  c : Bool → O
  d : Bool → O
  cub (i) : φ (x i) = u ^ 3 * c i
  sq (i) : φ (f i) = u ^ 2 * d i
  cross : ∃ i : Bool, IsUnit (d i) ∧ IsUnit (c (!i))

/-- Map a set of variables to prescribed series, using π on the remaining
coefficient series; reduction returns π if π kills these variables. -/
private lemma prescribe {α : Type} [Fintype α] (j : α → σ) (hj : Function.Injective j)
    (π : MvPowerSeries σ R →+* k) (hπ : ∀ i, π (X (j i)) = 0)
    (v : α → MvPowerSeries τ k) (hv : ∀ i, constantCoeff (v i) = 0) :
    ∃ θ : MvPowerSeries σ R →+* MvPowerSeries τ k,
      (∀ i, θ (X (j i)) = v i) ∧
      ∀ z, θ z - C (π z) ∈ Ideal.span (Set.range v) := by
  classical
  let rest := (Set.range j)ᶜ
  let e : α ⊕ rest ≃ σ :=
    (Equiv.sumCongr (Equiv.ofInjective j hj) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range j))
  let D := MPS.cut (R := R) e
  let q : MvPowerSeries rest R →+* k := (π.comp D.symm.toRingHom).comp C
  have Dx (i) : D (X (j i)) = X i := MPS.cut_X_l e i
  obtain ⟨s,hC,hX⟩ := MPS.exists_substitution v hv
  let θ := (s.comp (map q)).comp D.toRingHom
  have hθ (i) : θ (X (j i)) = v i := by
    change s (map q (D _)) = _
    rw [Dx, map_X, hX]
  refine ⟨θ,hθ, fun z => ?_⟩
  obtain ⟨w,hw⟩ := MPS.decompose (D z)
  have hc : π z = q (constantCoeff (D z)) := by
    have hx (i) : D.symm (X i) = X (j i) := by rw [← Dx, D.symm_apply_apply]
    have := congrArg π (congrArg D.symm hw)
    simpa only [RingEquiv.symm_apply_apply, map_add, map_sum, map_mul, hx, hπ,
      zero_mul, Finset.sum_const_zero, add_zero] using! this
  change s (map q (D z)) - _ ∈ _
  rw [hw, map_add, map_add, map_C, hC, ← hc, add_sub_cancel_left,
    map_sum, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [map_mul, map_mul, map_X, hX]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- An element cuts out a locus of positive dimension on the plane. -/
private lemma plane_prime (g : MvPowerSeries Bool k) (hg : ¬ IsUnit g) :
    ∃ P : Ideal (MvPowerSeries Bool k), P.IsPrime ∧ g ∈ P ∧ ∃ i, X i ∉ P := by
  by_cases h : X false ∣ g
  · refine ⟨Ideal.span {X false}, (Ideal.span_singleton_prime (MPS.X_ne_zero _)).mpr
      (MPS.prime_X _), Ideal.mem_span_singleton.mpr h, true, ?_⟩
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    intro h
    simpa [coeff_X] using h (Finsupp.single true 1) (by simp)
  let I := Ideal.span {g}
  let S := Submonoid.powers (X (R := k) false)
  have hd : Disjoint (I : Set (MvPowerSeries Bool k)) (S : Set (MvPowerSeries Bool k)) := by
    rw [Set.disjoint_left]
    rintro _ hI ⟨n,rfl⟩
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hI
    obtain ⟨b,rfl⟩ := (MPS.prime_X false).pow_dvd_of_dvd_mul_left n h
      (dvd_of_eq ha)
    have : g * b = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero n (MPS.X_ne_zero false))
      rw [mul_one, mul_left_comm]
      exact ha.symm
    exact hg (isUnit_iff_dvd_one.mpr ⟨b,this.symm⟩)
  obtain ⟨P,hP,hI,hS⟩ := I.exists_le_prime_disjoint S hd
  exact ⟨P,hP,hI (Ideal.mem_span_singleton_self _), false,
    fun hx => Set.disjoint_left.mp hS hx ⟨1, pow_one _⟩⟩

private lemma plane_valuation (g : MvPowerSeries Bool k) (hg : ¬ IsUnit g) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : ValuationRing O)
      (φ : MvPowerSeries Bool k →+* O),
      IsLocalHom φ ∧ φ g = 0 ∧ ∃ i, φ (X i) ≠ 0 := by
  obtain ⟨P,hP,hg',i,hi⟩ := plane_prime g hg
  let D := MvPowerSeries Bool k ⧸ P
  let f := (algebraMap D (FractionRing D)).comp (Ideal.Quotient.mk P)
  obtain ⟨O,h,hO⟩ := exists_factor_valuationRing f
  refine ⟨O, inferInstance, inferInstance, inferInstance, f.codRestrict _ h, hO, ?_, i, ?_⟩
  · ext
    change algebraMap D (FractionRing D) (Ideal.Quotient.mk P g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg', map_zero]
  · intro he
    apply hi
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply IsFractionRing.injective D (FractionRing D)
    rw [map_zero]
    exact congrArg Subtype.val he

private lemma pair (v : Bool → O) (h : ∃ j, v j ≠ 0) :
    ∃ (i : Bool) (m : Bool → O), v i ≠ 0 ∧ (∀ j, v j = v i * m j) ∧ m i = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, ∀ j, v i ∣ v j := by
    rcases ValuationRing.dvd_total (v false) (v true) with h|h
    · exact ⟨false, fun j => by cases j; exact dvd_rfl; exact h⟩
    · exact ⟨true, fun j => by cases j; exact h; exact dvd_rfl⟩
  choose m hm using hi
  obtain ⟨j,hj⟩ := h
  have nz : v i ≠ 0 := ne_zero_of_dvd_ne_zero hj ⟨_, hm j⟩
  exact ⟨i,m,nz,hm,mul_left_cancel₀ nz (by rw [mul_one]; exact (hm i).symm)⟩

omit [IsDomain O] [ValuationRing O] in
private lemma span_div {ι : Type} (φ : B →+* O) (x : ι → B) (a : O)
    (h : ∀ i, a ∣ φ (x i)) {z} (hz : z ∈ Ideal.span (Set.range x)) :
    a ∣ φ z := by
  have : Ideal.span (Set.range x) ≤ Ideal.comap φ (Ideal.span {a}) :=
    Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Ideal.mem_span_singleton.mpr (h i))
  exact Ideal.mem_span_singleton.mp (this hz)

private lemma finish (π : B →+* k) (x y f : Bool → B) (P : Ideal B) (φ : B →+* O)
    (ι : k →+* O) (hP : P ≤ RingHom.ker φ)
    (hf : ∀ i, f i - y i ∈ Ideal.span (Set.range x))
    (u : O) (nz : u ≠ 0) (small : ¬ IsUnit u) (m : Bool → O) (i : Bool) (one : m i = 1)
    (agree : ∀ z, u ^ 2 ∣ φ z - ι (π z))
    (hx : ∀ j, φ (x j) = (u * m (!j)) ^ 3)
    (hy : ∀ j, φ (y j) = (u * m j) ^ 2) :
    Nonempty (Chart π x f P O) := by
  have cub (j) : φ (x j) = u ^ 3 * m (!j) ^ 3 := by rw [hx, mul_pow]
  have hd (j) : u ^ 3 ∣ φ (y j) - φ (f j) := by
    rw [← neg_sub, dvd_neg, ← map_sub]
    exact span_div φ x _ (fun l => ⟨_, cub l⟩) (hf j)
  choose b hb using hd
  refine ⟨⟨φ,ι,hP,u,nz,small,agree, (fun j => m (!j) ^ 3), (fun j => m j ^ 2 - u * b j),
    cub, ?_, ?_⟩⟩
  · intro j
    rw [mul_sub, ← mul_pow, ← hy, ← mul_assoc, ← pow_succ, ← hb, sub_sub_cancel]
  · refine ⟨i, ?_, by simp [one]⟩
    rw [one, one_pow]
    exact (isUnit_or_isUnit_one_sub_self _).resolve_left
      fun h => small (isUnit_of_dvd_unit (dvd_mul_right _ _) h)

theorem chart (π : MvPowerSeries σ R →+* k) (x y : Bool → σ)
    (f : Bool → MvPowerSeries σ R) (P : Ideal (MvPowerSeries σ R))
    (distinct : Function.Injective (Sum.elim x y))
    (centerX : ∀ i, π (X (x i)) = 0) (centerY : ∀ i, π (X (y i)) = 0)
    (hf : ∀ i, f i - X (y i) ∈ Ideal.span (Set.range (fun j => X (x j))))
    (hp : P.IsPrincipal) (hle : P ≤ RingHom.ker π) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : ValuationRing O),
      Nonempty (Chart π (X ∘ x) f P O) := by
  -- Map to a plane.
  let v : Bool ⊕ Bool → MvPowerSeries Bool k :=
    Sum.elim (fun i => X (!i) ^ 3) (fun i => X i ^ 2)
  have hv (i) : constantCoeff (v i) = 0 := by cases i <;> simp [v]
  obtain ⟨θ,hθ,h⟩ := prescribe (Sum.elim x y) distinct π (Sum.rec centerX centerY) v hv
  obtain ⟨⟨g,hg⟩⟩ := hp
  change P = Ideal.span {g} at hg
  have hp : π g = 0 := RingHom.mem_ker.mp (hle (hg.symm ▸ Ideal.mem_span_singleton_self _))
  have small : ¬ IsUnit (θ g) := by
    have hz := h g
    rw [hp, map_zero, sub_zero] at hz
    have : constantCoeff (θ g) = 0 := zero_dvd_iff.mp
      (span_div constantCoeff v 0 (fun i => zero_dvd_iff.mpr (hv i)) hz)
    rw [isUnit_iff_constantCoeff, this]
    exact not_isUnit_zero
  -- Specialize further so P vanishes.
  obtain ⟨O,_,_,_,φ,hφ,hg',hX⟩ := plane_valuation _ small
  have hk : P ≤ RingHom.ker (φ.comp θ) := by
    rw [hg, Ideal.span_singleton_le_iff_mem]
    exact RingHom.mem_ker.mpr hg'
  obtain ⟨i,m,nz,hm,one⟩ := pair _ hX
  let u := φ (X i)
  have us : ¬ IsUnit u := fun e =>
    (MPS.prime_X i).not_isUnit (IsLocalHom.map_nonunit _ e)
  refine ⟨O, _, inferInstance, inferInstance,
    finish π (X ∘ x) (X ∘ y) f P (φ.comp θ) (φ.comp C) hk hf u nz us m i one
    ?_ ?_ ?_⟩
  · have dv : ∀ j, u ^ 2 ∣ φ (v j) := by
      rintro (j | j)
      · change u ^ 2 ∣ φ (X (!j) ^ 3)
        rw [map_pow, hm, mul_pow]
        exact dvd_mul_of_dvd_left (pow_dvd_pow u (by decide)) _
      · change u ^ 2 ∣ φ (X j ^ 2)
        rw [map_pow, hm, mul_pow]
        exact dvd_mul_right _ _
    intro z
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
    exact span_div φ v _ dv (h z)
  · intro j
    rw [RingHom.comp_apply, Function.comp_apply,
      show θ (X (x j)) = X (!j)^3 from hθ (.inl j), map_pow, hm]
  · intro j
    rw [RingHom.comp_apply, Function.comp_apply,
      show θ (X (y j)) = X j ^ 2 from hθ (.inr j), map_pow, hm]

/-! ## Dimension comparison across a valuation ring -/
open Module
variable {U F : Type} [Field F] [Algebra O F] [IsFractionRing O F]
local notation "ℓ" => ResidueField O

private lemma normalize {J : Type} [Finite J] (x : J → F) (hx : x ≠ 0) :
    ∃ (b : F) (y : J → O) (j : J), algebraMap O F ∘ y = b • x ∧ y j = 1 := by
  let v := ValuationRing.valuation O F
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have : Nonempty J := ⟨i⟩
  obtain ⟨j,hj⟩ := Finite.exists_max (fun i => v (x i))
  have hv : 0 < v (x j) := lt_of_lt_of_le (pos_iff_ne_zero.mpr (by simpa using hi)) (hj i)
  have hj0 : x j ≠ 0 := by simpa using hv.ne'
  have hz (l) : ∃ z : O, algebraMap O F z = x l / x j := by
    apply (ValuationRing.mem_integer_iff O F _).mp
    change v (x l / x j) ≤ 1
    rw [map_div₀, div_le_one₀ hv]
    exact hj l
  choose y hy using hz
  refine ⟨(x j)⁻¹, y, j, ?_, ?_⟩
  · exact funext fun i => (hy i).trans (div_eq_inv_mul ..)
  · apply IsFractionRing.injective O F
    rw [hy, div_self hj0, map_one]

private lemma primitive (S : Screen O U) {z : U → F}
    (hz : (S.map (algebraMap O F)).Accepts z) (nz : z ≠ 0) :
    ∃ (b : F) (w : U → O), S.Accepts w ∧ algebraMap O F ∘ w = b • z ∧ residue O ∘ w ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := hz
  have : x ≠ 0 := by rintro rfl; exact nz (act_zero _)
  obtain ⟨b,y,j,hy,hj⟩ := normalize (O := O) x this
  have hD : act S.D y = 0 := by
    ext r
    apply IsFractionRing.injective O F
    rw [act_eq, RingHom.map_mulVec, hy, ← act_eq, act_smul,
      show act (S.D.map (algebraMap O F)) x = 0 from hx, smul_zero]
    exact (map_zero _).symm
  refine ⟨b, act S.read y, S.accepts_read hD, ?_, ?_⟩
  · rw [← act_smul, ← hy]
    exact funext fun r => (algebraMap O F).map_mulVec S.read y r
  · intro h
    have e : residue O ∘ y = 0 := by
      apply (S.map (residue O)).detect
      · exact funext fun r => ((residue O).map_mulVec S.D y r).symm.trans
          (by rw [← act_eq, hD]; exact map_zero _)
      · exact funext fun r => ((residue O).map_mulVec S.read y r).symm.trans (congrFun h r)
    simpa [hj] using congrFun e j

private lemma separators {W : Type} [AddCommGroup W] [Module k W] [Module.Finite k W]
    (f : W →ₗ[k] (U → k)) :
    ∃ (J : Type) (_ : Fintype J) (u : J → U), Fintype.card J ≤ finrank k W ∧
      ∀ w, (∀ j, f w (u j) = 0) → f w = 0 := by
  let g (i : U) : Module.Dual k W := (LinearMap.proj i).comp f
  obtain ⟨J,u,_,span,ind⟩ := exists_linearIndependent' k g
  have := ind.finite
  let := Fintype.ofFinite J
  refine ⟨J,inferInstance,u,by simpa using ind.fintype_card_le_finrank, ?_⟩
  intro w hw
  have h : Submodule.span k (Set.range g) ≤ LinearMap.ker (Module.Dual.eval k W w) := by
    rw [← span, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact hw j
  exact funext fun i => h (Submodule.subset_span ⟨i,rfl⟩)

/-- If all integral solutions reduce into observations from W, generic
dimension is at most dim W. Indeed any observations separating W also
separate generic solutions: scale and reduce. -/
lemma dimension (S : Screen O U) {W : Type} [AddCommGroup W] [Module ℓ W]
    [Module.Finite ℓ W] (obs : W →ₗ[ℓ] (U → ℓ))
    (h : ∀ w : U → O, S.Accepts w → ∃ v, obs v = residue O ∘ w) :
    (S.map (algebraMap O F)).dim ≤ finrank ℓ W := by
  obtain ⟨J,_,u,hJ,sep⟩ := separators obs
  let L : (S.map (algebraMap O F)).space F →ₗ[F] (J → F) :=
    (LinearMap.funLeft F F u).domRestrict _
  refine le_trans ?_ hJ
  rw [← finrank_pi F]
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  rw [injective_iff_map_eq_zero]
  intro z hz
  refine Subtype.ext ?_
  by_contra nz
  obtain ⟨b,w,hw,hb,nw⟩ := primitive S z.property nz
  obtain ⟨v,hv⟩ := h w hw
  refine nw (hv.symm.trans (sep v ?_))
  intro j
  have ej : z.val (u j) = 0 := congrFun hz j
  have : w (u j) = 0 := by
    apply IsFractionRing.injective O F
    simpa [ej] using congrFun hb (u j)
  simp [hv, this]

omit [IsDomain O] [ValuationRing O] in
private lemma aux_lower (S : Screen O U) {J : Type} [Fintype J] [DecidableEq J]
    (t : J → U) (u : O) (f : O →+* k) (hu : f u ≠ 0) :
    (S.map f).dim ≤
      ((S.addendum t (u • (1 : Matrix J J O))).map f).dim := by
  let S' := S.addendum t (u • (1 : Matrix J J O))
  have acc (z : U ⊕ J → k) :
      (S'.map f).Accepts z ↔
        (S.map f).Accepts (z ∘ Sum.inl) ∧
        f u • (z ∘ Sum.inr) = z ∘ Sum.inl ∘ t := by
    let := Module.compHom k f
    change S'.Accepts z ↔ S.Accepts (z ∘ Sum.inl) ∧ u • (z ∘ Sum.inr) = _
    rw [Screen.accepts_addendum, smul_act, one_act]
  let L : (S'.map f).space k →ₗ[k] (S.map f).space k :=
    ((LinearMap.funLeft k k Sum.inl).domRestrict _).codRestrict _
      (fun z => ((acc _).mp z.property).1)
  apply LinearMap.finrank_le_finrank_of_surjective (f := L)
  intro z
  refine ⟨⟨Sum.elim z.1 ((f u)⁻¹ • (z.1 ∘ t)), (acc _).mpr ⟨z.2,?_⟩⟩,rfl⟩
  exact smul_inv_smul₀ hu _

/-- Dimension with auxiliary divided reads. -/
lemma dimension_div (S : Screen O U) {W ι : Type} [AddCommGroup W] [Module ℓ W]
    [Module.Finite ℓ W] [Fintype ι]
    (obs : W →ₗ[ℓ] (U → ℓ)) (aux : W →ₗ[ℓ] (Bool → ι → ℓ))
    (t : Bool → ι → U) (u : O) (hu : u ≠ 0)
    (h : ∀ (z : U → O) (r : Bool → ι → O), S.Accepts z →
      (∀ i, u • r i = z ∘ t i) →
      ∃ w, obs w = residue O ∘ z ∧ ∀ i, aux w i = residue O ∘ r i) :
    (S.map (algebraMap O F)).dim ≤ finrank ℓ W := by
  classical
  refine (aux_lower S (Function.uncurry t) u _ (by
    simpa using (IsFractionRing.injective O F).ne hu)).trans ?_
  let L : W →ₗ[ℓ] (U ⊕ (Bool × ι) → ℓ) :=
    { toFun := fun w => Sum.elim (obs w) (Function.uncurry (aux w))
      map_add' := by intro a b; ext (_|⟨_,_⟩) <;> simp
      map_smul' := by intro c a; ext (_|⟨_,_⟩) <;> simp }
  apply dimension _ L
  intro v hv
  rw [Screen.accepts_addendum, smul_act, one_act] at hv
  obtain ⟨w,hw,hr⟩ := h _ (fun i a => v (.inr (i,a))) hv.1
    (fun i => funext fun a => congrFun hv.2 (i,a))
  refine ⟨w, ?_⟩
  ext (j|⟨i,a⟩)
  · exact congrFun hw j
  · exact congrFun (hr i) a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Edge
