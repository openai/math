module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Center
public import Mathlib.RingTheory.Smooth.Field

/-!
# Parameters for dilatation

An elementary local calculation for smoothening. We use the differentials
to choose equations of the centre along which to perform a dilatation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Smoothen

open IsLocalRing KaehlerDifferential

variable {R P : Type} [CommRing R] [CommRing P] [Algebra R P]

lemma deriv_zero [Algebra.FormallySmooth R P]
    (q : Ideal P) (f : P) (h : ∀ d : Derivation R P P, d f ∈ q)
    {M : Type} [AddCommGroup M] [Module R M] [Module P M] [IsScalarTower R P M]
    (d : Derivation R P M) (hM : ∀ x ∈ q, ∀ m : M, x • m = 0) : d f = 0 := by
  obtain ⟨s,hs⟩ := (inferInstance : Module.Projective P Ω[P⁄R]).out
  rw [← d.liftKaehlerDifferential_comp]
  change d.liftKaehlerDifferential (D R P f) = _
  rw [← hs (D R P f), Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [map_smul]
  exact hM _ (h (((Finsupp.lapply i).comp s).compDer (D R P))) _

section Parameters
variable [IsDomain R] [IsDiscreteValuationRing R] [PerfectField (ResidueField R)]
    [Algebra.Smooth R P]

private lemma test_square
    (q : Ideal P) (f : P) (hf : f ∈ q) (h : ∀ d : Derivation R P P, d f ∈ q)
    (A : Type) [CommRing A] [Algebra P A] [Algebra R A] [IsScalarTower R P A]
    [IsLocalRing A] [Algebra.EssFiniteType R A] (hπ : varpi R A = 0)
    (hq : ∀ x ∈ q, algebraMap P A x ∈ maximalIdeal A)
    (hsq : maximalIdeal A ^ 2 = ⊥) :
    algebraMap P A f = 0 := by
  have hker : maximalIdeal R ≤ RingHom.ker (algebraMap R A) := by
    rw [(irreducible_uniformizer R).maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]
    exact hπ
  let k := ResidueField R
  let : Algebra k A := (Ideal.Quotient.lift _ (algebraMap R A) (fun _ hx => hker hx)).toAlgebra
  have : IsScalarTower R k A := .of_algebraMap_eq (fun _ => rfl)
  let : Algebra.EssFiniteType k A := .of_comp R _ _
  have : Algebra.EssFiniteType k (ResidueField A) := .comp _ A _
  obtain ⟨s,hs⟩ := Algebra.FormallySmooth.exists_lift (maximalIdeal A) ⟨2,hsq⟩
    (AlgHom.id k (ResidueField A))
  let r := alg R A (ResidueField A)
  have hr : RingHom.ker r = maximalIdeal A := ker_residue
  let D := derivationOfSectionOfKerSqZero r (by rw [hr]; exact hsq) (s.restrictScalars R)
    (AlgHom.ext (fun x => by exact (DFunLike.congr_fun hs x : (Ideal.Quotient.mkₐ k _).comp s x = x)))
  have H := deriv_zero q f h (D.compAlgebraMap P)
  have hzero : r (algebraMap P A f) = 0 := (residue_eq_zero_iff _).mpr (hq _ hf)
  have hh (x) (hx : x ∈ q) (m : RingHom.ker r) : x • m = 0 := by
    refine Subtype.ext ?_
    change x • (m : A) = 0
    rw [Algebra.smul_def]
    change _ ∈ (⊥ : Ideal A)
    rw [← hsq, sq]
    exact Ideal.mul_mem_mul (hq x hx) (hr ▸ m.2)
  have := congrArg Subtype.val (H hh)
  change algebraMap P A f - s (r (algebraMap P A f)) = 0 at this
  rwa [hzero,map_zero,sub_zero] at this

variable {q : Ideal P} [q.IsPrime]

lemma mem_square (hπ : varpi R P ∈ q)
    (f : P) (hf : f ∈ q) (h : ∀ d : Derivation R P P, d f ∈ q) :
    let Q := Localization.AtPrime q
    algebraMap P Q f ∈ (maximalIdeal Q)^2 ⊔ Ideal.span {varpi R Q} := by
  intro Q
  let I := (maximalIdeal Q)^2 ⊔ Ideal.span {varpi R Q}
  have hq (x : P) (hx : x ∈ q) : algebraMap P Q x ∈ maximalIdeal Q := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q Q]
    exact Ideal.mem_map_of_mem _ hx
  have hI : I ≤ maximalIdeal Q :=
    sup_le (Ideal.pow_le_self (by decide)) (by
      rw [Ideal.span_singleton_le_iff_mem]
      rw [← algebraMap_varpi (A := P)]
      exact hq _ hπ)
  let A := Q ⧸ I
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance) hI)
  have : IsLocalRing A := .of_surjective' _ Ideal.Quotient.mk_surjective
  have he : (maximalIdeal Q).map (algebraMap Q A) = maximalIdeal A :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change algebraMap P A f = 0
  refine test_square q f hf h _ ?_ ?_ ?_
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_right : Ideal.span _ ≤ I)
      (Ideal.mem_span_singleton_self _))
  · intro x hx
    rw [← he]
    exact Ideal.mem_map_of_mem _ (hq x hx)
  · rw [← he, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    exact fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_left : _ ≤ I) hx)

omit [IsDomain R] [IsDiscreteValuationRing R] [PerfectField (ResidueField R)] [Algebra.Smooth R P] in
lemma deriv_sum_apply {ι : Type} (s : Finset ι) (d : ι → Derivation R P P) (x : P) :
    (∑ i ∈ s, d i) x = ∑ i ∈ s, d i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

private lemma of_maximal (hπ : varpi R P ∈ q)
    {ι : Type} [Fintype ι] [DecidableEq ι] {g : ι → P} {h : P}
    (hg : ∀ i, g i ∈ q) (hh : h ∉ q) (d : ι → Derivation R P P)
    (hd : ∀ i j, d i (g j) = if i = j then h else 0)
    (x : P) (hx : x ∈ q)
    (hall : ∀ D : Derivation R P P, (∀ i, D (g i) = 0) → D x ∈ q) :
    let Q := Localization.AtPrime q
    algebraMap P Q x ∈
      ((maximalIdeal Q)^2 ⊔ Ideal.span {varpi R Q}) ⊔
      (Ideal.span (Set.range g)).map (algebraMap P Q) := by
  intro Q
  let y := ∑ i, d i x * g i
  have hy : y ∈ Ideal.span (Set.range g) := Ideal.sum_mem _ (fun i _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_,rfl⟩))
  have hz : h*x-y ∈ q := q.sub_mem (q.mul_mem_left _ hx)
    (Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hg i) hy)
  apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units Q (⟨h,hh⟩ : q.primeCompl))).mp
  change algebraMap P Q h * algebraMap P Q x ∈ _
  rw [← map_mul, ← sub_add_cancel (h*x) y, map_add]
  refine Submodule.add_mem_sup ?_ (Ideal.mem_map_of_mem _ hy)
  refine mem_square hπ _ hz (fun D => ?_)
  let D' := h • D - ∑ i, D (g i) • d i
  have he (z) : D' z = h * D z - ∑ i, D (g i) * d i z := by simp [D']
  have H := hall D' (fun i => by simp [he,hd,mul_comm])
  have : D (h*x-y) = D' x + x * D h - ∑ i, g i * D (d i x) := by
    simp only [y,map_sub,map_sum,Derivation.leibniz,smul_eq_mul,he,
      Finset.sum_add_distrib,mul_comm]
    abel
  rw [this]
  exact q.sub_mem (q.add_mem H (q.mul_mem_right _ hx))
    (q.sum_mem (fun i _ => q.mul_mem_right _ (hg i)))

private lemma parameters (hπ : varpi R P ∈ q) :
    let Q := Localization.AtPrime q
    ∃ (n : ℕ) (g : Fin n → P) (h : P) (d : Fin n → Derivation R P P),
      (∀ i, g i ∈ q) ∧ h ∉ q ∧
      (∀ i j, d i (g j) = if i = j then h else 0) ∧
      maximalIdeal Q ≤ Ideal.span {varpi R Q} ⊔
        (Ideal.span (Set.range g)).map (algebraMap P Q) := by
  intro Q
  have := Algebra.EssFiniteType.isNoetherianRing R P
  have := Algebra.EssFiniteType.isNoetherianRing R Q
  let T : Set (Ideal P) := { I | ∃ (n : ℕ) (g : Fin n → P) (h : P)
    (d : Fin n → Derivation R P P), (∀ i, g i ∈ q) ∧ h ∉ q ∧
    (∀ i j, d i (g j) = if i = j then h else 0) ∧ I = Ideal.span (Set.range g) }
  have hT : T.Nonempty :=
    ⟨_, 0,Fin.elim0,1,Fin.elim0,fun i => i.elim0,
      q.primeCompl.one_mem,fun i => i.elim0,rfl⟩
  obtain ⟨_,⟨n,g,h,d,hg,hh,hd,rfl⟩,hm⟩ :=
    (IsNoetherian.wf inferInstance).has_min T hT
  refine ⟨n,g,h,d,hg,hh,hd,Submodule.le_of_le_smul_of_le_jacobson_bot
    (isNoetherian_def.mp inferInstance _) (jacobson_eq_maximalIdeal _ bot_ne_top).ge ?_⟩
  rw [smul_eq_mul, ← sq, sup_comm, ← sup_assoc]
  refine (IsLocalization.AtPrime.map_eq_maximalIdeal q Q).ge.trans
    (Ideal.map_le_iff_le_comap.mpr (fun x hx => ?_))
  by_cases hxg : x ∈ Ideal.span (Set.range g)
  · exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hxg)
  refine of_maximal hπ hg hh d hd x hx (fun D hD => ?_)
  by_contra hex
  let g' : Fin (n+1) → P := Fin.cons x g
  refine hm (Ideal.span (Set.range g')) ?_ (lt_of_le_not_ge (Ideal.span_mono ?_) ?_)
  · let d' : Fin (n+1) → Derivation R P P :=
      Fin.cons (h • D) (fun i => D x • d i - d i x • D)
    refine ⟨_,g',D x * h,d',Fin.cases hx hg,q.primeCompl.mul_mem hex hh,?_,rfl⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [g',d',hD,hd,mul_comm, Ne.symm (Fin.succ_ne_zero _)]
  · rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,rfl⟩
  · exact fun hle => hxg (hle (Ideal.subset_span ⟨0,rfl⟩))

variable {S : Type} [CommRing S] [Algebra R S] [IsLocalRing S] [Module.IsTorsionFree R S]

/-- If `f` vanishes on a test section but has zero derivative modulo π,
we can find parameters `g` for dilatation: `(df ↦ 0)` is converted
to `f ∈ (g, π)²` after clearing denominators. -/
lemma find_parameters
    (hm : maximalIdeal S = Ideal.span {varpi R S})
    (s : P →ₐ[R] S) (f : P) (hf : s f = 0)
    (h : ∀ d : Derivation R P P, ¬ IsUnit (s (d f))) :
    ∃ (n : ℕ) (g : Fin n → P) (a b : P) (d : Fin n → Derivation R P P),
      (∀ i, varpi R S ∣ s (g i)) ∧ IsUnit (s a) ∧ IsUnit (s b) ∧
      (∀ i j, d i (g j) = if i = j then a else 0) ∧
      b * f ∈ (Ideal.span {varpi R P} ⊔ Ideal.span (Set.range g))^2 := by
  let q := center s
  let Q := Localization.AtPrime q
  have hπ : varpi R P ∈ q := by
    change s _ ∈ maximalIdeal S
    rw [map_varpi,hm]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨n,g,a,d,hg,ha,hd,gen⟩ := parameters hπ
  have hπ' : varpi R Q ∈ maximalIdeal Q := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q Q,
      ← algebraMap_varpi (A := P)]
    exact Ideal.mem_map_of_mem _ hπ
  have hfq : f ∈ q := by change s f ∈ maximalIdeal S; rw [hf]; exact zero_mem _
  obtain ⟨x,hx,_,hy,he⟩ := Submodule.mem_sup.mp (mem_square hπ f hfq h)
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hy
  let t := atLift q s rfl
  have hy : t y ∈ maximalIdeal S := by
    have H : t (algebraMap P Q f) = 0 :=
      (DFunLike.congr_fun (atLift_comp q s rfl) f).trans hf
    rw [← he,map_add,map_mul,map_varpi,add_comm] at H
    have : (maximalIdeal Q).map t ≤ maximalIdeal S :=
      Ideal.map_le_iff_le_comap.mpr (fun z hz h => hz ((isUnit_map_iff _ _).mp h))
    have : varpi R S * t y ∈ maximalIdeal S ^2 := by
      rw [eq_neg_of_add_eq_zero_left H]
      apply neg_mem
      apply Ideal.pow_right_mono this
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hx
    rw [show maximalIdeal S ^ 2 = Ideal.span {varpi R S} ^ 2 by rw [hm],Ideal.span_singleton_pow,sq,Ideal.mem_span_singleton] at this
    obtain ⟨z,hz⟩ := this
    rw [mul_assoc] at hz
    apply hm.ge
    rw [Ideal.mem_span_singleton]
    exact ⟨_,(regular_varpi R S).left hz⟩
  have hf2 : algebraMap P Q f ∈ maximalIdeal Q ^2 := by
    rw [← he]
    refine Ideal.add_mem _ hx ?_
    rw [sq]
    exact Ideal.mul_mem_mul hπ' (fun h => hy (h.map _))
  let I := Ideal.span {varpi R P} ⊔ Ideal.span (Set.range g)
  have hmI : maximalIdeal Q ≤ I.map (algebraMap P Q) := by
    simpa only [I,Ideal.map_sup,Ideal.map_span,Set.image_singleton,algebraMap_varpi]
      using gen
  have H := Ideal.pow_right_mono hmI 2 hf2
  rw [← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl] at H
  obtain ⟨b,hb,hbf⟩ := H
  exact ⟨n,g,a,b,d,fun i => Ideal.mem_span_singleton.mp (hm.le (hg i)),
    not_not.mp ha,not_not.mp hb,hd,hbf⟩

end Parameters

/-! ### Partial-coordinate changes -/

open scoped TensorProduct

variable {ι T : Type} [CommRing T] [Algebra R T]

/-- A smooth restriction given by `u` invertible on `P` and `g i = c i` on `P × T`. -/
structure Change (R : Type) [CommRing R] [Algebra R P] [Algebra R T]
    (u : P) (g : ι → P) (c : ι → T) where
  Q : Type
  [ring : CommRing Q]
  [algebra : Algebra R Q]
  smooth : Algebra.Smooth R Q
  l : P →ₐ[R] Q
  r : T →ₐ[R] Q
  unit : IsUnit (l u)
  coord : ∀ i, l (g i) = r (c i)
  lift : ∀ {A : Type} [CommRing A] [Algebra R A] (f : P →ₐ[R] A) (t : T →ₐ[R] A),
    IsUnit (f u) → (∀ i, f (g i) = t (c i)) →
    ∃ h : Q →ₐ[R] A, h.comp l = f ∧ h.comp r = t
  ext : ∀ {A : Type} [CommRing A] [Algebra R A] {h h' : Q →ₐ[R] A},
    h.comp l = h'.comp l → h.comp r = h'.comp r → h = h'

attribute [instance] Change.ring Change.algebra Change.smooth

variable [Fintype ι] [DecidableEq ι]

/-- Adjust lift by a tangent correction. -/
lemma lift_coord [Algebra.FormallySmooth R P]
    {a : P} {g : ι → P} (d : ι → Derivation R P P)
    (hd : ∀ i j, d i (g j) = if i = j then a else 0)
    {A : Type} [CommRing A] [Algebra R A] (I : Ideal A) (sq : I ^ 2 = ⊥)
    (z : ι → A) (f : P →ₐ[R] A ⧸ I)
    (ha : IsUnit (f a)) (hz : ∀ i, f (g i) = Ideal.Quotient.mk I (z i)) :
    ∃ h : P →ₐ[R] A, (Ideal.Quotient.mkₐ R I).comp h = f ∧ ∀ i, h (g i) = z i := by
  obtain ⟨p,rfl⟩ := Algebra.FormallySmooth.exists_lift _ ⟨2,sq⟩ f
  obtain ⟨v,hv⟩ : ∃ v, p a * v = 1 :=
    isUnit_iff_exists_inv.mp ((IsNilpotent.isUnit_quotient_mk_iff ⟨2,sq⟩).mp ha)
  let t i := (z i - p (g i)) * v
  have ht (i) : t i ∈ I := I.mul_mem_right _ (Ideal.Quotient.eq_zero_iff_mem.mp
    (by rw [map_sub,← hz]; exact sub_self _))
  let D x := ∑ i, p (d i x) * t i
  have hD x : D x ∈ I := I.sum_mem (fun i _ => I.mul_mem_left _ (ht i))
  refine ⟨{
    toFun := fun x => p x + D x
    map_zero' := by simp [D]
    map_one' := by simp [D]
    map_add' := by
      intro x y
      simp [D,add_mul,Finset.sum_add_distrib]
      abel
    map_mul' := by
      intro x y
      have H : D x * D y = 0 := by
        change _ ∈ (⊥ : Ideal A)
        rw [← sq,pow_two]
        exact Ideal.mul_mem_mul (hD x) (hD y)
      have H' : D (x*y) = p x * D y + p y * D x := by
        simp [D,Derivation.leibniz,add_mul,Finset.sum_add_distrib,
          Finset.mul_sum,mul_assoc]
      rw [map_mul,H',add_mul,mul_add,mul_add,H]
      ring
    commutes' := by simp [D]
  }, AlgHom.ext (fun x => ?_), fun i => ?_⟩
  · change Ideal.Quotient.mk I (p x + D x) = _
    rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr (hD x),add_zero]; rfl
  · change p (g i) + D (g i) = _
    simp [D,hd, apply_ite p,t]
    rw [mul_left_comm,hv,mul_one]
    abel

lemma Change.exists [Algebra.Smooth R P] [Algebra.Smooth R T] [IsNoetherianRing R]
    {a u : P} (hau : a ∣ u) {g : ι → P} (c : ι → T) (d : ι → Derivation R P P)
    (hd : ∀ i j, d i (g j) = if i = j then a else 0) :
    Nonempty (Change R u g c) := by
  let V := P ⊗[R] T
  let L : P →ₐ[R] V := fst R P T
  let W : T →ₐ[R] V := snd R P T
  let I := Ideal.span (Set.range (fun i => L (g i) - W (c i)))
  let B := V ⧸ I
  let m := Ideal.Quotient.mkₐ R I
  let b := m (L u)
  let Q := Localization.Away b
  let k := alg R B Q
  let l := k.comp (m.comp L)
  let r := k.comp (m.comp W)
  have hu : IsUnit (l u) := IsLocalization.Away.algebraMap_isUnit b
  have hc (i) : l (g i) = r (c i) := by
    have : L (g i) - W (c i) ∈ I := Ideal.subset_span ⟨i,rfl⟩
    have : m (L (g i) - W (c i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr this
    rw [map_sub,sub_eq_zero] at this
    exact congrArg k this
  have ext {A} [CommRing A] [Algebra R A] {h h' : Q →ₐ[R] A}
      (hl : h.comp l = h'.comp l) (hr : h.comp r = h'.comp r) : h = h' := by
    apply IsLocalization.algHom_ext (Submonoid.powers b)
    apply (AlgHom.cancel_right (f := m) Ideal.Quotient.mk_surjective).mp
    exact tensor_ext hl hr
  have lift {A} [CommRing A] [Algebra R A] (f : P →ₐ[R] A) (t : T →ₐ[R] A)
      (hf : IsUnit (f u)) (he : ∀ i, f (g i) = t (c i)) :
      ∃ h : Q →ₐ[R] A, h.comp l = f ∧ h.comp r = t := by
    have pl : (pair f t).comp L = f := pair_fst ..
    have pr : (pair f t).comp W = t := pair_snd ..
    have hi : I ≤ RingHom.ker (pair f t) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change pair f t (L (g i) - W (c i)) = 0
      rw [map_sub, ← AlgHom.comp_apply, ← AlgHom.comp_apply (pair f t) W]
      rw [pl,pr,he,sub_self]
    let s := Ideal.Quotient.liftₐ I (pair f t) (fun _ hx => hi hx)
    have hb : IsUnit (s b) := by change IsUnit ((pair f t).comp L u); rwa [pl]
    have hs (x : Submonoid.powers b) : IsUnit (s x) := by
      obtain ⟨_,n,rfl⟩ := x
      change IsUnit (s (b^n))
      rw [map_pow]
      exact hb.pow _
    let h : Q →ₐ[R] A := IsLocalization.liftAlgHom hs
    have hk : h.comp k = s := AlgHom.ext (IsLocalization.lift_eq (S := Q) hs)
    exact ⟨h,by unfold l; rw [← AlgHom.comp_assoc,hk]; exact pl,
      by unfold r; rw [← AlgHom.comp_assoc,hk]; exact pr⟩
  have : Algebra.FiniteType R V := .trans (S := P) inferInstance inferInstance
  have : Algebra.FiniteType R B := .of_surjective m Ideal.Quotient.mk_surjective
  have : Algebra.Smooth B Q := .of_isLocalization_Away b
  have hp : Algebra.FinitePresentation R Q :=
    Algebra.FinitePresentation.of_finiteType.mp (.trans (S := B) inferInstance inferInstance)
  refine ⟨⟨Q, ?_, l,r,hu,hc,lift,ext⟩⟩
  refine { formallySmooth := Algebra.FormallySmooth.of_comp_surjective ?_ }
  intro A _ _ J sq w
  obtain ⟨t,ht⟩ := Algebra.FormallySmooth.exists_lift _ ⟨2,sq⟩ (w.comp r)
  have hw : IsUnit ((w.comp l) a) := isUnit_of_dvd_unit (map_dvd (w.comp l) hau) (hu.map w)
  have hg i : (w.comp l) (g i) = Ideal.Quotient.mk J (t (c i)) := by
    change w (l _) = ((Ideal.Quotient.mkₐ R J).comp t) _
    rw [ht,hc]; rfl
  obtain ⟨f,hf,hc'⟩ := lift_coord d hd J sq (fun i => t (c i)) (w.comp l) hw hg
  have : IsUnit (f u) := by
    apply (IsNilpotent.isUnit_quotient_mk_iff ⟨2,sq⟩).mp
    change IsUnit (((Ideal.Quotient.mkₐ R J).comp f) u)
    rw [hf]; exact hu.map w
  obtain ⟨h,hl,hr⟩ := lift f t this hc'
  exact ⟨h, ext (by rw [AlgHom.comp_assoc,hl,hf]) (by rw [AlgHom.comp_assoc,hr,ht])⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Smoothen
