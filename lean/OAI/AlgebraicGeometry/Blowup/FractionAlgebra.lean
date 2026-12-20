module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Fraction algebras of blowup charts

`IsBlowupChart I a S` characterizes `R[I/a]` by fractions even when
`a` is a zero divisor in `R`. We construct a model in `R[1/a]`
and prove its mapping property. An algebra map is determined by the
ratios `b/a` whenever the image of `a` in the target is regular.

For a permutably regular sequence of generators,
`IsBlowupChart.incidence` presents the chart by the equations
`b i = a * X i`.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Blowup

@[expose] public section

universe u
variable {R : Type u} [CommRing R]

/-- `S` is the affine blowup algebra `R[I/a]`, for `a ∈ I`. The
element `a` need not be regular in `R`. -/
structure IsBlowupChart (I : Ideal R) (a : R) (S : Type*) [CommRing S] [Algebra R S] :
    Prop where
  mem : a ∈ I
  map_eq_span : I.map (algebraMap R S) = Ideal.span {algebraMap R S a}
  regular : IsRegular (algebraMap R S a)
  exists_fraction (x : S) : ∃ (n : ℕ), ∃ b ∈ I ^ n, algebraMap R S b = algebraMap R S a ^ n * x
  annihilated_by_pow (r : R) : algebraMap R S r = 0 → ∃ n : ℕ, a ^ n * r = 0

variable {I : Ideal R} {a : R}

/-- Subalgebra defined by the same fraction equations in any ambient
`R`-algebra. We will use this construction with a product algebra to
take graphs. -/
def fractionChart (ha : a ∈ I) (S : Type*) [CommRing S] [Algebra R S] :
    Subalgebra R S where
  carrier := {x | ∃ n : ℕ, ∃ b ∈ I ^ n, algebraMap R S b = algebraMap R S a ^ n * x}
  algebraMap_mem' r := ⟨0, r, by simp, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, b, hb, hx⟩ ⟨n, c, hc, hy⟩
    refine ⟨m+n, b*c, pow_add I m n ▸ ?_, ?_⟩
    · exact Ideal.mul_mem_mul hb hc
    · rw [map_mul, hx, hy, mul_mul_mul_comm, ← pow_add]
  add_mem' := by
    rintro x y ⟨m, b, hb, hx⟩ ⟨n, c, hc, hy⟩
    refine ⟨m+n, b * a ^ n + a ^ m * c, ?_, ?_⟩
    · rw [pow_add]
      exact add_mem (Ideal.mul_mem_mul hb (I.pow_mem_pow ha _))
        (Ideal.mul_mem_mul (I.pow_mem_pow ha _) hc)
    · rw [map_add, map_mul, map_mul, hx, hy, map_pow, map_pow, pow_add,
          mul_right_comm, ← mul_assoc, ← mul_add]

variable {S T : Type*} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]

/-- The subalgebra is a model when the ambient ring makes `a` regular,
makes `a` generate, and has minimal possible kernel. -/
theorem isBlowupChart_fractionChart (ha : a ∈ I)
    (hreg : IsRegular (algebraMap R S a))
    (hmap : I.map (algebraMap R S) ≤ Ideal.span {algebraMap R S a})
    (hker : ∀ r, algebraMap R S r = 0 → ∃ n : ℕ, a ^ n * r = 0) :
    IsBlowupChart I a (fractionChart ha S) where
  mem := ha
  map_eq_span := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ ha))
    intro b hb
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp (hmap (Ideal.mem_map_of_mem _ hb))
    have hx' : x ∈ fractionChart ha S :=
      ⟨1, b, by rwa [pow_one], by rwa [pow_one]⟩
    exact Ideal.mem_span_singleton.mpr ⟨⟨x, hx'⟩, Subtype.ext hx⟩
  regular := ⟨fun _ _ h ↦ Subtype.ext (hreg.left (congrArg Subtype.val h)),
              fun _ _ h ↦ Subtype.ext (hreg.right (congrArg Subtype.val h))⟩
  exists_fraction x := by
    obtain ⟨n, b, hb, hx⟩ := x.property
    exact ⟨n, b, hb, Subtype.ext hx⟩
  annihilated_by_pow r hr := hker r (congrArg Subtype.val hr)

/-- Standard model inside `R[1/a]`. (The value for `a ∉ I` is not
used.) -/
def blowupChartSubalgebra (I : Ideal R) (a : R) : Subalgebra R (Localization.Away a) := by
  classical
  exact if ha : a ∈ I then fractionChart ha _ else
    fractionChart (show a ∈ (⊤ : Ideal R) from trivial) _

/-- A ring `R[I/a]`. Use `isBlowupChart` for its properties. -/
def BlowupChart (I : Ideal R) (a : R) : Type u := blowupChartSubalgebra I a

instance (I : Ideal R) (a : R) : CommRing (BlowupChart I a) :=
  inferInstanceAs (CommRing (blowupChartSubalgebra I a))

instance (I : Ideal R) (a : R) : Algebra R (BlowupChart I a) :=
  inferInstanceAs (Algebra R (blowupChartSubalgebra I a))

lemma isBlowupChart (ha : a ∈ I) : IsBlowupChart I a (BlowupChart I a) := by
  have hu : IsUnit (algebraMap R (Localization.Away a) a) :=
    IsLocalization.Away.algebraMap_isUnit _
  change IsBlowupChart I a (blowupChartSubalgebra I a)
  rw [blowupChartSubalgebra, dite_eq_left ha]
  refine isBlowupChart_fractionChart ha hu.isRegular
    (fun _ _ ↦ Ideal.mem_span_singleton.mpr hu.dvd) ?_
  intro r hr
  rw [← map_zero (algebraMap R _)] at hr
  simpa only [mul_zero] using IsLocalization.Away.exists_of_eq a hr

namespace IsBlowupChart

section Maps
variable (h : IsBlowupChart I a S)
include h

lemma dvd_map (n : ℕ) {b : R} (hb : b ∈ I ^ n) :
    algebraMap R S a ^ n ∣ algebraMap R S b := by
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← h.map_eq_span, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hb

lemma exists_algHom
    (hreg : IsRegular (algebraMap R T a))
    (hmap : I.map (algebraMap R T) ≤ Ideal.span {algebraMap R T a}) :
    Nonempty (S →ₐ[R] T) := by
  let G := fractionChart h.mem (S × T)
  let φ : G →ₐ[R] S := (AlgHom.fst R S T).comp G.val
  have hi : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ).mpr
    intro p hp
    change p.val.1 = 0 at hp
    refine Subtype.ext (Prod.ext hp ?_)
    obtain ⟨n, b, _, he⟩ := p.property
    have hb : algebraMap R S b = algebraMap R S a ^ n * p.val.1 :=
      congrArg Prod.fst he
    rw [hp, mul_zero] at hb
    obtain ⟨m, hm⟩ := h.annihilated_by_pow b hb
    have hc : algebraMap R T b = algebraMap R T a ^ n * p.val.2 :=
      congrArg Prod.snd he
    change p.val.2 = 0
    apply (hreg.pow (m+n)).left
    dsimp only
    rw [pow_add, mul_zero, mul_assoc, ← hc, ← map_pow, ← map_mul, hm, map_zero]
  have hs : Function.Surjective φ := by
    intro s
    obtain ⟨n, b, hb, he⟩ := h.exists_fraction s
    obtain ⟨t, ht⟩ : algebraMap R T a ^ n ∣ algebraMap R T b := by
      rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
      apply pow_le_pow_left' hmap n
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hb
    have : (s, t) ∈ G := ⟨n, b, hb, Prod.ext he ht⟩
    exact ⟨⟨(s, t), this⟩, rfl⟩
  exact ⟨((AlgHom.snd R S T).comp G.val).comp
    (AlgEquiv.ofBijective φ ⟨hi, hs⟩).symm.toAlgHom⟩

/-- Lift into any algebra where `a` stays regular and generates the
extended ideal. -/
def lift
    (hreg : IsRegular (algebraMap R T a))
    (hmap : I.map (algebraMap R T) ≤ Ideal.span {algebraMap R T a}) :
    S →ₐ[R] T := Classical.choice (h.exists_algHom hreg hmap)

lemma algHom_ext (hreg : IsRegular (algebraMap R T a)) (f g : S →ₐ[R] T) :
    f = g := by
  apply AlgHom.ext
  intro s
  obtain ⟨n, b, _, he⟩ := h.exists_fraction s
  have hf := congrArg f he
  have hg := congrArg g he
  simp only [map_mul, map_pow, AlgHom.commutes] at hf hg
  exact (hreg.pow n).left (hf.symm.trans hg)

/-- Any two models are canonically isomorphic. -/
def algEquiv (h' : IsBlowupChart I a T) : S ≃ₐ[R] T :=
  AlgEquiv.ofAlgHom (h.lift h'.regular h'.map_eq_span.le) (h'.lift h.regular h.map_eq_span.le)
    (h'.algHom_ext h'.regular _ _) (h.algHom_ext h.regular _ _)

variable {U : Type*} [CommRing U]

/-- The same lift with explicit ring map. -/
def liftRingHom (f : R →+* U) (hreg : IsRegular (f a))
    (hmap : I.map f ≤ Ideal.span {f a}) : S →+* U :=
  letI := f.toAlgebra
  (h.lift (T := U) hreg hmap).toRingHom

@[simp] lemma liftRingHom_algebraMap (f : R →+* U) (hreg : IsRegular (f a))
    (hmap : I.map f ≤ Ideal.span {f a}) (b : R) :
    h.liftRingHom f hreg hmap (algebraMap R S b) = f b :=
  letI := f.toAlgebra
  (h.lift (T := U) hreg hmap).commutes b

lemma ringHom_ext {f g : S →+* U} (hreg : IsRegular (f (algebraMap R S a)))
    (he : ∀ b : R, f (algebraMap R S b) = g (algebraMap R S b)) : f = g := by
  let := (f.comp (algebraMap R S)).toAlgebra
  let F : S →ₐ[R] U := { f with commutes' := fun _ => rfl }
  let G : S →ₐ[R] U := { g with commutes' := fun b => (he b).symm }
  exact congrArg AlgHom.toRingHom (h.algHom_ext hreg F G)

lemma exists_ratio : ∃ q : I →ₗ[R] S,
    ∀ b : I, algebraMap R S a * q b = algebraMap R S b := by
  have (b : I) : algebraMap R S a ∣ algebraMap R S b := by
    rw [← Ideal.mem_span_singleton, ← h.map_eq_span]
    exact Ideal.mem_map_of_mem _ b.property
  choose q hq using this
  let q' : I →ₗ[R] S :=
    { toFun := q
      map_add' := fun x y => h.regular.left (by
        change _ * q (x+y) = _ * (q x + q y)
        rw [mul_add, ← hq, ← hq, ← hq, ← map_add]; rfl)
      map_smul' := fun r x => h.regular.left (by
        change _ * q (r • x) = _ * (r • q x)
        rw [Algebra.smul_def, mul_left_comm _ (algebraMap R S r), ← hq, ← hq, ← map_mul]; rfl) }
  exact ⟨q', fun b => (hq b).symm⟩

/-- Ratio `b/a`. -/
def ratio : I →ₗ[R] S := h.exists_ratio.choose

lemma mul_ratio (b : I) : algebraMap R S a * h.ratio b = algebraMap R S b :=
  h.exists_ratio.choose_spec b

lemma ratio_mul (b : I) : h.ratio b * algebraMap R S a = algebraMap R S b := by
  rw [mul_comm, h.mul_ratio]

lemma ratio_eq_iff (b : I) (x : S) :
    h.ratio b = x ↔ algebraMap R S b = algebraMap R S a * x :=
  ⟨fun e => by rw [← e, h.mul_ratio], fun e => h.regular.left ((h.mul_ratio b).trans e)⟩

@[simp] lemma ratio_self : h.ratio ⟨a, h.mem⟩ = 1 := by
  rw [h.ratio_eq_iff, mul_one]

lemma of_algEquiv (e : S ≃ₐ[R] T) : IsBlowupChart I a T where
  mem := h.mem
  map_eq_span := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ h.mem))
    intro b hb
    apply Ideal.mem_span_singleton.mpr
    refine ⟨e (h.ratio ⟨b, hb⟩), ?_⟩
    rw [← e.commutes a, ← map_mul, h.mul_ratio, e.commutes]
  regular := by
    refine (Commute.isRegular_iff (mul_comm _)).mpr ?_
    intro x y hxy
    apply e.symm.injective
    have := congrArg e.symm hxy
    change e.symm (_ * x) = e.symm (_ * y) at this
    rw [map_mul, map_mul, e.symm.commutes] at this
    exact h.regular.left this
  exists_fraction t := by
    obtain ⟨s, rfl⟩ := e.surjective t
    obtain ⟨n, b, hb, hs⟩ := h.exists_fraction s
    exact ⟨n, b, hb, by rw [← e.commutes b, hs, map_mul, map_pow, e.commutes]⟩
  annihilated_by_pow r hr := h.annihilated_by_pow r (e.injective (by rw [map_zero, e.commutes, hr]))

end Maps

/-! ## Generation and localization of chart algebras -/

lemma of_adjoin (ha : a ∈ I) (hreg : IsRegular (algebraMap R S a))
    (hmap : I.map (algebraMap R S) ≤ Ideal.span {algebraMap R S a})
    (hker : ∀ r, algebraMap R S r = 0 → ∃ n : ℕ, a ^ n * r = 0)
    {s : Set S} (hs : Algebra.adjoin R s = ⊤)
    (hfrac : ∀ x ∈ s, ∃ n : ℕ, ∃ b ∈ I ^ n,
      algebraMap R S b = algebraMap R S a ^ n * x) :
    IsBlowupChart I a S where
  mem := ha
  regular := hreg
  map_eq_span := le_antisymm hmap ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ ha))
  annihilated_by_pow := hker
  exists_fraction x :=
    have : Algebra.adjoin R s ≤ fractionChart ha S :=
      Algebra.adjoin_le (fun y hy => hfrac y hy)
    @this x (by rw [hs]; trivial)

/-- Criterion with a family generating `I` together with `a`. -/
lemma of_generators (hreg : IsRegular (algebraMap R S a))
    (hker : ∀ r, algebraMap R S r = 0 → ∃ n : ℕ, a ^ n * r = 0)
    {ι : Type*} (b : ι → R) (x : ι → S) (hb : Ideal.span (insert a (Set.range b)) = I)
    (hx : Algebra.adjoin R (Set.range x) = ⊤)
    (hfrac : ∀ i, algebraMap R S a * x i = algebraMap R S (b i)) :
    IsBlowupChart I a S := by
  subst I
  refine of_adjoin (Ideal.subset_span (Set.mem_insert ..)) hreg ?_ hker hx ?_
  · apply Ideal.map_le_iff_le_comap.mpr
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact Ideal.subset_span (Set.mem_singleton _)
    · exact Ideal.mem_span_singleton.mpr ⟨x i, (hfrac i).symm⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨1, b i, ?_, by rw [pow_one, hfrac]⟩
    rw [pow_one]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))

variable (h : IsBlowupChart I a S)
include h

lemma eq_top (U : Subalgebra R S)
    (hmap : I.map (algebraMap R U) ≤ Ideal.span {algebraMap R U a}) :
    U = ⊤ := by
  have hr : IsRegular (algebraMap R U a) :=
    (Commute.isRegular_iff (mul_comm _)).mpr fun _ _ hxy =>
      Subtype.ext (h.regular.left (congrArg Subtype.val hxy))
  let g := h.lift hr hmap
  have he := h.algHom_ext h.regular (U.val.comp g) (.id ..)
  apply top_unique
  intro s _
  have e : (g s : S) = s := DFunLike.congr_fun he s
  exact (congrArg (· ∈ U) e).mp (g s).property

lemma adjoin_eq_top {ι : Type*} (b : ι → R) (x : ι → S)
    (hb : I ≤ Ideal.span (insert a (Set.range b)))
    (hx : ∀ i, algebraMap R S a * x i = algebraMap R S (b i)) :
    Algebra.adjoin R (Set.range x) = ⊤ := by
  apply h.eq_top
  apply Ideal.map_le_iff_le_comap.mpr
  apply hb.trans
  rw [Ideal.span_le]
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact Ideal.subset_span (Set.mem_singleton _)
  · exact Ideal.mem_span_singleton.mpr
      ⟨⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩, Subtype.ext (hx i).symm⟩

lemma adjoin_ratio : Algebra.adjoin R (Set.range h.ratio) = ⊤ := by
  apply h.adjoin_eq_top Subtype.val _ _ h.mul_ratio
  intro r hr
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨⟨r, hr⟩, rfl⟩)

lemma finiteType (hI : I.FG) : Algebra.FiniteType R S := by
  obtain ⟨s, hs, he⟩ := Submodule.fg_def.mp hI
  change Ideal.span s = I at he
  have := hs.to_subtype
  let x (i : s) : S := h.ratio ⟨i.val, he ▸ Ideal.subset_span i.property⟩
  refine ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range x, h.adjoin_eq_top Subtype.val _ ?_
    (fun _ => h.mul_ratio _)⟩⟩
  exact he.symm.le.trans (Ideal.span_mono
    (fun i hi => Set.mem_insert_of_mem _ ⟨⟨i, hi⟩, rfl⟩))

lemma algebraMap_injective (ha : IsRegular a) : Function.Injective (algebraMap R S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro r hr
  obtain ⟨n, hn⟩ := h.annihilated_by_pow r hr
  exact (ha.pow n).left (hn.trans (mul_zero _).symm)

lemma algHom_injective (f : S →ₐ[R] T)
    (hker : ∀ r, algebraMap R T r = 0 → ∃ n : ℕ, a ^ n * r = 0) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  obtain ⟨n, b, _, hb⟩ := h.exists_fraction s
  obtain ⟨m, hm⟩ := hker b (by rw [← f.commutes, hb, map_mul, hs, mul_zero])
  have := congrArg (algebraMap R S) hm
  rw [map_mul, map_pow, hb, ← mul_assoc, ← pow_add, map_zero] at this
  exact (h.regular.pow (m+n)).left (this.trans (mul_zero _).symm)

section Localization
variable (T) [Algebra S T] [IsScalarTower R S T]

lemma away_base [IsLocalization.Away (algebraMap R S a) T] :
    IsLocalization.Away a T := by
  have e := IsScalarTower.algebraMap_apply R S T
  apply IsLocalization.Away.mk
  · rw [e]
    exact IsLocalization.Away.algebraMap_isUnit _
  · intro t
    obtain ⟨n, s, hs⟩ := IsLocalization.Away.surj (algebraMap R S a) t
    obtain ⟨m, b, _, hb⟩ := h.exists_fraction s
    exact ⟨n+m, b, by rw [pow_add, e, ← mul_assoc, hs, e, hb, map_mul, map_pow, mul_comm]⟩
  · intro x y hxy
    rw [e, e] at hxy
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (algebraMap R S a) hxy
    have := (h.regular.pow n).left hn
    obtain ⟨m, hm⟩ := h.annihilated_by_pow (x-y) (by rw [map_sub, this, sub_self])
    rw [mul_sub, sub_eq_zero] at hm
    exact ⟨m, hm⟩

lemma away_chart [IsLocalization.Away a T] :
    IsLocalization.Away (algebraMap R S a) T := by
  have e := IsScalarTower.algebraMap_apply R S T
  have hi : Function.Injective (algebraMap S T) := by
    apply h.algHom_injective (IsScalarTower.toAlgHom R S T)
    intro r hr
    rw [← map_zero (algebraMap R T)] at hr
    simpa only [mul_zero] using IsLocalization.Away.exists_of_eq a hr
  apply IsLocalization.Away.mk
  · rw [← e]
    exact IsLocalization.Away.algebraMap_isUnit _
  · intro t
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj a t
    exact ⟨n, algebraMap R S b, by rw [← e, ← e, hb]⟩
  · intro x y hxy
    exact ⟨0, by rw [hi hxy]⟩

end Localization

lemma map_ratio (h' : IsBlowupChart I a T) (f : S →ₐ[R] T) (b : I) :
    f (h.ratio b) = h'.ratio b := by
  symm
  rw [h'.ratio_eq_iff, ← f.commutes a, ← map_mul, h.mul_ratio, f.commutes]

end IsBlowupChart

end

/-! ## The incidence presentation of a blowup chart -/

variable {R : Type*} [CommRing R]

lemma extend_nonzerodivisor (t b x : R) (J : Ideal R)
    (ht : ∀ r, t*r ∈ J → r ∈ J)
    (hb : ∀ r, b*r ∈ (Ideal.span {t} ⊔ J : Ideal R) → r ∈ (Ideal.span {t} ⊔ J : Ideal R))
    (r : R) (hr : t*r ∈ (Ideal.span {b - t*x} ⊔ J : Ideal R)) :
    r ∈ (Ideal.span {b - t*x} ⊔ J : Ideal R) := by
  obtain ⟨c, d, hd, he⟩ := Ideal.mem_span_singleton_sup.mp hr
  have hc := hb c <| Ideal.mem_span_singleton_sup.mpr
    ⟨r + c*x, -d, neg_mem hd, by rw [add_mul, mul_comm r t, ← he]; ring⟩
  obtain ⟨c', d', hd', rfl⟩ := Ideal.mem_span_singleton_sup.mp hc
  refine Ideal.mem_span_singleton_sup.mpr ⟨c', r - c'*(b - t*x), ht _ ?_, by ring⟩
  rw [mul_sub, ← he, show _ + d - _ = d'*(b - t*x) + d from ?_]
  · exact add_mem (J.mul_mem_right _ hd') hd
  · ring

open _root_.MvPolynomial
variable {ι : Type*} (a : R) (b : ι → R)

@[expose] public def blowupEquations : Ideal (MvPolynomial ι R) :=
  Ideal.span (Set.range fun i => C (b i) - C a * X i)

lemma span_eq (s : Set ι) :
    (Ideal.span (insert a (b '' s))).map C =
      Ideal.span {C a} ⊔
        Ideal.span ((fun i => C (b i) - C a * X i) '' s) := by
  rw [Ideal.map_span, Set.image_insert_eq, Ideal.span_insert]
  apply le_antisymm
  · refine sup_le le_sup_left (Ideal.span_le.mpr ?_)
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact Ideal.mem_span_singleton_sup.mpr
      ⟨X i, _, Ideal.subset_span ⟨i, hi, rfl⟩, by ring⟩
  · refine sup_le le_sup_left (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact Ideal.mem_span_singleton_sup.mpr
      ⟨-X i, _, Ideal.subset_span ⟨_, ⟨i, hi, rfl⟩, rfl⟩, by ring⟩

lemma saturation [Finite ι] (ha : IsRegular a)
    (hb : ∀ i s, i ∉ s → ∀ r, b i * r ∈ Ideal.span (insert a (b '' s)) →
      r ∈ Ideal.span (insert a (b '' s))) :
    ∀ p, C a * p ∈ blowupEquations a b → p ∈ blowupEquations a b := by
  let e := fun i => C (b i) - C a * X i
  suffices ∀ s : Set ι, ∀ p, C a * p ∈ Ideal.span (e '' s) → p ∈ Ideal.span (e '' s) by
    simpa only [Set.image_univ, blowupEquations] using this Set.univ
  intro s
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty =>
    rw [Set.image_empty, Ideal.span_empty]
    intro p hp
    change C a * p = 0 at hp
    change p = 0
    ext m
    change p.coeff m = 0
    apply ha.left
    change a * _ = a * _
    rw [mul_zero, ← coeff_C_mul, hp]
    rfl
  | @insert i s hi _ ih =>
    rw [Set.image_insert_eq, Ideal.span_insert]
    refine extend_nonzerodivisor _ _ _ _ ih ?_
    intro p
    rw [← span_eq a b s, mem_map_C_iff, mem_map_C_iff]
    intro h m
    apply hb i s hi
    rw [← coeff_C_mul]
    exact h m

variable {T : Type*} [CommRing T]

lemma equations_lift [Algebra R T] (z : ι → T)
    (hz : ∀ i, algebraMap R T (b i) = algebraMap R T a * z i) :
    ∃ g : MvPolynomial ι R ⧸ blowupEquations a b →ₐ[R] T,
      ∀ i, g (Ideal.Quotient.mk _ (X i)) = z i := by
  have h : blowupEquations a b ≤ RingHom.ker (aeval z) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change aeval z (C (b i) - C a * X i) = 0
    rw [map_sub, map_mul, aeval_X, aeval_C, aeval_C, hz, sub_self]
  exact ⟨Ideal.Quotient.liftₐ _ (aeval z) (fun _ hp => h hp), fun i => aeval_X z i⟩

lemma mul_X (i : ι) :
    algebraMap R (MvPolynomial ι R ⧸ blowupEquations a b) a * Ideal.Quotient.mk _ (X i) =
      algebraMap R _ (b i) := by
  have h : C (b i) - C a * X i ∈ blowupEquations a b :=
    Ideal.subset_span (Set.mem_range_self i)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, sub_eq_zero] at h
  exact h.symm

public theorem isBlowupChart_equations [Finite ι] (ha : IsRegular a)
    (hb : ∀ i s, i ∉ s → ∀ r, b i * r ∈ Ideal.span (insert a (b '' s)) →
      r ∈ Ideal.span (insert a (b '' s))) :
    IsBlowupChart (Ideal.span (insert a (Set.range b))) a
      (MvPolynomial ι R ⧸ blowupEquations a b) := by
  let q := Ideal.Quotient.mkₐ R (blowupEquations a b)
  refine IsBlowupChart.of_generators ?_ ?_ b (q ∘ X) rfl ?_ (mul_X a b)
  · apply (Commute.isRegular_iff (mul_comm _)).mpr
    intro x y h
    apply sub_eq_zero.mp
    obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective R (blowupEquations a b) (x-y)
    rw [← hp]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply saturation a b ha hb
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (C a * p) = 0
    rw [map_mul]
    change q p = _ at hp
    rw [hp, mul_sub]
    exact sub_eq_zero.mpr h
  · intro r hr
    have H := isBlowupChart
      (show a ∈ Ideal.span (insert a (Set.range b)) from Ideal.subset_span (Set.mem_insert ..))
    obtain ⟨g, _⟩ := equations_lift a b
      (fun i => H.ratio ⟨b i, Ideal.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩)
      (fun i => by rw [H.mul_ratio])
    exact H.annihilated_by_pow r (by rw [← g.commutes, hr, map_zero])
  · rw [Set.range_comp, Algebra.adjoin_image, adjoin_range_X]
    apply top_unique
    intro x _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (blowupEquations a b) x
    exact ⟨p, trivial, rfl⟩

variable {a : R}

/-- A chart of a center cut out by a permutably regular sequence
represents the incidence problem. No regularity assumption on the image
of `a` in `T`. -/
public theorem IsBlowupChart.incidence [Finite ι] {I : Ideal R}
    {S : Type*} [CommRing S] [Algebra R S]
    (H : IsBlowupChart I a S) (b : ι → R) (hI : Ideal.span (insert a (Set.range b)) = I)
    (ha : IsRegular a)
    (hb : ∀ i s, i ∉ s → ∀ r, b i * r ∈ Ideal.span (insert a (b '' s)) →
      r ∈ Ideal.span (insert a (b '' s)))
    (f : R →+* T) (z : ι → T) (hz : ∀ i, f (b i) = f a * z i) :
    ∃! g : S →+* T,
      (∀ r, g (algebraMap R S r) = f r) ∧
      ∀ i (hi : b i ∈ I), g (H.ratio ⟨b i, hi⟩) = z i := by
  subst I
  let := f.toAlgebra
  obtain ⟨g, hg⟩ := equations_lift a b z hz
  have H' := isBlowupChart_equations a b ha hb
  let e := (H.algEquiv H').toAlgHom
  let g' := g.comp e
  let c (i : ι) : Ideal.span (insert a (Set.range b)) :=
    ⟨b i, Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩
  have hratio (i : ι) : g' (H.ratio (c i)) = z i := by
    have : H'.ratio (c i) = Ideal.Quotient.mk _ (X i) := by
      rw [H'.ratio_eq_iff, mul_X]
    change g (e _) = _
    rw [H.map_ratio H', this, hg]
  refine ⟨g'.toRingHom, ⟨g'.commutes, fun i _ => hratio i⟩, ?_⟩
  rintro ψ ⟨hψ, hψ'⟩
  let ψ' : S →ₐ[R] T := { ψ with commutes' := hψ }
  suffices ψ' = g' from congrArg AlgHom.toRingHom this
  apply AlgHom.ext_of_adjoin_eq_top (H.adjoin_eq_top b (H.ratio ∘ c) le_rfl
    (fun i => H.mul_ratio (c i)))
  rintro _ ⟨i, rfl⟩
  exact (hψ' i _).trans (hratio i).symm

end OAI.AlgebraicGeometry.Blowup
