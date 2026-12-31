module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Points on separated locally finite type schemes have finite support

Explicit descent along any injective algebra map containing finitely many
prescribed elements. Does not require local finite presentation.

See also `AG.AffineLimit` (more general limits, locally finitely presented
targets).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B C : CommAlgCat.{0} k}

lemma ClosedImm.of_mem_of_injective {f : X ⟶ Y} (hf : ClosedImm f)
    {φ : A ⟶ B} (hφ : Function.Injective φ) (y : Y A)
    (hx : Y.map φ y ∈ Set.range f.app) :
    y ∈ Set.range f.app := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨D, ψ, i, sq⟩ := hf.affine.exists_sq (ofPoint y)
  obtain ⟨g, -, hg⟩ := sq.exists_app x φ hx
  change D ⟶ B at g
  change ψ ≫ g = φ at hg
  have hinj : Function.Injective ψ := fun a b h => hφ (by rw [← hg]; exact congrArg g h)
  let e := AlgEquiv.ofBijective ψ.hom ⟨hinj, hf.ring sq⟩
  let u := CommAlgCat.ofHom e.symm.toAlgHom
  have hu : ψ ≫ u = 𝟙 A := by ext a; exact e.symm_apply_apply _
  refine ⟨i.app u, ?_⟩
  erw [sq.w_app]
  change Y.map (ψ ≫ u) y = y
  rw [hu, map_id]

lemma Separated.injective {f : X ⟶ Y} (hf : Separated f) {x y : X A}
    {φ : A ⟶ B} (hφ : Function.Injective φ) (h₁ : f.app x = f.app y)
    (h₂ : X.map φ x = X.map φ y) : x = y := by
  obtain ⟨z, hz⟩ := hf.diagonal.of_mem_of_injective hφ ⟨(x, y), h₁⟩
    ⟨X.map φ x, Subtype.ext (Prod.ext rfl h₂)⟩
  exact (congrArg (fun v => v.val.1) hz).symm.trans (congrArg (fun v => v.val.2) hz)

lemma Separated.map_injective (hf : Separated (toPt X))
    {φ : A ⟶ B} (hφ : Function.Injective φ) :
    Function.Injective (X.map φ) :=
  fun _ _ => hf.injective hφ rfl

private lemma aw_inj {φ : A ⟶ B} (hφ : Function.Injective φ)
    {s : A} {g : AwayAlg s ⟶ AwayAlg (φ s)}
    (hg : toAway s ≫ g = φ ≫ toAway (φ s)) :
    Function.Injective g := by
  refine (injective_iff_map_eq_zero g.hom).mpr ?_
  intro x hx
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj s x
  have E : toAway (φ s) (φ a) = 0 := by
    change (φ ≫ toAway _) a = _
    rw [← hg]
    change g.hom (algebraMap A _ a) = _
    rw [← ha, map_mul, hx, zero_mul]
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (φ s) (E.trans (map_zero _).symm)
  rw [mul_zero, ← map_pow, ← map_mul, ← map_zero (ConcreteCategory.hom φ)] at hn
  have h := congrArg (algebraMap A (AwayAlg s)) (hφ hn)
  rw [map_mul, map_pow, map_zero, ← ha] at h
  exact ((isUnit_toAway s).pow m).mul_left_eq_zero.mp
    (((isUnit_toAway s).pow n).mul_right_eq_zero.mp h)

/-- A partial descent of `x`. -/
private def Partial (φ : A ⟶ B) (x : X B) (s : A) (y : X (AwayAlg s)) : Prop :=
  ∀ ⦃C⦄ (f : AwayAlg s ⟶ C) (g : B ⟶ C), toAway s ≫ f = φ ≫ g →
    X.map f y = X.map g x

private lemma glue_partial [Zariski X] (hX : Separated (toPt X))
    {φ : A ⟶ B} (hφ : Function.Injective φ) (x : X B)
    (hx : ∀ p : PrimeSpectrum A, ∃ s ∉ p.asIdeal, ∃ y, Partial φ x s y) :
    x ∈ Set.range (X.map φ) := by
  let R := fun {C} (f : A ⟶ C) v =>
    ∃ s w, Partial φ x s w ∧ ∃ i, toAway s ≫ i = f ∧ X.map i w = v
  suffices ∃ y : X A, ∀ ⦃C⦄ (f : A ⟶ C) v, R f v → X.map f y = v by
    obtain ⟨y, hy⟩ := this
    refine ⟨y, ZariskiSep.eq_of_locEq ?_⟩
    intro p
    obtain ⟨s, hs, w, hw⟩ := hx (primeMap φ p)
    refine ⟨φ s, hs, fun D f hf => ?_⟩
    obtain ⟨i, hi⟩ := exists_liftAway s (φ ≫ f) hf
    rw [← X.map_comp, hy _ _ ⟨s, w, hw, i, hi, rfl⟩]
    exact hw i f hi
  apply Zariski.exists_point
  · rintro C D g f _ ⟨s, w, hw, i, hi, rfl⟩
    exact ⟨s, w, hw, i ≫ g, by rw [← Category.assoc, hi], X.map_comp ..⟩
  · rintro C f _ _ ⟨s, w, hw, i, hi, rfl⟩ ⟨t, v, hv, j, hj, rfl⟩
    obtain ⟨g, hg⟩ := exists_liftAway (s * t) f (by
      rw [map_mul]; exact IsUnit.mul (hi ▸ isUnit_comp_toAway s i) (hj ▸ isUnit_comp_toAway t j))
    have hh := isUnit_toAway (s * t)
    rw [map_mul] at hh
    obtain ⟨hs, ht⟩ := (Commute.all _ _).isUnit_mul_iff.mp hh
    obtain ⟨u, hu⟩ := exists_liftAway _ _ hs
    obtain ⟨l, hl⟩ := exists_liftAway _ _ ht
    rw [show i = u ≫ g by rw [← cancel_epi (toAway s), hi, ← Category.assoc, hu, hg],
      show j = l ≫ g by rw [← cancel_epi (toAway t), hj, ← Category.assoc, hl, hg],
      map_comp, map_comp]
    apply congrArg (X.map g)
    obtain ⟨k, hk⟩ := exists_liftAway (s * t) (φ ≫ toAway (φ (s * t))) (isUnit_toAway _)
    apply hX.map_injective (aw_inj hφ hk)
    rw [← X.map_comp, ← X.map_comp, hw _ (toAway (φ (s * t))), hv _ (toAway (φ (s * t)))]
    · rw [← Category.assoc, hl, hk]
    · rw [← Category.assoc, hu, hk]
  · intro p
    obtain ⟨s, hs, w, hw⟩ := hx p
    refine ⟨s, hs, fun C f hf => ?_⟩
    obtain ⟨i, hi⟩ := exists_liftAway _ _ hf
    exact ⟨_, s, w, hw, i, hi, rfl⟩

private lemma patch {x : X B} (t : B) (z : X C) [Algebra.FiniteType k C]
    (f : C ⟶ AwayAlg t) (hz : X.map f z = X.map (toAway t) x) :
    ∃ S : Set B, S.Finite ∧
      ∀ {A} (φ : A ⟶ B), Function.Injective φ → S ⊆ Set.range φ →
        ∀ s, φ s = t → ∃ y, Partial φ x s y := by
  obtain ⟨F, hF⟩ := Algebra.FiniteType.out (R := k) (A := C)
  choose n a ha using fun c : C => IsLocalization.Away.surj t (f c)
  refine ⟨a '' F, F.finite_toSet.image _, ?_⟩
  rintro A φ hφ hs s rfl
  obtain ⟨g, hg⟩ := exists_liftAway s (φ ≫ toAway (φ s)) (isUnit_toAway _)
  have H : ⊤ ≤ g.hom.range.comap f.hom := by
    rw [← hF, Algebra.adjoin_le_iff]
    intro c hc
    obtain ⟨b, hb⟩ := hs (Set.mem_image_of_mem a hc)
    obtain ⟨w, hw⟩ := (show _ ∣ toAway s b from ((isUnit_toAway s).pow (n c)).dvd)
    refine ⟨w, ?_⟩
    have e (r : A) : g.hom (toAway s r) = toAway (φ s) (φ r) := by
      change (toAway s ≫ g) r = _
      rw [hg]; rfl
    change g.hom w = f c
    apply ((isUnit_toAway (φ s)).pow (n c)).mul_left_cancel
    rw [← e, ← map_pow, ← map_mul, ← hw, e, hb, map_pow, e, mul_comm]
    exact (ha c).symm
  let e := AlgEquiv.ofInjective g.hom (aw_inj hφ hg)
  let i : C ⟶ AwayAlg s := CommAlgCat.ofHom (e.symm.toAlgHom.comp
    (f.hom.codRestrict g.hom.range (fun _ => H trivial)))
  have hi : i ≫ g = f := by
    ext c
    exact congrArg Subtype.val (e.apply_symm_apply ⟨f c, H (x := c) trivial⟩)
  refine ⟨X.map i z, fun D h j hj => ?_⟩
  obtain ⟨k, hk⟩ := exists_liftAway (φ s) j (show IsUnit ((φ ≫ j) s) by
    rw [← hj]; exact isUnit_comp_toAway _ _)
  have he : h = g ≫ k := by
    rw [← cancel_epi (toAway s), hj, ← Category.assoc, hg, Category.assoc, hk]
  rw [he, ← map_comp, ← Category.assoc, hi, X.map_comp, hz, ← map_comp, hk]

lemma LocallyFiniteType.small_support (hl : LocallyFiniteType (toPt X))
    (hs : Separated (toPt X)) (x : X B) :
    ∃ S : Set B, S.Finite ∧
      ∀ {A} (φ : A ⟶ B), Function.Injective φ → S ⊆ Set.range φ →
        ∃ y, X.map φ y = x := by
  classical
  have sq : IsPullback (𝟙 X) (toPt X ≫ (ptIso k).hom) (toPt X) (ptIso k).inv :=
    .of_horiz_isIso ⟨rfl⟩
  have : IsScheme X := hl.representable sq
  have H (p : PrimeSpectrum B) :
      ∃ t ∉ p.asIdeal, ∃ S : Set B, S.Finite ∧
      ∀ {A} (φ : A ⟶ B), Function.Injective φ → S ⊆ Set.range φ →
        ∀ s, φ s = t → ∃ y, Partial φ x s y := by
    obtain ⟨t, ht, C, z, hz, f, hf⟩ := Near.exists_away (zar_factors_chart x p)
    have : Algebra.FiniteType k C :=
      RingHom.finiteType_algebraMap.mp (hl.charts sq z hz)
    exact ⟨t, ht, patch t z f hf⟩
  choose t ht S hS desc using H
  have Htop : Ideal.span (Set.range t) = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    exact ht ⟨m, hm.isPrime⟩ ((Ideal.span_le.mp hle) (Set.mem_range_self _))
  obtain ⟨r, hr⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show 1 ∈ Ideal.span (Set.range t) from Htop.symm ▸ trivial)
  refine ⟨⋃ p ∈ r.support, insert (t p) (insert (r p) (S p)), ?_, ?_⟩
  · exact r.support.finite_toSet.biUnion fun p _ => ((hS p).insert _).insert _
  intro A φ hφ hrange
  simp only [Set.iUnion_subset_iff, Set.insert_subset_iff] at hrange
  choose! s hts using fun p hp => (hrange p hp).1
  choose! a hra using fun p hp => (hrange p hp).2.1
  have hsum : ∑ p ∈ r.support, a p * s p = 1 := by
    apply hφ
    rw [map_sum, map_one, ← hr]
    exact Finset.sum_congr rfl fun p hp => by rw [map_mul, hra p hp, hts p hp]; rfl
  refine glue_partial hs hφ x fun q => ?_
  obtain ⟨p, hp, hq⟩ : ∃ p ∈ r.support, s p ∉ q.asIdeal := by
    by_contra! h
    apply q.isPrime.one_notMem
    rw [← hsum]
    exact q.asIdeal.sum_mem fun p hp => Ideal.mul_mem_left _ _ (h p hp)
  exact ⟨s p, hq, desc p φ hφ (hrange p hp).2.2 _ (hts p hp)⟩

end OAI.NumberTheory.Langlands.AG
