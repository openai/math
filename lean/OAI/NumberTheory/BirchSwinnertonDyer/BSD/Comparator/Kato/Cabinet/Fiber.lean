module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Discrim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia

/-!
# Integral geometric fibers and detection of covers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet

open CategoryTheory AlgebraicGeometry IsLocalRing
open Nat (Primes)
open BSDSpec.Kato (Γ)

abbrev D (q : Primes) : Subgroup Γ := (ratPlace q).decomp
abbrev I (q : Primes) : Subgroup Γ := (ratPlace q).inertia
abbrev val (q : Primes) : AbsoluteValue Ω ℝ := (ratPlace q).absClosure

variable {p q : Primes} {X Y : Site p}

def O (q : Primes) : ValuationSubring Ω where
  carrier := {x | val q x ≤ 1}
  one_mem' := (map_one (val q)).le
  mul_mem' hx hy := (map_mul (val q) _ _).trans_le (_root_.le_trans (_root_.mul_le_of_le_one_left ((val q).nonneg _) hx) hy)
  zero_mem' := (map_zero (val q)).trans_le zero_le_one
  add_mem' hx hy := ((ratPlace q).isNonarchimedean_absClosure _ _).trans (max_le hx hy)
  neg_mem' hx := ((val q).map_neg _).trans_le hx
  mem_or_inv_mem' x := (le_total (val q x) 1).imp_right fun h =>
    (map_inv₀ (val q) _).trans_le (inv_le_one_of_one_le₀ h)

lemma val_q_lt (q : Primes) : val q (q.1 : Ω) < 1 :=
  ((ratPlace q).absClosure_p).trans_lt
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt))

lemma o_nonunit (x : O q) (h : val q (x : Ω) < 1) : ¬ IsUnit x := by
  rintro ⟨u,rfl⟩
  let y : O q := ↑u⁻¹
  have : val q (((u : O q) * y : O q) : Ω) < 1 :=
    (map_mul (val q) _ _).trans_lt
      ((mul_le_of_le_one_right ((val q).nonneg _) y.property).trans_lt h)
  simp [y] at this

lemma spanMax (q : Primes) : (Ideal.span {(q.1 : ℤ)}).IsMaximal := by
  have h := Nat.prime_iff_prime_int.mp q.2
  exact ((Ideal.span_singleton_prime h.ne_zero).mpr h).isMaximal
    (by simpa using h.ne_zero)

lemma o_prime (q : Primes) :
    Ideal.comap (Int.castRingHom (O q)) (maximalIdeal (O q)) =
    Ideal.span {(q.1 : ℤ)} := by
  refine Eq.symm ((spanMax q).eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
  exact o_nonunit _ (by simpa using val_q_lt q)

lemma o_unit (h : q ≠ p) : IsUnit (p.1 : O q) := by
  rw [← notMem_maximalIdeal]
  intro hp
  have : (p.1 : ℤ) ∈ Ideal.span {(q.1 : ℤ)} := by simpa [← o_prime q] using hp
  rw [Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at this
  exact h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp this))

/-- Integral at q as a geometric generic point. -/
def B (q : Primes) (x : P X) : Prop := ∀ a, val q (x a) ≤ 1

lemma B.pmap {x : P X} (h : B q x) (f : X ⟶ Y) : B q (Cabinet.pmap f x) :=
  fun a => h (read f a)

lemma B.smul {x : P X} (h : B q x) {g : Γ} (hg : g ∈ D q) : B q (g • x) :=
  fun a => ((ratPlace q).mem_decomp_iff.mp hg _).trans_le (h a)

def B.lower {x : P X} (h : B q x) : Coord X →+* O q :=
  x.codRestrict _ h

def raise (x : Coord X →+* O q) : P X :=
  (O q).toSubring.subtype.comp x

lemma b_raise (x : Coord X →+* O q) : B q (raise x) :=
  fun a => (x a).property

lemma b_root (h : q ≠ p) (x : P (root p)) : B q x := by
  let y : Coord (root p) →+* O q := baseLift (o_unit h)
  rw [Subsingleton.elim x (raise y)]
  exact b_raise y

lemma B.fixed {x : P X} (h : B q x) {g : Γ} (hg : g ∈ I q) : g • x = x := by
  obtain ⟨hd,hi⟩ := (ratPlace q).mem_inertia_iff.mp hg
  let u := (h.smul hd).lower
  let v := h.lower
  let r := residue (O q)
  have e : r.comp u = r.comp v := by
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply,RingHom.comp_apply,← sub_eq_zero,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (o_nonunit _ (hi _ (h a)))
  obtain ⟨t,ht,H⟩ := diagonal u v r e
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have : u = v := RingHom.ext fun a => mul_right_cancel₀ ht0 (H a)
  exact congrArg raise this

lemma b_jointly (h : q ≠ p) {S : Sieve X} (hS : S ∈ J p X)
    {x : P X} (hx : B q x) :
    ∃ (Y : Site p) (f : Y ⟶ X), S f ∧ ∃ y, B q y ∧ pmap f y = x := by
  obtain ⟨Y,f,hf,y,e⟩ := (eye p (o_unit h) Ω).jointly_surjective S hS hx.lower
  exact ⟨Y,f,hf,raise y,b_raise y,congrArg raise e⟩

lemma glueB {M : Type} (h : q ≠ p) {S : Sieve X} (hS : S ∈ J p X)
    (d : ∀ {Y} (f : Y ⟶ X), S f → (x : P Y) → B q x → M)
    (hd : ∀ {Y Z W} (a : W ⟶ Y) (b : W ⟶ Z) {f : Y ⟶ X} {g : Z ⟶ X}
      (hf : S f) (hg : S g), a ≫ f = b ≫ g → ∀ w (hw : B q w),
        d f hf (pmap a w) (hw.pmap a) = d g hg (pmap b w) (hw.pmap b)) :
    ∃ t : (x : P X) → B q x → M, ∀ {Y} (f : Y ⟶ X) (hf : S f) y (hy : B q y),
      t (pmap f y) (hy.pmap f) = d f hf y hy := by
  obtain ⟨t,e⟩ := glue (eye p (o_unit h) Ω) hS
    (fun f hf x => d f hf (raise x) (b_raise x))
    (by intros; exact hd _ _ _ _ ‹_› _ (b_raise _))
  exact ⟨fun _ hx => t hx.lower, fun f hf _ hy => e f hf hy.lower⟩

/-! ### Detecting covers -/

private lemma jac : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P h => ?_
  by_cases h0 : P = ⊥
  · subst P
    refine bot_unique fun a ha => ?_
    obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (a.natAbs + 1)
    have : a ∈ Ideal.span {(p : ℤ)} :=
      Ideal.mem_sInf.mp ha ⟨bot_le, spanMax ⟨p,h⟩⟩
    rw [Ideal.mem_span_singleton, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at this
    exact Ideal.mem_bot.mpr (Int.natAbs_eq_zero.mp
      (Nat.eq_zero_of_dvd_of_lt this hp))
  · have := h.isMaximal h0
    exact Ideal.jacobson_eq_self_of_isMaximal

private lemma prime_of_max (m : Ideal ℤ) (hm : m.IsMaximal) :
    ∃ q : Primes, m = Ideal.span {(q.1 : ℤ)} := by
  have hm0 : m ≠ ⊥ := by
    rintro rfl
    have := hm.eq_of_le (spanMax ⟨2,Nat.prime_two⟩).ne_top bot_le
    exact (by decide : (2 : ℤ) ≠ 0) (Ideal.span_singleton_eq_bot.mp this.symm)
  obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal m
  have e : Ideal.span {(a.natAbs : ℤ)} = m := by rw [Int.natCast_natAbs, Ideal.span_singleton_abs]; exact ha.symm
  refine ⟨⟨a.natAbs, Nat.prime_iff_prime_int.mpr ?_⟩, e.symm⟩
  rw [← Ideal.span_singleton_prime, e]; exact hm.isPrime
  intro h
  exact hm0 (by rw [← e, h, Ideal.span_singleton_eq_bot])

lemma b_center (x : PrimeSpectrum (Coord X)) (hx : x.asIdeal.IsMaximal) :
    ∃ q, q ≠ p ∧ ∃ z : Coord X →+* O q, sp z (closedPoint (O q)) = x := by
  have := jac
  let f := toInt (Coord X)
  have : Etale f := niceCoord X
  have hc : f x ∈ closedPoints _ := f.closePoints_subset_preimage_closedPoints
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr hx)
  obtain ⟨q,hq⟩ := prime_of_max _ ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hc)
  let y := Int.castRingHom (O q)
  have e : sp y (closedPoint (O q)) = f x :=
    PrimeSpectrum.ext ((o_prime q).trans hq.symm)
  obtain ⟨z,_,hz⟩ := lift_val Ω _ ‹Etale f› y x e
  refine ⟨q, ?_, z,hz⟩
  intro h
  exact (o_nonunit (q.1 : O q) (by simpa using val_q_lt q)) (by simpa [← h] using (unit_coord X).map z)

lemma cover_of_b (S : Sieve X)
    (h : ∀ q, q ≠ p → ∀ x : P X, B q x →
      ∃ (Y : Site p) (f : Y ⟶ X), S f ∧ ∃ y, B q y ∧ pmap f y = x) :
    S ∈ J p X := by
  refine (cover_iff S).mpr fun x => ?_
  change PrimeSpectrum (Coord X) at x
  obtain ⟨m,hm,le⟩ := x.asIdeal.exists_le_maximal x.isPrime.ne_top
  let w : PrimeSpectrum (Coord X) := ⟨m,hm.isPrime⟩
  obtain ⟨q,hq,z,hz⟩ := b_center w hm
  obtain ⟨Y,f,hf,y,hy,e⟩ := h q hq _ (b_raise z)
  have he : sp hy.lower ≫ arrow f = sp z := by
    rw [arrow, sp, sp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a =>
      Subtype.ext (DFunLike.congr_fun e a)))
  exact ⟨Y,f,hf, ((x.le_iff_specializes w).mp le).mem_open (arrow_open f)
    ⟨sp hy.lower (closedPoint _), by rw [← Scheme.Hom.comp_apply, he, hz]⟩⟩

/-! ### Refining integral points with small stabilizers -/

open NumberField

lemma Nice.quot {R T : Type} [CommRing R] [CommRing T] [IsDomain T] [CharZero T]
    (h : Nice R) (f : R →+* T) (hf : Function.Surjective f) : Nice T := by
  have := (nice_iff _).mp h
  have := Algebra.FormallyUnramified.of_surjective f.toIntAlgHom hf
  have := Algebra.FiniteType.of_surjective f.toIntAlgHom hf
  have := Algebra.FinitePresentation.of_finiteType.mp this
  exact (nice_iff _).mpr Algebra.Etale.of_formallyUnramified_of_flat

open scoped TensorProduct in
private lemma fuse {T : Type} [CommRing T] [IsDomain T] [CharZero T]
    (x : Coord X →+* T)
    {R : Type} [CommRing R] (h : Nice R) (u : R →+* T)
    (d : R) (hd : IsUnit (u d)) :
    ∃ (Y : Site p) (f : Y ⟶ X) (z : Coord Y →+* T) (i : R →+* Coord Y),
      Function.Injective z ∧ z.comp (read f) = x ∧ z.comp i = u ∧ IsUnit (i d) := by
  let S := R ⊗[ℤ] Coord X
  let k : Coord X →+* S := Algebra.TensorProduct.includeRight.toRingHom
  let j : R →+* S := Algebra.TensorProduct.includeLeftRingHom
  let a := Algebra.TensorProduct.lift u.toIntAlgHom x.toIntAlgHom (fun _ _ => Commute.all ..)
  have hj r : a (j r) = u r := by change a (_ ⊗ₜ 1) = _; simp [a]
  let L := Localization.Away (j d)
  let b : L →+* T :=
    IsLocalization.Away.lift (g := a.toRingHom) (j d) (by change IsUnit (a _); rwa [hj])
  let c := b.rangeRestrict.comp (algebraMap S L)
  have hL : Nice L := (h.extend S).extend L
  let Y := object p b.range (hL.quot _ b.rangeRestrict_surjective)
    ((map_natCast (c.comp k) p.1) ▸ (unit_coord X).map (c.comp k))
  have hc r : (c r : T) = a r := IsLocalization.Away.lift_eq (j d) _ _
  refine ⟨Y, write (c.comp k), b.range.subtype, c.comp j, Subtype.val_injective, ?_,
    RingHom.ext fun r => (hc (j r)).trans (hj r), ?_⟩
  · refine RingHom.ext fun v => (hc (k v)).trans ?_
    change a (1 ⊗ₜ v) = x v
    simp [a]
  · exact (IsLocalization.Away.algebraMap_isUnit (j d)).map b.rangeRestrict

section field
variable {K : Type} [Field K] [NumberField K] [Places K] (i : K →ₐ[ℚ] Ω)

private abbrev place (q : Primes) (i : K →ₐ[ℚ] Ω) := (ratPlace q).over i
private abbrev T (q : Primes) (i : K →ₐ[ℚ] Ω) := (O q).comap i.toRingHom

private lemma separate (s : Set Primes) (hs : s.Finite) (q : Primes) :
    ∃ d ∉ (place q i).asIdeal, ∀ t ∈ s, ∀ j : K →ₐ[ℚ] Ω,
      d ∉ (place t j).asIdeal → place q i = place t j := by
  let w := place q i
  let W := {v | ∃ t ∈ s, ∃ j, v = place t (K := K) j}
  have hW : W.Finite :=
    (hs.biUnion (fun t _ => Set.finite_range (place t (K := K)))).subset (by
      rintro _ ⟨t,ht,j,rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨t,ht,j,rfl⟩)
  suffices main : ∃ d ∉ w.asIdeal, ∀ v ∈ W, d ∉ v.asIdeal → w = v by
    obtain ⟨d,h,h'⟩ := main
    exact ⟨d,h,fun t ht j => h' _ ⟨t,ht,j,rfl⟩⟩
  clear_value W
  induction W, hW using Set.Finite.induction_on with
  | empty => exact ⟨1,(Ideal.IsPrime.one_notMem inferInstance),by simp⟩
  | @insert v W _ _ ih =>
    obtain ⟨d,hd,hd'⟩ := ih
    by_cases h : w = v
    · refine ⟨d,hd,?_⟩
      rintro y (rfl | hy)
      · exact fun _ => h
      · exact hd' _ hy
    have : ¬ v.asIdeal ≤ w.asIdeal := by
      intro le
      apply h
      apply FPlace.equivPrime.injective
      have eq := (show v.asIdeal.IsMaximal from inferInstance).eq_of_le
        (Ideal.IsPrime.ne_top inferInstance) le
      exact IsDedekindDomain.HeightOneSpectrum.ext eq.symm
    change ¬ (v.asIdeal : Set (𝓞 K)) ⊆ (w.asIdeal : Set (𝓞 K)) at this
    obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp this
    refine ⟨d*a, w.asIdeal.primeCompl.mul_mem hd ha', ?_⟩
    rintro y (rfl | hy) hdy
    · exact (hdy (Ideal.mul_mem_left _ _ ha)).elim
    · exact hd' y hy fun he => hdy (Ideal.mul_mem_right _ _ he)

private lemma chart (hw : (place q i).ramificationIdx ℚ = 1)
    (x : Coord X →+* K) (hx : B q (i.toRingHom.comp x))
    (d : 𝓞 K) (hd : d ∉ (place q i).asIdeal) :
    ∃ (Y : Site p) (f : Y ⟶ X) (z : Coord Y →+* K) (k : 𝓞 K →+* Coord Y),
      Function.Injective z ∧ z.comp (read f) = x ∧ z.comp k = algebraMap (𝓞 K) K ∧
      IsUnit (k d) ∧ B q (i.toRingHom.comp z) := by
  let w := place q i
  have hu : Algebra.IsUnramifiedAt ℤ w.asIdeal :=
    Ideal.ramificationIdx_eq_one_iff.mp (w.ramificationIdx_int.trans hw)
  have : Algebra.FinitePresentation ℤ (𝓞 K) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsEtaleAt ℤ w.asIdeal := .of_isUnramifiedAt_of_flat _
  obtain ⟨a,ha,h⟩ := Algebra.exists_etale_of_isEtaleAt (R := ℤ) w.asIdeal
  let r : 𝓞 K →+* T q i := (algebraMap _ _).codRestrict _ (fun b =>
    ((ratPlace q).abs_over i _).symm.trans_le (w.abs_le_one b))
  have unit (b : 𝓞 K) (hb : b ∉ w.asIdeal) : IsUnit (r b) := by
    have e : val q (i b) = 1 := by
      rw [val, ← (ratPlace q).abs_over]
      exact (w.abs_le_one b).eq_or_lt.resolve_right ((w.abs_lt_one_iff_mem b).not.mpr hb)
    have h0 : (b : K) ≠ 0 := by intro he; simp [he] at e
    refine isUnit_iff_exists_inv.mpr ⟨⟨(b : K)⁻¹,?_⟩,Subtype.ext (mul_inv_cancel₀ h0)⟩
    change val q (i _) ≤ 1
    rw [map_inv₀, map_inv₀, e, inv_one]
  let R := Localization.Away a
  let u : R →+* T q i := IsLocalization.Away.lift _ (unit a ha)
  let k := algebraMap (𝓞 K) R
  have e (b) : u (k b) = r b := IsLocalization.Away.lift_eq ..
  obtain ⟨Y,f,z,l,hinj,hx,hu,hd⟩ := fuse
    (x.codRestrict (T q i) hx) ((nice_iff _).mpr h)
    u (k d) (by rw [e]; exact unit _ hd)
  let j := (T q i).toSubring.subtype
  refine ⟨Y,f,j.comp z,l.comp k,Subtype.val_injective.comp hinj, ?_,?_, hd,
    fun b => (z b).property⟩
  · exact congrArg (RingHom.comp j) hx
  · exact RingHom.ext fun b => congrArg j ((DFunLike.congr_fun hu (k b)).trans (e b))

omit [Places K] in
private lemma viaK {z : Coord Y →+* K} (k : 𝓞 K →+* Coord Y)
    (hinj : Function.Injective z) (hz : z.comp k = algebraMap (𝓞 K) K) (y : P Y) :
    ∃ j : K →ₐ[ℚ] Ω, j.toRingHom.comp z = y := by
  have hj : Function.Injective (y.comp k) := by
    have h : RingHom.ker (y.comp k) = ⊥ := Ideal.absNorm_eq_zero_iff.mp (by
      have := Ideal.absNorm_mem (RingHom.ker (y.comp k))
      rwa [RingHom.mem_ker, map_natCast, Nat.cast_eq_zero] at this)
    refine (injective_iff_map_eq_zero _).mpr fun a ha => Ideal.mem_bot.mp ?_
    rwa [← h]
  let j : K →+* Ω := IsFractionRing.lift hj
  refine ⟨j.toRatAlgHom, RingHom.ext fun a => ?_⟩
  obtain ⟨⟨b,c⟩,h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) (z a)
  change z a * _ = algebraMap _ _ b at h
  have e : a * k c = k b := hinj (by rw [map_mul, ← RingHom.comp_apply, hz, h, ← hz]; rfl)
  replace h := congrArg j h
  rw [map_mul, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at h
  exact mul_right_cancel₀ ((map_ne_zero_iff _ hj).mpr (nonZeroDivisors.ne_zero c.property))
    (h.trans (by simp [← e]))

end field

structure Neat (q : Primes) (H : Subgroup Γ) (s : Set Primes) (x : P X) : Prop where
  int : B q x
  trans (y : P X) : ∃ g : Γ, g • x = y
  integral (t) (ht : t ∈ insert q s) (y : P X) :
    B t y → t = q ∧ ∃ g ∈ D q, g • x = y
  stab : MulAction.stabilizer Γ x ≤ H

private lemma by_field {K : Type} [Field K] [NumberField K] [Places K]
    (i : K →ₐ[ℚ] Ω) (x : Coord X →+* K) (hx : B q (i.toRingHom.comp x))
    (H : Subgroup Γ) (hH : I q ≤ i.fieldRange.fixingSubgroup)
    (hi : i.fieldRange.fixingSubgroup ≤ H) (s : Set Primes) (hs : s.Finite) :
    ∃ (Y : Site p) (f : Y ⟶ X) (y : P Y), pmap f y = i.toRingHom.comp x ∧ Neat q H s y := by
  have hw := ((ratPlace q).inertia_le_fixingSubgroup_iff i).mp hH
  obtain ⟨d,hd,hd'⟩ := separate i _ (hs.insert q) q
  obtain ⟨Y,f,z,k,hz,hx,hk,hkd,hB⟩ := chart i hw x hx d hd
  refine ⟨Y,f,i.toRingHom.comp z, congrArg (RingHom.comp i.toRingHom) hx,hB,?_,?_,?_⟩
  · intro y
    obtain ⟨j,rfl⟩ := viaK k hz hk y
    obtain ⟨g,hg⟩ := exists_gal_postcomp i j
    exact ⟨g, RingHom.ext fun a => hg (z a)⟩
  · intro t ht y h
    obtain ⟨j,rfl⟩ := viaK k hz hk y
    have e := hd' t ht j (fun hd => by
      refine o_nonunit (h.lower (k d)) ?_ (hkd.map h.lower)
      change val t (j (z (k d))) < 1
      rw [← RingHom.comp_apply,hk,val,← FPlace.abs_over]
      exact ((place t j).abs_lt_one_iff_mem d).mpr hd)
    have e' := ((ratPlace q).below_over i).symm.trans
      ((congrArg (FPlace.below ℚ) e).trans ((ratPlace t).below_over j))
    have et : t = q := e'.symm
    subst t
    obtain ⟨g,hg,e⟩ := (ratPlace q).over_eq_iff.mp e
    exact ⟨rfl,g,hg,RingHom.ext fun a => e (z a)⟩
  · intro g hg
    change g • _ = _ at hg
    have h : g.toRingEquiv.toRingHom.comp i.toRingHom = i.toRingHom := by
      refine IsFractionRing.ringHom_ext (A := 𝓞 K) fun a => ?_
      rw [← hk]
      exact DFunLike.congr_fun hg (k a)
    apply hi
    rintro ⟨_,a,rfl⟩
    exact DFunLike.congr_fun h a

/-- Around every integral point, refine so the P fiber is transitive,
q-integral part D-transitive, s (except q) absent, and stabilizer as small
as prescribed. -/
lemma refinement {x : P X} (hx : B q x)
    (H : Subgroup Γ) (ho : IsOpen (H : Set Γ)) (hi : I q ≤ H)
    (s : Set Primes) (hs : s.Finite) :
    ∃ (Y : Site p) (f : Y ⟶ X) (y : P Y), pmap f y = x ∧ Neat q H s y := by
  let H' : OpenSubgroup Γ := ⟨H ⊓ MulAction.stabilizer Γ x, ho.inter (orbit_open x)⟩
  let K : IntermediateField ℚ Ω := IntermediateField.fixedField H'.toSubgroup
  have he : K.fixingSubgroup = H'.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, H'.isClosed⟩
  have hfin := (InfiniteGalois.isOpen_iff_finite K).mp (by rw [he]; exact H'.isOpen)
  have : NumberField K := {}
  let z : Coord X →+* K := x.codRestrict _ (fun a =>
    (IntermediateField.mem_fixedField_iff _ _).mpr fun g hg =>
      DFunLike.congr_fun (show g • x = x from hg.2) a)
  refine by_field K.val z hx H ?_ ?_ s hs
  · erw [IntermediateField.fieldRange_val,he]
    exact fun g hg => ⟨hi hg, hx.fixed hg⟩
  · erw [IntermediateField.fieldRange_val,he]
    exact inf_le_left

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet
