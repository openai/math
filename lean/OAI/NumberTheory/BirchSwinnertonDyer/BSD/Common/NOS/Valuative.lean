module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NOS.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points

/-!
# Valuative test on a single ring

Over a complete DVR with finite residue field, consider a separated finite-type scheme
both of whose fibers are proper. To check properness, it suffices to test on a single ring
V (the valuation ring of an algebraic closure).

Indeed, if the valuative criterion fails, we can specialize the point to an algebraic one
preserving the witness to nonproperness: at each chart either the point is outside the chart,
or one of the chart coordinates is not integral.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NOS

open IsLocalRing Function

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)]
variable (V Ω : Type) [CommRing V] [IsDomain V] [IsLocalRing V] [IsIntegrallyClosed V]
  [Field Ω] [IsAlgClosed Ω] [Algebra R V] [Algebra V Ω] [Algebra R Ω] [IsScalarTower R V Ω]
  [IsFractionRing V Ω] [IsLocalHom (algebraMap R V)] [Module.IsTorsionFree R V]

section Affine
variable (W : Type) {K : Type} [CommRing W] [IsDomain W] [ValuationRing W] [Field K]
variable [Algebra W K] [IsFractionRing W K]

open IsLocalization

lemma debt (x : K) (h : ¬ IsInteger W x) :
    ∃ t ∈ maximalIdeal W, x * algebraMap W K t = 1 := by
  have hx : x ≠ 0 := by rintro rfl; exact h ⟨0,map_zero _⟩
  obtain ⟨t,e⟩ := (ValuationRing.isInteger_or_isInteger W x).resolve_left h
  have hx' : x * algebraMap W K t = 1 := by rw [e, mul_inv_cancel₀ hx]
  refine ⟨t,?_,hx'⟩
  rintro ⟨u,rfl⟩
  exact h ⟨↑u⁻¹, by rw [← one_mul (algebraMap W K ↑u⁻¹), ← hx', mul_assoc, ← map_mul,
    Units.mul_inv, map_one, mul_one]⟩

lemma lift_alg {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C)
    (hg : Injective g) (h : ∀ x, f x ∈ g.range) :
    ∃ j : A →ₐ[R] B, ∀ x, g (j x) = f x :=
  let e := AlgEquiv.ofInjective g hg
  ⟨e.symm.toAlgHom.comp (f.codRestrict _ h), fun x ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨_,h x⟩)⟩

variable [Algebra R W] [Algebra R K] [IsScalarTower R W K]
variable {B : Type} [CommRing B] [Algebra R B] [Algebra.FiniteType R B]

lemma transfer_aux {B R V K Ω A : Type}
    [CommRing B] [CommRing R] [CommRing V] [IsLocalRing V] [CommRing A]
    [Field K] [Field Ω] [Algebra R B] [Algebra R A] [Algebra R K]
    [Algebra R V] [Algebra V Ω] [Algebra R Ω] [IsScalarTower R V Ω] [IsFractionRing V Ω]
    (f : B →ₐ[R] K) {ι : Type} (b : ι → B)
    (s : Finset B) (hs : Algebra.adjoin R (s : Set B) = ⊤) (a : A)
    (j₀ : A →ₐ[R] K) (hj₀ : Injective j₀) (haj : j₀ a ≠ 0) (v : A →ₐ[R] V) (hva : v a ≠ 0)
    (hn : ∀ i : s, ∃ n, j₀ n = j₀ a * f i)
    (ht : ∀ i, ∃ t, f (b i) * j₀ t = 1 ∧ v t ∈ maximalIdeal V) :
    ∃ g : B →ₐ[R] Ω, RingHom.ker f ≤ RingHom.ker g ∧ ∀ i, ¬ IsInteger V (g (b i)) := by
  let C := Localization.Away a
  let j : C →ₐ[R] K := Away.liftAlgHom a (isUnit_iff_ne_zero.mpr haj)
  have ej (x : A) : j (algebraMap A C x) = j₀ x :=
    (Away.liftAlgHom_apply ..).trans (Away.lift_eq ..)
  have hj : Injective j := by
    apply (injective_iff_map_algebraMap_eq (Submonoid.powers a) j.toRingHom).mpr
    refine fun x y ↦ ⟨congrArg _,fun e ↦ ?_⟩
    exact congrArg _ (hj₀ ((ej x).symm.trans (e.trans (ej y))))
  have hr : ⊤ ≤ j.range.comap f := by
    rw [← hs, Algebra.adjoin_le_iff]
    intro x hx
    let i : s := ⟨x,hx⟩
    obtain ⟨y,hy⟩ := hn i
    obtain ⟨z,ez⟩ := (Away.algebraMap_isUnit (S := C) a).exists_right_inv
    refine ⟨z * algebraMap A C y, ?_⟩
    change j _ = f x
    apply mul_left_cancel₀ haj
    rw [← ej, ← map_mul, ← mul_assoc, ez, one_mul, ej, ej]
    exact hy
  obtain ⟨l,el⟩ := lift_alg f j hj (fun x ↦ hr (Algebra.mem_top))
  let k₀ := (IsScalarTower.toAlgHom R V Ω).comp v
  have hak : IsUnit (k₀ a) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective V Ω)).mpr hva)
  let k : C →ₐ[R] Ω := Away.liftAlgHom a hak
  have ek (x : A) : k (algebraMap A C x) = k₀ x :=
    (Away.liftAlgHom_apply ..).trans (Away.lift_eq ..)
  refine ⟨k.comp l,?_,?_⟩
  · intro x hx
    have hz : l x = 0 := hj (by rw [el,map_zero]; exact hx)
    exact show k (l x) = 0 by rw [hz,map_zero]
  · rintro i ⟨z,ez : _ = k (l (b i))⟩
    obtain ⟨y,ey,hym⟩ := ht i
    have he : l (b i) * algebraMap A C y = 1 := hj (by rw [map_mul,el,ej,map_one]; exact ey)
    have hu : z * v y = 1 := by
      apply IsFractionRing.injective V Ω
      rw [map_mul, ez]
      change _ * k₀ y = _
      rw [← ek, ← map_mul, he, map_one, map_one]
    exact hym ((IsUnit.mul_iff.mp (hu.symm ▸ isUnit_one : IsUnit (z * v y))).2)

lemma transfer (hl : maximalIdeal R ≤ (maximalIdeal W).comap (algebraMap R W))
    (hinj : Injective (algebraMap R W))
    (f : B →ₐ[R] K) {ι : Type} [Finite ι] (b : ι → B) (h : ∀ i, ¬ IsInteger W (f (b i))) :
    ∃ g : B →ₐ[R] Ω, RingHom.ker f ≤ RingHom.ker g ∧ ∀ i, ¬ IsInteger V (g (b i)) := by
  choose t ht et using fun i ↦ debt W _ (h i)
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := B)
  obtain ⟨d,hd⟩ := exist_integer_multiples_of_finite (nonZeroDivisors W) (fun i : s ↦ f i)
  choose n en using hd
  simp only [Algebra.smul_def] at en
  let A := Algebra.adjoin R (insert d.val (Set.range t ∪ Set.range n))
  have : Algebra.FiniteType R A := A.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr
    ⟨_, ((Set.finite_range t).union (Set.finite_range n)).insert _, rfl⟩)
  let a : A := ⟨d,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have ha : a ≠ 0 := fun e ↦ nonZeroDivisors.coe_ne_zero d (congrArg Subtype.val e)
  let j₀ := (IsScalarTower.toAlgHom R W K).comp A.val
  have hj₀ : Injective j₀ := (IsFractionRing.injective W K).comp Subtype.val_injective
  have haj : j₀ a ≠ 0 := (map_ne_zero_iff _ hj₀).mpr ha
  obtain ⟨v,hva,hv⟩ := slice V Ω ((maximalIdeal W).comap A.val)
    (Ideal.IsPrime.ne_top <| Ideal.IsPrime.comap _) hl
    (fun _ _ e ↦ hinj (congrArg Subtype.val e)) a ha
  apply transfer_aux f b s hs a j₀ hj₀ haj v hva
  · intro i
    let y : A := ⟨n i,Algebra.subset_adjoin (.inr (.inr ⟨i,rfl⟩))⟩
    exact ⟨y,en i⟩
  · intro i
    let y : A := ⟨t i,Algebra.subset_adjoin (.inr (.inl ⟨i,rfl⟩))⟩
    exact ⟨y,et i,hv (ht i)⟩

end Affine

open AlgebraicGeometry IsLocalization
open scoped Topology

section Chart

variable {R : Type} [CommRing R] {X : Sch R}
variable (W : Type) {K : Type} [CommRing W] [Field K]
variable [Algebra W K] [IsFractionRing W K] [Algebra R W] [Algebra R K] [IsScalarTower R W K]

lemma witness (x : X.pts K) (hn : x ∉ Set.range (X.extend W K)) (c : X.AffChart)
    (hc : c.contains x) : ∃ t, ¬ IsInteger W (c.lift hc t) := by
  by_contra! h
  let := c.a.toAlgebra
  let f : c.S →ₐ[R] K := ⟨c.lift hc,fun r ↦ RingHom.congr_fun (c.lift_a hc) r⟩
  let g := IsScalarTower.toAlgHom R W K
  obtain ⟨j,hj⟩ := lift_alg f g (IsFractionRing.injective W K) h
  let pt : X.pts c.S := c.pt
  refine hn ⟨X.mapPts j pt, ?_⟩
  rw [Sch.extend,X.mapPts_mapPts,show g.comp j = f by ext; exact hj _]
  exact c.map_lift hc

lemma specializes_eval {B L : Type} [CommRing B] [Field L] [Algebra R B] [Algebra R L]
    (f : B →ₐ[R] K) (g : B →ₐ[R] L) (h : RingHom.ker f ≤ RingHom.ker g)
    (x : X.pts B) : X.support (X.mapPts f x) ⤳ X.support (X.mapPts g x) := by
  unfold Sch.support Sch.mapPts
  rw [Sch.probe_map, Sch.probe_map, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  refine Specializes.map (f := X.probe x) ?_ (X.probe x).continuous
  apply (PrimeSpectrum.le_iff_specializes ..).mp
  change (maximalIdeal K).comap f ≤ (maximalIdeal L).comap g
  rwa [maximalIdeal_eq_bot, maximalIdeal_eq_bot]

end Chart

section Generic

variable (W K : Type) [CommRing W] [IsDomain W] [ValuationRing W] [Field K]
variable [Algebra W K] [IsFractionRing W K]
variable (X : Sch R)

lemma test_injective_local [Algebra R W] [Algebra R K] [IsScalarTower R W K]
    (hl : maximalIdeal R ≤ (maximalIdeal W).comap (algebraMap R W))
    (hinj : Injective (algebraMap R W))
    [QuasiCompact X.scheme.hom] [LocallyOfFiniteType X.scheme.hom]
    (h : Surjective (X.extend V Ω)) : Surjective (X.extend W K) := by
  intro x
  by_contra hn
  obtain ⟨ι,hι,c,hc⟩ := X.exists_finite_atlas
  let I := {i // (c i).contains x}
  let sets : I → Set X.scheme.left := fun i ↦ (c i.val).opens
  let U : X.scheme.left.Opens :=
    ⟨⋂ i : I, sets i, isOpen_iInter_of_finite
      (s := sets) fun i ↦ (c i.val).opens.isOpen⟩
  have hx : X.support x ∈ U := Set.mem_iInter.mpr fun i ↦ ((c i.val).contains_iff x).mp i.property
  obtain ⟨d,hd,hdu⟩ := Sch.exists_affChart_le hx
  have hdc (i : I) : d ≤ c i.val := fun _ hy ↦ Set.mem_iInter.mp (hdu hy) i
  have hd' := (d.contains_iff x).mpr hd
  choose t ht using fun i : I ↦ witness W x hn (c i.val) i.property
  let := d.a.toAlgebra
  have : Algebra.FiniteType R d.S := d.finiteType
  let b (i : I) := Sch.AffChart.res (hdc i) (t i)
  let f : d.S →ₐ[R] K := ⟨d.lift hd',fun r ↦ RingHom.congr_fun (d.lift_a hd') r⟩
  have hb (i : I) : ¬ IsInteger W (f (b i)) := by
    have := ht i
    rw [Sch.AffChart.lift_mono (hdc i) hd'] at this
    exact this
  obtain ⟨g,hsp,hg⟩ := transfer V Ω W hl hinj f b hb
  let y := X.mapPts g d.pt
  have hxy : X.support x ⤳ X.support y :=
    (show X.mapPts f d.pt = x from d.map_lift hd') ▸ specializes_eval f g hsp d.pt
  obtain ⟨z,hz⟩ := h y
  obtain ⟨i,hi⟩ := hc.exists_contains z
  have hw := (IsScalarTower.toAlgHom R V Ω).comp_algebraMap
  have hy : (c i).contains y := hz ▸ (c i).contains_map hi _ hw
  have hx : (c i).contains x := ((c i).contains_iff x).mpr (hxy.mem_open (c i).opens.isOpen
    (((c i).contains_iff y).mp hy))
  let j : I := ⟨i,hx⟩
  have hdY : d.contains y := d.contains_map_pt _ g.comp_algebraMap
  have e : d.lift hdY = g.toRingHom := d.lift_map_pt _ g.comp_algebraMap
  have e' : (c i).lift hy (t j) = g (b j) := by
    rw [Sch.AffChart.lift_mono (hdc j) hdY,e]
    rfl
  refine hg j ⟨(c i).lift hi (t j),?_⟩
  rw [← e']
  clear e'
  revert hy
  rw [← hz]
  intro _
  exact (RingHom.congr_fun ((c i).lift_map hi _ hw) (t j)).symm

lemma test_base {R W K : Type} [CommRing R] [CommRing W] [IsDomain W] [ValuationRing W]
    [Field K] [Algebra W K] [IsFractionRing W K]
    (X : Sch R) (a : R →+* W) {S : Type} [CommRing S] (q : R →+* S)
    (hb : IsProper (X.bc q).scheme.hom)
    (b : S →+* W) (ha : b.comp q = a) :
    Surjective (X.map (f := a) (algebraMap W K) rfl) := by
  subst a
  exact (X.bc q).map_surjective_valuation (K := K) (a := b) rfl

lemma test (F : Type) [Field F] [Algebra R F] [IsFractionRing R F]
    [QuasiCompact X.scheme.hom] [LocallyOfFiniteType X.scheme.hom]
    (hg : IsProper (X.bc (algebraMap R F)).scheme.hom)
    (hs : IsProper (X.bc (residue R)).scheme.hom)
    (h : Surjective (X.extend V Ω)) (a : R →+* W) :
    Surjective (X.map (f := a) (algebraMap W K) rfl) := by
  by_cases hinj : Injective a
  · by_cases hl : (maximalIdeal W).comap a = ⊥
    · have hu (r : nonZeroDivisors R) : IsUnit (a r) := by
        by_contra hn
        have hr : r.val ∈ (maximalIdeal W).comap a := hn
        exact nonZeroDivisors.coe_ne_zero r (hl.le hr)
      exact test_base X a _ hg (IsLocalization.lift hu) (IsLocalization.lift_comp _)
    · let := a.toAlgebra
      let := ((algebraMap W K).comp a).toAlgebra
      have : IsScalarTower R W K := IsScalarTower.of_algebraMap_eq' rfl
      have hprime : ((maximalIdeal W).comap a).IsPrime := Ideal.IsPrime.comap _
      exact test_injective_local V Ω W K X
        (eq_maximalIdeal (IsPrime.to_maximal_ideal hl)).ge hinj h
  · rw [RingHom.injective_iff_ker_eq_bot] at hinj
    have := RingHom.ker_isPrime a
    have hk : maximalIdeal R ≤ RingHom.ker a := (eq_maximalIdeal (IsPrime.to_maximal_ideal hinj)).ge
    exact test_base X a _ hs (Ideal.Quotient.lift _ a hk) (by ext; rfl)

end Generic

open CategoryTheory

public lemma proper (F : Type) [Field F] [Algebra R F] [IsFractionRing R F]
    (X : Sch R) [QuasiCompact X.scheme.hom] [LocallyOfFiniteType X.scheme.hom]
    [IsSeparated X.scheme.hom]
    (hg : IsProper (X.bc (algebraMap R F)).scheme.hom)
    (hs : IsProper (X.bc (residue R)).scheme.hom)
    (h : Surjective (X.extend V Ω)) :
    IsProper X.scheme.hom := by
  suffices hu : UniversallyClosed X.scheme.hom from .mk
  rw [UniversallyClosed.eq_valuativeCriterion]
  refine ⟨fun v ↦ ?_,inferInstance⟩
  let a : R →+* v.R := spPreimage v.i₂
  have ha : spMap a = v.i₂ := spMap_spPreimage _
  have he : v.i₁ ≫ X.scheme.hom = spMap ((algebraMap v.R v.K).comp a) := by
    rw [spMap_comp,ha]
    exact v.commSq.w
  obtain ⟨x,hx⟩ := Sch.exists_probe_of_over v.i₁ he
  obtain ⟨y,rfl⟩ := test V Ω v.R v.K X F hg hs h a x
  rw [Sch.probe_map] at hx
  exact ⟨⟨⟨X.probe y,hx,(Sch.probe_over y).trans ha⟩⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NOS
