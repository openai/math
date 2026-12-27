module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Arch.AffineGrowth.AffineGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilPullback
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Connected analytification

In the integral affine case, use Noether normalization and then pass to a normal
Galois cover. Complex fibers over affine space are orbits; the projection is a
quotient map by properness. Suppose there is a clopen U of the covering space.
For a regular function b, take its 'partial norm' from U: the product on Galois
conjugates in U. It descends to a continuous function on affine space and is
integral, hence is polynomial by `AffineGrowth`. This shows U is Zariski closed:
on U, this partial norm agrees pointwise with one of finitely many products
involving b as a factor, a closed condition. But for any point outside U, we
can violate that condition by choosing b vanishing there but nowhere on the
intersection of U and that fiber.

Then for general schemes, pull a clopen back to irreducible components
of affine charts. This shows that it is clopen also in the Zariski topology;
apply the Jacobson property.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace BSD.Common.Sch

open scoped Analytic

namespace ComplexConn

variable (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

abbrev Pts := (spec (algebraMap ℂ A)).pt (.id ℂ)

variable {A B}

def restrict (u : A →ₐ[ℂ] B) : Pts B → Pts A :=
  (specMap u.toRingHom (RingHom.ext u.commutes)).app _

lemma quotient (u : A →ₐ[ℂ] B) (hi : Function.Injective u) (hf : u.toRingHom.Finite) :
    IsQuotientMap (restrict u) := by
  let v := specMap u.toRingHom (a := algebraMap ℂ A) (b := algebraMap ℂ B)
    (RingHom.ext u.commutes)
  have : IsFinite v.scheme.left :=
    (prop_specMap (@IsFinite) _).mpr ((IsFinite.SpecMap_iff _).mpr hf)
  have : Surjective v.scheme.left :=
    (prop_specMap (@Surjective) _).mpr ⟨hf.to_isIntegral.comap_surjective hi⟩
  exact (v.isProperMap_app _).isClosedMap.isQuotientMap (v.continuous_app _) (surjective_app_ac v _)

lemma separate (y : Pts B) {S : Set (Pts B)} (hs : S.Finite) (hy : y ∉ S) :
    ∃ b, y.val b = 0 ∧ ∀ z ∈ S, z.val b ≠ 0 := by
  -- make b = 1 - product, using elements in ker z with y-value 1
  have scal (z : Pts B) (c : ℂ) : z.val (algebraMap ℂ B c) = c :=
    RingHom.congr_fun z.property c
  have h (z : S) : ∃ b, y.val b = 1 ∧ z.val.val b = 0 := by
    have ne : ∃ b, y.val b ≠ z.val.val b := by
      by_contra! k
      have e : y = z.val := Subtype.ext (RingHom.ext k)
      exact hy (e ▸ z.property)
    obtain ⟨b,hb⟩ := ne
    exact ⟨(b - algebraMap ℂ B (z.val.val b)) * algebraMap ℂ B (y.val b - z.val.val b)⁻¹,
      by simp [scal, sub_ne_zero.mpr hb], by simp [scal]⟩
  choose b hb e using h
  let := hs.fintype
  refine ⟨1 - ∏ z, b z, by simp [hb], fun z hz => ?_⟩
  rw [map_sub, map_one, map_prod, Finset.prod_eq_zero (Finset.mem_univ (⟨z,hz⟩ : S)) (e ⟨z,hz⟩),
    sub_zero]
  exact one_ne_zero

open Arch.AffineGrowth

structure Good (A : Type) [CommRing A] [Algebra ℂ A] : Prop where
  regular (f : Pts A → ℂ) : Continuous f → Integral (fun x => x.val) f →
    ∃ a : A, ∀ x : Pts A, x.val a = f x
  dense {a : A} : (∀ x : Pts A, x.val a = 0) → a = 0

lemma good_affine (n : ℕ) : Good (MvPolynomial (Fin n) ℂ) := by
  let y (x : Fin n → ℂ) : Pts (MvPolynomial _ ℂ) :=
    ⟨MvPolynomial.eval x, RingHom.ext (fun _ => MvPolynomial.eval_C _)⟩
  have hc : Continuous y := continuous_spec_iff.mpr (fun p => by
    induction p using MvPolynomial.induction_on with
    | C => simpa [y] using continuous_const
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simpa [y] using! hp.mul (continuous_apply i))
  have hs : Function.Surjective y := by
    intro z
    refine ⟨fun i => z.val (MvPolynomial.X i),Subtype.ext ?_⟩
    change MvPolynomial.eval (fun i => z.val (MvPolynomial.X i)) = _
    ext a
    · exact (MvPolynomial.eval_C _).trans (RingHom.congr_fun z.property a).symm
    · exact MvPolynomial.eval_X _
  constructor
  · rintro f hf ⟨p,hp,h⟩
    obtain ⟨a,ha⟩ := polynomial (hf.comp hc) ⟨p,hp,fun x => h (y x)⟩
    refine ⟨a,?_⟩
    rintro z; obtain ⟨x,rfl⟩ := hs z; exact ha x
  · exact fun h => MvPolynomial.funext (fun x => (h (y x)).trans (map_zero _).symm)

section Invariant

variable (A) [Algebra A B] [IsScalarTower ℂ A B]

local notation "π" => restrict (IsScalarTower.toAlgHom ℂ A B)
local notation "Γ" => B ≃ₐ[A] B

def twist (y : Pts B) (g : Γ) : Pts B :=
  restrict (g.toAlgHom.restrictScalars ℂ) y

lemma twist_mul (y : Pts B) (g k : Γ) :
    twist A (twist A y g) k = twist A y (g*k) := rfl

variable [Fintype (B ≃ₐ[A] B)] [Algebra.IsInvariant A B (B ≃ₐ[A] B)]

omit [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B] in
lemma exists_norm (b : B) : ∃ a : A, algebraMap A B a = ∏ g : Γ, g b := by
  apply Algebra.IsInvariant.isInvariant (G := Γ)
  intro k
  change k _ = _
  rw [map_prod]
  exact Equiv.prod_comp (Equiv.mulLeft k) (fun g : Γ => g b)

lemma norm_eval (b : B) :
    ∃ a : A, ∀ y : Pts B, (π y).val a = ∏ g : Γ, (twist A y g).val b := by
  obtain ⟨a,e⟩ := exists_norm A b
  refine ⟨a,fun y => ?_⟩
  change y.val (algebraMap A B a) = _
  rw [e,map_prod]; rfl

lemma orbit (y z : Pts B) (h : π y = π z) :
    ∃ g, twist A y g = z := by
  by_contra hn
  obtain ⟨b,hz,hy⟩ := separate z (Set.finite_range (twist A y)) hn
  obtain ⟨a,ha⟩ := norm_eval A b
  have k := ha y
  rw [h,ha,Finset.prod_eq_zero (Finset.mem_univ 1) hz] at k
  exact (Finset.prod_ne_zero_iff.mpr (fun g _ => hy (twist A y g) ⟨g,rfl⟩)) k.symm

open Polynomial in
lemma regular_piecewise (hA : Good A) (hq : IsQuotientMap π)
    (f : Pts B → ℂ) (hc : Continuous f)
    (hi : ∀ y g, f (twist A y g) = f y)
    {I : Type} [Fintype I] (b : I → B) (h : ∀ y, ∃ i, f y = y.val (b i)) :
    ∃ c : B, ∀ y : Pts B, y.val c = f y := by
  choose s hs using hq.surjective
  let v := f ∘ s
  have e (y) : v (π y) = f y := by
    obtain ⟨g,hg⟩ := orbit A y _ (hs _).symm
    exact (congrArg f hg.symm).trans (hi _ _)
  have vc : Continuous v := hq.continuous_iff.mpr (by rw [show v ∘ π = f from funext e]; exact hc)
  have vi : Integral (fun x => x.val) v := by
    have := Algebra.IsInvariant.isIntegral A B Γ
    choose p hp he using fun i => Algebra.IsIntegral.isIntegral (R := A) (b i)
    refine ⟨∏ i, p i, monic_prod_of_monic _ _ (fun i _ => hp i), fun x => ?_⟩
    obtain ⟨y,rfl⟩ := hq.surjective x
    obtain ⟨i,k⟩ := h y
    rw [e,k,eval₂_finsetProd]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (((p i).hom_eval₂ _ y.val _).symm.trans ((congrArg _ (he i)).trans (map_zero _)))
  obtain ⟨a,ha⟩ := hA.regular v vc vi
  exact ⟨_,fun y => (ha (π y)).trans (e y)⟩

lemma clopen_closed (hA : Good A) (hq : IsQuotientMap π)
    {U : Set (Pts B)} (hu : IsClopen U) (z : Pts B) (hz : z ∉ U) :
    ∃ c, z.val c ≠ 0 ∧ ∀ y ∈ U, y.val c = 0 := by
  classical
  obtain ⟨b,hbz,hb⟩ := separate z
    ((Set.finite_range (twist A z)).inter_of_left U) (fun h => hz h.2)
  let w (y : Pts B) := if y ∈ U then y.val b else 1
  have hw : Continuous w :=
    (continuous_spec b).if (by simp [hu.frontier_eq]) continuous_const
  let f y := ∏ g : Γ, w (twist A y g)
  have hc : Continuous f := continuous_finsetProd _ (fun g _ => hw.comp
    (continuous_spec_iff.mpr (fun c => continuous_spec (g c))))
  have hi y k : f (twist A y k) = f y :=
    Equiv.prod_comp (Equiv.mulLeft k) (fun g => w (twist A y g))
  have hf : f z ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun g _ => by
    unfold w; split
    · exact hb _ ⟨⟨g,rfl⟩,by assumption⟩
    · exact one_ne_zero)
  let p (s : Finset Γ) := ∏ g ∈ s, g b
  let s y := Finset.univ.filter (fun g => twist A y g ∈ U)
  have e y : f y = y.val (p (s y)) := by
    unfold p s; rw [map_prod,Finset.prod_filter]; rfl
  obtain ⟨a,ha⟩ := regular_piecewise A hA hq f hc hi p (fun y => ⟨_,e y⟩)
  let D := Finset.univ.filter (fun s : Finset Γ => 1 ∈ s)
  refine ⟨∏ t ∈ D, (a - p t), ?_, ?_⟩
  · rw [map_prod, Finset.prod_ne_zero_iff]
    intro t ht
    have ht₁ := (Finset.mem_filter.mp ht).2
    unfold p; rw [map_sub,map_prod,Finset.prod_eq_zero ht₁ hbz,sub_zero,ha]
    exact hf
  · intro y hy
    have ht : s y ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
    rw [map_prod]; exact Finset.prod_eq_zero ht (by rw [map_sub, ha, e, sub_self])

lemma dense [IsDomain B] (hA : Good A) (hq : IsQuotientMap π)
    (b : B) (h : ∀ y : Pts B, y.val b = 0) : b = 0 := by
  obtain ⟨a,ha⟩ := exists_norm A b
  have k : a = 0 := by
    apply hA.dense
    intro x
    obtain ⟨y,rfl⟩ := hq.surjective x
    change y.val (algebraMap A B a) = _
    rw [ha,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (h y)
  rw [k,map_zero] at ha
  obtain ⟨g,-,hg⟩ := Finset.prod_eq_zero_iff.mp ha.symm
  exact g.injective (hg.trans (map_zero g).symm)

lemma connInvariant [IsDomain B] (hA : Good A) (hq : IsQuotientMap π) :
    PreconnectedSpace (Pts B) := by
  rw [preconnectedSpace_iff_clopen]
  intro U hu
  obtain he|⟨y,hy⟩ := U.eq_empty_or_nonempty
  · exact .inl he
  right; apply Set.eq_univ_of_forall
  intro z; by_contra hz
  obtain ⟨c,hc,h⟩ := clopen_closed A hA hq hu z hz
  obtain ⟨d,hd,k⟩ := clopen_closed A hA hq hu.compl y (Set.notMem_compl_iff.mpr hy)
  have he : c*d = 0 := dense A hA hq _ fun w => by
    rw [map_mul]; by_cases hw : w ∈ U
    · rw [h w hw, zero_mul]
    · rw [k w hw, mul_zero]
  rcases mul_eq_zero.mp he with rfl|rfl
  · exact hc (map_zero _)
  · exact hd (map_zero _)

end Invariant

variable {S : Type} [CommRing S] [Algebra ℂ S]

lemma conn_desc [Algebra A S] [Algebra A B] [IsScalarTower ℂ A S] [IsScalarTower ℂ A B]
    [Module.Finite A B] (u : S →ₐ[A] B) (hi : Function.Injective u)
    (hc : PreconnectedSpace (Pts B)) : PreconnectedSpace (Pts S) := by
  have hf : u.toRingHom.Finite := .of_comp_finite
    (f := algebraMap A S) (by
      rw [show u.toRingHom.comp (algebraMap A S) = algebraMap A B from RingHom.ext u.commutes]
      exact RingHom.finite_algebraMap.mpr inferInstance)
  have hq := quotient (u.restrictScalars ℂ) hi hf
  exact preconnectedSpace_iff_univ.mpr
    (hq.surjective.range_eq ▸ isPreconnected_range hq.continuous)

section

variable (A) [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [Algebra A S] [IsScalarTower ℂ A S] [Module.Finite A S]

lemma conn_galois (hA : Good A)
    (K E : Type) [Field K] [Field E] [Algebra A K] [IsFractionRing A K]
    [Algebra A E] [Algebra K E] [IsScalarTower A K E] [FiniteDimensional K E] [IsGalois K E]
    (u : S →ₐ[A] E) (hi : Function.Injective u) :
    PreconnectedSpace (Pts S) := by
  let C := integralClosure A E
  let : Algebra ℂ C := ((algebraMap A C).comp (algebraMap ℂ A)).toAlgebra
  have : IsScalarTower ℂ A C := IsScalarTower.of_algebraMap_eq' rfl
  have := IsIntegralClosure.finite A K E C
  let v : S →ₐ[A] C := u.codRestrict _ (fun x => (Algebra.IsIntegral.isIntegral (R := A) x).map u)
  refine conn_desc v (fun _ _ h => hi (congrArg Subtype.val h)) ?_
  have := FaithfulSMul.trans A K E
  have hj : Function.Injective (algebraMap A C) := fun _ _ h =>
    FaithfulSMul.algebraMap_injective A E (congrArg Subtype.val h)
  have := IsIntegralClosure.isFractionRing_of_finite_extension A K E C
  have := Algebra.isInvariant_of_isGalois' A K E C
  have := Finite.of_equiv _ (galRestrict A K E C).toEquiv
  let := Fintype.ofFinite (C ≃ₐ[A] C)
  exact connInvariant A hA (quotient _ hj (RingHom.finite_algebraMap.mpr inferInstance))

lemma conn_domain [IsDomain S] [FaithfulSMul A S] (hA : Good A) :
    PreconnectedSpace (Pts S) := by
  let K := FractionRing A
  let L := FractionRing S
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let : Algebra K L := FractionRing.liftAlgebra A L
  let E := IntermediateField.normalClosure K L (AlgebraicClosure L)
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A L E := IsScalarTower.to₁₃₄ _ K _ _
  exact conn_galois A hA K E
    ((IsScalarTower.toAlgHom A L E).comp (IsScalarTower.toAlgHom A S L))
    ((FaithfulSMul.algebraMap_injective L E).comp (FaithfulSMul.algebraMap_injective S L))

end

theorem affine_domain (S : Type) [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] :
    PreconnectedSpace (Pts S) := by
  obtain ⟨n,u,hi,hf⟩ := exists_finite_inj_algHom_of_fg ℂ S
  let P := MvPolynomial (Fin n) ℂ
  let := u.toRingHom.toAlgebra
  have : FaithfulSMul P S := (faithfulSMul_iff_algebraMap_injective ..).mpr hi
  have : Module.Finite P S := hf
  have : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq fun c => (u.commutes c).symm
  exact conn_domain P (good_affine n)

end ComplexConn

open ComplexConn

namespace Impl

variable {X : Sch ℂ} [LocallyOfFiniteType X.scheme.hom]

omit [LocallyOfFiniteType X.scheme.hom] in
lemma preconnected_probe {S : Type} [CommRing S] [IsDomain S] {a : ℂ →+* S}
    (h : a.FiniteType) (x : X.pt a) [LocallyOfFiniteType (X.probe x)] :
    _root_.IsPreconnected (X.support (f := .id ℂ) ⁻¹' Set.range (X.probe x)) := by
  let := a.toAlgebra
  have : Algebra.FiniteType ℂ S := h
  have : LocallyOfFiniteType (X.ofPt x).scheme.left :=
    (prop_probe_iff _ x).mp inferInstance
  have eq : X.support (f := .id ℂ) ⁻¹' Set.range (X.probe x) =
      Set.range ((X.ofPt x).app _) := by
    ext y
    rw [Set.mem_preimage, range_app_ac, ← probe_ofPt]
    rw [show ∀ {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C),
        ⇑(f ≫ g) = g ∘ f from fun _ _ => rfl, Set.range_comp,
      (Scheme.Hom.surjective ((spec a).probe (specId a))).range_eq, Set.image_univ]
  have : PreconnectedSpace ((spec a).pt (.id ℂ)) := affine_domain S
  rw [eq]
  exact isPreconnected_range ((X.ofPt x).continuous_app _)

lemma preconnected_closed (c : X.AffChart) (p : Ideal c.S) [p.IsPrime] :
    _root_.IsPreconnected (X.support (f := .id ℂ) ⁻¹'
      (X.probe c.pt '' PrimeSpectrum.zeroLocus p)) := by
  let u := Ideal.Quotient.mk p
  have hu : Function.Surjective u := Ideal.Quotient.mk_surjective
  have h := RingHom.FiniteType.of_surjective u hu
  have : LocallyOfFiniteType (spMap u) := HasRingHomProperty.Spec_iff.mpr h
  let x : X.pt (u.comp c.a) := X.map u rfl c.pt
  have e : X.probe x = spMap u ≫ X.probe c.pt := probe_map u rfl c.pt
  have : LocallyOfFiniteType (X.probe x) := by rw [e]; infer_instance
  have k : Set.range (X.probe x) = X.probe c.pt '' PrimeSpectrum.zeroLocus p := by
    rw [e]
    let j : PrimeSpectrum c.S → X.scheme.left := X.probe c.pt
    change Set.range (j ∘ PrimeSpectrum.comap u) = j '' PrimeSpectrum.zeroLocus p
    rw [Set.range_comp, range_comap_of_surjective _ _ hu,
      show RingHom.ker u = p from Ideal.mk_ker]
  rw [← k]
  exact preconnected_probe (h.comp c.finiteType) x

lemma interior_zariski {U : Set (X.pt (.id ℂ))} (hu : IsClopen U)
    {x} (hx : x ∈ U) : X.support x ∈ interior (X.support '' Uᶜ)ᶜ := by
  obtain ⟨c,hc⟩ := X.exists_affChart (X.support x)
  let := c.a.toAlgebra
  have : Algebra.FiniteType ℂ c.S := c.finiteType
  have := Algebra.FiniteType.isNoetherianRing ℂ c.S
  let j : PrimeSpectrum c.S → X.scheme.left := X.probe c.pt
  obtain ⟨z,hz⟩ : X.support x ∈ Set.range j := hc
  let P := {p ∈ minimalPrimes c.S | z ∉ PrimeSpectrum.zeroLocus (p : Set c.S)}
  have hP : P.Finite := (minimalPrimes.finite_of_isNoetherianRing c.S).subset fun _ h => h.1
  let V := (⋃ p ∈ P, PrimeSpectrum.zeroLocus (p : Set c.S))ᶜ
  have hv : IsOpen (j '' V) := (show IsOpenMap j from (X.probe c.pt).isOpenMap) _
    (hP.isClosed_biUnion (fun p _ => PrimeSpectrum.isClosed_zeroLocus (p : Set c.S))).isOpen_compl
  have hzv : z ∈ V := fun h => by obtain ⟨_,hp,k⟩ := Set.mem_iUnion₂.mp h; exact hp.2 k
  refine interior_maximal ?_ hv ⟨z,hzv,hz⟩
  rintro _ ⟨w,hw,rfl⟩ ⟨y,hy,e⟩
  obtain ⟨p,hp,hpw⟩ := Ideal.exists_minimalPrimes_le (J := w.asIdeal) bot_le
  have hw' : w ∈ PrimeSpectrum.zeroLocus p := hpw
  have hpz : z ∈ PrimeSpectrum.zeroLocus p := by
    by_contra hn
    exact hw (Set.mem_iUnion₂_of_mem (show p ∈ P from ⟨hp,hn⟩) hw')
  have : p.IsPrime := hp.1.1
  exact hy ((preconnected_closed c p).subset_isClopen hu ⟨x,⟨z,hpz,hz⟩,hx⟩ ⟨w,hw',e.symm⟩)

theorem connected_complex (X : Sch ℂ)
    [LocallyOfFiniteType X.scheme.hom] [ConnectedSpace X.scheme.left] :
    ConnectedSpace (X.pt (.id ℂ)) := by
  have := LocallyOfFiniteType.jacobsonSpace X.scheme.hom
  let s := X.support (f := .id ℂ)
  have lift (Z : Set X.scheme.left) (hz : IsLocallyClosed Z) (hn : Z.Nonempty) :
      ∃ x, s x ∈ Z := by
    obtain ⟨z,h,hc⟩ := nonempty_inter_closedPoints hn hz
    rw [← range_support] at hc
    obtain ⟨x,rfl⟩ := hc; exact ⟨x,h⟩
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr ?_
           toNonempty := by obtain ⟨x,-⟩ := lift _ isOpen_univ.isLocallyClosed Set.univ_nonempty; exact ⟨x⟩ }
  intro U hu
  obtain e|⟨x,hx⟩ := U.eq_empty_or_nonempty
  · exact .inl e
  right
  apply Set.eq_univ_of_forall
  intro y; by_contra hy
  let V := interior (s '' Uᶜ)ᶜ
  let W := interior (s '' Uᶜᶜ)ᶜ
  have hv : IsOpen V := isOpen_interior
  have hw : IsOpen W := isOpen_interior
  have cover : Set.univ ⊆ V ∪ W := by
    intro p _; by_contra hp
    obtain ⟨t,ht⟩ := lift _ (hv.union hw).isClosed_compl.isLocallyClosed ⟨p,hp⟩
    by_cases h : t ∈ U
    · exact ht (.inl (interior_zariski hu h))
    · exact ht (.inr (interior_zariski hu.compl h))
  obtain ⟨p,-,hp⟩ := isPreconnected_univ _ _ hv hw cover
    ⟨_,Set.mem_univ _,interior_zariski hu hx⟩ ⟨_,Set.mem_univ _,interior_zariski hu.compl hy⟩
  obtain ⟨t,hv',hw'⟩ := lift _ (hv.inter hw).isLocallyClosed ⟨p,hp⟩
  exact interior_subset hw' ⟨t,fun h => interior_subset hv' ⟨t,h,rfl⟩,rfl⟩

end Impl
end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
