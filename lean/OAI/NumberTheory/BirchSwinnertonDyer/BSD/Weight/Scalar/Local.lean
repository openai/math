module
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.DVR
import Mathlib.RingTheory.Smooth.NoetherianDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Stalk

/-!
# Stalks over unions of DVRs

The local algebra for extending Kummer roots.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common
open scoped TensorProduct nonZeroDivisors

namespace BSD.Weight.Scalar

variable {R : Type} [CommRing R]

/-- The ring is approximable by discrete valuation rings. -/
@[expose] public def DVRApprox (R : Type) [CommRing R] : Prop :=
  ∀ s : Set R, s.Finite → ∃ D : Subring R, s ⊆ D ∧
    ∃ _ : IsDomain D, IsDiscreteValuationRing D

variable [IsDomain R]

variable {B : Type} [CommRing B] [Algebra R B] [Algebra.Smooth R B]

set_option backward.isDefEq.respectTransparency false

private lemma descendAffine (hR : DVRApprox R) {ι : Type} [Finite ι]
    (x : ι → B) (r : R) :
    ∃ (D : Subring R), r ∈ D ∧ ∃ (_ : IsDomain D) (_ : IsDiscreteValuationRing D)
      (C : Type) (_ : CommRing C) (_ : Algebra D C) (_ : Algebra.Smooth D C)
      (f : C →+* B), f.Flat ∧
      (∀ d : D, f (algebraMap D C d) = algebraMap R B d) ∧
      ∀ i, x i ∈ Set.range f := by
  obtain ⟨A,E,_,_,⟨s,hs⟩,_,⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ R B
  choose t ht using fun i => TensorProduct.exists_finset (e (x i))
  obtain ⟨D,hD,_,_⟩ := hR _ (((s.finite_toSet).union <|
    Set.finite_iUnion (fun i => (t i).finite_toSet.image Prod.fst)).insert r)
  have hle : A ≤ subalgebraOfSubring D := hs.ge.trans <| Algebra.adjoin_le fun _ h =>
    hD (.inr (.inl h))
  let : Algebra A D := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let j : D →ₐ[A] R := ⟨D.subtype, fun _ => rfl⟩
  let m := Algebra.TensorProduct.map j (AlgHom.id A E)
  let f := e.symm.toRingEquiv.toRingHom.comp m.toRingHom
  refine ⟨D,hD (.inl rfl),inferInstance,inferInstance,D ⊗[A] E, inferInstance,
    inferInstance,inferInstance,f,?_,?_,?_⟩
  · have h : Module.Flat D R := by
      rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
        ← Submodule.isTorsionFree_iff_torsion_eq_bot]
      infer_instance
    exact RingHom.Flat.comp
      (RingHom.Flat.tensorProductMap (f := j) (RingHom.flat_algebraMap_iff.mpr h)
        (RingHom.Flat.of_bijective Function.bijective_id))
      (RingHom.Flat.of_bijective e.symm.bijective)
  · intro d
    change e.symm (m (d ⊗ₜ (1:E))) = _
    rw [Algebra.TensorProduct.map_tmul]
    exact e.symm.commutes d
  · intro i
    suffices e (x i) ∈ m.range by
      obtain ⟨y,hy⟩ := this
      exact ⟨y,e.symm_apply_eq.mpr hy⟩
    rw [ht]
    refine sum_mem fun p hp => ?_
    let d : D := ⟨p.1,hD (.inr <| .inr (Set.mem_iUnion.mpr ⟨i,_,hp,rfl⟩))⟩
    exact ⟨d ⊗ₜ p.2, Algebra.TensorProduct.map_tmul ..⟩

/-- Every divisor of a nonzero scalar is itself a scalar up to a unit. -/
@[expose] public def Primitive (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ r : R, r ≠ 0 → ∀ x : S, x ∣ algebraMap R S r →
    ∃ s : R, Associated x (algebraMap R S s)

open Neron in
private lemma traits_of_dvr [IsDiscreteValuationRing R] (I : Ideal B) [I.IsPrime] :
    IsDomain (Localization.AtPrime I) ∧ IsGCDMonoid (Localization.AtPrime I) ∧
    Primitive R (Localization.AtPrime I) := by
  let T := Localization.AtPrime I
  have : IsRegularRing B := Regular.of_smooth R B
  have : IsRegularRing T := Regular.of_localization B T I.primeCompl
  have hd := Regular.domain' T
  have := Regular.factorial T
  let : Module.IsTorsionFree R T := tf_at I
  refine ⟨hd,(inferInstance : IsGCDMonoid T),?_⟩
  intro a ha x hx
  obtain ⟨n, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha
    (irreducible_uniformizer R)
  obtain ⟨b,hb⟩ := hx.trans (map_dvd (algebraMap R T) e.dvd)
  rw [map_pow] at hb
  obtain ⟨k,u,hk⟩ := factor_power (regular_varpi R T) (prime_varpi_at R B I) hb.symm
  exact ⟨uniformizer R ^ k, Associated.symm ⟨u, by rw [map_pow, hk, mul_comm]; rfl⟩⟩

variable {S : Type} [CommRing S] [IsLocalRing S] [Algebra R S]

private lemma descendPair (M : Submonoid B) [Algebra B S] [IsLocalization M S]
    [IsScalarTower R B S] (hR : DVRApprox R) (x y : S) (r : R) :
    ∃ D : Subring R, r ∈ D ∧
      ∃ (T : Type) (_ : CommRing T) (_ : Algebra D T),
        IsDomain T ∧ IsGCDMonoid T ∧ Primitive D T ∧
        ∃ i : T →+* S, i.Flat ∧ Function.Injective i ∧
          (∀ d : D, i (algebraMap D T d) = algebraMap R S d) ∧
          x ∈ Set.range i ∧ y ∈ Set.range i := by
  obtain ⟨⟨a,m⟩,e⟩ := IsLocalization.surj M x
  obtain ⟨⟨b,n⟩,e'⟩ := IsLocalization.surj M y
  obtain ⟨D,hr,_,_,C,_,_,_,f,hf,hc,hl⟩ := descendAffine hR ![a,m.val,b,n.val] r
  let g := (algebraMap B S).comp f
  let p := (IsLocalRing.maximalIdeal S).comap g
  let T := Localization.AtPrime p
  obtain ⟨hd,hg,ht⟩ := traits_of_dvr (R := (↥D)) p
  have hu (s : p.primeCompl) : IsUnit (g s) := IsLocalRing.notMem_maximalIdeal.mp s.property
  let i : T →+* S := IsLocalization.lift hu
  have eq (c : C) : i (algebraMap C T c) = g c := IsLocalization.lift_eq hu c
  let : Algebra C S := g.toAlgebra
  let : Algebra T S := i.toAlgebra
  have : IsScalarTower C T S := .of_algebraMap_eq (fun c => (eq c).symm)
  have flat : Module.Flat T S := (Module.flat_iff_of_isLocalization T p.primeCompl S).mpr
    (hf.comp <| RingHom.flat_algebraMap_iff.mpr <| IsLocalization.flat S M)
  have inj := FaithfulSMul.algebraMap_injective T S
  have aux (z : S) (d : B) (s : M) (he : z * algebraMap B S s = algebraMap B S d)
      (hd : d ∈ Set.range f) (hs : s.val ∈ Set.range f) : z ∈ Set.range i := by
    obtain ⟨d,rfl⟩ := hd
    obtain ⟨c,hc⟩ := hs
    rw [← hc] at he
    have hs : IsUnit (g c) := by
      change IsUnit (algebraMap B S (f c))
      rw [hc]; exact IsLocalization.map_units S s
    have : c ∈ p.primeCompl := IsLocalRing.notMem_maximalIdeal.mpr hs
    have hu := IsLocalization.map_units T (⟨c,this⟩ : p.primeCompl)
    obtain ⟨t,ht⟩ : algebraMap C T c ∣ algebraMap C T d := hu.dvd
    refine ⟨t, hs.mul_right_inj.mp ?_⟩
    rw [mul_comm _ z, show z * g c = g d from he, ← eq, ← eq, ← map_mul, ← ht]
  refine ⟨D,hr,T,inferInstance,inferInstance,hd,hg,ht,i,flat,inj,?_,
    aux x a m e (hl 0) (hl 1),aux y b n e' (hl 2) (hl 3)⟩
  intro d
  rw [IsScalarTower.algebraMap_apply D C T, eq]
  rw [IsScalarTower.algebraMap_apply R B S, ← hc]; rfl

private lemma imagePair {T W : Type} [CommRing T] [CommRing W] (i : T →+* W)
    (hi : i.Flat) (h : IsGCDMonoid T) (x y : T) :
    ∃ z, ∀ d, i x ∣ d ∧ i y ∣ d ↔ z ∣ d := by
  obtain ⟨c,hc⟩ := (isGCDMonoid_iff_exists_lcm.mp h).2 x y
  obtain ⟨hx,hy⟩ := (hc c).mpr dvd_rfl
  refine ⟨i c, fun d => ⟨?_,fun h => ⟨(map_dvd i hx).trans h, (map_dvd i hy).trans h⟩⟩⟩
  rintro ⟨⟨a,rfl⟩,b,he⟩
  let := i.toAlgebra
  have e : x • a = y • b := he
  have hz : ∑ k : Fin 2, ![x,-y] k • ![a,b] k = 0 := by simp [Fin.sum_univ_two,e]
  obtain ⟨_,p,w,hp,hw⟩ := Module.Flat.iff_forall_isTrivialRelation.mp
    (show Module.Flat T W from hi) hz
  have eq : a = ∑ j, p 0 j • w j := hp 0
  rw [eq, Finset.mul_sum]
  refine Finset.dvd_sum fun j _ => ?_
  have eq : x * p 0 j = y * p 1 j := sub_eq_zero.mp (by
    simpa [Fin.sum_univ_two,sub_eq_add_neg] using hw j)
  have hd := (hc _).mp ⟨dvd_mul_right x (p 0 j),eq.symm ▸ dvd_mul_right y (p 1 j)⟩
  change i c ∣ i x * (i (p 0 j) * w j)
  rw [← mul_assoc, ← map_mul]
  exact dvd_mul_of_dvd_left (map_dvd i hd) _

private lemma localTraits (M : Submonoid B) [Algebra B S] [IsLocalization M S]
    [IsScalarTower R B S] (hR : DVRApprox R) :
    IsDomain S ∧ IsGCDMonoid S ∧ Primitive R S := by
  have descend := descendPair (S := S) M hR
  have : NoZeroDivisors S := by
    refine ⟨fun {x y} e => ?_⟩
    obtain ⟨_,_,T,_,_,_,_,_,i,_,hi,_,⟨x,rfl⟩,y,rfl⟩ := descend x y 0
    have h : x * y = 0 := hi (by rw [map_mul, e,map_zero])
    rcases mul_eq_zero.mp h with rfl | rfl <;> simp
  have := NoZeroDivisors.to_isDomain S
  refine ⟨this,isGCDMonoid_iff_exists_lcm.mpr ⟨inferInstance, fun x y => ?_⟩,?_⟩
  · obtain ⟨_,_,T,_,_,_,hg,_,i,hi,_,_,⟨x,rfl⟩,y,rfl⟩ := descend x y 0
    exact imagePair i hi hg x y
  rintro r hr x ⟨y,e⟩
  obtain ⟨D,hD,T,_,_,_,_,h,i,_,hi,he,⟨x,rfl⟩,y,rfl⟩ := descend x y r
  obtain ⟨d,hd⟩ := h ⟨r,hD⟩ (fun k => hr (congrArg D.subtype k)) x
    ⟨y,hi (by rw [map_mul,he]; exact e)⟩
  exact ⟨d, he d ▸ hd.map i⟩

public lemma DVRApprox.stalk (hR : DVRApprox R) (X : Sch R)
    [AlgebraicGeometry.Smooth X.scheme.hom] (p : X.scheme.left) :
    IsDomain (X.stalk p) ∧ IsGCDMonoid (X.stalk p) ∧ Primitive R (X.stalk p) := by
  obtain ⟨c,h⟩ := X.exists_affChart p
  let := c.a.toAlgebra
  let := (c.germ h).toAlgebra
  have : IsScalarTower R c.S (X.stalk p) :=
    .of_algebraMap_eq' (c.germ_a h).symm
  have : Algebra.Smooth R c.S := c.smooth
  have : IsLocalization (c.prime h).asIdeal.primeCompl (X.stalk p) :=
    c.stalk_isLocalization h
  exact localTraits (c.prime h).asIdeal.primeCompl hR

private lemma gcd_loc {U V : Type} [CommRing U] [CommRing V] [Algebra U V]
    (M : Submonoid U) [IsLocalization M V] [IsDomain V]
    (h : IsGCDMonoid U) : IsGCDMonoid V := by
  have aux (x : V) : ∃ t : U, Associated x (algebraMap U V t) := by
    obtain ⟨⟨t,s⟩,e⟩ := IsLocalization.surj M x
    exact ⟨_, (IsLocalization.map_units V s).unit,e⟩
  refine isGCDMonoid_iff_exists_lcm.mpr ⟨inferInstance,fun x y => ?_⟩
  obtain ⟨a,ha⟩ := aux x
  obtain ⟨b,hb⟩ := aux y
  obtain ⟨c,hc⟩ := imagePair (algebraMap U V)
    (RingHom.flat_algebraMap_iff.mpr <| IsLocalization.flat V M) h a b
  exact ⟨c, fun d => (and_congr ha.dvd_iff_dvd_left hb.dvd_iff_dvd_left).trans (hc d)⟩

variable {K F : Type} [Field K] [Field F] [Algebra R K] [IsFractionRing R K]

omit [IsLocalRing S] in
/-- Insert the ring obtained by inverting scalars between local ring and
function field; each unit there is a local unit up to constant. -/
public lemma Primitive.square (hp : Primitive R S) (hg : IsGCDMonoid S)
    (i : K →+* F) (j : S →+* F) (hj : Function.Injective j)
    (e : j.comp (algebraMap R S) = i.comp (algebraMap R K)) :
    ∃ (T : Type) (_ : CommRing T), IsDomain T ∧ IsGCDMonoid T ∧
      ∃ (a : K →+* T) (b : S →+* T) (c : T →+* F),
        b.comp (algebraMap R S) = a.comp (algebraMap R K) ∧
        c.comp a = i ∧ c.comp b = j ∧
        ∀ u : Tˣ, ∃ k : Kˣ, ∃ s : Sˣ, (u : T) * a k = b s := by
  let M := R⁰.map (algebraMap R S)
  let T := Localization M
  let b := algebraMap S T
  have h (r : R⁰) : IsUnit ((b.comp (algebraMap R S)) r) :=
    IsLocalization.map_units T (⟨_,r,r.property,rfl⟩ : M)
  let a : K →+* T := IsLocalization.lift h
  have sq := (IsLocalization.lift_comp h (S := K)).symm
  have hm (s : M) : IsUnit (j s) := by
    rcases s with ⟨_,r,hr,rfl⟩
    change IsUnit ((j.comp (algebraMap R S)) r)
    rw [e]
    exact (IsLocalization.map_units K (⟨r,hr⟩ : R⁰)).map i
  let c : T →+* F := IsLocalization.lift hm
  have cb : c.comp b = j := IsLocalization.lift_comp hm
  have hi : Function.Injective c := (IsLocalization.lift_injective_iff hm).mpr fun x y =>
    ⟨fun h => by rw [← cb]; exact congrArg c h, fun h => congrArg b (hj h)⟩
  have hd : IsDomain T := Function.Injective.isDomain c hi
  refine ⟨T,inferInstance,hd,gcd_loc M hg,a,b,c,sq,?_,cb,?_⟩
  · apply IsLocalization.ringHom_ext R⁰
    change c.comp (a.comp _) = _
    rw [← sq,← RingHom.comp_assoc,cb,e]
  intro u
  obtain ⟨⟨x,_,r,hr,rfl⟩,hu⟩ := IsLocalization.surj M u.val
  have be (r : R) : algebraMap S T (algebraMap R S r) = a (algebraMap R K r) :=
    DFunLike.congr_fun sq r
  change _ * algebraMap S T (algebraMap R S r) = algebraMap S T x at hu
  rw [be] at hu
  have Ur := IsLocalization.map_units K (⟨r,hr⟩ : R⁰)
  have Ux : IsUnit (algebraMap S T x) := hu ▸ u.isUnit.mul (Ur.map a)
  obtain ⟨_,⟨d,hd,rfl⟩,h⟩ := (IsLocalization.algebraMap_isUnit_iff M).mp Ux
  obtain ⟨t, ht⟩ := hp d (nonZeroDivisors.ne_zero hd) x h
  have Ut := (ht.map (algebraMap S T)).isUnit_iff.mp Ux
  rw [be] at Ut
  have Vt : IsUnit (algebraMap R K t) := isUnit_iff_ne_zero.mpr <| fun he =>
    Ut.ne_zero (by rw [he,map_zero])
  obtain ⟨s,hs⟩ := ht.symm
  refine ⟨Ur.unit * Vt.unit⁻¹, s, Ut.mul_left_inj.mp ?_⟩
  rw [mul_assoc, ← map_mul]
  have we : ((Ur.unit * Vt.unit⁻¹ : Kˣ) : K) * algebraMap R K t =
      algebraMap R K r := Vt.unit.inv_mul_cancel_right _
  rw [we,hu]
  rw [← hs,map_mul,be,mul_comm]

end BSD.Weight.Scalar

end OAI.NumberTheory.BirchSwinnertonDyer
