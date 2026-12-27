module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FormalBase
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.FormalImpl
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# A point test for surjectivity on tangent

Let u : M → N be a hom of smooth commutative group schemes over a DVR. A
sufficient condition for surjective tangent map on the Lie lattices
is surjectivity up to constant translates on sections over **every DVR enlargement with
unchanged uniformizer**. In fact just one enlargement suffices:
the localization D at the generic point of a special fibre component
of N.

For the tautological element y of N(D), lifting (up to translation
by a constant point) to M(D) suffices: it implies lifting every tangent
D-vector at y (apply a homomorphism into dual numbers), so by translation
we have surjective tangent over D. Now descend by faithful flatness.

We also apply this tautological point in the sharp log calculation at seven.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Surface

open CategoryTheory IsLocalRing Function Common

variable {R D : Type} [CommRing R] [CommRing D] {M N : GS R}

/-- A tautological local point: it lifts deformations universally. -/
private structure Focal (f : R →+* D) (y : N.pt f) : Prop where
  ext {A : Type} [CommRing A] {g : R →+* A} {i j : D →+* A} {hi : i.comp f = g}
    {hj : j.comp f = g} : N.map i hi y = N.map j hj y → i = j
  lift {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {g : R →+* A} (π : A →+* B) [IsLocalHom π] (i : D →+* B) (h : i.comp f = π.comp g)
    (z : N.pt g) : N.map π rfl z = N.map i h y →
      ∃ (j : D →+* A) (hj : j.comp f = g), N.map j hj y = z

private theorem focal_loc (c : N.space.AffChart)
    [Algebra c.S D] (f : R →+* D) (hf : (algebraMap c.S D).comp c.a = f)
    (P : Submonoid c.S) [IsLocalization P D] :
    Focal f (N.map _ hf c.pt) where
  ext h := by
    rw [N.map_map,N.map_map] at h
    exact IsLocalization.ringHom_ext P (c.map_inj h)
  lift {A B} _ _ _ _ {g} π _ i h z hz := by
    rw [N.map_map] at hz
    have : c.contains z := by
      rw [← c.contains_map_local_iff z π rfl]
      change c.contains (N.map π rfl z)
      rw [hz]
      exact c.contains_map_pt ..
    obtain ⟨l,hl,e⟩ := c.exists_lift this
    change N.map _ hl c.pt = z at e
    rw [← e,N.map_map] at hz
    have e₁ : π.comp l = i.comp (algebraMap c.S D) := c.map_inj hz
    have unit (x : P) : IsUnit (l x) := by
      rw [← isUnit_map_iff π, ← RingHom.comp_apply, e₁]
      exact (IsLocalization.map_units D x).map i
    let j : D →+* A := IsLocalization.lift unit
    have e₂ : j.comp (algebraMap c.S D) = l := IsLocalization.lift_comp unit
    have hj : j.comp f = g := by rw [← hf, ← RingHom.comp_assoc,e₂,hl]
    refine ⟨j,hj,?_⟩
    rw [N.map_map]
    exact (N.map_apply_congr _ e₂).trans e

open Neron in
private theorem exists_focal [IsDomain R] [IsDiscreteValuationRing R]
    (N : GS R) [N.IsSmooth] :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsDiscreteValuationRing D)
      (_ : Algebra R D) (_ : Module.FaithfullyFlat R D),
      (maximalIdeal R).map (algebraMap R D) = maximalIdeal D ∧
      ∃ y : N.pt (algebraMap R D), Focal _ y := by
  obtain ⟨c,hc⟩ := N.space.exists_affChart_contains (0 : N.pt (.id R))
  let := c.a.toAlgebra
  have hu : ¬ IsUnit (varpi R c.S) := by
    intro he
    have hv := he.map (c.lift hc)
    change IsUnit (((c.lift hc).comp c.a) (uniformizer R)) at hv
    rw [c.lift_a hc] at hv
    exact (irreducible_uniformizer R).not_isUnit hv
  obtain ⟨p,hp⟩ := Ideal.nonempty_minimalPrimes
    (mt Ideal.span_singleton_eq_top.mp hu)
  change IsCenter R p at hp
  have := hp.prime
  let D := Localization.AtPrime p
  have : AlgebraicGeometry.Smooth N.space.scheme.hom :=
    (inferInstance : AlgebraicGeometry.Smooth N.scheme.hom)
  have : Algebra.Smooth R c.S := c.smooth
  have : IsDomain D := domain_at R p
  have : IsDiscreteValuationRing D := hp.dvr_at
  have : IsLocalHom (algebraMap R D) := by
    apply ((local_hom_TFAE _).out 1 3).mpr
    rw [Neron.map_maximalIdeal,hp.maximal_at]
  have : Module.Flat R D := Module.Flat.trans R c.S D
  have : Module.FaithfullyFlat R D := .of_flat_of_isLocalHom
  refine ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_,_,
    focal_loc c _ (IsScalarTower.algebraMap_eq R c.S D).symm p.primeCompl⟩
  rw [Neron.map_maximalIdeal,hp.maximal_at]

private theorem focal_lie (u : M ⟶ N) [IsLocalRing D] (f : R →+* D) (y : N.pt f)
    (hy : Focal f y) (b : M.pt f) (t : N.pt (.id R))
    (hb : u.app _ b + N.map f rfl t = y) :
    Surjective (u.bc f).lie := by
  intro v
  let g := (algebraMap D (DualNumber D)).comp f
  let π := DualNum.proj D
  have : IsLocalHom π := ⟨fun _ => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr⟩
  have : IsLocalRing (DualNumber D) := by
    apply of_isUnit_or_isUnit_of_isUnit_add
    intro a b
    rw [← isUnit_map_iff π (a+b), ← isUnit_map_iff π a, ← isUnit_map_iff π b, map_add]
    exact isUnit_or_isUnit_of_isUnit_add
  let i := algebraMap D (DualNumber D)
  let vv : N.pt g := v.val
  have hr : N.map π rfl (vv + N.map i rfl y) = N.map (.id D) rfl y := by
    rw [map_add,show N.map π rfl vv = 0 from v.reduce_eq_zero,zero_add]
    exact N.map_map ..
  obtain ⟨j,hj,h⟩ := hy.lift (g := g) π (.id D) rfl _ hr
  have hπ : π.comp j = .id D :=
    hy.ext ((N.map_map j hj π rfl y).symm.trans (by rw [h]; exact hr))
  refine ⟨⟨M.map j hj b - M.map i rfl b,?_⟩,GS.Lie.ext ?_⟩
  · change M.map π rfl _ = 0
    rw [map_sub,M.map_map,M.map_map,sub_eq_zero]
    exact M.map_apply_congr _ hπ
  · change u.app g _ = vv
    rw [map_sub,u.naturality,u.naturality, eq_sub_iff_add_eq.mpr hb]
    erw [map_sub,map_sub,N.map_map,N.map_map,h]
    rw [N.map_apply_congr t (show j.comp f = i.comp f from hj)]
    · rw [add_sub_assoc,add_sub_cancel_right]
    · rfl

variable [M.IsSmooth] [N.IsSmooth]

open scoped TensorProduct in
private theorem descend
    (u : M ⟶ N) [Algebra R D] [Module.FaithfullyFlat R D]
    (h : Surjective (u.bc (algebraMap R D)).lie) : Surjective u.lie := by
  apply (Module.FaithfullyFlat.lTensor_surjective_iff_surjective R D _).mp
  let f := algebraMap R D
  let e := (M.isBaseChange_lieExtend D).equiv
  let e' := (N.isBaseChange_lieExtend D).equiv
  have square (x : D ⊗[R] M.Lie) :
      e' (u.lie.lTensor D x) = (u.bc f).lie (e x) := by
    induction x with
    | add _ _ ih jh => rw [map_add,map_add,map_add,map_add,ih,jh]
    | tmul a x =>
      unfold e e' f
      rw [LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul,
        map_smul, u.lie_extend]
  intro y
  obtain ⟨x,hx⟩ := h (e' y)
  obtain ⟨x,rfl⟩ := e.surjective x
  exact ⟨x,e'.injective ((square x).trans hx)⟩

/-- The tangent test. -/
public theorem lie_surjective
    [IsDomain R] [IsDiscreteValuationRing R] (u : M ⟶ N)
    (h : ∀ (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
      (f : R →+* D), Injective f → (maximalIdeal R).map f = maximalIdeal D →
      ∀ y : N.pt f, ∃ (b : M.pt f) (t : N.pt (.id R)), u.app _ b + N.map f rfl t = y) :
    Surjective u.lie := by
  obtain ⟨D,_,_,_,_,_,he,y,hy⟩ := exists_focal N
  obtain ⟨b,t,hb⟩ := h D _ (FaithfulSMul.algebraMap_injective R D) he y
  exact descend u (focal_lie u _ y hy b t hb)

end BSD.P5.Surface

/-!
# The unramified formal logarithm bound at odd p

The project already has the formal logarithm (by contact) at level 2.
Here p is itself a uniformizer, so level 1 is the kernel of reduction.
Apply formal log to p times the point; to extend injectivity to level 1
it suffices to eliminate p-torsion in that kernel.

We give a coordinate-free argument by translation of the tautological
section at D (see Focal), inducing a ring map σ on D that is the identity
mod p. If σ has order dividing p, σ is the identity. Thus translation
was trivial.
-/

namespace BSD.P5.Surface
open CategoryTheory IsLocalRing Function Common

variable {D : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]

private lemma sigma_rigid (p : ℕ) (hp : p.Prime) (h2 : 2 < p)
    (he : maximalIdeal D = Ideal.span {(p : D)})
    (σ : D →+* D) (h : (residue D).comp σ = residue D)
    (ho : σ ^ p = 1) : σ = 1 := by
  have hp' : Irreducible (p : D) := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr he
  have div (y : D) : (p : D) * y ∣ σ y - y := by
    by_cases hy : y = 0
    · simp [hy]
    obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hp'
    have : (p : D) ∣ σ u - u := by
      rw [← Ideal.mem_span_singleton, ← he, ← residue_eq_zero_iff, map_sub]
      exact sub_eq_zero.mpr (DFunLike.congr_fun h (u:D))
    rw [map_mul,map_pow,map_natCast, ← sub_mul, ← mul_assoc]
    exact mul_dvd_mul (by simpa using this) dvd_rfl
  ext x
  let y := σ x - x
  let z := σ y - y
  have haux (i : ℕ) :
      ∃ w, (σ ^ i) x = x + i * y + i.choose 2 * z + (p:D)^2 * y * w := by
    induction i with
    | zero => exact ⟨0,by simp⟩
    | succ i ih =>
      obtain ⟨w,hw⟩ := ih
      obtain ⟨a,ha⟩ : ∃ a, z = p * y * a := div y
      obtain ⟨b,hb⟩ := div z
      rw [pow_succ']
      refine ⟨i.choose 2 * a * b + (1+p*a)*σ w, ?_⟩
      change σ ((σ^i) x) = _
      simp only [hw, map_add, map_mul, map_pow, map_natCast]
      rw [show σ x = y + x from (sub_add_cancel _ _).symm,
        show σ y = z + y from (sub_add_cancel _ _).symm,
        sub_eq_iff_eq_add.mp hb, ha, Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      ring
  obtain ⟨w,hw⟩ := haux p
  rw [ho] at hw
  change x = _ at hw
  obtain ⟨a,ha⟩ : ∃ a, z = p * y * a := div y
  obtain ⟨k,hk⟩ := hp.dvd_choose_self (by decide) h2
  rw [ha,hk,Nat.cast_mul] at hw
  suffices y = 0 from sub_eq_zero.mp this
  by_contra hy
  apply hp'.not_isUnit
  refine isUnit_iff_exists_inv.mpr ⟨-(k*a+w),?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hp'.ne_zero hy)
  linear_combination hw

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (G : GS R) [G.IsSmooth]
  (p : Nat.Primes) (hp : 2 < p.val)
  (he : maximalIdeal R = Ideal.span {(p.val : R)})

include hp he

private lemma first (x : G.pt (.id R)) (hx : G.map (residue R) rfl x = 0)
    (ht : p.val • x = 0) : x = 0 := by
  obtain ⟨D,_,_,_,_,_,hD,y,hy⟩ := exists_focal G
  let f := algebraMap R D
  have : IsLocalHom f := ((local_hom_TFAE f).out 1 3).mpr (by rw [hD])
  have hr : G.map (residue D) rfl (y + G.map f rfl x) = G.map (residue D) rfl y := by
    erw [map_add,G.map_map, ← G.map_map_eq (hi := rfl)
      (hj := ResidueField.map_comp_residue f) (ResidueField.map_comp_residue f)]
    rw [hx,map_zero,add_zero]
  obtain ⟨σ,hσ,hs⟩ := hy.lift (residue D) (residue D) rfl _ hr
  have hrσ : (residue D).comp σ = residue D :=
    hy.ext ((G.map_map σ hσ (residue D) rfl y).symm.trans (by rw [hs]; exact hr))
  have hit (n : ℕ) : ∃ w : (σ ^ n).comp f = f,
      G.map _ w y = y + G.map f rfl (n • x) := by
    induction n with
    | zero =>
      rw [pow_zero,zero_smul,map_zero,add_zero]
      exact ⟨rfl,G.map_id y⟩
    | succ n ih =>
      obtain ⟨w,hw⟩ := ih
      rw [pow_succ']
      refine ⟨_,(G.map_map _ w σ hσ y).symm.trans ?_⟩
      erw [hw,map_add,hs,G.map_map,add_assoc,succ_nsmul',map_add]
      congr 2
      exact G.map_apply_congr _ hσ
  obtain ⟨w,hw⟩ := hit p.val
  rw [ht,map_zero,add_zero] at hw
  have sig : σ = 1 := sigma_rigid p.val p.property hp
    (by rw [← hD,he,Ideal.map_span,Set.image_singleton,map_natCast])
    σ hrσ (hy.ext (hw.trans (G.map_id y).symm))
  have hh := hs.symm.trans ((G.map_apply_congr y sig).trans (G.map_id y))
  have ff : f.FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  exact G.map_injective_ff ff rfl ((add_eq_left.mp hh).trans (map_zero _).symm)

variable [FormalBase p R]

/-- Existence of an injective normalized formal log on the kernel of reduction,
at odd p with p itself a uniformizer. -/
public theorem sharp_log :
    ∃ L : (G.map (f := .id R) (residue R) rfl).ker →+ G.Lie,
      (∀ x, G.IsFormalLog p 1 x.val (L x)) ∧ Injective L := by
  let K := (G.map (f := .id R) (residue R) rfl).ker
  have hk (x : K) : G.reducePow p 1 x.val = 0 := by
    change G.map (Ideal.Quotient.mk (Ideal.span {(_ : R)^1})) rfl x.val = 0
    rw [pow_one, ← he]
    exact x.prop
  let m : K →+ (G.reducePow p 2).ker :=
    ((nsmulAddMonoidHom (α := G.pts R) p.val).comp K.subtype).codRestrict _ fun x => by
      obtain ⟨z,hz⟩ := Neron.Impl.exists_approx (p := p) (hk x)
      exact hz.nsmul.red_zero le_rfl
  let L₂ := Neron.Impl.normLog G p le_rfl
  refine ⟨L₂.comp m,?_,(Neron.Impl.normLog_injective G p le_rfl).comp ?_⟩
  · intro x k
    cases k with
    | zero =>
      rw [pow_zero,one_smul,Neron.Impl.contact_zero (hm := le_rfl)]
      exact hk x
    | succ k =>
      let P (n : ℕ) := G.reducePow p (2*n-1) (p.val^k • (m x).val) =
        G.contact p n _ (Nat.sub_le ..) (L₂ (m x))
      rw [pow_succ,mul_smul]
      change P (1+k.succ)
      rw [show 1+k.succ=2+k by omega]
      exact Neron.Impl.normLog_spec G p le_rfl (m x) k
  · rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (first G p hp he _ x.prop (congrArg Subtype.val hx))

private theorem torsion_sharp [CharZero R] (x : G.pt (.id R))
    (hx : G.map (residue R) rfl x = 0) (n : ℤ) (hn : n ≠ 0) (ht : n • x = 0) :
    x = 0 := by
  obtain ⟨L,-,hL⟩ := sharp_log G p hp he
  have : (n : R) • L ⟨x,hx⟩ = 0 := by
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul]
    exact (congrArg L (Subtype.ext ht)).trans (map_zero _)
  have h0 := (smul_eq_zero.mp this).resolve_left (by exact_mod_cast hn)
  exact congrArg Subtype.val (hL (h0.trans (map_zero L).symm))

end BSD.P5.Surface

namespace BSD.P5.Surface
open CategoryTheory AlgebraicGeometry IsLocalRing Function Common

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

local notation "O" => LocalInt F
local notation "ι" => algebraMap (LocalInt F) F

public theorem torsCount_dvd {K : Type} [Field K] (A : AV K) (i : K →+* F)
    (p : Nat.Primes) (hp : 2 < p.val)
    (he : maximalIdeal O = Ideal.span {(p.val : O)}) :
    A.torsCount ∣ Nat.card ((A.bc i).special.pts (LocalRes F)) := by
  have : FormalBase p O := FormalBase.localInt p (by
    have h : (p.val : O) ∈ maximalIdeal O := he.symm ▸ Ideal.mem_span_singleton_self _
    rw [← map_natCast ι]
    exact LocalInt.mem_maximalIdeal_iff.mp h)
  let B := A.bc i
  let N := B.localNeron.scheme
  let e := AddEquiv.ofBijective _ B.localNeron_spec.bijective_points
  let g := A.map (f := .id K) i rfl
  let h := e.symm.toAddMonoidHom.comp g
  let r : N.pts O →+ B.special.pts (LocalRes F) := N.map (residue O) rfl
  have inj : Injective h := e.symm.injective.comp (A.map_injective_sep i.injective _)
  apply AddSubgroup.card_dvd_of_injective
    ((r.comp h).comp (Submodule.torsion ℤ _).subtype.toAddMonoidHom)
  rw [injective_iff_map_eq_zero]
  rintro ⟨x,hx⟩ h0
  obtain ⟨⟨n,hn⟩,ht⟩ := (Submodule.mem_torsion_iff _).mp hx
  refine Subtype.ext (inj ?_)
  change h x = h 0
  rw [map_zero]
  apply torsion_sharp N p hp he (h x) h0 n (nonZeroDivisors.ne_zero hn)
  change n • x = 0 at ht
  exact (map_zsmul h n x).symm.trans ((congrArg h ht).trans (map_zero h))

end BSD.P5.Surface

end OAI.NumberTheory.BirchSwinnertonDyer
