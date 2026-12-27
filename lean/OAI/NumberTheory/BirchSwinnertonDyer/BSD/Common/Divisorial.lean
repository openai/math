module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SectionExtend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Intersection.RR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.CartierLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular.Regular
public import Mathlib.RingTheory.Localization.NumDen

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry Filter
open scoped Topology
set_option autoImplicit false

/-! ## Divisorial basis via pole divisors

Let X be smooth integral separated over a field. Any nonempty affine
open U is the nonvanishing locus of a global section of some line:
Take the finitely many coordinate functions for U as rational functions.
The pointwise condition that they've no poles characterizes U
(by separatedness); and by local factoriality, poles are detected by
some effective Cartier divisor.

We argue directly with denominators and ideals thereof. A denominator
ideal localizes, so an inclusion of denominator ideals at a stalk persists
nearby. Hence a "best possible" denominator persists nearby.
-/

variable {R : Type} [CommRing R]

/-- Denominator ideal relative to a map. -/
def denIdeal {F : Type} [Field F] (i : R →+* F) (x : F) : Ideal R where
  carrier := {r | i r * x ∈ i.range}
  add_mem' := by
    intro r s hr hs
    change _ * x ∈ i.range
    rw [map_add,add_mul]; exact add_mem hr hs
  zero_mem' := ⟨0,by simp⟩
  smul_mem' := by
    intro r s hs
    change i (r*s) * x ∈ i.range
    rw [map_mul,mul_assoc]
    exact mul_mem (i.mem_range_self _) hs

variable {F : Type} [Field F]

lemma den_local (M : Submonoid R) {S : Type} [CommRing S] [Algebra R S] [IsLocalization M S]
    {i : R →+* F} (j : S →+* F) (h : j.comp (algebraMap R S) = i) (x : F) :
    (denIdeal i x).map (algebraMap R S) = denIdeal j x := by
  subst i
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    rintro a ⟨b,e⟩
    exact ⟨_,e⟩
  · rintro s ⟨t,ht⟩
    obtain ⟨a,b,d,ha,hb⟩ := IsLocalization.surj₂ M S s t
    rw [← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S d),mul_comm,ha]
    exact Ideal.mem_map_of_mem _ ⟨b, by
      rw [RingHom.comp_apply,RingHom.comp_apply,← hb,← ha,map_mul,map_mul,ht,mul_right_comm]⟩

/-- Being an optimal local denominator for x. -/
def PoleDen (i : R →+* F) (x : F) (d : Fˣ) : Prop :=
  d.val ∈ i.range ∧ d.val * x ∈ i.range ∧ denIdeal i x ≤ denIdeal i (d.val⁻¹)

lemma PoleDen.clear {i : R →+* F} {x : F} {d} (h : PoleDen i x d)
    (y : F) (hy : y ∈ i.range) (e : y * x ∈ i.range) :
    y * d.val⁻¹ ∈ i.range := by
  obtain ⟨a,rfl⟩ := hy
  exact @h.2.2 a e

open IsFractionRing in
lemma PoleDen.exists (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Algebra R F] [IsFractionRing R F] (x : F) :
    ∃ d, PoleDen (algebraMap R F) x d := by
  let i := algebraMap R F
  let b : R := den R x
  let a := num R x
  have h : i b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den R x).prop
  have e : i a = i b * x :=
    (num_mul_den_eq_num_iff_eq.mpr rfl).symm.trans (mul_comm ..)
  refine ⟨Units.mk0 _ h,⟨b,rfl⟩,⟨a,e⟩,?_⟩
  rintro r ⟨s,hs⟩
  change i s = i r * x at hs
  have hb : b ∣ a*r := ⟨s,(IsFractionRing.injective R F) (by
    change i _ = i _
    rw [map_mul,map_mul,e,hs]; ring)⟩
  obtain ⟨t,rfl⟩ := (num_den_reduced R x).symm.dvd_of_dvd_mul_left hb
  exact ⟨t, by
    change i t = i (b*t) * (i b)⁻¹
    rw [map_mul,mul_comm (i b),mul_assoc,mul_inv_cancel₀ h,mul_one]⟩

namespace Sch

section

variable {K : Type} [CommRing K] {X : Sch K} [AlgebraicGeometry.IsIntegral X.scheme.left]
variable {p : X.scheme.left}

abbrev den (p : X.scheme.left) := denIdeal (X.stalkFF p).toRingHom

lemma AffChart.den_stalk (c : X.AffChart) [Nontrivial c.S] (hp : p ∈ c.opens) (x : X.ff) :
    (denIdeal c.toFF x).map (c.germ hp) = den p x := by
  let := (c.germ hp).toAlgebra
  have := c.stalk_isLocalization hp
  exact den_local (c.prime hp).asIdeal.primeCompl _ (c.stalkFF_germ hp) x

lemma eventually_den_le [IsNoetherianRing K] [LocallyOfFiniteType X.scheme.hom] {x y : X.ff}
    (h : den p x ≤ den p y) : ∀ᶠ q in 𝓝 p, den q x ≤ den q y := by
  obtain ⟨c,hc⟩ := X.exists_affChart_contains (X.localPt p)
  have hp := c.contains_localPt.mp hc
  have := c.nontrivial hp
  have : IsNoetherianRing c.S := by
    let := c.a.toAlgebra
    have : Algebra.FiniteType K c.S := c.finiteType
    exact Algebra.FiniteType.isNoetherianRing K _
  obtain ⟨s,e⟩ := (isNoetherianRing_iff_ideal_fg _).mp this (denIdeal c.toFF x)
  have eq (q : X.scheme.left) (hq : q ∈ c.opens) :
      den q x ≤ den q y ↔ ∀ a ∈ (s : Set c.S), RegularFnAt (c.toFF a * y) q := by
    rw [← c.den_stalk hq x,← e,Ideal.map_le_iff_le_comap,Submodule.span_le]
    exact forall_congr' fun a => forall_congr' fun _ => by
      rw [← c.stalkFF_germ hq]
      rfl
  have H := (eventually_all_finite (s.finite_toSet)).mpr (fun a ha =>
    (isOpen_regularFnAt _).eventually_mem ((eq p hp).mp h a ha))
  filter_upwards [H,c.opens.isOpen.eventually_mem hp] with q hq m
  exact (eq q m).mpr hq

abbrev pole (p : X.scheme.left) := PoleDen (X.stalkFF p).toRingHom

variable {x : X.ff} {d e : X.ffˣ}

lemma eventually_pole [IsNoetherianRing K] [LocallyOfFiniteType X.scheme.hom] (h : pole p x d) :
    ∀ᶠ q in 𝓝 p, pole q x d := by
  filter_upwards [(isOpen_regularFnAt d.val).eventually_mem h.1,
    (isOpen_regularFnAt (d.val*x)).eventually_mem h.2.1,eventually_den_le h.2.2]
    with q h k l
  exact ⟨h,k,l⟩

lemma pole_le (h : pole p x d) (he : RegularFnAt e.val p) (hxe : RegularFnAt (e.val*x) p) :
    eqn p d ≤ eqn p e := by
  rw [← sub_nonneg,← eqn_div,eqn_nonneg]
  simpa [div_eq_mul_inv,RegularFnAt] using h.clear _ he hxe

lemma pole_unique (h : pole p x d) (k : pole p x e) : eqn p d = eqn p e :=
  le_antisymm (pole_le h k.1 k.2.1) (pole_le k h.1 h.2.1)

lemma pole_eq_zero (h : pole p x d) : eqn p d = 0 ↔ RegularFnAt x p := by
  constructor
  · intro z
    have k : d.val⁻¹ ∈ (X.stalkFF p).range := by
      rw [← Units.val_inv_eq_inv_val]
      change RegularFnAt (d⁻¹).val p
      rw [← eqn_nonneg,eqn_inv,z,neg_zero]
    rw [← inv_mul_cancel_left₀ d.ne_zero x]
    exact show _ ∈ (X.stalkFF p).range from mul_mem k h.2.1
  · intro hx
    exact le_antisymm (pole_le (e := 1) h ⟨1,map_one _⟩ (by simpa))
      (eqn_nonneg.mpr h.1)

end

variable {K : Type} [Field K] {X : Sch K} [AlgebraicGeometry.IsIntegral X.scheme.left]
variable {p : X.scheme.left}
variable [Smooth X.scheme.hom]

lemma exists_pole_divisor (x : X.ff) :
    ∃ D : X.Cartier, 0 ≤ D ∧ ∀ p, D p = 0 ↔ RegularFnAt x p := by
  have k (p : X.scheme.left) : ∃ d, pole p x d := by
    have : IsRegularRing (X.stalk p) := Regular.stalk K X.scheme.hom p
    have := Regular.factorial (X.stalk p)
    exact PoleDen.exists _ _
  choose d hd using k
  exact ⟨Cartier.mk (fun p => eqn p (d p)) (fun p =>
      ⟨d p,(eventually_pole (hd p)).mono (fun q h => pole_unique h (hd q))⟩),
    fun p => eqn_nonneg.mpr (hd p).1,fun p => pole_eq_zero (hd p)⟩

lemma exists_pole_divisor_finite (s : Finset X.ff) :
    ∃ D : X.Cartier, 0 ≤ D ∧ ∀ p, D p = 0 ↔ ∀ x ∈ s, RegularFnAt x p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨D,hD,kD⟩ := exists_pole_divisor x
    obtain ⟨E,hE,kE⟩ := ih
    exact ⟨D+E,add_nonneg hD hE,fun p => by
      rw [Cartier.add_apply,add_eq_zero_iff_of_nonneg (hD p) (hE p),kD,kE]
      simp⟩

variable [IsSeparated X.scheme.hom]

omit [Smooth X.scheme.hom] in
lemma AffChart.mem_iff_regular (c : X.AffChart) [Nontrivial c.S]
    {ι : Type} {z : ι → c.S} (h : Generates c.a z) :
    p ∈ c.opens ↔ ∀ i, RegularFnAt (c.toFF (z i)) p := by
  constructor
  · intro hp i
    exact ⟨_,DFunLike.congr_fun (c.stalkFF_germ hp) (z i)⟩
  · intro hr
    let y : (spec c.a).pts X.ff := ⟨c.toFF,c.toFF_a⟩
    have m := X.stalkFF_injective p
    have w := (X.stalkFF p).comp_algebraMap
    obtain ⟨x,hx⟩ := (h.mem_range_map _ w m y).mpr hr
    have k := c.hom.naturality _ w x
    rw [hx,show c.hom.app _ y = X.eta from c.map_toFF] at k
    have e := (X.map_stalkFF p).trans k
    rw [← c.contains_localPt]
    rw [X.map_injective_sep m w e]
    exact c.contains_app _

lemma AffChart.exists_basicOpen (c : X.AffChart) [Nontrivial c.S] :
    ∃ (L : LineBundle X) (s : L.Section), s.basicOpen.opens = c.opens := by
  classical
  obtain ⟨n,z,hz⟩ := exists_generates c.finiteType
  obtain ⟨D,hD,k⟩ := exists_pole_divisor_finite (Finset.univ.image (fun i => c.toFF (z i)))
  refine ⟨_,D.canonical hD,?_⟩
  ext p
  change p ∈ (D.canonical hD).basicOpen.opens ↔ p ∈ c.opens
  rw [D.canonical_open,k,c.mem_iff_regular hz]
  simp

theorem divisorial_of_smooth : X.Divisorial := by
  intro p
  obtain ⟨c,hc⟩ := X.exists_affChart_contains (X.localPt p)
  have hp := c.contains_localPt.mp hc
  have := c.nontrivial hp
  obtain ⟨L,s,e⟩ := c.exists_basicOpen
  have a : IsAffine s.basicOpen.ι.scheme.left.opensRange := by
    rw [OpenSub.opensRange_ι,e]
    exact c.isAffineOpen
  exact ⟨L,s,e.symm ▸ hp,⟨isAffine_of_isAffineHom s.basicOpen.ι.scheme.left.isoOpensRange.hom⟩⟩

end Sch

/-! ## Finite-dimensionality of sections via the valuative criterion -/

variable {K : Type} [Field K] {X : Sch K}
    [AlgebraicGeometry.IsIntegral X.scheme.left] [IsProper X.scheme.hom]

namespace Sch

lemma exists_valuation_center (v : ValuationSubring X.ff)
    (hv : ∀ z : K, algebraMap K X.ff z ∈ v) :
    ∃ p, ∀ x, RegularFnAt x p → x ∈ v := by
  let i := (algebraMap K X.ff).codRestrict v hv
  have e : (algebraMap v X.ff).comp i = algebraMap K X.ff := rfl
  obtain ⟨z,hz⟩ := X.map_surjective_valuation e X.eta
  let p := X.support z
  obtain ⟨j,w,d,-⟩ := exists_map_localPt_of_eq (x := z) (p := p) rfl
  have eq := (X.map_map j w _ e _).symm.trans ((congrArg _ d).trans hz)
  have k : (algebraMap v X.ff).comp j = (X.stalkFF p).toRingHom :=
    X.localPt_inj p (hj := (X.stalkFF p).comp_algebraMap) (eq.trans (X.map_stalkFF p).symm)
  refine ⟨p,?_⟩
  rintro _ ⟨a,rfl⟩
  change (X.stalkFF p).toRingHom a ∈ v
  rw [← k]
  exact (j a).property

namespace Cartier

lemma sections_finite_proper (D : X.Cartier) : Module.Finite K D.sections := by
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun f => (principal f).isOpen_eq D)
    (fun p _ => Set.mem_iUnion.mpr <| (eqn_surjective p (D p)))
  let r (f : X.ffˣ) := f.val⁻¹
  let V := Submodule.span K (r '' (s : Set X.ffˣ))
  have : Module.Finite K V := .span_of_finite _ (s.finite_toSet.image _)
  obtain ⟨W,_,hW⟩ := Intersection.rr_finite K X.ff V
  suffices D.sections ≤ W from .of_injective (Submodule.inclusion this) (Submodule.inclusion_injective _)
  intro x hx
  apply hW
  intro v hv
  obtain ⟨p,hp⟩ := exists_valuation_center v hv
  obtain ⟨f,hf,e⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
  refine ⟨r f,Submodule.subset_span ⟨f,hf,rfl⟩,?_⟩
  have hm := (v.valuation_le_one_iff _).mpr (hp _ (hx p f e))
  calc v.valuation x
    _ = v.valuation (x * f.val) * v.valuation (r f) := by
        rw [← map_mul,mul_assoc,show f.val * r f = 1 from mul_inv_cancel₀ f.ne_zero,mul_one]
    _ ≤ v.valuation (r f) := by simpa using mul_le_mul_left hm (v.valuation (r f))

end Cartier
end Sch

lemma LineBundle.sections_finite_proper (L : LineBundle X) :
    Module.Finite K L.Section :=
  let s : L.RFrame := Classical.ofNonempty
  have := (L.div s).sections_finite_proper
  Module.Finite.of_surjective (sectionsEquiv s).symm.toLinearMap
    (sectionsEquiv s).symm.surjective

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
