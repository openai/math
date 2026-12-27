module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AwayInputImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Periods.PeriodsBasis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
public import Mathlib.RepresentationTheory.Invariants

/-!
# Locally lucid coefficients

A test for uniqueness of local lifts: no local invariants away and no φ
fixed crystalline periods here, **after any finite extension**. Stability
under sums, induction and K-isomorphism. In particular for low and induced
low samples. See `Coeff.Lucid.detected` for the detection property.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep

open Function

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable {k : Type} [Field k] (V : CRep k (GalAbs K)) [Module.Finite k V] [T2Space V]

local notation "I" => localInertia K

local notation "Vin" => Representation.invariants (V.ρ.comp (Subgroup.subtype I))

lemma unram_frob_surjective (h : Subsingleton V.invariants) :
    Surjective (V.ρ.toInvariants I (localFrob K) - 1 : Module.End k Vin) := by
  refine LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).mpr ?_)
  rintro ⟨x,hx⟩ he
  have k : x ∈ V.invariants := fun g =>
    g.local_induction (P := fun g => V.ρ g x = x) (fun τ hτ => hx ⟨τ,hτ⟩)
      (sub_eq_zero.mp (congrArg Subtype.val he))
      (fun g i a b => by rw [map_mul, Module.End.mul_apply, b, a])
      (isClosed_eq (continuous_ρ continuous_id' continuous_const) continuous_const)
  exact Subtype.ext (congrArg (fun x : V.invariants => x.val) (h.elim ⟨_,k⟩ 0))

lemma zero_of_unram (h : Subsingleton V.invariants)
    (z : V.Z1) (hz : ∀ τ ∈ I, z τ = 0) : H1.mk z = 0 := by
  have inv (g) : z g ∈ Vin := by
    rintro ⟨τ,hτ⟩
    have k := Subgroup.Normal.conj_mem' (inferInstance : (I).Normal) _ hτ g
    have := congrArg z (show τ*g = g*(g⁻¹*τ*g) by group)
    rw [z.mul, z.mul, hz _ hτ, hz _ k, map_zero, zero_add, add_zero] at this
    exact this
  obtain ⟨⟨x,hx⟩, e⟩ := V.unram_frob_surjective h ⟨_, inv (localFrob K)⟩
  refine (H1.mk_eq_zero_iff _).mpr ⟨x, Z1.ext fun g => ?_⟩
  induction g using GalAbs.local_induction
  case inertia τ hτ =>
    rw [hz _ hτ, coboundary_apply]
    exact sub_eq_zero.mpr (hx ⟨τ,hτ⟩)
  case frob => exact congrArg Subtype.val e
  case mul g i a b => rw [Z1.mul, z.mul, a, b]
  case closed => exact isClosed_eq (Z1.continuous _) z.continuous

abbrev onInertia :=
  V.restH1 (G' := I) ⟨(I).subtype, continuous_subtype_val⟩

/-- Unramified classes are zero. -/
lemma onInertia_injective (h : Subsingleton V.invariants) :
    Injective V.onInertia := by
  rw [injective_iff_map_eq_zero]
  rintro c hz
  obtain ⟨z,rfl⟩ := H1.mk_surjective c
  rw [onInertia, restH1_mk] at hz
  obtain ⟨x,hx⟩ := (H1.mk_eq_zero_iff _).mp hz
  suffices H1.mk (V.coboundary x - z) = 0 by
    rwa [map_sub, H1.mk_coboundary, zero_sub, neg_eq_zero] at this
  exact V.zero_of_unram h _ fun τ hτ =>
    sub_eq_zero.mpr (DFunLike.congr_fun hx ⟨τ,hτ⟩)

end BSD.Common.CRep

namespace BSD.P4.Coeff
open Common CRep Hodge

variable {V : Coeff} {p q : Nat.Primes}

theorem sheet_iff (hne : q ≠ p)
    (h : Subsingleton (V.atPrime q p).V.invariants) (x) :
    x ∈ V.sheet p q ↔ (V.atPrime q p).V.onInertia x = 0 := by
  rw [V.sheet_of_ne hne]
  exact (map_eq_zero_iff _ (onInertia_injective _ h)).symm

theorem sheet_self_iff (d : IsDR (base p) (V.localRep p).V)
    (h : NoCrisFixed (base p) (V.localRep p).V)
    (z : (V.localRep p).V.Z1) :
    H1.mk z ∈ V.sheet p p ↔ HasPrimitive .cris (base p) _ z := by
  rw [V.sheet_self]
  exact mem_range_bkExp_iff d h z

end BSD.P4.Coeff

namespace BSD.P4.Coeff

open _root_.CategoryTheory CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

open Hodge

variable {p ℓ : Nat.Primes}

/-- Restrict the ℓ-adic coefficient at p to a finite extension. -/
abbrev atBaseV (A : Coeff) (K : Base p) (ℓ : Nat.Primes) :=
  (A.atPrime p ℓ).V.res K.iota

/-- A test of the ith coordinate over the Gaussian field. -/
structure Detection (A : Coeff) (i : A.ι) where
  B : Coeff
  f : Matrix B.ι A.ι ℤ
  equiv : A.IsKEquivariant B f
  read (R : Type) [CommRing R] : ∃ l : (B.ι → R) →ₗ[R] R,
    ∀ x, l (f.castInt _ *ᵥ x) = x i

/-- The closure principle used here. -/
@[expose] def Detectable (P : Coeff → Prop) : Prop :=
  ∀ {A} (d : ∀ i, Detection A i), (∀ i, P (d i).B) → P A

variable {A B : Coeff}

namespace Detectable
variable {P : Coeff → Prop} (h : Detectable P)
include h

lemma separate (g : ∀ i, ∃ d : Detection A i, P d.B) : P A := by
  choose d hd using g
  exact h d hd

lemma of_ki (h' : P A) (e : A.KIso B) : P B := by
  refine h.separate fun i => ⟨⟨A,_,e.inv,?_⟩,h'⟩
  intro R _
  refine ⟨(LinearMap.proj i).comp (e.matrix.val.castInt R).toLin', fun x => ?_⟩
  change (e.matrix.val.castInt _ *ᵥ _) i = _
  rw [Matrix.mulVec_mulVec, ← Matrix.castInt_mul, MIso.val_inv, Matrix.castInt_one,
    Matrix.one_mulVec]

lemma sum (h' : P A) (k : P B) : P (A.sum B) := by
  apply h.separate
  rintro (i|i)
  · refine ⟨⟨A,_, (fst A B).isEquivariant.isKEquivariant,?_⟩,h'⟩
    intro R _; refine ⟨LinearMap.proj i, fun x => ?_⟩
    rw [fst_matrix, Matrix.castInt_fromCols, Matrix.fromCols_mulVec]; simp
  · refine ⟨⟨B,_, (snd A B).isEquivariant.isKEquivariant,?_⟩,k⟩
    intro R _; refine ⟨LinearMap.proj i, fun x => ?_⟩
    rw [snd_matrix, Matrix.castInt_fromCols, Matrix.fromCols_mulVec]; simp

lemma tensorK (h' : P A) (k : B.KTrivial) : P (A.tensor B) := by
  apply h.separate
  rintro ⟨i,j⟩
  refine ⟨⟨A,_,Column.project_equiv A k j,?_⟩,h'⟩
  intro R _; refine ⟨LinearMap.proj i, fun x => ?_⟩
  rw [Matrix.castInt_transpose, Column.inj_castInt]
  exact Column.project_mulVec ..

end Detectable

open Filter

/-- Residual action in coordinates, at all powers. -/
abbrev modAct (A : Coeff) (ℓ : Nat.Primes) (n : ℕ) (g : GalAbs ℚ_[p]) :
    Matrix A.ι A.ι (ZMod (ℓ.val ^ n)) :=
  (A.act ℓ ((ratPlace p).loc g)).map (PadicInt.toZModPow n)

lemma mod_comm {n : ℕ} {f : Matrix B.ι A.ι ℤ} {g : GalAbs ℚ_[p]}
    (h : B.act ℓ ((ratPlace p).loc g) * f.castInt _ = f.castInt _ * A.act ℓ ((ratPlace p).loc g)) :
    B.modAct ℓ n g * f.castInt _ = f.castInt _ * A.modAct ℓ n g := by
  have c : (f.castInt ℤ_[ℓ]).map (PadicInt.toZModPow n) = f.castInt _ :=
    Matrix.ext fun _ _ => map_intCast (PadicInt.toZModPow n (p:=ℓ)) _
  rw [← c, modAct, modAct, ← Matrix.map_mul, ← Matrix.map_mul, h]

lemma Detection.modFixed {i : A.ι} (d : Detection A i) {n : ℕ}
    {g : GalAbs ℚ_[p]} (hg : (ratPlace p).loc g ∈ gaussSub)
    {x} (hx : A.modAct ℓ n g *ᵥ x = x) :
    d.B.modAct ℓ n g *ᵥ d.f.castInt _ *ᵥ x = d.f.castInt _ *ᵥ x := by
  rw [Matrix.mulVec_mulVec, mod_comm (d.equiv ℓ _ hg), ← Matrix.mulVec_mulVec, hx]

structure Lucid (A : Coeff) : Prop where
  away {p ℓ : Nat.Primes} (K : Base p) (hne : ℓ ≠ p) (x : A.atBaseV K ℓ)
    (hx : ∀ g, (A.atBaseV K ℓ).ρ g x = x) : x = 0
  here {p : Nat.Primes} (K : Base p) : NoCrisFixed K (A.atBaseV K p)
  residual {p : Nat.Primes} (K : Base p) :
    ∀ᶠ ℓ in cofinite, ∀ n x, (∀ g, A.modAct ℓ n (K.iota g) *ᵥ x = x) → x = 0

namespace Lucid

lemma extends_gauss (K : Base p) :
    ∃ L, K ≤ L ∧ ∀ g, (ratPlace p).loc (L.iota g) ∈ gaussSub := by
  let f := (ratPlace p).loc.comp K.iota
  let H := gaussSub.comap f.toMonoidHom f.continuous
  obtain ⟨L,k,he⟩ := K.exists_range_res H H.isOpen
  refine ⟨L,k,fun g => ?_⟩
  rw [← K.iota_res L k]
  change K.res L k g ∈ H.toSubgroup
  rw [← he]
  exact ⟨_, rfl⟩

lemma detected : Detectable Lucid := by
  intro A dd h
  have fac {p : Nat.Primes} (K : Base p) (ℓ : Nat.Primes) (i : A.ι) :
      ∃ (B : Coeff) (L : Base p) (k : K ≤ L)
        (f : (A.atBaseV K ℓ).res (K.res L k) ⟶ B.atBaseV L ℓ)
        (l : B.atBaseV L ℓ →ₗ[ℚ_[ℓ]] ℚ_[ℓ]),
      B.Lucid ∧ ∀ x : A.ι → ℚ_[ℓ], l (f.hom x) = x i := by
    obtain ⟨L,k,hl⟩ := extends_gauss K
    obtain ⟨l,hx⟩ := (dd i).read ℚ_[ℓ]
    let B := (dd i).B
    let f := (dd i).f
    have hb : B.Lucid := h i
    have hf : A.IsKEquivariant B f := (dd i).equiv
    refine ⟨B,L,k, ⟨(f.castInt _).toLin', fun g x => ?_, ?_⟩, l, hb, hx⟩
    · change (f.castInt _ *ᵥ A.actQ ℓ ((ratPlace p).loc (K.iota (K.res L k g))) *ᵥ x) =
        B.actQ ℓ ((ratPlace p).loc (L.iota g)) *ᵥ f.castInt _ *ᵥ x
      rw [Base.iota_res, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hf.p_adic ℓ _ (hl g)]
    · exact (f.castInt ℚ_[ℓ]).toLin'.continuous_of_finiteDimensional
  constructor
  · intro p ℓ K he x hx
    funext i
    obtain ⟨B,L,k,f,l,hb,e⟩ := fac K ℓ i
    rw [← e x, hb.away L he _ (fun g => (f.comm g x).symm.trans (congrArg f.hom (hx _))),
      map_zero, Pi.zero_apply]
  · intro p K d hd
    refine D.ext (Periods.ext_coord (Pi.basisFun ℚ_[p] A.ι) (fun i => ?_))
    obtain ⟨B,L,k,f,l,hb,e⟩ := fac K p i
    let y := D.res .cris K _ L k d
    have hy : Cris.phi L _ y = y := congrArg (D.res .cris K _ L k) hd
    have hz : Cris.map L f y = 0 := hb.here L _ (by rw [Cris.phi_map, hy])
    have he : (Pi.basisFun ℚ_[p] A.ι).coord i = l.comp f.hom := by
      refine LinearMap.ext fun x => ?_
      simp [e]
    rw [he]
    exact congrArg (fun x => x.val l) hz
  · intro p K
    obtain ⟨L,k,hl⟩ := extends_gauss K
    filter_upwards [eventually_all.mpr fun i => (h i).residual L] with ℓ r n x hx
    funext i
    obtain ⟨l,e⟩ := (dd i).read (ZMod (ℓ.val ^ n))
    rw [← e x, Pi.zero_apply, ← map_zero l]
    refine congrArg l (r i n _ ?_)
    intro g
    apply (dd i).modFixed (hl g)
    rw [← K.iota_res L k, hx]

private lemma exists_restrict (K : Base p) :
    ∃ j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K,
      ∀ g, GalAbs.restrict j g = (ratPlace p).loc (K.iota g) := by
  let i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p] := (ratPlace p).prolong
  let u := (base p).prolong K
  refine ⟨(u.restrictScalars ℚ).comp i, fun g => ?_⟩
  rw [← K.restrict_prolong_base]
  change _ = GalAbs.restrict i (GalAbs.restrict u g)
  ext x
  apply ((u.restrictScalars ℚ).comp i).injective
  exact (GalAbs.restrict_apply ((u.restrictScalars ℚ).comp i) g x).trans
    ((congrArg u (GalAbs.restrict_apply i (GalAbs.restrict u g) x)).trans
      (GalAbs.restrict_apply u g (i x))).symm

theorem cof (Y : GS ℚ) [Y.IsSemiAV] : Y.cof.Lucid := by
  constructor
  · intro p ℓ K _ x hx
    obtain ⟨j,hj⟩ := exists_restrict K
    exact Y.fixed_zero_at ℓ j x fun g => by rw [hj]; exact hx g
  · intro p K
    let Z := Y.bc (algebraMap ℚ ℚ_[p])
    suffices h : NoCrisFixed K ((Z.VpRep p).res K.iota) from
      h.iso ((CRep.resFunctor K.iota).mapIso (Y.vpCofIsoAt ..)).symm
    rw [← K.restrict_prolong_base]
    exact (GS.lieComparison K _).noCrisFixed.iso (Z.resVpRep ..).symm
  · intro p K
    obtain ⟨j,hj⟩ := exists_restrict K
    filter_upwards [Y.fixed_mod_at j Y.emptyMotive] with ℓ h n x hx
    refine h n x (funext fun i => isEmptyElim i) (fun g => ?_)
    rw [hj]; exact hx g

open Function Module

lemma awayInv (h : A.Lucid) (K : Base p) (hne : ℓ ≠ p) :
    Subsingleton (A.atBaseV K ℓ).invariants :=
  (subsingleton_iff_forall_eq 0).mpr fun x => Subtype.ext (h.away K hne _ x.property)

lemma good_frob (h : A.Lucid) (hg : A.GoodAt p) (K : Base p) (hne : ℓ ≠ p) :
    Surjective ((A.atBaseV K ℓ).ρ (localFrob K) - 1 : End ℚ_[ℓ] _) := by
  intro x
  let hI : x ∈ Representation.invariants ((A.atBaseV K ℓ).ρ.comp (localInertia K).subtype) := by
    rintro ⟨τ,hτ⟩
    change ((A.atPrime p ℓ).act (K.iota τ)).map (algebraMap _ ℚ_[ℓ]) *ᵥ x = x
    rw [hg.unram hne ((K.iota_mem_inertia _).mpr hτ),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  obtain ⟨y,e⟩ := CRep.unram_frob_surjective _ (h.awayInv K hne) ⟨_,hI⟩
  exact ⟨_,congrArg Subtype.val e⟩

lemma to_trivial (h : A.Lucid) (hs : A.Sound) (k : B.KTrivial)
    {f : Matrix B.ι A.ι ℤ} (hf : A.IsKEquivariant B f) : f = 0 := by
  obtain ⟨p,hp⟩ := hs.eventually_goodAt.exists
  obtain ⟨ℓ,hl⟩ := exists_ne p
  obtain ⟨K,-,he⟩ := extends_gauss (Hodge.base p)
  apply Matrix.castInt_injective ℚ_[ℓ]
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨x,rfl⟩ := h.good_frob hp K hl x
  change _ *ᵥ (A.actQ ℓ ((ratPlace p).loc (K.iota (localFrob K))) *ᵥ x - x) = _
  rw [Matrix.castInt_zero, Matrix.zero_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    ← hf.p_adic ℓ _ (he _), k.actQ_one ℓ _ (he _), Matrix.one_mul, sub_self]

end Lucid

end BSD.P4.Coeff

end OAI.NumberTheory.BirchSwinnertonDyer
