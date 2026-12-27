module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinOrder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteHeight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Integral Tate module of a model

For a smooth separated commutative group scheme of finite type over local
integers, the `p`-adic Tate module over `𝓞_{Cp}` identifies with a
subrepresentation of that of the generic fiber. There is a character
pairing (under finite-height hypotheses; definitions here).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Hodge
open scoped BSD.LocalIntAlgebra BSD.ModuleTop

variable {p : Nat.Primes} (K : Base p)

namespace Hodge.Base

def closCp : AlgebraicClosure K →ₐ[K] Cp p :=
  (IsScalarTower.toAlgHom K (PadicAlgCl p) (Cp p)).comp K.clos.toAlgHom

lemma closCp_galois (g : GalAbs K) (x : AlgebraicClosure K) :
    K.closCp (g x) = K.iota g • K.closCp x := by
  change algebraMap _ (Cp p) (K.clos _) = _ • algebraMap _ _ (K.clos _)
  rw [Cp.smul_algebraMap, iota_apply]

def actCp (g : GalAbs K) : Cp p →ₐ[K] Cp p :=
  { MulSemiringAction.toRingHom _ _ (K.iota g) with
    commutes' := K.smul_algebraMap_cp g }

def actCpInt (g : GalAbs K) : CpInt p →ₐ[LocalInt K] CpInt p :=
  { MulSemiringAction.toRingHom _ _ (K.iota g) with
    commutes' := fun x => Subtype.ext (K.smul_algebraMap_cp g x) }

end Hodge.Base

namespace GS

section
variable (X : GS K) [X.IsSmooth] [X.FiniteType]

theorem cp_bijective :
    Function.Bijective (Tate.map (p := p) (X.mapPts K.closCp)) :=
  X.bijective_tate_map p _ _

def tpCp : X.Tp p ≃ₗ[ℤ_[p]] Tate p (X.pts (Cp p)) :=
  LinearEquiv.ofBijective _ (X.cp_bijective K)

lemma tpCp_apply (x : X.Tp p) (n : ℕ) :
    X.tpCp K x n = X.mapPts K.closCp (x n) := rfl

lemma tpCp_galois (g : GalAbs K) (x : X.Tp p) (n : ℕ) :
    X.tpCp K ((X.TpRep p).ρ g x) n = X.mapPts (K.actCp g) (X.tpCp K x n) := by
  change X.mapPts K.closCp (X.mapPts g.toAlgHom _) = _
  rw [tpCp_apply, mapPts_mapPts, mapPts_mapPts]
  exact X.map_congr (RingHom.ext (K.closCp_galois g)) _

end

variable (G : GS (LocalInt K))

abbrev intTate : Type := Tate p (G.pts (CpInt p))

local notation "gen" => algebraMap (LocalInt K) K

def toGeneric : G.pts (CpInt p) →+ (G.bc gen).pts (Cp p) :=
  G.map (algebraMap _ _) rfl

def intTateAction : Representation ℤ_[p] (GalAbs K) (G.intTate K) where
  toFun g := Tate.map (G.mapPts (K.actCpInt g))
  map_one' := by
    have : K.actCpInt 1 = .id _ _ := AlgHom.ext fun x => by
      change K.iota 1 • x = x
      simp
    rw [this]
    exact LinearMap.ext fun _ => Tate.ext fun _ => G.map_id _
  map_mul' g h := LinearMap.ext fun x => Tate.ext fun n => by
    change _ = G.mapPts (K.actCpInt g) (G.mapPts (K.actCpInt h) (x n))
    rw [mapPts_mapPts]
    apply G.map_congr
    ext1 y
    change K.iota (g*h) • y = K.iota g • K.iota h • y
    rw [map_mul, mul_smul]

variable [G.IsSmooth] [G.FiniteType]

def intTateToTp : G.intTate K →ₗ[ℤ_[p]] (G.bc gen).Tp p :=
  ((G.bc gen).tpCp K).symm.toLinearMap ∘ₗ Tate.map (G.toGeneric K)

lemma tpCp_intTateToTp (x : G.intTate K) (n : ℕ) :
    (G.bc gen).tpCp K (G.intTateToTp K x) n = G.toGeneric K (x n) := by
  rw [intTateToTp, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

lemma intTateToTp_comm (g : GalAbs K) (x : G.intTate K) :
    G.intTateToTp K (G.intTateAction K g x) =
      ((G.bc gen).TpRep p).ρ g (G.intTateToTp K x) := by
  apply ((G.bc gen).tpCp K).injective
  refine Tate.ext fun n => ?_
  rw [tpCp_galois, tpCp_intTateToTp, tpCp_intTateToTp]
  simp only [intTateAction, MonoidHom.coe_mk, OneHom.coe_mk, Tate.map_apply, toGeneric]
  refine (G.map_map ..).trans ?_
  symm
  refine (G.map_map ..).trans (G.map_congr (RingHom.ext (fun _ => rfl)) _)

variable [G.Separated]

theorem intTateToTp_injective : Function.Injective (G.intTateToTp K) :=
  ((G.bc gen).tpCp K).symm.injective.comp (Tate.map_injective _
    (G.map_injective_sep (IsFractionRing.injective (CpInt p) (Cp p)) _))

instance : Module.Finite ℤ_[p] (G.intTate K) :=
  Module.Finite.of_injective _ (G.intTateToTp_injective K)

theorem intTateToTp_continuous : Continuous (G.intTateToTp K) :=
  IsModuleTopology.continuous_of_linearMap _

theorem intTateAction_continuous :
    Continuous (fun x : GalAbs K × G.intTate K => G.intTateAction K x.1 x.2) := by
  apply ((G.intTateToTp_continuous K).isClosedEmbedding
    (G.intTateToTp_injective K)).isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, intTateToTp_comm]
  have h : Continuous (fun x : GalAbs K × G.intTate K => (x.1, G.intTateToTp K x.2)) :=
    continuous_fst.prodMk ((G.intTateToTp_continuous K).comp continuous_snd)
  have := ((G.bc gen).TpRep p).cont.comp h
  exact this

/-- Integral Tate representation. -/
abbrev intTateRep : CRep ℤ_[p] (GalAbs K) :=
  CRep.of (G.intTateAction K) (G.intTateAction_continuous K)

lemma intTateRep_apply (g : GalAbs K) (x : G.intTate K) (n : ℕ) :
    (G.intTateRep K).ρ g x n = G.mapPts (K.actCpInt g) (x n) := rfl

def intTateIncl : G.intTateRep K ⟶ (G.bc gen).TpRep p where
  hom := G.intTateToTp K
  comm := G.intTateToTp_comm K
  cont := G.intTateToTp_continuous K

theorem intTateIncl_injective : Function.Injective (G.intTateIncl K) :=
  G.intTateToTp_injective K

theorem intTateIncl_surjective [AlgebraicGeometry.IsProper G.scheme.hom] :
    Function.Surjective (G.intTateIncl K) := by
  have h : Function.Bijective (G.toGeneric K) := G.map_bijective_valuation _
  have hh : Function.Bijective (Tate.map (p := p) (G.toGeneric K)) := by
    apply Tate.map_bijective
    intro n
    constructor
    · intro x y e
      exact Subtype.ext (h.1 (congrArg Subtype.val e))
    · rintro ⟨x,hx⟩
      obtain ⟨x,rfl⟩ := h.2 x
      refine ⟨⟨x,?_⟩,rfl⟩
      change p.val ^ n • x = 0
      apply h.1
      rw [map_nsmul, map_zero]
      exact hx
  exact ((G.bc gen).tpCp K).symm.surjective.comp hh.2

abbrev intTateV : CRep ℚ_[p] (GalAbs K) := (G.intTateRep K).baseChange ℚ_[p]

def intTateVIncl : G.intTateV K ⟶ (G.bc gen).VpRep p :=
  (G.intTateIncl K).baseChange ℚ_[p]

theorem intTateVIncl_injective : Function.Injective (G.intTateVIncl K) := by
  have : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat _ (nonZeroDivisors ℤ_[p])
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (G.intTateIncl_injective K)

theorem intTateVIncl_surjective [AlgebraicGeometry.IsProper G.scheme.hom] :
    Function.Surjective (G.intTateVIncl K) :=
  LinearMap.lTensor_surjective _ (G.intTateIncl_surjective K)

section
variable {G} {H : GS (LocalInt K)} [H.IsSmooth] [H.FiniteType] [H.Separated]

def NatHom.intTateMap (u : G ⟶ H) : G.intTateRep K ⟶ H.intTateRep K where
  hom := Tate.map (u.onPts _)
  comm g x := Tate.ext fun n => u.onPts_mapPts (K.actCpInt g) (x n)
  cont := IsModuleTopology.continuous_of_linearMap _

lemma intTateIncl_map (u : G ⟶ H) (x : G.intTate K) :
    H.intTateIncl K (u.intTateMap K x) =
      (u.bc gen).onTpRep p (G.intTateIncl K x) := by
  apply ((H.bc gen).tpCp K).injective
  refine Tate.ext fun n => ?_
  change (H.bc gen).tpCp K (H.intTateToTp K _) n =
    (H.bc gen).mapPts K.closCp ((u.bc gen).onPts _ (G.intTateToTp K x n))
  rw [tpCp_intTateToTp, ← (u.bc gen).onPts_mapPts, ← tpCp_apply, tpCp_intTateToTp]
  exact (u.naturality _ _ (x n)).symm

def NatHom.intTateVMap (u : G ⟶ H) : G.intTateV K ⟶ H.intTateV K :=
  (u.intTateMap K).baseChange ℚ_[p]

lemma intTateVIncl_map (u : G ⟶ H) (x : G.intTateV K) :
    H.intTateVIncl K (u.intTateVMap K x) =
      (u.bc gen).onVpRep p (G.intTateVIncl K x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add => rw [map_add,map_add,map_add,map_add]; congr 1
  | tmul a x => exact congrArg (TensorProduct.tmul ℤ_[p] a) (intTateIncl_map K u x)

end

end GS

namespace Tate

/-- Primary torsion. Same definition as in Crystal. -/
def primary (p : Nat.Primes) (A : Type) [AddCommGroup A] : AddSubgroup A where
  carrier := { x | ∃ n : ℕ, p.val ^ n • x = 0 }
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := fun ⟨m,h⟩ ⟨n,h'⟩ => ⟨m+n, by
    rw [smul_add, pow_add, mul_smul]
    rw [smul_comm (p.val^m) (p.val^n), h, smul_zero, mul_smul,h',smul_zero,add_zero]⟩
  neg_mem' := fun ⟨m,h⟩ => ⟨m, by rw [smul_neg,h,neg_zero]⟩

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def primaryMap (p : Nat.Primes) (f : A →+ B) :
    primary p A →+ primary p B :=
  (f.domRestrict (primary p A)).codRestrict (primary p B) (fun ⟨x,n,h⟩ => ⟨n,(map_nsmul f _ x).symm.trans
    (by rw [h,map_zero])⟩)

end Tate

namespace GS

abbrev TateChar (G : GS (LocalInt K)) := G.intTate K →ₗ[ℤ_[p]] Tate p (Additive (CpInt p)ˣ)

variable (G : GS (LocalInt K))

/-- A packet of finite-layer characters on the primary torsion functor,
on `p`-nilpotent test algebras over `𝓞_{Cp}`. -/
structure CharPacket (l : G.TateChar K) where
  app {R : Type} [CommRing R] (a : CpInt p →+* R) {b} (h : a.comp (algebraMap _ _) = b)
    (hp : IsNilpotent (p : R)) :
    Tate.primary p (G.pt b) →+ Additive Rˣ
  naturality {R S : Type} [CommRing R] [CommRing S] {a : CpInt p →+* R} {a' : CpInt p →+* S}
    {b b'} (h : a.comp (algebraMap _ _) = b) (h' : a'.comp (algebraMap _ _) = b')
    (hp : IsNilpotent (p : R)) (hp' : IsNilpotent (p : S)) (f : R →+* S)
    (e : f.comp a = a') (e' : f.comp b = b') (x : Tate.primary p (G.pt b)) :
    app a' h' hp' (Tate.primaryMap p (G.map f e') x) =
      (Units.map f.toMonoidHom).toAdditive (app a h hp x)
  pairing {R : Type} [CommRing R] (a : CpInt p →+* R) {b} (h : a.comp (algebraMap _ _) = b)
    (hp : IsNilpotent (p : R)) (t : G.intTate K) (n : ℕ) :
    app a h hp (Tate.primaryMap p (G.map _ h) ⟨t n, n, Tate.pow_smul t n⟩) =
      (Units.map a.toMonoidHom).toAdditive (l t n)

/-- An additive and equivariant family of packets. -/
structure CharPairing where
  packet (l : G.TateChar K) : G.CharPacket K l
  add (l l' : G.TateChar K) {R : Type} [CommRing R]
    (a : CpInt p →+* R) {b} (h : a.comp (algebraMap _ _) = b)
    (hp : IsNilpotent (p : R)) (x : Tate.primary p (G.pt b)) :
    (packet (l+l')).app a h hp x =
      (packet l).app a h hp x + (packet l').app a h hp x
  galois (g : GalAbs K) (l l' : G.TateChar K)
    (hl : ∀ t n, l' (G.intTateAction K g t) n =
      (Units.map (K.actCpInt g).toMonoidHom).toAdditive (l t n))
    {R : Type} [CommRing R] (a a' : CpInt p →+* R)
    (e : a'.comp (K.actCpInt g).toRingHom = a)
    {b} (h : a.comp (algebraMap _ _) = b) (h' : a'.comp (algebraMap _ _) = b)
    (hp : IsNilpotent (p : R)) (x : Tate.primary p (G.pt b)) :
    (packet l').app a' h' hp x = (packet l).app a h hp x

open IsLocalRing

structure IntTateResults : Prop where
  surjective : Function.Surjective (fun x : G.pts (CpInt p) => p.val • x)
  height : ((G.bc (residue _)).tors p.val).finOrder =
    p.val ^ Module.finrank ℤ_[p] (G.intTate K)
  pairing : Nonempty (G.CharPairing K)

end GS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
