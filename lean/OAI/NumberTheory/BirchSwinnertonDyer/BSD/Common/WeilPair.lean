module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MuS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerLoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.WeilPerfect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Duality

/-!
# Weil pairing for Galois modules

And the cup product.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory

namespace GS
variable {K : Type} [Field K] (A : GS K) [A.LocallyFiniteType] {n : ℕ}

/-- Geometric value of torsion point. -/
def torsVal : A.torsGal n →+ A.pt (algebraMap K (AlgebraicClosure K)) :=
  A.galPtsEquiv.toAddMonoidHom.comp ((A.galPts.ctorsIncl n).hom.toAddMonoidHom)

lemma nsmul_torsVal (x : A.torsGal n) : n • A.torsVal x = 0 := x.property

lemma torsVal_rho (σ : GalAbs K) (x : A.torsGal n) :
    A.torsVal ((A.torsGal n).ρ σ x) = σ • A.torsVal x := rfl

end GS

namespace muRep
variable {K : Type} [Field K] {n : ℕ}

def unit (x : muRep K n) : (AlgebraicClosure K)ˣ :=
  Additive.toMul (toUnits _ _ x)

lemma unit_injective : Function.Injective (unit (K := K) (n := n)) :=
  fun _ _ => Subtype.ext

@[simp] lemma unit_zero : unit (0 : muRep K n) = 1 := rfl
@[simp] lemma unit_add (x y : muRep K n) : unit (x+y) = unit x * unit y := rfl
@[simp] lemma unit_sub (x y : muRep K n) : unit (x-y) = unit x / unit y := rfl
@[simp] lemma unit_neg (x : muRep K n) : unit (-x) = (unit x)⁻¹ := rfl

end muRep

namespace Biext
open CRep

variable {K L : Type} [Field K] [Field L]
variable {A B C D : AV K}
variable {P : Biext A.toGS B.toGS} {Q : Biext C.toGS D.toGS}
local notation "Ω" => AlgebraicClosure

section
variable (P) (n : ℕ)

def galWeil (x : A.torsGal n) (y : B.torsGal n) : muRep K n :=
  ⟨P.weil _ n (A.torsVal x) (B.torsVal y), P.weil_pow (GS.nsmul_torsVal ..) (GS.nsmul_torsVal ..)⟩

lemma unit_galWeil (x : A.torsGal n) (y : B.torsGal n) :
    muRep.unit (P.galWeil n x y) = P.weil _ n (A.torsVal x) (B.torsVal y) := rfl

def torsPair : Pair (A.torsGal n) (B.torsGal n) (muRep K n) where
  map := (AddMonoidHom.mk' (fun x =>
    (AddMonoidHom.mk' (P.galWeil n x) (by
      intro y z
      apply muRep.unit_injective
      simp only [unit_galWeil, map_add, muRep.unit_add]
      exact P.weil_add_right (GS.nsmul_torsVal ..) (GS.nsmul_torsVal ..) (GS.nsmul_torsVal ..))).toIntLinearMap) (by
        intro x y
        ext1 z
        change P.galWeil n _ z = P.galWeil n x z + P.galWeil n y z
        apply muRep.unit_injective
        simp only [unit_galWeil, map_add, muRep.unit_add]
        exact P.weil_add_left (GS.nsmul_torsVal ..) (GS.nsmul_torsVal ..) (GS.nsmul_torsVal ..))).toIntLinearMap
  comm σ x y := muRep.unit_injective (P.weil_map σ.toAlgHom.toRingHom
    (RingHom.ext σ.commutes) (A.nsmul_torsVal x) (B.nsmul_torsVal y))
  cont := continuous_of_discreteTopology

lemma torsPair_unit (x : A.torsGal n) (y : B.torsGal n) :
    muRep.unit ((P.torsPair n).map x y) = P.weil _ n (A.torsVal x) (B.torsVal y) := rfl

lemma torsPair_flip (x : A.torsGal n) (y : B.torsGal n) :
    (P.flip.torsPair n).map y x = -(P.torsPair n).map x y := by
  apply muRep.unit_injective
  rw [muRep.unit_neg, torsPair_unit, torsPair_unit, P.weil_flip (GS.nsmul_torsVal ..) (GS.nsmul_torsVal ..)]

variable {P}

lemma IsDuality.torsPair_right [CharZero K] [NeZero n] (h : P.IsDuality) :
    (P.torsPair n).map.SeparatingRight := by
  intro y hy
  let e := Universal.compare h.1 A.poincare_isDuality.1
  suffices he : e.hom.app _ (B.torsVal y) = 0 from
    Subtype.ext ((GS.isoPt e _).injective (he.trans (map_zero (GS.isoPt e _)).symm))
  apply A.weil_nondeg_right (n := n) (by exact_mod_cast NeZero.ne n)
    (by rw [← map_nsmul, GS.nsmul_torsVal, map_zero])
  intro x hx
  refine ((Universal.compare_hom h.1 A.poincare_isDuality.1).weil hx (B.nsmul_torsVal y)).symm.trans ?_
  exact congrArg muRep.unit (hy ⟨x,hx⟩)

lemma IsDuality.torsPair_nd [CharZero K] [NeZero n] (h : P.IsDuality) :
    (P.torsPair n).map.Nondegenerate := by
  refine ⟨fun x hx => h.flip.torsPair_right n x (fun y => ?_), h.torsPair_right n⟩
  rw [torsPair_flip, hx, neg_zero]

lemma IsAdjoint.torsPair_cup {f : A.Hom C} {g : D.Hom B} (h : P.IsAdjoint Q f g)
    (x : (A.torsGal n).H1) (y : (D.torsGal n).H1) :
    (Q.torsPair n).cup ((f.onGalPts.ctors n).H1 x) y =
      (P.torsPair n).cup x ((g.onGalPts.ctors n).H1 y) := by
  obtain ⟨x,rfl⟩ := H1.mk_surjective x
  obtain ⟨y,rfl⟩ := H1.mk_surjective y
  rw [Hom.H1_mk, Hom.H1_mk, Pair.cup_mk, Pair.cup_mk]
  congr 1
  ext1 v
  rw [Pair.cupZ_apply, Pair.cupZ_apply, Hom.Z1_apply, Hom.Z1_apply, ← Hom.comm]
  exact muRep.unit_injective (h.weil (A.nsmul_torsVal _) (D.nsmul_torsVal _))

variable (P) [Algebra K L]

abbrev avOver (L : Type) [Field L] [Algebra K L] :
    Biext (A.bc (algebraMap K L)).toGS (B.bc (algebraMap K L)).toGS :=
  P.bc _

variable [CharZero K] [NeZero n] (j : Ω K →ₐ[K] Ω L)

lemma torsPair_over (x : A.torsGal n) (y : B.torsGal n) :
    ((P.avOver L).torsPair n).map ((A.resCtors n j).hom x) ((B.resCtors n j).hom y) =
      muRep.along n j ((P.torsPair n).map x y) := by
  apply muRep.unit_injective
  rw [torsPair_unit]
  exact P.weil_map _ j.comp_algebraMap (A.nsmul_torsVal x) (B.nsmul_torsVal y)

lemma torsPair_cup_over (x : ((A.torsGal n).res (GalAbs.restrict j)).H1)
    (y : ((B.torsGal n).res (GalAbs.restrict j)).H1) :
    ((P.avOver L).torsPair n).cup (h1Congr (A.resCtors n j) x)
      (h1Congr (B.resCtors n j) y) = (muRep.along n j).H 2
        (((P.torsPair n).res (GalAbs.restrict j)).cup x y) :=
  Pair.cup_map _ ((P.avOver L).torsPair n) (A.resCtors n j).hom
    (B.resCtors n j).hom _ (P.torsPair_over n j) x y

lemma torsPair_cup_over_zero [CharZero L] (x : ((A.torsGal n).res (GalAbs.restrict j)).H1)
    (y : ((B.torsGal n).res (GalAbs.restrict j)).H1) :
    ((P.torsPair n).res (GalAbs.restrict j)).cup x y = 0 ↔
      ((P.avOver L).torsPair n).cup (h1Congr (A.resCtors n j) x)
        (h1Congr (B.resCtors n j) y) = 0 := by
  have : IsIso ((muRep.along n j).H 2) := by
    exact inferInstanceAs (IsIso ((HFunctor ℤ _ 2).map (muRep.along n j)))
  rw [torsPair_cup_over, ← (ConcreteCategory.bijective_of_isIso ((muRep.along n j).H 2)).1.eq_iff,
    map_zero]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext
