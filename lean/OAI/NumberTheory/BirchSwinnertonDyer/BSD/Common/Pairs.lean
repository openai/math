module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Lattice

/-!
# Operations and lattices for Tate lines
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CRep

variable (K : Type) [Field K] (p : Nat.Primes)

section
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R]

def tateChar.mulEq (a b c : ℤ) (h : a + b = c) :
    Pair (line (tateChar K p R a)) (line (tateChar K p R b))
      (line (tateChar K p R c)) where
  map := LinearMap.mul R R
  comm g (x : R) (y : R) := by
    change (tateChar _ _ _ _ g * x) * (tateChar _ _ _ _ g * y) =
      tateChar _ _ _ c g * (x*y)
    rw [← h, tateChar_add]
    ring
  cont := continuous_mul

end


abbrev tateZ.mulEq (a b c : ℤ) (h : a + b = c) :
    Pair (tateZ K p a) (tateZ K p b) (tateZ K p c) :=
  tateChar.mulEq K p ℤ_[p] a b c h

abbrev tateZ.mul (a b : ℤ) :
    Pair (tateZ K p a) (tateZ K p b) (tateZ K p (a+b)) :=
  tateZ.mulEq K p a b _ rfl

abbrev tateQ.mulEq (a b c : ℤ) (h : a + b = c) :
    Pair (tateQ K p a) (tateQ K p b) (tateQ K p c) :=
  tateChar.mulEq K p ℚ_[p] a b c h

abbrev tateQ.mul (a b : ℤ) :
    Pair (tateQ K p a) (tateQ K p b) (tateQ K p (a+b)) :=
  tateQ.mulEq K p a b _ rfl

namespace tateZ

def inc (n : ℤ) :
    SHom (algebraMap ℤ_[p] ℚ_[p]) (tateZ K p n) (tateQ K p n) where
  hom := (algebraMap ℤ_[p] ℚ_[p]).toSemilinearMap
  comm g x := by
    rw [tateZ_ρ, tateQ_ρ, tateChar_apply, tateChar_apply]
    exact map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _
  cont := continuous_algebraMap _ _

lemma inc_apply (n : ℤ) (x : ℤ_[p]) : inc K p n x = (x : ℚ_[p]) := rfl

abbrev lattice (n : ℤ) : ZLattice p (tateQ K p n) where
  T := tateZ K p n
  inc := inc K p n
  injective := fun _ _ => PadicInt.ext
  span := by
    refine top_unique fun (x : ℚ_[p]) _ => ?_
    have hy := Submodule.smul_mem _ x (Submodule.subset_span
      (Set.mem_range_self (f := inc K p n) (1 : ℤ_[p])))
    rw [inc_apply, PadicInt.coe_one, smul_eq_mul, mul_one] at hy
    exact hy


end tateZ

variable {K} [CharZero K]

def tateQ.kummer (e : AlgebraicClosure ℚ →+* AlgebraicClosure K) :
    Additive Kˣ →+ (tateQ K p 1).H1 :=
  (tateZ.inc K p 1).H1.toAddMonoidHom.comp (tateZ.kummer p e)

lemma tateQ.kummer_apply (e : AlgebraicClosure ℚ →+* AlgebraicClosure K) (u) :
    tateQ.kummer p e u = (tateZ.inc K p 1).H1 (tateZ.kummer p e u) := rfl

section
open _root_.CategoryTheory CategoryTheory
variable {L : Type} [Field L] [CharZero L] [Algebra K L]
  (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

abbrev tateZ.resH (n j : ℤ) :
    (tateZ K p n).H j ⟶ (tateZ L p n).H j :=
  mapH _ (tateZ.restrict p i n).hom _

abbrev tateQ.resH (n j : ℤ) :
    (tateQ K p n).H j ⟶ (tateQ L p n).H j :=
  mapH _ (tateQ.restrict p i n).hom _

lemma tateZ.inc_resH1 (n : ℤ) (x) :
    (inc L p n).H1 (resH1 p i n x) =
      tateQ.resH1 p i n ((inc K p n).H1 x) := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective x
  rfl


lemma tateZ.inc_resH (n j : ℤ) (x) :
    (inc L p n).H j (resH p i n j x) =
      tateQ.resH p i n j ((inc K p n).H j x) := by
  obtain ⟨z,hz,rfl⟩ := (tateZ K p n).cochains.exists_cls j x
  rw [resH, tateQ.resH, CochainComplex.homologyMap_cls, SHom.H_cls,
    SHom.H_cls, CochainComplex.homologyMap_cls]
  apply CochainComplex.cls_congr
  cases j <;> rfl


end

lemma tateQ.resH1_kummer (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    {L : Type} [Field L] [CharZero L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (u : Additive Kˣ) :
    resH1 p i 1 (kummer p e u) =
      kummer p (i.toRingHom.comp e)
        (.ofMul (Units.map (algebraMap K L).toMonoidHom u.toMul)) := by
  rw [kummer_apply, ← tateZ.inc_resH1, tateZ.resH1_kummer, kummer_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
