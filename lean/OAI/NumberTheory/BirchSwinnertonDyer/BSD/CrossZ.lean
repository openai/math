module
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Rep

/-!
# Pairings in coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

namespace BSD.Common

variable {K : Type} [Field K] [CharZero K]

/-- Restriction to the rational Galois group. -/
abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.GalAbs.ratRest (i : AlgebraicClosure ℚ →+* AlgebraicClosure K) :
    GalAbs K →ₜ* GalAbs ℚ :=
  GalAbs.restrict (K := ℚ) i.toRatAlgHom

end BSD.Common

namespace BSD.P4

open BSD.Common

namespace MatRep

variable {R G ι κ : Type} [CommRing R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Covariant pairing of matrix representations. -/
def Paired (X : MatRep R G ι) (Y : MatRep R G κ) (t : G →ₜ* R)
    (J : Matrix ι κ R) : Prop :=
  ∀ g, (X.act g)ᵀ * J * Y.act g = t g • J

variable {X : MatRep R G ι} {Y : MatRep R G κ} {t : G →ₜ* R} {J : Matrix ι κ R}

lemma Paired.dot (h : X.Paired Y t J) (g) (x y) :
    (X.act g *ᵥ x) ⬝ᵥ (J *ᵥ Y.act g *ᵥ y) = t g * (x ⬝ᵥ J *ᵥ y) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h,
    smul_mulVec, dotProduct_smul, smul_eq_mul]

def Paired.pair [IsTopologicalRing R] (h : X.Paired Y t J) :
    CRep.Pair X.toCRep Y.toCRep (.line t) where
  map := LinearMap.mk₂ R (fun (x : ι → R) (y : κ → R) ↦ x ⬝ᵥ J *ᵥ y)
    (by simp) (by simp) (by simp [mulVec_add]) (by simp [mulVec_smul])
  comm := h.dot
  cont := continuous_fst.dotProduct (continuous_const.matrix_mulVec continuous_snd)

variable {S : Type} [CommRing S] [TopologicalSpace S]

lemma Paired.map (h : X.Paired Y t J) (i : R →+* S) (hi : Continuous i)
    {t' : G →ₜ* S} (he : ∀ g, t' g = i (t g)) :
    (X.map i hi).Paired (Y.map i hi) t' (J.map i) := by
  intro g
  have a := congrArg (Matrix.map · i) (h g)
  rw [Matrix.map_mul, Matrix.map_mul] at a
  refine a.trans ?_
  ext; simp [he]

lemma Paired.res {H : Type} [Group H] [TopologicalSpace H] (h : X.Paired Y t J)
    (r : H →ₜ* G) {t' : H →ₜ* R} (he : ∀ g, t' g = t (r g)) :
    (X.res r).Paired (Y.res r) t' J :=
  fun g ↦ by rw [he]; exact h (r g)

abbrev mapSHom [IsTopologicalRing R] [IsTopologicalRing S] (X : MatRep R G ι)
    (i : R →+* S) (hi : Continuous i) :
    CRep.SHom i X.toCRep (X.map i hi).toCRep where
  hom := {
    toFun := fun x : ι → R ↦ i ∘ x
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  comm _ x := funext (i.map_mulVec _ x)
  cont := continuous_pi fun j ↦ hi.comp (continuous_apply j)

abbrev inc {p : Nat.Primes} (X : MatRep ℤ_[p] G ι) :
    CRep.SHom (algebraMap ℤ_[p] ℚ_[p]) X.toCRep X.V :=
  X.mapSHom _ (continuous_algebraMap ..)

lemma inc_apply {p : Nat.Primes} (X : MatRep ℤ_[p] G ι) (x : ι → ℤ_[p]) :
    X.inc x = fun i ↦ (x i : ℚ_[p]) := rfl

end MatRep

namespace Coeff

variable {K : Type} [Field K] [CharZero K]

abbrev over (X : Coeff) (p : Nat.Primes) (i : AlgebraicClosure ℚ →+* AlgebraicClosure K) :
    MatRep ℤ_[p] (GalAbs K) X.ι :=
  (X.matRep p).res (GalAbs.ratRest i)

def CrossZ (p : Nat.Primes) (X Y : Coeff) (J : Matrix X.ι Y.ι ℤ_[p]) : Prop :=
  ∀ g, (X.act p g)ᵀ * J * Y.act p g = (cyc ℚ p g : ℤ_[p]) • J

namespace CrossZ

variable {p : Nat.Primes} {X Y : Coeff} {J : Matrix X.ι Y.ι ℤ_[p]} (h : CrossZ p X Y J)
include h

lemma paired : (X.matRep p).Paired (Y.matRep p) (tateChar ℚ p ℤ_[p] 1) J := by
  intro g; rw [tateChar_one]; exact h g

abbrev pair : CRep.Pair (X.matRep p).toCRep (Y.matRep p).toCRep (tateZ ℚ p 1) :=
  h.paired.pair

lemma pairedQ : (X.matRep p).rational.Paired (Y.matRep p).rational
    (tateChar ℚ p ℚ_[p] 1) (J.map (algebraMap ℤ_[p] ℚ_[p])) :=
  h.paired.map _ (continuous_algebraMap ..) fun _ ↦ by simp [tateChar_one]

abbrev pairQ : CRep.Pair (X.matRep p).V (Y.matRep p).V (tateQ ℚ p 1) :=
  h.pairedQ.pair

variable (i : AlgebraicClosure ℚ →+* AlgebraicClosure K)

lemma pairedAt : (X.over p i).Paired (Y.over p i) (tateChar K p ℤ_[p] 1) J :=
  h.paired.res _ fun g ↦ by
    rw [tateChar_one, tateChar_one, cyc_restrict p g (GalAbs.ratRest i g) i
      (fun x ↦ (GalAbs.restrict_apply i.toRatAlgHom g x).symm)]

abbrev pairAt : CRep.Pair (X.over p i).toCRep (Y.over p i).toCRep (tateZ K p 1) :=
  (h.pairedAt i).pair

lemma pairedQAt : (X.over p i).rational.Paired (Y.over p i).rational
    (tateChar K p ℚ_[p] 1) (J.map (algebraMap ℤ_[p] ℚ_[p])) :=
  (h.pairedAt i).map _ (continuous_algebraMap ..) fun _ ↦ by simp [tateChar_one]

abbrev pairQAt : CRep.Pair (X.over p i).V (Y.over p i).V (tateQ K p 1) :=
  (h.pairedQAt i).pair

lemma pairAt_map (x y) : (h.pairAt i).map x y = x ⬝ᵥ J *ᵥ y := rfl

lemma pairQAt_map (x y) :
    (h.pairQAt i).map x y = x ⬝ᵥ (J.map (algebraMap ℤ_[p] ℚ_[p])) *ᵥ y := rfl

lemma pairQAt_inc (x y) :
    (h.pairQAt i).map ((X.over p i).inc x) ((Y.over p i).inc y) =
      algebraMap ℤ_[p] ℚ_[p] ((h.pairAt i).map x y) := by
  rw [pairQAt_map, pairAt_map, RingHom.map_dotProduct]
  congr 1
  exact funext fun j ↦ ((algebraMap ℤ_[p] ℚ_[p]).map_mulVec J y j).symm

end CrossZ
end Coeff

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
