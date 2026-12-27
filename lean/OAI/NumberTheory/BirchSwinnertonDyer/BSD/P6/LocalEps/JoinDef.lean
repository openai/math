module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.Arrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.TrioPi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlopeJoin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common
open scoped TensorProduct

variable {K : Base p}

namespace Word

variable (X : Word K)

abbrev Coords := ∀ i, Coord (X.V i)

variable {R S : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [NormedCommRing S] [NormedAlgebra ℚ_[p] S]

def factor (ρ : K →ₐ[ℚ_[p]] R) (a : R) (i : X.ι) : R := ρ (X.c i) * a

lemma factor_map {ρ : K →ₐ[ℚ_[p]] R} {ρ' : K →ₐ[ℚ_[p]] S}
    (σ : R →ₐ[ℚ_[p]] S) (h : ∀ x, σ (ρ x) = ρ' x)
    {a a'} (ha : σ a = a') (i) : σ (X.factor ρ a i) = X.factor ρ' a' i := by
  rw [factor,factor,map_mul,ha,h]

variable (R) in
abbrev Parts := ∀ i, R ⊗[ℚ_[p]] DR (base p) (X.V i)

variable (c : X.Coords)
  [IsUltrametricDist R] [IsUltrametricDist S]

abbrev cube (ρ : K →ₐ[ℚ_[p]] R) (a w : R) :=
  Trio.pi fun i => (c i).cube (X.factor ρ a i) w

def cubeMap {ρ : K →ₐ[ℚ_[p]] R} {ρ' : K →ₐ[ℚ_[p]] S}
    (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    (h : ∀ x, σ (ρ x) = ρ' x) {a a' w w'} (ha : σ a = a') (hw : σ w = w') :
    Trio.Map σ.toRingHom (X.cube c ρ a w) (X.cube c ρ' a' w') :=
  Trio.piMap fun i => (c i).cubeMap σ hσ (X.factor_map σ h ha i) hw

abbrev coker (w : R) := ∀ i, (c i).coker w (Band.core p)

def proj (ρ : K →ₐ[ℚ_[p]] R) (a w : R) :
    (X.cube c ρ a w).H1 →ₗ[R] X.coker c w :=
  (LinearMap.piMap fun i => (c i).proj _ w).comp (Trio.piH1 _).toLinearMap

def exp [CompleteSpace R] (ρ : K →ₐ[ℚ_[p]] R) (a : R) :
    X.Parts R →ₗ[R] (X.cube c ρ a 0).H1 :=
  (Trio.piH1 _).symm.toLinearMap.comp (LinearMap.piMap fun i => (c i).exp _)

end Word

variable {X Y : Word K} (c : X.Coords) (d : Y.Coords)

structure JoinFees where
  ι : Type
  [fin : Fintype ι]
  k : ι → ℤ
  pos (i) : 0 < k i

attribute [instance] JoinFees.fin

def JoinFees.fee (p : Nat.Primes) (f : JoinFees) {R : Type} [NormedCommRing R]
    [NormedAlgebra ℚ_[p] R] (w : R) (i : f.ι) : R := ell p w + f.k i

structure JoinPoint (f : JoinFees) {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
    [IsUltrametricDist R] [CompleteSpace R] (ρ : K →ₐ[ℚ_[p]] R) where
  cube (a w : R) : Trio.Hom (X.cube c ρ a w) (Y.cube d ρ a w)
  dr : X.Parts R ≃ₗ[R] Y.Parts R
  vert (w : R) : X.coker c w →ₗ[R] Y.coker d w
  exp (a x) : (cube a 0).h1 (X.exp c ρ a x) = Y.exp d ρ a (dr x)
  proj (a w x) : Y.proj d ρ a w ((cube a w).h1 x) = vert w (X.proj c ρ a w x)
  arrow [IsDomain R] [NormOneClass R] (a w : R) (hw : ‖w‖ < 1) (hf : ∀ i, f.fee p w i ≠ 0) :
    Trio.Arrow (cube a w) (f.fee p w)

structure JoinGlue where
  fees : JoinFees
  pt {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
    [IsUltrametricDist R] [CompleteSpace R] (ρ : K →ₐ[ℚ_[p]] R) :
    JoinPoint c d fees ρ
  natural {R S : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
    [IsUltrametricDist R] [CompleteSpace R]
    [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S] [CompleteSpace S]
    {ρ : K →ₐ[ℚ_[p]] R} {ρ' : K →ₐ[ℚ_[p]] S}
    (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ) (h : ∀ x, σ (ρ x) = ρ' x)
    {a a' w w'} (ha : σ a = a') (hw : σ w = w') :
    (Y.cubeMap d σ hσ h ha hw).comp ((pt ρ).cube a w) =
    ((pt ρ').cube a' w').comp (X.cubeMap c σ hσ h ha hw)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
