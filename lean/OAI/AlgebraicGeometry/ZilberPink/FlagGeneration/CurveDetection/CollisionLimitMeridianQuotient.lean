module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitCoinvariants
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitMeridianTransport
import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight

/-!
# A limit quotient along the meridian
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
variable {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {W : PeriodVariation B (G.Index n)}

variable {b : NearbyMark B}

open Filter _root_.Topology NormedSpace
open scoped Real Matrix.Norms.Elementwise

local notation "θ" => (2 * π * Complex.I : ℂ)
local notation "σ" => (algebraMap ℚ ℂ)

local notation "ψ₂" => (algebraMap ℚ ℚ_[2])

open Coefficients

variable [Tangent.Current] {J : Hall} {k : Type} [DecidableEq k] [Fintype k]

structure Band (a : SlitMarking D b) (T : LineCohomology.Line G n) (j : Pass J B.D) (V : Panel 2 J k) where
  L : Coeff (LimitFiber D) n
  height : TateNormalization D.cove.out.z L (a.chill T)
  link : Link D.cove.edge L j.toHom V

namespace Band
variable {a : SlitMarking D b} {j : Pass J B.D} {V : Panel 2 J k}
  (g : Band a T j V) {x : J.Mark} (S : MarkedSector D (j.lift x))

def lam : Matrix k n ℚ := g.link.β x S.twinkle

def bet := g.lam S * S.residueBlock a T

lemma inertia :
    (g.L.tr _ _ S.twinkle.inertia).val = (S.north a T)⁻¹.val.map ψ₂ := by
  have h := g.height.tr _ _ S.twinkle.inertia
  have chi : (LimitFiber D).chi 2 S.twinkle.inertia = 1 := by
    rw [MarkedSector.twinkle,S.inertia,Hall.chi_sail]
  rw [chi,Units.val_one,PadicInt.coe_one,one_smul] at h
  rw [← h,MarkedSector.twinkle, S.inertia_tr]; rfl

lemma fixed : g.lam S * (S.north a T).val = g.lam S := by
  have h : g.lam S * (S.north a T)⁻¹.val = g.lam S :=
    (g.link.turn x _ _ (g.inertia S)).1
  calc _ = g.lam S * (S.north a T)⁻¹.val * (S.north a T).val := by rw [h]
       _ = _ := by rw [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

lemma fixedC : (g.lam S).map σ * S.northC a T = (g.lam S).map σ := by
  rw [MarkedSector.northC,← Matrix.map_mul,g.fixed]

variable (f : ConvolvedVariation D T W) (c : BoundaryVariation b W)

lemma betC : (g.bet S).map σ = (g.lam S).map σ * S.residueBlockC a T :=
  Matrix.map_mul ..

include f c

lemma kills : (g.bet S).map σ * c.nc = 0 := by
  rw [g.betC]
  exact S.kills a f c _ (g.fixedC S)

lemma meridianProjection (K : S.EulerFrame a T) :
    (g.bet S).map σ = (g.lam S).map σ * K.meridianProjection c := by
  rw [g.betC,K.penned c f _ (g.fixedC S)]

lemma kernel (v) (h : c.nc *ᵥ v = 0) : (g.bet S).map σ *ᵥ v = 0 := by
  obtain ⟨K⟩ := S.eulerFrame_exists a f
  rw [g.meridianProjection S f c K,← mulVec_mulVec,(K.kernel c f v).mpr h,mulVec_zero]

lemma epi : Function.Surjective (g.bet S).mulVec := by
  obtain ⟨K⟩ := S.eulerFrame_exists a f
  rw [← surjective_mulVec_map_iff _ σ, g.meridianProjection S f c K]
  intro v
  obtain ⟨u,hu⟩ := (surjective_mulVec_map_iff (g.lam S) σ).mpr (g.link.onto _ _) v
  obtain ⟨w,hw⟩ := K.surjective c f u
  exact ⟨w, by rw [← mulVec_mulVec,hw,hu]⟩

lemma weight (m : ℤ) :
    ((c.fiber (j.lift x)).W m).map ((g.bet S).map σ).mulVecLin ≤ (V.fiber x).W m := by
  rw [c.W,f.weight,← BoundaryVariation.nc,Submodule.map_le_iff_le_comap, OAI.NumberTheory.Transcendence.MumfordTate.Spec.mw_le]
  intro l i h v hv
  change (g.bet S).map σ *ᵥ (c.nc^l *ᵥ v) ∈ (V.fiber x).W m
  cases l with
  | zero =>
    obtain ⟨K⟩ := S.eulerFrame_exists a f
    rw [g.meridianProjection S f c K,← mulVec_mulVec]
    refine (V.fiber x).opposed.monoW (show (i:ℤ)-1 ≤ m by omega) ?_
    exact (g.link.turn x _ _ (g.inertia S)).2 i ⟨_,K.meridianProjection_pow c f i _ hv,rfl⟩
  | succ l =>
    rw [pow_succ',mulVec_mulVec, ← Matrix.mul_assoc, g.kills S f]
    simp
