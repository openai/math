module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitResidue
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.NilpotentExponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The meridian readout modulo coinvariants

A surjective comparison map inducing the meridian readout,
with kernel computed before passing to coinvariants.
Afterward, kernel = ker N + im N.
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

namespace MarkedSector
variable [Tangent.Current]
variable {y : B.D.Mark} {S : MarkedSector D y} {a : SlitMarking D b}

namespace EulerFrame
variable (K : EulerFrame S a T) (c : BoundaryVariation b W)

def meridianProjection : Matrix n (G.Index n) ℂ :=
  (θ • (K.C.val * G.R n (centerPt y))) * (c.P y)⁻¹.val

lemma meridianProjection_P :
    K.meridianProjection c * (c.P y).val = θ • (K.C.val * G.R n (centerPt y)) := by
  rw [meridianProjection,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

variable (f : ConvolvedVariation D T W)
include f

lemma commutes : K.N * K.meridianProjection c = K.meridianProjection c * c.nc := by
  have e : G.R n (centerPt y) * W.res (B.D.loc y) =
      T.A (centerPt y) * G.R n (centerPt y) :=
    (f.boundary _).commute
  suffices h : K.N * K.meridianProjection c * (c.P y).val =
      K.meridianProjection c * c.nc * (c.P y).val by
    simpa [Matrix.mul_assoc] using congrArg (· * (c.P y)⁻¹.val) h
  rw [Matrix.mul_assoc,Matrix.mul_assoc,BoundaryVariation.nc,← c.residue,Matrix.mul_smul,
    ← Matrix.mul_assoc (K.meridianProjection c),K.meridianProjection_P,
    Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc,← K.residue,Matrix.smul_mul,
    Matrix.mul_assoc,← e,Matrix.mul_assoc]

lemma kernel (x) :
    K.meridianProjection c *ᵥ x = 0 ↔ c.nc *ᵥ x = 0 := by
  obtain ⟨z,rfl⟩ := (mulVec_surjective_iff_isUnit.mpr (c.P y).isUnit) x
  rw [mulVec_mulVec,mulVec_mulVec,K.meridianProjection_P,BoundaryVariation.nc,← c.residue,
    smul_mulVec,smul_mulVec,smul_eq_zero_iff_right Complex.two_pi_I_ne_zero,
    smul_eq_zero_iff_right Complex.two_pi_I_ne_zero,← mulVec_mulVec,← mulVec_mulVec,
    (mulVec_injective_iff_isUnit.mpr K.C.isUnit).eq_iff' (mulVec_zero _),
    (mulVec_injective_iff_isUnit.mpr (c.P y).isUnit).eq_iff' (mulVec_zero _)]
  change z ∈ LinearMap.ker (G.R n (B.base.pt (B.D.loc y))).mulVecLin ↔ _
  rw [(f.boundary _).kernel]
  rfl

lemma surjective : Function.Surjective (K.meridianProjection c).mulVec := by
  intro x
  obtain ⟨z,cz⟩ := mulVec_surjective_iff_isUnit.mpr K.C.isUnit (θ⁻¹ • x)
  obtain ⟨w,cw⟩ := (f.rise.boundary _ (center_dry y)).onto z
  exact ⟨(c.P y).val *ᵥ w, by
    rw [mulVec_mulVec,K.meridianProjection_P,smul_mulVec,← mulVec_mulVec,cw,cz,
      smul_inv_smul₀ Complex.two_pi_I_ne_zero]⟩

lemma pow_kernel (i : ℕ) (x) :
    K.N^i *ᵥ (K.meridianProjection c *ᵥ x) = 0 ↔ c.nc^(i+1) *ᵥ x = 0 := by
  induction i generalizing x with
  | zero => simpa using K.kernel c f x
  | succ i ih =>
    rw [pow_succ,pow_succ,← mulVec_mulVec,mulVec_mulVec x,K.commutes c f,
      ← mulVec_mulVec, ih,mulVec_mulVec]

open Module in
include K in
lemma dim_range :
    finrank ℂ (LinearMap.range c.nc.mulVecLin) = Fintype.card n := by
  have h := LinearMap.finrank_range_add_finrank_ker c.nc.mulVecLin
  have k := LinearMap.finrank_range_add_finrank_ker (K.meridianProjection c).mulVecLin
  have ker : LinearMap.ker (K.meridianProjection c).mulVecLin = LinearMap.ker c.nc.mulVecLin :=
    Submodule.ext (K.kernel c f)
  rw [ker,LinearMap.range_eq_top.mpr (K.surjective c f),
    finrank_top, finrank_fintype_fun_eq_card] at k
  exact add_right_cancel (h.trans k.symm)

lemma penned {m : Type} [Fintype m] (L : Matrix m n ℂ) (h : L * S.northC a T = L) :
    L * S.residueBlockC a T = L * K.meridianProjection c := by
  rw [meridianProjection,← Matrix.mul_assoc,Matrix.mul_smul,← Matrix.mul_assoc,
    ← S.residue a f c L h K,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

include K in
lemma detects :
    ∃ L : Matrix n n ℂ, L * S.northC a T = L ∧
      LinearMap.ker (L * S.residueBlockC a T).mulVecLin =
        LinearMap.ker c.nc.mulVecLin ⊔ LinearMap.range c.nc.mulVecLin := by
  obtain ⟨L,e⟩ : ∃ L : Matrix n n ℂ,
      LinearMap.ker L.mulVecLin = LinearMap.range K.N.mulVecLin := by
    obtain ⟨P,h⟩ := (LinearMap.range K.N.mulVecLin).exists_isCompl
    obtain ⟨L,e⟩ := Matrix.toLin'.surjective (P.projection _ h.symm)
    refine ⟨L,?_⟩
    rw [show L.mulVecLin = _ from e,Submodule.ker_projection]
  have fix : L * S.northC a T = L := by
    rw [← K.shift,exp_fixed_iff K.nil]
    refine ext_of_mulVec_single (fun x => ?_)
    rw [zero_mulVec,← mulVec_mulVec]
    exact LinearMap.mem_ker.mp (e.symm ▸ (show K.N *ᵥ _ ∈ LinearMap.range _ from ⟨_,rfl⟩))
  have im : (LinearMap.range c.nc.mulVecLin).map (K.meridianProjection c).mulVecLin =
      LinearMap.range K.N.mulVecLin := by
    rw [← LinearMap.range_comp,← mulVecLin_mul,← K.commutes c f,mulVecLin_mul,
      LinearMap.range_comp,LinearMap.range_eq_top.mpr (K.surjective c f),Submodule.map_top]
  have ker : LinearMap.ker (K.meridianProjection c).mulVecLin = LinearMap.ker c.nc.mulVecLin :=
    Submodule.ext (K.kernel c f)
  refine ⟨L,fix,?_⟩
  rw [K.penned c f L fix,mulVecLin_mul,LinearMap.ker_comp,e,← im,Submodule.comap_map_eq,
    ker,sup_comm]

lemma meridianProjection_pow (i : ℕ) (x) (h : c.nc^(i+1) *ᵥ x = 0) :
    ((S.north a T)⁻¹.val.map σ - 1)^i *ᵥ (K.meridianProjection c *ᵥ x) = 0 := by
  have e : (S.north a T)⁻¹.val.map σ = exp (-K.N) := by
    rw [Matrix.exp_neg, K.shift]
    change (GeneralLinearGroup.map σ _).val = ((GeneralLinearGroup.map σ _).val)⁻¹
    rw [map_inv]
    simp
  rw [e,exp_mulVec_pow_iff K.nil.neg]
  rw [show -K.N = (-1 : ℂ) • K.N by simp, smul_pow, smul_mulVec,
    (K.pow_kernel c f i x).mpr h,smul_zero]
