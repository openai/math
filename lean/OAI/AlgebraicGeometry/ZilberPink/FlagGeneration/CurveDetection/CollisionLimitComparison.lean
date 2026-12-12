module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitMeridianQuotient
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitMorphism

/-!
# Comparison on the meridian quotient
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

def rig (T : LineCohomology.Line G n) (p : B.H.Pt) (z : ℂ) :=
  (T.rack p).S.val.map (·.eval z)
def rig₀ (T : LineCohomology.Line G n) (p : B.H.Pt) :=
  (T.rack p).S.val.map (·.coeff 0)

lemma rig_lim (T : LineCohomology.Line G n) (p : B.H.Pt) :
    Tendsto (rig T p) (𝓝 0) (𝓝 (rig₀ T p)) := by
  have c : Continuous (rig T p) :=
    continuous_matrix fun _ _ => Polynomial.continuous _
  have e : rig₀ T p = rig T p 0 := by ext; exact Polynomial.coeff_zero_eq_eval_zero _
  rw [e]
  exact c.tendsto 0

lemma split_P (T : LineCohomology.Line G n) (s : G.H.Mark) :
    (T.split.P s).val = (T.V.P s).val *
      rig T (G.base.pt (G.H.loc s)) (G.H.loc s G.z) :=
  congrArg ((T.V.P s).val * ·)
    (show T.K.S.val.map ((G.H.eval s).comp G.ringMap) = rig T _ _ from
      Matrix.ext fun _ _ => G.toStrip.ringMap_apply _ _)

open scoped unitInterval

lemma beam_lim (s : ℂ) : Tendsto (rayLog s) (𝓝[>] 0) tipFilter := by
  rw [tipFilter,tendsto_comap_iff]
  have c : Continuous (fun i : I => (i:ℝ) * Puiseux.q s) := by fun_prop
  have h := c.tendsto 0
  simp only [Set.Icc.coe_zero,Complex.ofReal_zero,zero_mul] at h
  exact (h.mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun i hi => (q_rayLog s i hi).symm)

local notation "ψ₂" => (algebraMap ℚ ℚ_[2])

open Coefficients

variable [Tangent.Current] {J : Hall} {k : Type} [DecidableEq k] [Fintype k]

namespace Band
variable {a : SlitMarking D b} {j : Pass J B.D} {V : Panel 2 J k}
  (g : Band a T j V) {x : J.Mark} (S : MarkedSector D (j.lift x))

local notation "p₀" => centerPt (j.lift x)

lemma frame {s : ℂ} (h : s ∈ S.sector) :
    θ • S.frame a T s = (g.L.P (S.μ s)).val * rig T p₀ (Puiseux.q s) := by
  have hP : θ • (T.V.P (S.crown a s)).val = Puiseux.q s • (g.L.P (S.μ s)).val :=
    (g.height.cmp (S.μ s)).trans (congrArg (· • (g.L.P (S.μ s)).val) (S.z h))
  rw [MarkedSector.frame,split_P,S.eulerFrame_base a h,S.eulerFrame_z a h,
    smul_comm, ← Matrix.smul_mul,hP,Matrix.smul_mul,inv_smul_smul₀ (Puiseux.q_ne _)]

lemma read (K : S.EulerFrame a T) :
    θ • ((g.lam S).map σ * K.C.val) =
      (V.P x).val * g.link.dR.map (J.eval x) * rig₀ T p₀ := by
  have := nhdsGT_neBot_of_exists_gt (show ∃ i : I, 0 < i from ⟨1,zero_lt_one⟩)
  apply tendsto_nhds_unique
    (((K.frame_lim _ (g.fixedC S)).comp (beam_lim S.start)).const_smul θ)
  apply (converges_mul (g.link.cmp x S.twinkle)
    ((rig_lim T p₀).comp (tip_q.comp (beam_lim S.start)))).congr'
  filter_upwards [eventually_mem_nhdsWithin] with i hi
  rw [Matrix.mul_assoc]
  simp only [Function.comp_apply]
  rw [← Matrix.mul_smul,g.frame S (S.ray_mem S.init i hi)]; rfl

variable (f : ConvolvedVariation D T W) (c : BoundaryVariation b W)
include f

lemma cmp :
    (g.bet S).map σ * (c.P (j.lift x)).val =
      (V.P x).val * g.link.dR.map (J.eval x) * (rig₀ T p₀ * G.R n p₀) := by
  obtain ⟨K⟩ := S.eulerFrame_exists a f
  rw [g.meridianProjection S f c K,Matrix.mul_assoc,K.meridianProjection_P,Matrix.mul_smul,
    ← Matrix.mul_assoc,← Matrix.smul_mul,g.read S K,Matrix.mul_assoc]

lemma filt (m : ℤ) :
    ((c.fiber (j.lift x)).F m).map ((g.bet S).map σ).mulVecLin ≤ (V.fiber x).F m := by
  rw [c.F]
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  change (g.bet S).map σ *ᵥ ((c.P (j.lift x)).val *ᵥ v) ∈ (V.fiber x).F m
  rw [mulVec_mulVec,g.cmp S f c,← mulVec_mulVec]
  refine g.link.filt x m ⟨_,?_,rfl⟩
  intro i hi
  have k : T.V.grade i < m-1 := lt_of_eq_of_lt (g.height.grade i) (by omega)
  exact (f.boundary (B.D.loc (j.lift x))).filt m ⟨v,hv,rfl⟩ i k
