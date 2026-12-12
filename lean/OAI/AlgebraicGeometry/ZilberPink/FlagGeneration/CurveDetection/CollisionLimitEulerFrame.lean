module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitDoublePoint
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.NilpotentExponential
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitMorphism
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitMarkedSector
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitSpecialization
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SplitConnection
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogExtension
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TwoSlices

/-!
# Normalized Euler frame

Using Metric.LogForm.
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

def centerPt (y : B.D.Mark) := B.base.pt (B.D.loc y)

def tipFilter := comap Puiseux.q (𝓝 0)

lemma tip_q : Tendsto Puiseux.q tipFilter (𝓝 0) := tendsto_comap

lemma tip_sector {r} (hr : 0 < r) : Puiseux.sector r ∈ tipFilter :=
  tip_q (by simpa [Metric.ball] using Metric.ball_mem_nhds (0:ℂ) hr)

namespace MarkedSector
variable {y : B.D.Mark} (S : MarkedSector D y) (a : SlitMarking D b)

def crown (s : ℂ) := a.face.lift (S.μ s)

def frame (T : LineCohomology.Line G n) (s : ℂ) :=
  (Puiseux.q s)⁻¹ • (T.split.P (S.crown a s)).val

def north (T : LineCohomology.Line G n) : GL n ℚ := S.wind (a.chill T).toArithmeticSystem

def northC (T : LineCohomology.Line G n) := (S.north a T).val.map σ

/-- C is the constant term, N is the monodromy logarithm of the
normalized split Euler frame. -/
structure EulerFrame (S : MarkedSector D y) (a : SlitMarking D b) (T : LineCohomology.Line G n) where
  C : GL n ℂ
  N : Matrix n n ℂ
  nil : IsNilpotent N
  shift : exp N = S.northC a T
  residue : θ • (C.val * T.A (centerPt y)) = N * C.val
  euler : ∃ F : ℂ → Matrix n n ℂ, Tendsto F (𝓝 0) (𝓝 C.val) ∧
    ∀ᶠ s in tipFilter, S.frame a T s = exp (s • N) * F (Puiseux.q s)

variable {s : ℂ}

lemma eulerFrame_base (h : s ∈ S.sector) :
    G.base.pt (G.H.loc (S.crown a s)) = centerPt y := by
  rw [crown,a.face.loc_lift,a.face_over.base_pt,S.base_loc h]; rfl

lemma eulerFrame_z (h : s ∈ S.sector) :
    G.H.loc (S.crown a s) G.z = Puiseux.q s := by
  rw [crown,a.face.loc_lift,a.face_over.z_pt]
  exact S.z h

lemma frame_shift (f : ConvolvedVariation D T W) (h : s ∈ S.sector) :
    S.frame a T (s+1) = S.northC a T * S.frame a T s := by
  have P := (split_sound f.line).P_eq _ _ (a.face.overlaps (S.same h))
  rw [frame,frame,crown,crown,Puiseux.q_add_one,P,northC,north,← S.winding _ h,Matrix.mul_smul]
  rfl

lemma frame_unit (s) : IsUnit (S.frame a T s) := by
  rw [frame,Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero (Puiseux.q_ne _))).map _).mul (Units.isUnit _)

lemma center_dry (y : B.D.Mark) : Geometry.Edge (centerPt y) := dry _

lemma frame_der (f : ConvolvedVariation D T W) (h : s ∈ S.sector) :
    HasDerivAt (S.frame a T)
      (S.frame a T s * (θ • canticle T (centerPt y) (Puiseux.q s))) s := by
  have op := Puiseux.sector_open.mem_nhds h
  have ct : ContinuousAt (S.crown a) s := a.face.lift.continuous.continuousAt.comp
    (S.cont.continuousAt op)
  have der := split_der_z f.line ct (analytic_q s) (deriv_q s)
    (eventually_of_mem op (fun _ h => ⟨S.eulerFrame_base a h,S.eulerFrame_z a h⟩))
  have inv : HasDerivAt (fun u => (Puiseux.q u)⁻¹) (-(Puiseux.q s)⁻¹ * θ) s := by
    convert! (deriv_q s).inv (Puiseux.q_ne _) using 1
    field_simp [Puiseux.q_ne]
  have k : G.toStrip.Good (centerPt y) (Puiseux.q s) := by
    rw [← S.eulerFrame_base a h,← S.eulerFrame_z a h]
    exact G.toStrip.good_coord _
  convert! inv.smul der using 1
  rw [frame,canticle_eval f.geo.core f.line (center_dry _) k]
  simp only [smul_sub,mul_sub,Matrix.smul_mul,Matrix.mul_smul,mul_one,smul_smul]
  module

lemma eulerFrame_exists (f : ConvolvedVariation D T W) : Nonempty (EulerFrame S a T) := by
  have hy : Geometry.Edge (centerPt y) := dry _
  have nil : IsNilpotent (canticle T (centerPt y) 0) := by
    rw [canticle_zero]; exact (f.line.double _ hy).2
  obtain ⟨nlog,e,F,an,u,r,k⟩ := logForm (P := S.frame a T)
    (canticle_analytic f.geo.core hy) nil
    (eventually_of_mem (tip_sector S.pos) fun _ h => ⟨S.frame_unit a _, S.frame_der a f h⟩)
    (S.north a T)
    (eventually_of_mem (tip_sector S.pos) fun _ => S.frame_shift a f)
  rw [canticle_zero] at r
  exact ⟨⟨u.unit,_,nlog.map (σ).mapMatrix,e,r,F,an.continuousAt.tendsto,k⟩⟩

variable {S a} {m : Type}

lemma EulerFrame.frame_lim (K : EulerFrame S a T) (L : Matrix m n ℂ)
    (h : L * S.northC a T = L) :
    Tendsto (fun s => L * S.frame a T s) tipFilter (𝓝 (L * K.C.val)) := by
  obtain ⟨F,hF,e⟩ := K.euler
  rw [← K.shift, exp_fixed_iff K.nil] at h
  refine (converges_mul tendsto_const_nhds (hF.comp tip_q)).congr' ?_
  filter_upwards [e] with s hs
  have l : L * exp (s • K.N) = L := by
    rw [exp_fixed_iff (K.nil.smul s),Matrix.mul_smul,h,smul_zero]
  rw [hs, ← Matrix.mul_assoc, l]; rfl
