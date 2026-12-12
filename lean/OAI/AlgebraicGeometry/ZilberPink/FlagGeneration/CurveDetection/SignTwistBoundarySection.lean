module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistConfigurations
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionGeometry
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MarkedMap

/-!
# Boundary section for a collision
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace SignTwist

open Transport Polynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {P : Plain E ι}

namespace TwistGeometry
variable {D : MobiusBoundary P} {B : BoundaryPair E (FaceIx ι)} (m : TwistGeometry D B)

open LineCohomology Geometry

def shore : Hom B.D P.H := m.σ.comp B.base

def full : B.face.Strip := ⟨m.H0.map B.base.ψ,(m.H0_mon.map _).ne_zero⟩

lemma full_over : ∃ f, D.full.Over m.full m.shore f := by
  refine D.full.exists_over _ _ fun s z h => ?_
  change ev s z (m.H0.map _) ≠ 0 at h
  rw [ev_map,H0,map_mul,mul_ne_zero_iff,F,ev_map] at h
  exact h.1

def wing : CollisionGeometry m.geo where
  t := t
  spot := m.p
  cove := {
    full := m.full
    out := ⟨m.J.map B.base.ψ,(m.J_mon.map _).ne_zero⟩
    poly := by
      change m.J.map _ = X * m.H0.map _
      rw [J,Polynomial.map_mul,map_X]
    zero s := by
      change ev s 0 (m.H0.map _) ≠ 0
      rw [ev_map]
      exact m.H0_zero _
    denom := by
      obtain ⟨f,h⟩ := m.full_over
      have := D.denom.map f.ψ
      rwa [map_add,map_one,h.z] at this
    b := D.b
    ne := D.ne
  }

lemma U_face (s : B.D.Pt) :
    B.base.pt s m.U = B.face.coord s u :=
  congrFun (B.coord_base s) (some u)

lemma wind (s : B.D.Pt) (v : B.H.Pt)
    (e : B.coord v ∘ some = B.face.coord s) (z) :
    m.geo.toStrip.Good v z ↔
      m.wing.cove.out.Good s z ∧ z ≠ B.face.coord s u * B.coord v none := by
  have e' (i) : B.coord v (some i) = B.coord (B.base.pt s) (some i) := by
    rw [B.coord_base]; exact congrFun e i
  have t' : v m.T = B.base.pt s m.T := e' _
  have σ : m.σ.pt v = m.σ.pt (B.base.pt s) :=
    P.injective_coord (by rw [m.coord,m.coord]; exact funext fun i => e' _)
  have r' : v m.r = B.face.coord s u * B.coord v none := by
    rw [r,map_mul]
    exact congrArg (· * _) (congrFun e u)
  change ev v z m.g ≠ 0 ↔ ev s z (m.J.map _) ≠ 0 ∧ _
  rw [m.g_J,map_mul,mul_ne_zero_iff,m.n_eval,sub_ne_zero,r',
    ev_map,m.J_eq,map_mul,map_mul,F0,ev_map,ev_map,σ,m.H_eval,m.H_eval,t']

lemma good_wing : m.wing.Good where
  core := m.good_geo
  center := m.center
  slides := m.slides
  monic := m.J_mon.map _
  sep := m.J_sep.map
  ne_speed s := (m.U_face s).symm ▸ (m.ok (B.base.pt s)).1
  wind := m.wind

lemma across_exists : ∃ f, D.out.Over m.geo.toStrip m.σ f :=
  D.out.exists_over _ _ fun s z h => ((m.good_g s z).mp h).2.1

def across : Pass m.geo.H D.out.total.H := pass m.across_exists.choose

lemma across_over : D.out.Over m.geo.toStrip m.σ m.across.toHom := m.across_exists.choose_spec
