module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistCoprimeFactors
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoordinateMap
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.CurveFamily

/-!
# Derivatives in the boundary and scaling directions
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

lemma axis : CoordinateMap m.σ i₀ where
  inj := fun _ _ h => Option.some.inj (Option.some.inj (Option.some.inj h))
  coord j := hall_ext fun s => congrFun (m.coord s) j

lemma edge_r {s : B.H.Pt} : Edge s ↔ s m.r = 0 := by
  rw [r,map_mul,mul_eq_zero,or_iff_right (m.ok s).1]; rfl

def ScalingDir (a : BedIx ι) : Prop := a = none ∨ a = some u

omit [FiniteDimensional ℚ E] [Fintype ι] in
lemma off {a : BedIx ι} (h : ScalingDir a) : a ∉ Set.range i₀ := by
  rcases h with rfl|rfl <;> rintro ⟨_,h⟩ <;> cases h

lemma dF {a} (h : ScalingDir a) : B.lineD (some a) m.F = 0 := m.axis.lineD_off (off h) _

lemma dT {a} (h : ScalingDir a) : B.partialD a m.T = 0 := by
  classical
  rw [T,Plain.partialD_X,ite_eq_right]
  rcases h with rfl|rfl <;> simp [t,u]

lemma dH {a} (h : ScalingDir a) : B.lineD (some a) m.H = 0 := by
  simp only [H,Plain.lineD_some,Derivation.leibniz,polyD_X,polyD_C,m.dT h,
    map_sub,Derivation.map_algebraMap,map_zero,sub_self,smul_zero,add_zero]

lemma dH0 {a} (h : ScalingDir a) : B.lineD (some a) m.H0 = 0 := by
  simp [H0,Derivation.leibniz,m.dF h,m.dH h]

lemma dr_w : B.partialD none m.r = m.U := by
  classical
  simp [r,U,Derivation.leibniz,Plain.partialD_X]

lemma dr_u : B.partialD (some u) m.r = B.X none := by
  classical
  simp [r,U,Derivation.leibniz,Plain.partialD_X]

lemma dr_off {a} (h : ¬ ScalingDir a) : B.partialD a m.r = 0 := by
  classical
  obtain ⟨w,u⟩ := not_or.mp h
  simp [r,U,Derivation.leibniz,Plain.partialD_X,Ne.symm w,Ne.symm u]

lemma dn (a) : B.lineD (some a) m.n₁ = - C (B.partialD a m.r) := by
  simp [n₁,Plain.lineD_some,polyD_X,polyD_C]

lemma dA_edge {s : B.H.Pt} (hs : Edge s) :
    (B.lineD (some (some u)) m.A).map s.toRingHom = 0 := by
  classical
  simp only [A,N,Derivation.leibniz,Plain.lineD_X,m.dn,m.dH (Or.inr rfl),
    smul_eq_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_neg,map_C,m.dr_u,
    show s.toRingHom (B.X none) = 0 from hs]
  simp

lemma dg_edge {s : B.H.Pt} (hs : Edge s) :
    (B.lineD (some (some u)) m.g).map s.toRingHom = 0 := by
  rw [g,Derivation.leibniz,m.dF (Or.inr rfl),smul_zero,add_zero,smul_eq_mul,
    Polynomial.map_mul,m.dA_edge hs,mul_zero]

lemma H_map (s : B.H.Pt) :
    m.H.map s.toRingHom = (X - C (m.p : ℂ)) * (X - C (m.q : ℂ)) * (X - C (s m.T)) := by
  simp only [H,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,cast_q]
  rfl

structure Same (s v : B.H.Pt) : Prop where
  old : m.σ.pt s = m.σ.pt v
  time : s m.T = v m.T
  moving : s m.r = v m.r

namespace Same
variable {m} {s v : B.H.Pt} (e : m.Same s v)
include e

lemma same_F : m.F.map s.toRingHom = m.F.map v.toRingHom := by
  rw [F,Polynomial.map_map,Polynomial.map_map]
  exact congrArg (fun x : P.H.Pt => D.full.poly.map x.toRingHom) e.old

lemma same_N : m.N.map s.toRingHom = m.N.map v.toRingHom := by
  simp -index only [N,n₁,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,H_map,e.time,
    show s.toRingHom m.r = v.toRingHom m.r from e.moving]

lemma same_A : m.A.map s.toRingHom = m.A.map v.toRingHom := by
  rw [A,Polynomial.map_mul,Polynomial.map_mul,map_X,map_X,e.same_N]

lemma same_g : m.g.map s.toRingHom = m.g.map v.toRingHom := by
  rw [g,Polynomial.map_mul,Polynomial.map_mul,e.same_F,e.same_A]
