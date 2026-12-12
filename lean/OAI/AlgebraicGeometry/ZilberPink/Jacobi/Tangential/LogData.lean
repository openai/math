module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Tangential.Coordinates
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.MatrixHol
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.MatrixLocal

/-!
# Tangential log data
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B}

namespace GeometricPeriods
variable (k)

def res (x : k.C.T) := ∑ i, (k.rate i:ℂ) • k.P.A i x

def ink (x : k.C.T) (w : k.W) (i : k.P.I) :=
  (if i ∈ k.P.b then w i else (1:ℂ))⁻¹ • k.P.A i x

lemma qres {x : k.C.T} (hx : x ∈ k.P.U) : QMorphAt k.res x := by
  refine qmorphAt_matrix_iff.mpr fun i j => ?_
  simp only [res,Matrix.sum_apply,Matrix.smul_apply]
  exact QMorphAt.finset_sum _ (fun t _ =>
    ((QMorph.const_qbar ⟨_,qbar.natCast_mem (k.rate t)⟩).qmorphAt _).mul (k.P.qA hx t i j))

lemma qink {x : k.C.T} {w : k.W} (hx : x ∈ k.P.U) (hw : ∀ i ∈ k.P.b, w i ≠ 0)
    (i : k.P.I) :
    QMorphAt (fun p => k.ink p.1 p.2 i) (x,w) := by
  refine qmorphAt_matrix_iff.mpr fun j t => ?_
  simp only [ink,Matrix.smul_apply,smul_eq_mul]
  refine QMorphAt.mul ?_ ((k.P.qA hx i j t).comp (x := (x,w)) (f:=Prod.fst) QMorphAt.id.fst)
  by_cases m : i ∈ k.P.b
  · simp only [ite_eq_left m]
    exact (QMorphAt.id.snd.apply i).inv (hw _ m)
  simp only [ite_eq_right m,inv_one]
  exact QMorph.one.qmorphAt _

lemma ink_griff {x : k.C.T} (hx : x ∈ k.P.U) (w : k.W) (i)
    (j t) (h : k.P.grade j < k.P.grade t - 1) : k.ink x w i j t = 0 := by
  rw [ink, Matrix.smul_apply,k.P.griff hx _ _ _ h,smul_zero]

lemma nil {x : k.C.T} {w : k.W} (h : k.Side x w) : IsNilpotent (k.res x) :=
  k.P.nil h.mem _ (by
    intro i hn
    have : k.rate i ≠ 0 := fun hz => hn (by rw [hz,Nat.cast_zero])
    exact ⟨(k.bound _).mp this, by rw [h.coord,zero_pow this,zero_mul]⟩)

lemma hol {x : B.dom} (m : k.C.p x ∈ k.P.U) :
    HolAt k.P.e x := regAt_matrix.mpr (k.P.hol m)

lemma eqvt {x : B.dom} (m : k.C.p x ∈ k.P.U) {g} (hg : g ∈ B.Γ) :
    k.P.e (B.act g x) = g.val.val * k.P.e x :=
  k.P.eqvt m ⟨_,B.Gamma_moves _ hg⟩ hg

end GeometricPeriods
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
