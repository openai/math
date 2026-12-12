module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.HodgeStructure
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.IntegralFlags
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Integral adapted coordinates

Application of prior integral fittings. In particular this uses
the release's lattice adaptation for MHS; the combination with
split quotient is as in Narrow/JacksProof.fit (we don't need the
generality of Jacks, and for imports route through PeriodBounds).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Operator

open Pink

variable {J S B : PointedDomain} (d : Score J S B)

local notation "ic" => Int.castRingHom ℂ

/-- Integral coin with weights adapted. -/
structure IntegralCoordinates [HodgeRealization] extends RateQuotient d where
  row : Matrix t (space B) ℤ
  column : Matrix (space B) t ℤ
  one : row * column = 1
  price : row.map ic = β
  cost : column.map ic = α
  wt : t → ℤ
  adapted (x p v) : v ∈ (toRateQuotient.fiber x).W p ↔ ∀ i, p < wt i → v i = 0

section
open PeriodBounds.SchwarzBounds

private structure TensorArrays where
  t : FI
  A : Matrix t (space B) ℤ
  B' : Matrix (space B) t ℤ
  eq : A * B' = 1
  ker : (A.map ic).mulVecLin.ker = d.U.N.mulVecLin.range

private lemma mold : Nonempty (TensorArrays d) := by
  obtain ⟨p,r,s,k⟩ := d.U_Q.definedOver_range.exists_msurj_ker (Fintype.card_fin _).symm
  obtain ⟨p,rfl⟩ := isRationalPoint_matrix_iff_range.mp r
  obtain ⟨g,A,B,h,e⟩ := LatticeSplittings.split_epi p ((surjective_mulVec_map_iff ..).mp s)
  refine ⟨⟨FI.of _,A,B,h,?_⟩⟩
  let σ := algebraMap ℚ ℂ
  have e' : A.map ic = (GeneralLinearGroup.map σ g).val * p.map σ := by
    change _ = g.val.map σ * p.map σ
    rw [← Matrix.map_mul,e]
    ext
    exact (map_intCast σ _).symm
  rw [e', mat_ker_mul_of_injective]
  · exact k
  · exact minj_gl _

variable {d}

private lemma TensorArrays.rat (m : TensorArrays d) : IsRationalPoint ℚ (m.A.map ic) := by
  intro σ _
  ext
  exact map_intCast σ _

private lemma TensorArrays.split (m : TensorArrays d) : m.A.map ic * m.B'.map ic = 1 := by
  rw [← Matrix.map_mul,m.eq,Matrix.map_one ic (map_zero ic) (map_one ic)]

private lemma TensorArrays.surj (m : TensorArrays d) : Function.Surjective (m.A.map ic).mulVec :=
  mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,m.split⟩

private abbrev TensorArrays.coin (m : TensorArrays d) : RateQuotient d :=
  ⟨m.t,_,_,m.rat,m.split,m.ker,_,(d.desc _ m.rat m.surj m.ker).choose_spec⟩

variable (d)

theorem integralCoordinates [HodgeRealization] : Nonempty (IntegralCoordinates d) := by
  obtain ⟨m⟩ := mold d
  obtain ⟨g,w,h⟩ := LatticeSplittings.adapt (m.coin.fiber d.star)
  let n : TensorArrays d := {
    t := m.t
    A := g.val * m.A
    B' := m.B' * g⁻¹.val
    eq := by rw [Matrix.mul_assoc,← Matrix.mul_assoc m.A,m.eq,Matrix.one_mul,Units.mul_inv]
    ker := by
      rw [Matrix.map_mul,mat_ker_mul_of_injective]
      · exact m.ker
      · exact minj_gl (GeneralLinearGroup.map ic g)
  }
  refine ⟨⟨n.coin,n.A,n.B',n.eq,rfl,rfl,w, fun x p v => ?_⟩⟩
  rw [← n.coin.map_W]
  rw [d.sound_W,← d.sound_W _ d.star]
  have e : n.coin.β = (GeneralLinearGroup.map ic g).val * m.coin.β :=
    Matrix.map_mul (L:=g.val) (M:=m.A) (f:=ic)
  rw [e,mulVecLin_mul,Submodule.map_comp,m.coin.map_W]
  exact h p v
end
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
