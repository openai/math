module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Auxiliary
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.FilteredComparison
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Residue
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Coinvariants
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality

/-!
# Scalar detection on coinvariants
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

open Availability Function

section
variable {k I J L : Type} [Field k] [CharZero k] [Fintype I] [Fintype J] [Fintype L]
variable {A : Coeff k I}

lemma horizontal_of_epi {q : Matrix J I k} {f : Matrix L J k}
    {B : Coeff k J} {C : Coeff k L}
    (hq : Horizontal A B q) (epi : Surjective q.mulVec) (h : Horizontal A C (f*q)) :
    Horizontal B C f :=
  horizontal_iff.mpr fun D v => by
    obtain ⟨w,rfl⟩ := epi v
    rw [hq.covK_mulVec, mulVec_mulVec, mulVec_mulVec, h.covK_mulVec]

lemma horizontal_cok {C : Matrix I I k} (c : Horizontal A A C)
    {q : Matrix J I k} (hq : Exact C.mulVec q.mulVec) :
    ∃ B : Coeff k J, Horizontal A B q := by
  have p (D : Derivation ℚ k k) : (q * A D - q.map D) * C = 0 := by

    have e : (q*C).map D = q.map D * C + q * C.map D := by
      ext; simp [mul_apply,D.leibniz,Finset.sum_add_distrib,mul_comm]
    rw [Matrix.sub_mul, Matrix.mul_assoc, eq_sub_iff_add_eq.mpr (c D),
        Matrix.mul_sub, ← Matrix.mul_assoc, mat_exact_mul hq, Matrix.zero_mul]
    rw [sub_sub, add_comm, ← e, mat_exact_mul hq]
    simp
  choose B h using fun D => factor_cok hq (p D)
  exact ⟨B,fun D => eq_sub_iff_add_eq.mp (h D)⟩

end

namespace RealizationRules

variable {R : Diagram} [CharZero R.K]
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
variable {S : RealizationRules R} {X : FilteredComparison R J} {Z : FilteredComparison R I}

/-- Using detection once we can realize the arc flags. -/
public lemma route (p₀ : R.Pick)
    (h : S.On X) {π u} (proj : Z.To X π) (i : (FilteredComparison.unit R).In X u)
    {m} (D : S.arena.CompatibleOperator m) {C N} (residueCompatibility : ResidueCompatibility Z.snap C N)
    (hc : Horizontal Z.conn Z.conn C) (kill : π*C = 0)
    {n : ℤ} (le : m ≤ n) {F} (det : Detects C π F n) (double : Doubles F)
    (lr : ∀ c, S.LR Z.snap (F c)) (arc : ∀ c d, (F c).Griff (covL Z.conn d)) :
    D.mat h.scene = D.scalar • (1 : Matrix J J _) := by
  obtain ⟨r,Y,q,eq,hq,gq,s⟩ := residueCompatibility.quotient p₀
  obtain ⟨B,hb⟩ := horizontal_cok hc hq
  obtain ⟨f,fq⟩ := factor_cok hq kill
  have l c := S.lr_map gq eq (lr c)
  have g c d := (arc c d).map (hb.covL_mulVec d)
  let E : S.arena.FlagObject (Fin r) := ⟨⟨Y,s⟩,B,_,l 0,g 0⟩
  exact D.routed ⟨i.goodMap,i.horizontal⟩ i.mono le det double (E := E)
    ⟨desc_good gq eq (fq.symm ▸ proj.goodMap), horizontal_of_epi hb eq (fq.symm ▸ proj.horizontal)⟩
    eq hq fq (fun c => ⟨l c,g c⟩)

end RealizationRules
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
