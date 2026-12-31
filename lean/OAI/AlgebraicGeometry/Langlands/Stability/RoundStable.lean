module

public import OAI.AlgebraicGeometry.Langlands.Stability.StabilityAPI
public import OAI.AlgebraicGeometry.Langlands.Stability.Leading
import OAI.AlgebraicGeometry.Langlands.Stability.Induction
import OAI.AlgebraicGeometry.Langlands.Stability.ConstTest
import OAI.AlgebraicGeometry.Langlands.Stability.RoundFits
import OAI.AlgebraicGeometry.Langlands.Stability.RoundLine
import OAI.AlgebraicGeometry.Langlands.Stability.Paint.Swatch

/-! Stability in the unit disc case. -/


noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Leading

variable {k K F : Type} [Field k] [IsAlgClosed k]
    [NormedField K] [IsAlgClosed K]
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [Algebra k K] [NormedAlgebra K F]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (h : Represents k K) {x : F} (g : Round K x) (hd : Dense (K⟮x⟯ : Set F))

include h g hd

section
variable (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K L] [NormedAlgebra F L] [IsScalarTower K F L]
    [FiniteDimensional F L]

lemma disc [Algebra k L] [IsScalarTower k K L] (cart : Cartesian F L) :
    ConstChart k K L ∧ Dense {t : L | Reduces p t} := by
  let := Algebra.compHom F (algebraMap k K)
  have : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k K F,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have : CharP k p := ⟨fun n => by
    rw [← (algebraMap k K).injective.eq_iff,map_natCast,map_zero,CharP.cast_eq_zero_iff K p]⟩
  obtain ⟨⟨_,paint,l⟩,v⟩ := line_above h g hd L
  obtain ⟨R,r⟩ := paint.sectionExists p l
  have lr := l.iso (paint.copy R r).symm
  have v' := v.extend L
  have d := round_dense r v' g hd cart
  obtain ⟨t,ht,f,-⟩ := lr.separating
  exact ⟨⟨R,r,span_dense r v' d,t,ht,f⟩,
    red_const r (essFiniteType_iff.mp lr.ft) d⟩
end

lemma disc_stable : Stable p (K := F)
    (fun L _ _ => FiniteDimensional F L ∧ Cartesian F L) := by
  constructor
  · intro L M _ _ _ _ _ _ _ _ _ _ _ a c
    have := a.1
    exact ⟨FiniteDimensional.trans F L M, a.2.trans c⟩
  · intro L M _ _ _ _ _ _ _ _ _ _ _ a w
    have := a.1
    let := NormedAlgebra.restrictScalars K F L
    have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let := Algebra.compHom L (algebraMap k K)
    have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : CharP L p :=
      CharP.of_ringHom_of_ne_zero (algebraMap K L) p (Fact.out : p.Prime).ne_zero
    exact w.of_reduces (disc p h g hd L a.2).2

include p in
public lemma round_curve (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K L] [NormedAlgebra F L] [IsScalarTower K F L]
    [FiniteDimensional F L] [Algebra k L] [IsScalarTower k K L] :
    ConstChart k K L := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap K F) p (Fact.out : p.Prime).ne_zero
  have self : Cartesian F F := ⟨LinearMap.id, rfl, fun _ => le_rfl⟩
  exact (disc p h g hd L
    ((disc_stable p h g hd).cartesian F L ⟨inferInstance,self⟩)).1

end OAI.AlgebraicGeometry.Langlands.Stability
