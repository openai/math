module

public import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.Naturals
public import OAI.NumberTheory.Langlands.MonoidalStructure
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TensorTransformations
import OAI.CategoryTheory.Langlands.TensorTransfer.TransferSeed
import OAI.NumberTheory.Langlands.BiAF.BiPre

/-!
# Promoting a functor through probes

Criterion: coverage through generator arrows becoming epic after the functor;
extension of natural transformations in a class containing the needed functors.
-/

public section

namespace OAI.CategoryTheory.Langlands.TensorTransfer

open NumberTheory.Langlands

open scoped Ac

theorem promote {C D E : Ac} [Tensor C] [Tensor D] [Tensor E]
    [Abel E] [TensorRightExact E] {P : AF D E → Prop}
    (i : TFun C D) (F : TFun C E) {G : AF D E}
    (e : AI (i.toAF.seq G) F.toAF)
    (h : i.toAF.ExtendsNaturals P)
    (k : ∀ X, ∃ x, ∃ p : Mor (i x) X, (G.map p).Epic)
    (sl : ∀ X, P (G.seq (tLeft (G X))))
    (sr : ∀ X, P (G.seq (tRight (G X))))
    (tl : ∀ X, P ((tLeft X).seq G))
    (tr : ∀ X, P ((tRight X).seq G)) :
    ∃ (m : G.Monoidal) (a : TI (i.seq m.promote) F), a.toAI = e := by
  have hd : Nonempty (DraftLift i F e) := by
    refine exists_draftLift i F e (lift₂ h _ ?_ ?_ tl tr) <;> intro X
    · rw [BiAF.pre_left]; exact sl X
    · rw [BiAF.pre_right]; exact sr X
  obtain ⟨d⟩ := hd
  let m := d.ofProbes k
  have hx (x y : C) :
      ((i.seq m.promote).mul x y).hom ≫ₐ (e.app (x ⊗ₒ y)).hom =
        (e.app x).hom ⊗ₐ (e.app y).hom ≫ₐ (F.mul x y).hom :=
    (Mor.seq_assoc _ _ _).trans (d.mul_compat x y)
  have hu : (i.seq m.promote).unit.hom ≫ₐ (e.app (tUnit C)).hom = F.unit.hom :=
    (Mor.seq_assoc _ _ _).trans d.unit_compat
  exact ⟨m, ⟨⟨e, hx⟩, hu⟩, rfl⟩

end OAI.CategoryTheory.Langlands.TensorTransfer
