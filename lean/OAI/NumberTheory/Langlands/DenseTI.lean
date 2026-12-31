module

public import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT
public import OAI.NumberTheory.Langlands.TransformationBasic
public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Extending TI along subquotient density

Two exact tensor functors to a tensor-exact category. Monoidality of
a natural isomorphism can be checked after precomposition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable {N M A : Ac} [Tensor N] [Tensor M] [Tensor A]
  [Abel M] [Abel A] [TensorExact M] [TensorExact A]
  {m : TFun N M} {F G : TFun M A}

private theorem mulDense (d : m.SubquotDense) (f : F.Exact) (g : G.Exact)
    (s : AI F.toAF G.toAF)
    (h : ∀ X Y, (F.mul (m X) (m Y)).hom ≫ₐ (s.app _).hom =
      (s.app (m X)).hom ⊗ₐ (s.app (m Y)).hom ≫ₐ (G.mul (m X) (m Y)).hom)
    (X Y : M) :
    (F.mul X Y).hom ≫ₐ (s.app _).hom =
      (s.app X).hom ⊗ₐ (s.app Y).hom ≫ₐ (G.mul X Y).hom := by
  obtain ⟨U,P,i,p,hi,hp⟩ := d X
  obtain ⟨V,Q,j,q,hj,hq⟩ := d Y
  have h' : (F.mul P Q).hom ≫ₐ (s.app _).hom =
      (s.app P).hom ⊗ₐ (s.app Q).hom ≫ₐ (G.mul P Q).hom := by
    apply (g.map_monic (hi.tensor hj)).cancel.mp
    rw [Mor.seq_assoc, ← s.natural, ← raₐ% F.mul_nat, h,
      ← Mor.seq_assoc, ← tMap_seq, s.natural, s.natural, tMap_seq,
      Mor.seq_assoc, G.mul_nat, Mor.seq_assoc]
  apply ((f.map_epic hp).tensor (f.map_epic hq)).cancel.mp
  rw [raₐ% F.mul_nat, s.natural, ← Mor.seq_assoc, h', Mor.seq_assoc,
    ← G.mul_nat, ← Mor.seq_assoc, ← tMap_seq, ← s.natural, ← s.natural,
    tMap_seq, Mor.seq_assoc]

namespace AF.SubquotDense

/-- Upgrade an AI to a TI if it restricts correctly to the dense subcategory. -/
def liftTI (d : m.SubquotDense) (f : F.Exact) (g : G.Exact)
    (i : TI (m.seq F) (m.seq G)) (s : AI F.toAF G.toAF)
    (h : ∀ X, s.app (m X) = i.app X) :
    TI F G where
  toAI := s
  mul := by
    apply mulDense d f g s
    intro X Y
    apply (G.iso (m.mul X Y)).hom_monic.cancel.mp
    rw [Mor.seq_assoc, AF.iso_hom, ← s.natural, ← Mor.seq_assoc, h,h,h,Mor.seq_assoc _ (G.mul _ _).hom]
    exact i.mul ..
  unit := by
    apply (G.iso m.unit).hom_monic.cancel.mp
    rw [Mor.seq_assoc, AF.iso_hom, ← s.natural, ← Mor.seq_assoc, h]
    exact i.unit

/-- Lift a cut-preserving tensor isomorphism. -/
theorem exists_ti (d : m.SubquotDense) (f : F.Exact) (g : G.Exact)
    (i : TI (m.seq F) (m.seq G))
    (h : ∀ {X} (p : Sb (m X)), (i.app X).hom.push (F.sub p) = G.sub p) :
    ∃ s : TI F G, ∀ X, s.app (m X) = i.app X := by
  obtain ⟨s,hs⟩ := d.exists_ai f g i.toAI h
  exact ⟨d.liftTI f g i s hs, hs⟩

end AF.SubquotDense

end OAI.NumberTheory.Langlands
