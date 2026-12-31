module

public import OAI.NumberTheory.Langlands.AF.Bi
public import OAI.NumberTheory.Langlands.ActionA.Measured
public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
import OAI.NumberTheory.Langlands.AF.Lift
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ActionA

open CategoryTheory.Langlands

open scoped Ac

open AF AF.BiLink

variable {A B C : Ac} [Tensor A] [Tensor B]

private def associator (S : ActionA C A) : Assoc S.toBiAF (tensorBi A) :=
  ⟨S.assoc, S.assoc_nat⟩

private def runit (S : ActionA C A) : AI (S.right (tUnit A)) (AF.id C) :=
  ⟨S.unit, S.unit_nat⟩

private def lunit (A : Ac) [Tensor A] : AI ((tensorBi A).left (tUnit A)) (AF.id A) :=
  ⟨tLUnit, tLUnit_nat⟩

variable [Abel C] [Measured C] [Abel B] [Measured B] [TensorMeasured B]

private def tensorLink (i : TFun A B) :
    BiLink i.toAF i.toAF i.toAF (tensorBi A) (tensorBi B) :=
  ⟨i.mul, i.mul_nat, (regular_isMeasured B).left_exact, (regular_isMeasured B).right_exact⟩

private theorem self : (AF.id C).ExtendsNaturals (E := C) Scalable where
  ext _ _ _ _ _ _ h := AT.ext h
  lift _ _ _ _ α := ⟨⟨α.app, α.natural⟩, fun _ => rfl⟩

variable (S : ActionA C A) (i : TFun A B)

/-- Extend a module action along a scalar functor having the universal property
of generating the larger scalar category, provided mixed ranks scale correctly
for this action. -/
theorem extendScalars (hi : i.toAF.CanExtend C)
    (hl : ∀ X ⦃a b⦄ (f : Mor a b),
      (len C).rk ((S.left X).map f) = len C X * (len B).rk (i.map f))
    (hr : ∀ a, (S.right a).Exact) :
    ∃ U : ActionA C B, U.IsMeasured ∧ Nonempty (S.ModData (U.restrict i) (AF.id C)) ∧
      (S.Coherent → U.Coherent) := by
  obtain ⟨T, ht, ht', ⟨e⟩⟩ := hi.bi S.toBiAF hl hr
  let w : BiLink (AF.id C) i.toAF (AF.id C) S.toBiAF T :=
    ⟨e.app, e.natural, fun _ => (ht _).exact, fun _ => (ht' _).exact⟩
  have hB := regular_isMeasured B
  obtain ⟨a, ha⟩ := w.lift_assoc (tensorLink i) self hi.naturals
    ⟨fun _ => ⟨_, ht _⟩, fun _ => ⟨_, ht' _⟩⟩
    ⟨fun _ => ⟨_, hB.left_scales _⟩, fun _ => ⟨_, hB.right_scales _⟩⟩ (associator S)
  let U : ActionA C B := {
    toBiAF := T
    assoc := a.app
    assoc_nat := a.natural
    unit X := (T.iso (IsoA.refl X) i.unit).trans ((w.app X _).trans (S.unit X))
    unit_nat := by
      intro X Y f
      have e' : T.map f (aid (i (tUnit A))) ≫ₐ (w.app Y _).hom =
          (w.app X _).hom ≫ₐ S.map f (aid _) := by
        rw [← i.map_aid]
        exact w.natural f (aid _)
      have k : T.map f (aid _) ≫ₐ T.map (aid _) i.unit.hom =
          T.map (aid _) i.unit.hom ≫ₐ T.map f (aid _) := by
        simp [← T.map_seq]
      dsimp only [IsoA.trans, BiAF.iso, IsoA.refl]
      rw [← Mor.seq_assoc, k, Mor.seq_assoc,
          ← Mor.seq_assoc _ _ (S.unit Y).hom, e', Mor.seq_assoc _ _ (S.unit Y).hom, S.unit_nat]
      simp only [Mor.seq_assoc]
  }
  refine ⟨U, ⟨fun _ => (ht _).exact, fun _ => (ht' _).exact, fun _ _ => (ht _).len_mul _⟩,
    ⟨⟨w.app, w.natural, ?_, ?_⟩⟩, ?_⟩
  · intro X y z
    change T.map _ (i.map (aid z)) ≫ₐ _ =
      ((a.app X (i y) (i z)).hom ≫ₐ T.map (aid X) (i.mul y z).hom) ≫ₐ _
    rw [i.map_aid, Mor.seq_assoc]
    exact ha ..
  · intro X
    change _ = T.map (aid X) i.unit.inv ≫ₐ T.map (aid X) i.unit.hom ≫ₐ
      (w.app X _).hom ≫ₐ (S.unit X).hom
    rw [← Mor.seq_assoc, ← T.map_seq, Mor.seq_aid, IsoA.inv_hom, T.map_aid, Mor.aid_seq]
    rfl
  · intro h
    have h0 : (AF.id C).SubquotDense := fun X =>
      ⟨X, X, _, _, (IsoA.refl X).hom_monic, (IsoA.refl X).hom_epic⟩
    have htensor : (tensorLink i).Compatible (tensorLink i)
        (associator (regular A)) (associator (regular B)) := i.assoc
    have hu : w.Unit i.unit (runit S) (runit U) := fun _ => rfl
    have hl : (tensorLink i).flip.Unit i.unit (lunit A) (lunit B) := i.lunit
    exact ⟨ha.pentagon htensor h0 hi.rank.subquot h.pentagon,
      ha.triangle hu hl h0 hi.rank.subquot h.triangle⟩

end OAI.NumberTheory.Langlands.ActionA
