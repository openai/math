module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Over
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
public import OAI.CategoryTheory.Langlands.TensorResolveAPI.ResolveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ResolveLift
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport

/-!
# Lifting a functor on bundles to an arithmetic map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac

variable {R S : Arith}

theorem resolves_obj (R : Arith) : R.obj.Resolves where
  full := R.full_obj
  faithful := R.faithful_obj
  sub {X Y} f hf := by
    have : IsBundle (R.obj X) := Bundle.isBundle X
    have := IsBundle.of_monic hf
    exact ⟨Bundle.of Y, ⟨.refl _⟩⟩
  cover Y := by
    obtain ⟨X,f,h,hf⟩ := R.cover' Y
    have : IsBundle X := ⟨h⟩
    exact ⟨Bundle.of X,f,hf⟩

/-- Monoidal version of `genericIso`. -/
def genFiberTI (R : Arith) : TI (R.objT.seq R.ηT) R.genT where
  toAI := R.genericIso
  mul X Y := by
    change ((R.ηT.mul ..).hom ≫ₐ R.η.map (aid _)) ≫ₐ (R.ηT.mul ..).inv ≫ₐ _ = _ ≫ₐ aid _
    simp
    rfl
  unit := by
    change (R.ηT.unit.hom ≫ₐ R.η.map (aid _)) ≫ₐ R.ηT.unit.inv = aid _
    simp


section

variable {g : AF R.G S.G} {b : AF R.B S.B}

/-- The map realizes a bundle functor over the generic fiber comparison. -/
def AddMap.RealizesB (m : AddMap R S) (b : AF R.B S.B)
    (e : AI (b.seq S.gen) (R.gen.seq m.g)) : Prop :=
  ∀ X, (S.genForm (b X)).reframe (e.app X) = m.form (R.genForm X)

private def square (e : AI (b.seq S.gen) (R.gen.seq g)) :
    AI ((b.seq S.obj).seq S.η) (R.obj.seq (R.η.seq g)) :=
  (S.genericIso.pre b).trans (e.trans (R.genericIso.symm.post g))

private theorem is_bundle {c : AF R.C S.C}
    (k : AI (R.obj.seq c) (b.seq S.obj)) (X : R.C) [IsBundle X] :
    IsBundle (c X) := by
  let i : R.B := Bundle.of X
  have : IsBundle ((b.seq S.obj) i) := Bundle.isBundle _
  exact IsBundle.of_iso (k.app i)

private theorem realizes {m : AddOver R S g} {e : AI (b.seq S.gen) (R.gen.seq g)}
    (k : AI (R.obj.seq m.c) (b.seq S.obj))
    (h : ∀ X, m.fiber.app (R.obj X) = (S.η.iso (k.app X)).trans ((square e).app X)) :
    m.map.RealizesB b e := by
  intro X
  let Y : S.B := m.map.bundle X
  suffices (S.genForm (b X)).reframe (e.app X) = S.genForm Y from
    this.trans (m.map.form_bundle X).symm
  refine (S.reframe_genForm_eq_iff ..).mpr ⟨isoObj (X := b X) (Y := Y) (k.app X).symm,IsoA.ext ?_⟩

  let a := R.genericIso.app X
  let d := S.genericIso.app (b X)
  change d.inv ≫ₐ S.η.map (k.app X).inv ≫ₐ (m.fiber.app (R.obj X)).hom ≫ₐ g.map a.hom = _
  rw [h X]
  change d.inv ≫ₐ (S.η.iso (k.app X)).inv ≫ₐ ((S.η.iso (k.app X)).hom ≫ₐ d.hom ≫ₐ
    (e.app X).hom ≫ₐ (g.iso a).inv) ≫ₐ (g.iso a).hom = _
  simp only [Mor.seq_assoc, IsoA.inv_hom_seq, IsoA.inv_hom, Mor.seq_aid]

theorem exists_add_over (hg : g.Exact) (hb : R.obj.RelExact (b.seq S.obj))
    (e : AI (b.seq S.gen) (R.gen.seq g)) :
    ∃ m : AddOver R S g, m.map.RealizesB b e := by
  obtain ⟨c,hc,k,f,h⟩ := R.resolves_obj.lift_exact_over hb S.exact.rightExact
    (R.exact.seq hg).rightExact (square e)
  exact ⟨⟨c,f,hc,hg,fun {_} _ => is_bundle k _⟩, realizes k h⟩

end

theorem exists_t_over [TensorResolveAPI] {g : TFun R.G S.G} {b : TFun R.B S.B}
    (hg : g.Exact) (hb : R.obj.RelExact (b.toAF.seq S.obj))
    (e : TI (b.seq S.genT) (R.genT.seq g)) :
    ∃ m : TOver R S g, m.map.RealizesB b.toAF e.toAI := by
  let q := ((S.genFiberTI.pre b).trans (e.trans (R.genFiberTI.symm.post g))).copyEnds
    (TFun.seq_assoc ..).symm (TFun.seq_assoc ..)

  obtain ⟨c,hc,k,f,h⟩ := R.resolves_obj.lift_exact_over_t hb S.exact.rightExact
    (R.exact.seq hg).rightExact q
  let m : TOver R S g :=
    { toAddOver := ⟨c.toAF,f.toAI,hc,hg,fun {_} _ => is_bundle k.toAI _⟩
      tc := c.monoidal
      fiber_mul := fun X Y => by rw [← Mor.seq_assoc]; exact f.mul X Y
      fiber_unit := by rw [← Mor.seq_assoc]; exact f.unit }
  exact ⟨m, realizes (m := m.toAddOver) k.toAI h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
