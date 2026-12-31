module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormRealize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.AF.AFIso
import OAI.NumberTheory.Langlands.BipSeq

/-!
# Pairing two realizations

Two realizations over a generic functor `F` and its postcomposition `F.seq g`
canonically pair some forms along `g`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BipForms

open scoped Ac

variable {R S : Arith} {C : Ac} {F : AF C R.G} {g : AF R.G S.G}
  (P : BipForms F) (Q : BipForms (F.seq g))

/-- Pair any simultaneous reframes of `P` and `Q`. -/
def pair : Pairing R S g :=
  fun _ L L' => ∃ X e, (P.form X).reframe e = L ∧ (Q.form X).reframe (g.iso e) = L'

theorem pair_form (X : C) : P.pair Q _ (P.form X) (Q.form X) :=
  ⟨X, .refl _, Form.reframe_refl _, by rw [AF.iso_refl]; exact Form.reframe_refl _⟩

theorem pair_reframe {X Y} {L L'} (h : P.pair Q X L L') (e : IsoA X Y) :
    P.pair Q Y (L.reframe e) (L'.reframe (g.iso e)) := by
  obtain ⟨A, d, rfl, rfl⟩ := h
  exact ⟨A, d.trans e, Form.reframe_trans .., by rw [AF.iso_trans, Form.reframe_trans]⟩

theorem pair_additive : (P.pair Q).Additive := by
  rintro X Y _ _ _ _ ⟨A, e, rfl, rfl⟩ ⟨B, d, rfl, rfl⟩
  refine ⟨bip A B, (F.bipIso A B).trans (bip.iso e d), ?_, ?_⟩
  · rw [Form.reframe_trans, reframe_bipIso, Form.bip_reframe]
  · have hn : (g.iso (bip.iso e d)).trans (g.bipIso X Y) =
        (g.bipIso (F A) (F B)).trans (bip.iso (g.iso e) (g.iso d)) :=
      IsoA.ext (g.bipIso_natural _ _)
    symm
    rw [Form.reframe_eq_iff_reframe_symm, IsoA.symm_symm, ← Form.reframe_trans,
      AF.iso_trans, IsoA.trans_assoc, hn, ← IsoA.trans_assoc, Form.reframe_trans,
      Form.bip_reframe]
    have hs : (F.seq g).bipIso A B =
        (g.iso (F.bipIso A B)).trans (g.bipIso _ _) :=
      AF.seq_bipIso _ _ _ _
    rw [← hs, reframe_bipIso]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BipForms

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {C : Ac} {R S : Arith}

/-- Pair associated to a comparison of two generic functors. -/
@[instance_reducible]
def pairAlong (F : AF C R.B) (G : AF C S.B) (g : AF R.G S.G)
    (i : AI ((F.seq R.gen).seq g) (G.seq S.gen)) : Pairing R S g :=
  (BipForms.of F).pair ((BipForms.of G).pre i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reform

open scoped Ac

variable {R S : Arith} {C : Ac} [Tensor C] {F : TFun C R.G} {g : TFun R.G S.G}
  (P : Reform F) (Q : Reform (F.seq g))

theorem pair_monoidal : (P.sums.pair Q.sums).Monoidal g.monoidal where
  unit := by
    refine ⟨tUnit C, F.unit.symm, ?_, ?_⟩ <;> dsimp only [sums]
    · rw [← P.unit, ← Form.reframe_trans, IsoA.self_trans_symm, Form.reframe_refl]
    · have hs : (F.seq g).unit = g.unit.trans (g.iso F.unit) := rfl
      rw [← Q.unit, ← Form.reframe_trans, hs, IsoA.trans_assoc, AF.iso_symm,
        IsoA.self_trans_symm, IsoA.trans_refl]
      rfl
  tensor := by
    rintro X Y _ _ _ _ ⟨A, e, rfl, rfl⟩ ⟨B, d, rfl, rfl⟩
    refine ⟨A ⊗ₒ B, (F.mul A B).symm.trans (e.tensor d), ?_, ?_⟩ <;> dsimp only [sums]
    · rw [← P.tensor, ← Form.reframe_trans, ← IsoA.trans_assoc, IsoA.self_trans_symm,
        IsoA.refl_trans, Form.tensor_reframe]
    · have hs : (F.seq g).mul A B = (g.mul (F A) (F B)).trans (g.iso (F.mul A B)) := rfl
      have hn : (g.mul (F A) (F B)).trans (g.iso (e.tensor d)) =
          ((g.iso e).tensor (g.iso d)).trans (g.mul X Y) :=
        IsoA.ext (g.mul_nat _ _).symm
      rw [← Q.tensor, ← Form.reframe_trans, hs, IsoA.trans_assoc, ← AF.iso_trans,
        ← IsoA.trans_assoc (F.mul A B), IsoA.self_trans_symm, IsoA.refl_trans, hn,
        Form.tensor_reframe, ← Form.reframe_trans]
      rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reform

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith} {C : Ac}

namespace AddMap

variable (m : AddMap R S) {A B : R.B}

theorem bundleAF_gen_map (f : Mor A B) :
    S.gen.map (m.bundleAF.map f) = m.g.map (R.gen.map f) :=
  m.bundle_map _ _ _

variable (F : AF C R.B)

/-- Lifting a generic comparison under a map of arithmetics. -/
theorem liftAI (G : AF C S.B)
    (i : AI ((F.seq R.gen).seq m.g) (G.seq S.gen))
    (h : ∀ X, (m.form (R.genForm (F X))).reframe (i.app X) = S.genForm (G X)) :
    ∃ j : AI (F.seq m.bundleAF) G, ∀ X, S.gen.iso (j.app X) = i.app X := by
  let k : AI ((F.seq m.bundleAF).seq S.gen) (G.seq S.gen) :=
    { app := i.app
      natural := fun f => (congrArg (· ≫ₐ _) (m.bundleAF_gen_map _)).trans (i.natural f) }
  apply exists_bundle_ai _ _ k
  intro X
  have hform : m.form (R.genForm (F X)) = S.genForm ((F.seq m.bundleAF) X) :=
    m.form_bundle _
  rw [← hform]
  exact h X

end AddMap

variable [Tensor C]

namespace TMap

variable (m : TMap R S) {A B : R.B}

theorem bundleT_gen_map (f : Mor A B) :
    S.gen.map (m.bundleT.map f) = m.g.map (R.gen.map f) :=
  m.bundle_map _ _ _

theorem bundleT_gen_iso (e : IsoA A B) :
    S.gen.iso (m.bundleT.iso e) = m.g.iso (R.gen.iso e) :=
  IsoA.ext (m.bundleT_gen_map _)

theorem bundleT_gen_mul (A B : R.B) :
    S.gen.iso (m.bundleT.mul A B) = m.gT.mul (R.gen A) (R.gen B) :=
  IsoA.ext (m.mul_hom ..)

theorem bundleT_gen_unit : S.gen.iso m.bundleT.unit = m.gT.unit :=
  IsoA.ext m.unit_hom

variable (F : TFun C R.B)

theorem seq_bundleT_seq_mul (X Y : C) :
    ((F.seq m.bundleT).seq S.genT).mul X Y = ((F.seq R.genT).seq m.gT).mul X Y := by
  rw [seq_genT_mul]
  change S.gen.iso ((m.bundleT.mul (F X) (F Y)).trans (m.bundleT.iso (F.mul X Y))) =
    (m.gT.mul _ _).trans (m.g.iso ((F.seq R.genT).mul X Y))
  rw [AF.iso_trans, bundleT_gen_mul, bundleT_gen_iso, seq_genT_mul]
  rfl

theorem seq_bundleT_seq_unit :
    ((F.seq m.bundleT).seq S.genT).unit = ((F.seq R.genT).seq m.gT).unit := by
  rw [seq_genT_unit]
  change S.gen.iso (m.bundleT.unit.trans (m.bundleT.iso F.unit)) =
    m.gT.unit.trans (m.g.iso (F.seq R.genT).unit)
  rw [AF.iso_trans, bundleT_gen_unit, bundleT_gen_iso, seq_genT_unit]

/-- Lifting a generic comparison under a map of arithmetics. -/
theorem liftTI (G : TFun C S.B)
    (i : TI ((F.seq R.genT).seq m.gT) (G.seq S.genT))
    (h : ∀ X, (m.form (R.genForm (F X))).reframe (i.app X) = S.genForm (G X)) :
    ∃ j : TI (F.seq m.bundleT) G, ∀ X, S.gen.iso (j.app X) = i.app X := by
  let k : TI ((F.seq m.bundleT).seq S.genT) (G.seq S.genT) :=
    { app := i.app
      natural := fun f => (congrArg (· ≫ₐ _) (m.bundleT_gen_map _)).trans (i.natural f)
      mul X Y := by rw [seq_bundleT_seq_mul]; exact i.mul X Y
      unit := by rw [seq_bundleT_seq_unit]; exact i.unit }
  apply exists_bundle_ti _ _ k
  intro X
  have hform : m.form (R.genForm (F X)) = S.genForm ((F.seq m.bundleT) X) :=
    m.form_bundle _
  rw [← hform]
  exact h X

end TMap

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {C : Ac} {R S : Arith}

section Add

variable (F : AF C R.B) (G : AF C S.B) (g : AF R.G S.G)
  (i : AI ((F.seq R.gen).seq g) (G.seq S.gen))

theorem pairAlong_additive : (pairAlong F G g i).Additive :=
  BipForms.pair_additive _ _

theorem pairAlong_at (X : C) :
    pairAlong F G g i _ (R.genForm (F X)) ((S.genForm (G X)).reframe (i.app X).symm) :=
  BipForms.pair_form ..

theorem pairAlong_dom_all (hF : F.EssSurj) {X} (L : Form X) :
    (pairAlong F G g i).dom X L := by
  obtain ⟨A, ⟨e⟩⟩ := hF L.rep
  exact ⟨_, A, R.gen.iso e, (R.reframe_gen_iso e).trans L.form_rep, rfl⟩

theorem AddOver.liftAI (m : AddOver R S g) (h : m.map.Agrees (pairAlong F G g i)) :
    ∃ j : AI (F.seq m.map.bundleAF) G, ∀ X, S.gen.iso (j.app X) = i.app X :=
  m.map.liftAI F G i fun X =>
    (Form.reframe_eq_iff_reframe_symm _).mpr (h (pairAlong_at _ _ _ _ X)).symm

end Add

variable [Tensor C] (F : TFun C R.B) (G : TFun C S.B) (g : TFun R.G S.G)
  (i : TI ((F.seq R.genT).seq g) (G.seq S.genT))

theorem pairAlong_monoidal :
    (pairAlong F.toAF G.toAF g.toAF i.toAI).Monoidal g.monoidal :=
  Reform.pair_monoidal (g := g) (Reform.of F) ((Reform.of G).pre i)

theorem TOver.liftTI (m : TOver R S g)
    (h : m.map.Agrees (pairAlong F.toAF G.toAF g.toAF i.toAI)) :
    ∃ j : TI (F.seq m.map.bundleT) G, ∀ X, S.gen.iso (j.app X) = i.app X :=
  m.map.liftTI F G i fun X =>
    (Form.reframe_eq_iff_reframe_symm _).mpr (h (pairAlong_at _ _ _ _ X)).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
