module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Fibres
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WaltzCore

/-!
# The family of trial pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
open _root_.CategoryTheory CategoryTheory Log Pack

variable (C : Context)

abbrev room := (Bead.hub C).pull (fun j : Sample C => j.1.1.P.root j.1.2) (.basic 0)

abbrev hall : (room C).Along where
  loc j := j.1.1.Q.root j.2
  disjoint j := (thin j.1).mono_right (j.1.1.Q.root_subset j.2)

lemma bounded : (hall C).both.b.Bounded := by
  show (Budget.basic (fun _ : Sample C => 0)).Bounded
  exact Budget.bounded_basic_const _

abbrev w : (hall C).both.Waltz where
  a := ⟨(bounded C).light, (hall C).left, (), C.horiz, 1⟩
  b := ⟨(bounded C).light, (hall C).right, (), C.horiz, 1⟩
  apart := (hall C).apart
  disj := Set.disjoint_left.mpr fun _ ⟨i,hi⟩ ⟨_,e⟩ => (hall C).ne_top i (hi.trans e.symm)

lemma SD (X) : ((w C).tx.obj (w C).a.S ((w C).b.D X)).IsConcrete :=
  VP.IsConcrete.tensor _ (WX.beadVP_concrete ..) (WX.beadVP_concrete ..)

lemma DS (X) : ((w C).tx.obj ((w C).a.D X) (w C).b.S).IsConcrete :=
  VP.IsConcrete.tensor _ (WX.beadVP_concrete ..) (WX.beadVP_concrete ..)

lemma DD (X Y) : ((w C).tx.obj ((w C).a.D X) ((w C).b.D Y)).IsConcrete :=
  VP.IsConcrete.tensor _ (WX.beadVP_concrete ..) (WX.beadVP_concrete ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
