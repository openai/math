module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Hall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz.Crossing


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
open _root_.CategoryTheory CategoryTheory Log Pack

variable (C : Context) (V : Primary)
open scoped _root_.Matrix ComplexConjugate

abbrev input (z : Duo C) := cloth (D C V) (S C) z
abbrev output (z : Duo C) := cloth (S C) (D C V) z

private lemma step (j : (w C).Ticket V) :
    ∃ F : ∀ z, input C V z ⟶ output C V z,
      C.R.W.plotAQ.Shows (.basic 0) (fun z => C.R.paletteAQ.live z.supp) F ∧
      ∀ z, Loom z (D C V) (S C) (S C) (D C V)
        (fun i k => (w C).moveMatrix j ((z,i),k)) (F z).matrix :=
  weave (a := D C V) (b := S C) (c := S C) (d := D C V)
    ((w C).moveVP j).raw (((w C).moveVP j).shows (DS C V) (SD C V))

open Proj.Hom

lemma leap :
    ∃ f : ∀ z : Duo C, (z.P.D V).rational ⟶ (z.Q.D V).rational,
      C.R.W.plotAQ.Shows (.basic 0) (fun z => C.R.paletteAQ.live z.supp) f ∧
      ∀ z, Double.Step V z.P z.Q (f z) := by
  obtain ⟨j⟩ := (w C).ticket V
  obtain ⟨F,h,b⟩ := step C V j
  refine ⟨_, shows_peel (peelR V) (peelL V) h, fun z => ⟨fun p x => ?_, fun x hx => ?_⟩⟩
  · have g := (b z).change (vertical C p)
    have s := Thread.id z.Q ((vertical C p).out (S C))
    have t := Thread.id z.P ((vertical C p).out (S C))
    have e := (((jet z.P V p x).prod (z := z) s).comp g).eq (t.prod (jet z.Q V p x))
      (full ..) (fun i k => (w C).jet_move j _ p x)
    exact ext_matrix (erase _ _ _ (simple' z.P (vertical C p)).one (simple' z.Q _).one _ _ e)
  · have g := (b z).change (arch C)
    have s := Thread.id z.Q ((arch C).out (S C))
    have t := Thread.id z.P ((arch C).out (S C))
    have e := (((period z.P V x).prod (z := z) s).comp g).eq (t.prod (period z.Q V x))
      (full ..) (fun i k => (w C).period_move j _ (.inl rfl) (.inl rfl) x hx)
    exact ext_matrix (erase _ _ _ (simple' z.P (arch C)).one (simple' z.Q _).one _ _ e)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
