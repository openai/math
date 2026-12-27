module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Stave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Heads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Fringe

/-!
# Pair projection at meromorphic vertex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
open _root_.CategoryTheory CategoryTheory Limits
open Rope P3.Paired Shore SharedCat Rec

variable (B : Basin) {S : Set Nat.Primes} {Y : Primary}
  {C : Type*} [Category.{1} C] [Abelian C]
  (J : Fog B.R ⥤ C) [J.Additive] (x : Guarded S) (y : Entry S Y)

lemma pipe_epic : (B.wrap x y (spring J S)).Epic := by
  apply B.wrap_epic
  intro _ _ f h
  have := Restrict.waters_crest J f h
  exact inferInstanceAs (Epi (Pro.const.map ((Restrict.waters J S).map f)))

abbrev qPipe : (B.wrap x y (spring J S)).complex ⟶ pipe J (B.enter x y) :=
  B.project x y _ _ (B.pipe_epic J x y) (pipeSlots J (B.enter x y)).sum

lemma qi_pipe : QuasiIso (B.qPipe J x y) := by
  unfold qPipe
  exact inferInstanceAs (QuasiIso (B.project x y _ _ (B.pipe_epic J x y) _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
