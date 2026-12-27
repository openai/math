module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft.Hoist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WideBead

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft

open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} (B : HeadBead C) (P : Pool C) (V : Primary)

lemma boarding (hd : Disjoint B.supp P.supp) :
    ∃ k : Knot B.S (P.N V).rational (B.bead.N V).rational, k.Tight ∧
      ∀ p v, (Knot.waist _ _).map (k.push (C.R.af p)) (𝟙 _) ((P.jetN V p).col v) =
        (B.bead.jetN V p).col v := by
  let Q (_ : Unit) := P
  have l := Budget.light_basic (0 : Unit → ℝ)
  have h : Towed (.basic 0) (bead V (fun _ : Unit => B.bead)) :=
    bead_towed V B.bead.toSpec (fun _ : Unit => B.bead.x) 1
  obtain ⟨k,t,_,_,c⟩ := hoist (A := bead V (fun _ : Unit => B.bead))
    (fun _ => B.reserve.countable_supp.mono B.subset)
    (((B.bead.toSpec.shows_S C).reindex (fun _ : Unit => B.bead.x)).map C.R.W.aAQHom
      (fun _ _ => C.R.aAQ_mem_aqSupport.mpr))
    (((B.bead.toSpec.shows_N C V).reindex (fun _ : Unit => B.bead.x)).map C.R.W.aAQHom
      (fun _ _ => C.R.aAQ_mem_aqSupport.mpr))
    l h Q (fun _ => hd.mono_left B.subset)
  exact ⟨_, t (), c ()⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft
