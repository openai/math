module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedATLift
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareOps

/-! Lift additive isomorphisms under form generation. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedAddMap

open scoped Ac

variable {C : Ac} {R S : Arith} {F : AF C R.B} {G H : AF C S.B} {close : Bool}
  {m : BasedAddMap F G} {n : BasedAddMap F H}

private theorem wire_inv (m : BasedAddMap F G) (n : BasedAddMap F H) (e : AI G H) (X : C) :
    (m.wireG n e.hom).app X ≫ₐ (n.wireG m e.inv).app X = aid _ :=
  by simpa [wireG] using (((m.gAI.app X).trans (((e.post S.gen).app X).trans (n.gAI.app X).symm)).hom_inv)

private theorem lifted_inv [SquareAPI] (hf : F.FormGenerates close)
    (e : AI G H) {c g c' g'} (h : m.Square n.toAddMap c g) (h' : n.Square m.toAddMap c' g')
    (hg : ∀ X, g.app (F.bundle X).gen = (m.wireG n e.hom).app X)
    (hg' : ∀ X, g'.app (F.bundle X).gen = (n.wireG m e.inv).app X) :
    (∀ X, c.app X ≫ₐ c'.app X = aid _) ∧
    (∀ X, g.app X ≫ₐ g'.app X = aid _) := by
  have hgg : g.seq g' = AT.id _ := by
    refine hf.generic.at_ext m.exactG m.exactG ?_
    intro X
    change g.app (F.bundle X).gen ≫ₐ g'.app (F.bundle X).gen = aid _
    rw [hg, hg', wire_inv]
    rfl
  have hcc : c.seq c' = AT.id _ :=
    SquareAPI.unique (h.seq h') (by rw [hgg]; exact .id _)
  exact ⟨fun X => congrArg (·.app X) hcc, fun X => congrArg (·.app X) hgg⟩

theorem lift_ai [SquareAPI] (m : BasedAddMap F G) (n : BasedAddMap F H)
    (e : AI G H) (hf : F.FormGenerates close)
    (hm : close = true → m.ContinuousForms)
    (hn : close = true → n.ContinuousForms)
    (he : ∀ ⦃X⦄ (p : (F.bundle X).Cut),
      (S.gen.map (e.app X).hom).push (m.cut p) = n.cut p) :
    ∃ (c : AI m.c n.c) (g : AI m.g n.g), m.Square n.toAddMap c.hom g.hom ∧
      (∀ X, (c.app (F.bundle X).obj).hom = (m.wireC n e.hom).app X) ∧
      (∀ X, (g.app (F.bundle X).gen).hom = (m.wireG n e.hom).app X) := by
  obtain ⟨c, g, h, hc, hg⟩ := m.lift_at n e.hom hf hm hn (fun _ p => (he p).le)
  obtain ⟨c', g', h', _, hg'⟩ := n.lift_at m e.inv hf hn hm (by
    intro X p
    rw [← he, ← Mor.seq_push, ← S.gen.map_seq, AI.inv_app, IsoA.hom_inv, AF.map_aid, Mor.aid_push])
  obtain ⟨hc1, hg1⟩ := lifted_inv hf e h h' hg hg'
  obtain ⟨hc2, hg2⟩ := lifted_inv hf e.symm h' h hg' hg
  exact ⟨⟨fun X => ⟨_, _, hc1 X, hc2 X⟩, c.natural⟩,
    ⟨fun X => ⟨_, _, hg1 X, hg2 X⟩, g.natural⟩, h, hc, hg⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedAddMap
