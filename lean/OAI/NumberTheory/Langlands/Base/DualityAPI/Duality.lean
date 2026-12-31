module

public import OAI.NumberTheory.Langlands.Base.DualityAPI
import OAI.NumberTheory.Langlands.Base.Dual
import OAI.NumberTheory.Langlands.Base.DualConjugation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationAPI.ConjugationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.MirrorExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Mirror.MirrorPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-!
# Closure: duality with changes of arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith

theorem DualityAPI.proved : DualityAPI := by
  refine { DualBaseAPI.proved with scale := Dual.scale, strong := ?_, relay := ?_ }
  · intro _ _ _ _ r s h k m hm hp
    have := ConjugationAPI.proved
    obtain ⟨n, ⟨c⟩⟩ := ConjugationAPI.conjugate r s m
    exact ⟨n, (ConjugationAPI.strong_iff c).mp hm, hp.conjugate h k c, ⟨c⟩⟩
  intro I U A A' B B' r s h k p
  obtain ⟨q, ⟨m⟩⟩ := p.p.exists_mirror (fun i => (r i).symm) s
  refine ⟨⟨q, fun F v => m.place (fun i => ((h i).place F v).symm)
    (k.place F v) (p.place F v), ?_⟩, ⟨m⟩⟩
  intro x
  rw [m.unit_eq, Bridge.via_mor, m.mor,
    funext (fun i => (h i).symm.scalar_rev x), p.scalar]
  exact k.scalar_rev x

end OAI.NumberTheory.Langlands.Base
