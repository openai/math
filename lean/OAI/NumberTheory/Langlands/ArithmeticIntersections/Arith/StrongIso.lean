module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Strongness: iso invariance and cancellation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


variable {R S T : Arith}

theorem Map.strong_seq_iff (m : Map R S) (n : Map S T) (hn : n.Strong) :
    (m.seq n).Strong ↔ m.Strong := by
  refine ⟨fun h A J x => ?_,fun h => h.seq hn⟩
  rw [← hn, ← h]
  simp only [List.map_map,Function.comp_def, ← m.exactG.seq_sub]
  exact congrArg (fun i => ({n.bundle (m.bundle A) with iso := i} : T.Bundle).tiltSup _ x)
    (m.seq_bundle_iso n.toAddMap A).symm

namespace MapIso

variable {m n : Map R S} (e : MapIso m n)

theorem fiber_bundle (A : R.Bundle) :
    (m.bundle A).map (n.bundle A) (e.c.app A.obj).hom = (e.g.app A.gen).hom := by
  dsimp [Bundle.map,AddMap.bundle]
  simp only [Mor.seq_assoc]
  erw [raₐ% e.fiber, IsoA.inv_hom_seq, ← e.g.natural]
  exact (m.g.iso A.iso).inv_hom_seq _

include e

theorem tiltSup (A : R.Bundle) (J : List (NNReal × A.Cut)) (x : ℝ) :
    (m.bundle A).tiltSup (J.map fun p => (p.1,m.g.sub p.2)) x =
    (n.bundle A).tiltSup (J.map fun p => (p.1,n.g.sub p.2)) x := by
  rw [← Bundle.tiltSup_iso _ (n.bundle A) (e.c.app A.obj), List.map_map]
  have h X : ((m.bundle A).mapIso (n.bundle A) (e.c.app A.obj)).hom.push (m.g.sub X)
      = n.g.sub X := by
    change ((m.bundle A).map _ _).push _ = _
    rw [fiber_bundle]
    exact e.g.push_sub X
  simp only [Function.comp_def,h]

theorem strong_iff : m.Strong ↔ n.Strong := by
  unfold Map.Strong
  simp_rw [e.tiltSup]

end MapIso
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
