module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Nat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq

/-! Vertical composition and whiskering of natural transformations. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square

open scoped Ac

variable {R S T : Arith} {m n p : AddMap R S}
  {c : AT m.c n.c} {g : AT m.g n.g} {d : AT n.c p.c} {h : AT n.g p.g}

theorem id (m : AddMap R S) : m.Square m (.id _) (.id _) := by
  intro X
  simp

theorem seq (a : m.Square n c g) (b : n.Square p d h) :
    m.Square p (c.seq d) (g.seq h) := by
  intro X
  rw [AT.seq_app, AF.map_seq, Mor.seq_assoc, b, raₐ% (a _), AT.seq_app]

theorem pre (a : m.Square n c g) (f : AddMap T R) :
    (f.seq m).Square (f.seq n) (c.pre f.c) (g.pre f.g) := by
  intro X
  dsimp [AddMap.seq]
  rw [raₐ% (a _), ← g.natural, Mor.seq_assoc]

theorem post (a : m.Square n c g) (f : AddMap S T) :
    (m.seq f).Square (n.seq f) (c.post f.c) (g.post f.g) := by
  intro X
  dsimp [AddMap.seq]
  rw [raₐ% f.fiber_natural, ← f.g.map_seq, a, f.g.map_seq, Mor.seq_assoc]

theorem symm {c : AI m.c n.c} {g : AI m.g n.g} (a : m.Square n c.hom g.hom) :
    n.Square m c.symm.hom g.symm.hom := by
  intro X
  have e : S.η.map (c.app X).hom ≫ₐ (n.fiber.app X).hom =
      (m.fiber.app X).hom ≫ₐ (g.app (R.η X)).hom := a X
  have h := congrArg
    (S.η.map (c.app X).inv ≫ₐ · ≫ₐ (g.app (R.η X)).inv) e.symm
  simp only [Mor.seq_assoc] at h
  rw [← Mor.seq_assoc _ (S.η.map (c.app X).hom), ← S.η.map_seq] at h
  simpa using h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square
