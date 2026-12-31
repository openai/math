module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Along
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-! # Pushing a bridge on the core to the full passage -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  (p : Passage U R S)
  {A A' : ∀ i, (R i).Bundle} {B B' : p.T.Bundle}

def outer (b : Bridge p.core.pass A B) : Bridge p A (p.outMap.bundle B) :=
  b.along p.outMap p.strong p.reg

theorem outer_mor (b : Bridge p.core.pass A B) (b' : Bridge p.core.pass A' B')
    (f : ∀ i, Mor (A i).obj (A' i).obj) :
    (b.outer p).mor (b'.outer p) f = p.outMap.c.map (b.mor b' f) :=
  b.along_mor b' p.outMap p.strong p.reg f

theorem outer_tensor (b : Bridge p.core.pass A B) (b' : Bridge p.core.pass A' B') :
    (b.tensor b').outer p =
      ((b.outer p).tensor (b'.outer p)).via (p.outMap.tc.mul _ _) :=
  b.along_tensor b' p.outMap p.strong p.reg

theorem outer_unit :
    p.core.pass.unit.outer p = p.unit.via p.outMap.tc.unit :=
  along_unit (l := p.core) p.outMap p.strong p.reg

variable {p}
def inner {X : S.Bundle} (b : Bridge p A X) : Bridge p.core.pass A b.mid :=
  p.core.bridge b.ui

theorem outer_inner {X : S.Bundle} (b : Bridge p A X) :
    (b.inner.outer p).via b.iso = b := by
  apply ext
  change p.outMap.c.map (aid _) ≫ₐ b.iso.hom = _
  rw [AF.map_aid, Mor.aid_seq]

variable (p)

theorem outer_cut_iff (b : Bridge p.core.pass A B) {X : ∀ i, (A i).Cut} {Y} :
    (b.outer p).Cut X Y ↔ ∃ Z, b.Cut X Z ∧ p.outMap.g.sub Z = Y :=
  b.along_cut_iff p.outMap p.strong p.reg X Y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
