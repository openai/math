module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
public import OAI.NumberTheory.Langlands.MulFrame
public import OAI.NumberTheory.Langlands.AF.SubFrame
import OAI.NumberTheory.Langlands.SeqRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Computation with changing frames in arithmetic limits

Infrastructure for `CutOps`: diagrams in the generic categories with
compatible frames, closed under biproducts and tensor products. Characterizes
the cut and generic arrow passage relations.
-/

noncomputable section

/-!
## Square to the right
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}

namespace Passage

@[instance_reducible]
def center (p : Passage U R S) : TFun (UISeq p.closed) p.T.G :=
  p.core.b.seq p.T.genT

def outTI (p : Passage U R S) :
    TI (p.center.seq p.outMap.gT) (p.bundleT.seq S.genT) :=
  p.outMap.bundleGenTI.symm.prePair p.core.b

theorem outTI_app (p : Passage U R S) (X) :
    (p.outTI.app X).hom = aid _ :=
  rfl

end Passage

/-!
## Changing frames for generic bridges
-/

namespace Bridge

/-- Frames on generic passage diagram
```
           center              right
 UISeq ───────────── T.G ─────────────── S.G
   │                   │
   │ strict            │ left
   │                   │
 GSeq ────────────── L.G
          base
```
compatible with `Bridge.frame` on the right and with the generic fiber square
on the left. -/
structure Loc (b : Bridge p A B) where
  X : p.T.G
  Y : p.L.G
  center : IsoA (p.center b.source) X
  left : IsoA (p.s.g X) Y
  base : IsoA (p.core.g b.ui.gen) Y
  right : IsoA (p.outMap.g X) B.gen
  fldLeft : p.core.fiber.Frames center left (.refl _) base
  fldRight : p.outTI.Frames center right b.frame (.refl _)

variable {b : Bridge p A B}

theorem loc_left_iff {X : p.T.G} {Y : p.L.G}
    (i : IsoA (p.center b.source) X) (j : IsoA (p.s.g X) Y)
    (d : IsoA (p.core.g b.ui.gen) Y) :
    p.core.fiber.Frames i j (.refl _) d ↔
      p.s.g.map i.hom ≫ₐ j.hom = b.left.hom ≫ₐ d.hom := by
  have e : p.core.g.map (aid b.ui.gen) ≫ₐ d.hom = d.hom := by simp
  rw [← e]
  exact ⟨fun h => congrArg IsoA.hom h, fun h => IsoA.ext h⟩

theorem loc_right_iff {X : p.T.G}
    (i : IsoA (p.center b.source) X) (j : IsoA (p.outMap.g X) B.gen) :
    p.outTI.Frames i j b.frame (.refl _) ↔
      p.outMap.g.map i.hom ≫ₐ j.hom = b.right.hom := by
  have e : (p.outTI.app b.source).hom ≫ₐ S.gen.map b.frame.hom ≫ₐ aid _ = b.right.hom := by
    rw [p.outTI_app, Mor.seq_aid]
    exact Mor.aid_seq _
  rw [← e]
  exact ⟨fun h => congrArg IsoA.hom h, fun h => IsoA.ext h⟩

@[instance_reducible]
def loc (b : Bridge p A B) : b.Loc where
  X := p.center b.source
  Y := p.core.g b.ui.gen
  center := IsoA.refl _
  left := b.left
  base := IsoA.refl _
  right := b.right
  fldLeft := (loc_left_iff (b := b) ..).mpr (by simp)
  fldRight := (loc_right_iff (b := b) ..).mpr (by simp)

namespace Loc

theorem left_atSub (l : b.Loc) (Z : b.mid.Cut) :
    p.s.g.atSub l.left (l.center.hom.push Z) =
      l.base.hom.push (b.left.hom.push (p.s.g.sub Z)) := by
  rw [AF.atSub, p.s.exactG.sub_push, ← Mor.seq_push,
    (loc_left_iff ..).mp l.fldLeft, Mor.seq_push]

theorem right_atSub (l : b.Loc) (Z : b.mid.Cut) :
    p.outMap.g.atSub l.right (l.center.hom.push Z) =
      b.right.hom.push (p.outMap.g.sub Z) := by
  rw [AF.atSub, p.outMap.exactG.sub_push, ← Mor.seq_push,
    (loc_right_iff ..).mp l.fldRight]

theorem Cut_iff (l : b.Loc) (D : ∀ i, (A i).Cut) (E : B.Cut) :
    b.Cut D E ↔
    ∃ Z : Sb l.X, p.s.g.atSub l.left Z = p.core.g.atSub l.base (U.seqCut b.ui.gen D) ∧
      p.outMap.g.atSub l.right Z = E := by
  constructor
  · rintro ⟨Z,hZ,rfl⟩
    refine ⟨_,?_,l.right_atSub Z⟩
    rw [l.left_atSub,hZ]
    exact congrArg l.base.hom.push (b.left.hom_epic.push_pull _)
  · rintro ⟨X,hX,rfl⟩
    obtain ⟨Z,rfl⟩ : ∃ Z : b.mid.Cut, l.center.hom.push Z = X :=
      l.center.sub.surjective X
    refine ⟨Z,?_,(l.right_atSub Z).symm⟩
    rw [l.left_atSub] at hX
    refine b.left.sub.injective <| Eq.trans (l.base.sub.injective hX) ?_
    exact (b.left.hom_epic.push_pull _).symm

end Loc
end Bridge

/-!
## Taking products of frames
-/

theorem gen_bipFrame (X Y : S.B) :
    S.genT.bipFrame (.refl (S.genT X)) (.refl (S.genT Y)) = IsoA.refl _ := by
  symm
  apply AF.eq_bipFrame
  · refine (AF.atMor_refl _ _).trans ?_; exact Bundle.map_fst X Y
  · refine (AF.atMor_refl _ _).trans ?_; exact Bundle.map_snd X Y

theorem UIClosed.gen_bipFrame (h : UIClosed U R) (X Y : UISeq h) :
    h.genT.bipFrame (.refl (h.genT X)) (.refl (h.genT Y)) = IsoA.refl _ := by
  symm
  refine h.genT.eq_bipFrame (.refl (h.genT X)) (.refl (h.genT Y)) (.refl _) ?_ ?_
  · refine (AF.atMor_refl _ _).trans ?_
    exact (U.ranked _).seqMor_ext fun i => Bundle.map_fst (X.1 i) (Y.1 i)
  · refine (AF.atMor_refl _ _).trans ?_
    exact (U.ranked _).seqMor_ext fun i => Bundle.map_snd (X.1 i) (Y.1 i)

namespace Bridge.Loc

variable {C : ∀ i, (R i).Bundle} {D : S.Bundle}
  {b : Bridge p A B} {d : Bridge p C D}

@[instance_reducible]
def unit (p : Passage U R S) : p.unit.Loc where
  X := tUnit p.T.G
  Y := tUnit p.L.G
  center := p.center.unit.symm
  left := p.s.gT.unit.symm
  base := p.core.g.unit.symm
  right := p.outMap.gT.unit.symm
  fldLeft := p.core.fiber.frames_unit
  fldRight := p.outTI.frames_unit

variable (l : b.Loc) (r : d.Loc)

@[instance_reducible]
def bip : (b.bip d).Loc where
  X := Langlands.bip l.X r.X
  Y := Langlands.bip l.Y r.Y
  center := p.center.bipFrame l.center r.center
  left := p.s.gT.bipFrame l.left r.left
  base := p.core.g.bipFrame l.base r.base
  right := p.outMap.gT.bipFrame l.right r.right
  fldLeft := by
    have h := l.fldLeft.bip r.fldLeft
    rw [UIClosed.gen_bipFrame] at h
    exact h
  fldRight := by
    have h := l.fldRight.bip r.fldRight
    rw [gen_bipFrame] at h
    exact h

@[instance_reducible]
def tensor : (b.tensor d).Loc where
  X := tObj l.X r.X
  Y := tObj l.Y r.Y
  center := p.center.mulFrame l.center r.center
  left := p.s.gT.mulFrame l.left r.left
  base := p.core.g.mulFrame l.base r.base
  right := p.outMap.gT.mulFrame l.right r.right
  fldLeft := by
    have h := l.fldLeft.tensor r.fldLeft
    rw [STFun.mulFrame_refl] at h
    exact h
  fldRight := by
    have h := l.fldRight.tensor r.fldRight
    rw [STFun.mulFrame_refl] at h
    exact h

end Bridge.Loc

/-!
## Generic arrow passage under frames
-/

namespace Bridge.Loc

variable {C : ∀ i, (R i).Bundle} {D : S.Bundle} {b : Bridge p A B} {d : Bridge p C D}
  (l : b.Loc) (r : d.Loc)
  (f : ∀ i, Mor (A i).gen (C i).gen) (g : Mor B.gen D.gen)

/-- Witness to the passage of a generic morphism, in frames. -/
structure Points (h : Mor l.X r.X) : Prop where
  left : p.s.g.atMor l.left r.left h =
    p.core.g.atMor l.base r.base (U.seqMor b.ui.gen d.ui.gen f)
  right : p.outMap.g.atMor l.right r.right h = g

theorem GenMor_iff :
    b.GenMor d f g ↔ ∃ h, l.Points r f g h := by
  rw [GenMor, (l.bip r).Cut_iff]
  change (∃ Z, p.s.g.atSub (p.s.g.bipFrame l.left r.left) Z =
      p.core.g.atSub (p.core.g.bipFrame l.base r.base)
        (U.seqCut (Langlands.bip b.ui.gen d.ui.gen) _) ∧
    p.outMap.g.atSub (p.outMap.g.bipFrame l.right r.right) Z = g.graph) ↔ _
  have k := U.seqCut_graph b.ui.gen d.ui.gen f
  rw [k, p.core.exact.atSub_graph]
  constructor
  · rintro ⟨Z,hz,hz'⟩
    have hzG : Z.IsGraph := by
      rw [← p.s.exactG.isGraph_atSub_iff p.s.faithfulG l.left r.left, hz]
      exact Sb.isGraph_graph _
    obtain ⟨u,rfl⟩ := hzG.exists_graph
    rw [p.s.exactG.atSub_graph] at hz
    rw [p.outMap.exactG.atSub_graph] at hz'
    exact ⟨_,Mor.graph_injective hz, Mor.graph_injective hz'⟩
  · rintro ⟨h,e⟩
    use h.graph
    rw [p.s.exactG.atSub_graph, p.outMap.exactG.atSub_graph, e.left, e.right]
    exact ⟨rfl,rfl⟩

theorem points_mor (a : ∀ i, Mor (A i).obj (C i).obj) :
    l.Points r (fun i => (A i).map (C i) (a i)) (B.map D (b.mor d a))
      (p.center.atMor l.center r.center (UISeq.mor b.source d.source a)) := by
  constructor
  · have h := l.fldLeft.atMor r.fldLeft (UISeq.mor b.source d.source a)
    rw [AF.atMor_refl] at h
    exact h
  · have h := l.fldRight.atMor r.fldRight (UISeq.mor b.source d.source a)
    rw [AF.atMor_refl] at h
    exact h

end Bridge.Loc

theorem Bridge.GenMor_mor {C : ∀ i, (R i).Bundle} {D : S.Bundle}
    (b : Bridge p A B) (d : Bridge p C D) (a : ∀ i, Mor (A i).obj (C i).obj) :
    b.GenMor d (fun i => (A i).map (C i) (a i)) (B.map D (b.mor d a)) :=
  (b.loc.GenMor_iff d.loc ..).mpr ⟨_,b.loc.points_mor d.loc a⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
