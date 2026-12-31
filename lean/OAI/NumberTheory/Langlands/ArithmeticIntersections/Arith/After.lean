module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reindexing.Reindex
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Along
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

import OAI.NumberTheory.Langlands.AFBasic

/-!
# Postcomposing a passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


@[instance_reducible]
def ALim.alongMap (l : ALim U R s) (m : Map T S) (h : m.Strong) (reg : S.Reg) :
    Reindexing (.id U) l.pass (l.passAlong m h reg) m where
  strong := h
  bridge b := b.along m h reg
  cut _ _ _ h' := h'.along m h reg
  mor b c := b.along_mor c m h reg
  tensor b c := b.along_tensor c m h reg
  unit := Bridge.along_unit m h reg

@[instance_reducible]
def Passage.after (p : Passage U R S) (m : Map S T) (h : m.Strong) (reg : T.Reg) :
    Passage U R T :=
  p.core.passAlong (p.outMap.seq m) (p.strong.seq h) reg

namespace Bridge

variable {C : ∀ i, (R i).Bundle} {D : S.Bundle}
  (b : Bridge p A B) (c : Bridge p C D)
  (m : Map S T) (hm : m.Strong) (reg : T.Reg)

def after : Bridge (p.after m hm reg) A (m.bundle B) :=
  ⟨b.ui, m.c.iso b.iso⟩

theorem after_mor (f : ∀ i, Mor (A i).obj (C i).obj) :
    (b.after m hm reg).mor (c.after m hm reg) f = m.c.map (b.mor c f) := by
  rw [mor, mor, m.c.map_seq, m.c.map_seq]
  rfl


theorem after_right :
    (b.after m hm reg).right.hom = m.g.map b.right.hom := by
  have this := congrArg (β := Mor (m.g (p.outMap.g b.mid.gen)) (m.g B.gen))
    (fun i => ({ m.bundle (p.outMap.bundle b.mid) with iso := i } : T.Bundle).map
      (m.bundle B) (m.c.map b.iso.hom))
    (p.outMap.seq_bundle_iso m.toAddMap b.mid)
  exact this.trans (m.bundle_map _ _ _)

theorem after_cut_iff (X Y) :
    (b.after m hm reg).Cut X Y ↔ ∃ Z, b.Cut X Z ∧ m.g.sub Z = Y := by
  have e (Z : b.mid.Cut) :
      (b.after m hm reg).right.hom.push ((p.outMap.seq m).g.sub Z) =
        m.g.sub (b.right.hom.push (p.outMap.g.sub Z)) := by
    rw [after_right, m.exactG.sub_push]
    erw [p.outMap.exactG.seq_sub]
  constructor
  · rintro ⟨V,hv,rfl⟩
    exact ⟨_,⟨_,hv,rfl⟩,(e V).symm⟩
  · rintro ⟨_,⟨V,hv,rfl⟩,rfl⟩
    exact ⟨_,hv,e V⟩

theorem Cut.after {b : Bridge p A B} {X Y} (h : b.Cut X Y) :
    (b.after m hm reg).Cut X (m.g.sub Y) :=
  (after_cut_iff ..).mpr ⟨_,h,rfl⟩


theorem after_tensor :
    (b.tensor c).after m hm reg =
      ((b.after m hm reg).tensor (c.after m hm reg)).via (m.tc.mul _ _) := by
  apply ext
  let f := p.outMap.c.map (p.T.obj.map (p.core.b.mul b.source c.source).inv)
  let g := (p.outMap.tc.mul b.mid.obj c.mid.obj).inv
  change m.c.map ((f ≫ₐ g) ≫ₐ b.iso.hom ⊗ₐ c.iso.hom) =
    ((m.c.map f ≫ₐ m.c.map g ≫ₐ (m.tc.mul _ _).inv) ≫ₐ
      m.c.map b.iso.hom ⊗ₐ m.c.map c.iso.hom) ≫ₐ (m.tc.mul _ _).hom
  simp only [AF.map_seq,Mor.seq_assoc,m.tc.mul_nat,IsoA.inv_hom_seq]

theorem after_unit :
    p.unit.after m hm reg = (p.after m hm reg).unit.via m.tc.unit := by
  apply ext
  let f := p.outMap.c.map (p.T.obj.map p.core.b.unit.inv)
  let g := p.outMap.tc.unit.inv
  change m.c.map (f ≫ₐ g) = (m.c.map f ≫ₐ m.c.map g ≫ₐ m.tc.unit.inv) ≫ₐ m.tc.unit.hom
  simp

end Bridge

@[instance_reducible]
def Passage.afterMap (p : Passage U R S) (m : Map S T) (h : m.Strong) (reg : T.Reg) :
    Reindexing (.id U) p (p.after m h reg) m where
  strong := h
  bridge b := b.after m h reg
  cut _ _ _ h' := h'.after m h reg
  mor b c := b.after_mor c m h reg
  tensor b c := b.after_tensor c m h reg
  unit := Bridge.after_unit m h reg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
