module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.MulFrame

/-!
# Post-composing an arithmetic limit with a strong map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {T L S : Arith} {s : Map T L} {l : ALim U R s}

namespace Bridge

variable {A C : ∀ i, (R i).Bundle} {B D : T.Bundle}
  (b : Bridge l.pass A B) (c : Bridge l.pass C D)
  (m : Map T S) (hm : m.Strong) (reg : S.Reg)

def along : Bridge (l.passAlong m hm reg) A (m.bundle B) :=
  ⟨b.ui, m.c.iso b.iso⟩

theorem along_mor (f : ∀ i, Mor (A i).obj (C i).obj) :
    (b.along m hm reg).mor (c.along m hm reg) f = m.c.map (b.mor c f) := by
  rw [mor, mor, m.c.map_seq, m.c.map_seq]
  rfl

theorem along_right :
    (b.along m hm reg).right.hom = m.g.map b.right.hom := by
  have h : b.right.hom = (l.bundle b.ui).map B b.iso.hom := by
    have this := congrArg (β := Mor (l.bundle b.ui).gen B.gen) (fun i : IsoA (T.η (l.bundle b.ui).obj) (l.bundle b.ui).gen => ({l.bundle b.ui with iso := i} : T.Bundle).map B b.iso.hom)
      (Map.id_bundle_iso (l.bundle b.ui))
    exact this
  rw [h]
  exact m.bundle_map _ _ _


theorem along_cut_iff (X Y) :
    (b.along m hm reg).Cut X Y ↔ ∃ Z, b.Cut X Z ∧ m.g.sub Z = Y := by
  have e (Z : b.mid.Cut) :
      (b.along m hm reg).right.hom.push (m.g.sub Z) =
        m.g.sub (b.right.hom.push (l.pass.outMap.g.sub Z)) := by
    rw [along_right, m.exactG.sub_push, show (l.pass.outMap.g.sub Z) = Z from AF.id_sub Z]
  constructor
  · rintro ⟨V,hv,rfl⟩
    exact ⟨_,⟨_,hv,rfl⟩,(e V).symm⟩
  · rintro ⟨_,⟨V,hv,rfl⟩,rfl⟩
    exact ⟨_,hv,e V⟩

theorem Cut.along {b : Bridge l.pass A B} {X Y} (h : b.Cut X Y) :
    (b.along m hm reg).Cut X (m.g.sub Y) :=
  (along_cut_iff ..).mpr ⟨_,h,rfl⟩

theorem along_via (i : IsoA B.obj D.obj) :
    ((b.via i).along m hm reg) = (b.along m hm reg).via (m.c.iso i) :=
  ext (m.c.map_seq b.iso.hom i.hom)

theorem along_tensor :
    (b.tensor c).along m hm reg =
      ((b.along m hm reg).tensor (c.along m hm reg)).via (m.tc.mul _ _) := by
  let f := T.obj.map (l.b.mul b.source c.source).inv
  apply ext
  change m.c.map ((f ≫ₐ aid _) ≫ₐ b.iso.hom ⊗ₐ c.iso.hom) =
    ((m.c.map f ≫ₐ (m.tc.mul _ _).inv) ≫ₐ m.c.map b.iso.hom ⊗ₐ m.c.map c.iso.hom) ≫ₐ (m.tc.mul _ _).hom
  rw [Mor.seq_aid, m.c.map_seq, Mor.seq_assoc, m.tc.mul_nat, Mor.seq_assoc, IsoA.inv_hom_seq]

theorem along_unit :
    l.pass.unit.along m hm reg = (l.passAlong m hm reg).unit.via m.tc.unit := by
  let f := T.obj.map l.b.unit.inv
  apply ext
  change m.c.map (f ≫ₐ aid _) = (m.c.map f ≫ₐ m.tc.unit.inv) ≫ₐ m.tc.unit.hom
  rw [Mor.seq_aid, Mor.seq_assoc, IsoA.inv_hom,Mor.seq_aid]

end Bridge

private theorem cut_copy {p : Passage U R S} {A : ∀ i, (R i).Bundle}
    {B : S.Bundle} {b : Bridge p A B} {X Y} (h : b.Cut X Y)
    {i} (he : i = B.iso) :
    (⟨b.ui,b.iso⟩ : Bridge p A { B with iso := i }).Cut X Y := by
  subst i; exact h

private theorem cong {p : Passage U R S} {A : ∀ i, (R i).Bundle}
    {B : S.Bundle} {b c : Bridge p A B} (e : b = c) : b.iso.hom = c.iso.hom := by
  cases e; rfl

namespace Diagonal

variable {O : Arith} {l : ALim U (fun _ => O) s} {n : Map O T}
  (d : Diagonal l.pass n) (m : Map T S) (hm : m.Strong) (reg : S.Reg)

def passAlong : Diagonal (l.passAlong m hm reg) (n.seq m) where
  strong := d.strong.seq hm
  bridge A := ⟨(d.bridge A).ui, ((d.bridge A).along m hm reg).iso⟩
  cut A X := by
    erw [n.exactG.seq_sub m.g X]
    exact cut_copy ((d.cut A X).along m hm reg) (n.seq_bundle_iso m.toAddMap A)
  mor A B f := ((d.bridge A).along_mor (d.bridge B) m hm reg _).trans (congrArg m.c.map (d.mor A B f))
  tensor A B := by
    have h := congrArg (fun b => Bridge.along b m hm reg) (d.tensor A B)
    rw [Bridge.along_via, Bridge.along_tensor, Bridge.via_via] at h
    have k := cong h
    apply Bridge.ext
    exact k
  unit := by
    have h := congrArg (fun b => Bridge.along b m hm reg) d.unit
    rw [Bridge.along_via, Bridge.along_unit, Bridge.via_via] at h
    have k := cong h
    apply Bridge.ext
    exact k

theorem passAlong_cut_iff (A X Y) :
    ((d.passAlong m hm reg).bridge A).Cut X Y ↔
      ∃ Z, (d.bridge A).Cut X Z ∧ m.g.sub Z = Y := by
  refine Iff.trans ?_ ((d.bridge A).along_cut_iff m hm reg X Y)
  exact ⟨fun h => cut_copy h (n.seq_bundle_iso m.toAddMap A).symm,
    fun h => cut_copy h (n.seq_bundle_iso m.toAddMap A)⟩

end Diagonal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
