module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Token
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange

/-!
# Frame calculus for token lifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

namespace Helix

open Token Function Set

variable {R S : Arith}

/-- A frame of an object in the token range, up to recoordination in source. -/
inductive Frame (m : Map R S) (s : Side) (Y : s.cat R) :
    ∀ X, Mor (s.functor m Y) X → Prop where
  | lift {Z} (e : IsoA Y Z) : Frame m s Y _ ((s.functor m).map e.hom)

namespace Frame

variable {m : Map R S} {s : Side} {Y Y' : s.cat R}
  {X X' : s.cat S} {a : Mor (s.functor m Y) X} {b : Mor (s.functor m Y') X'}

theorem id : Frame m s Y _ (aid (s.functor m Y)) := by
  rw [← (s.functor m).map_aid]
  exact lift (.refl _)

theorem some (hx : Token.obj s X ∈ range m.token) :
    ∃ Y a, Frame m s Y X a := by
  obtain ⟨Z,rfl⟩ := (m.obj_mem_range_iff _ _).mp hx
  exact ⟨Z,_,id⟩

theorem isIso (h : Frame m s Y X a) : a.IsIso := by
  cases h with | lift e => exact (s.functor m).map_isIso e.hom_isIso

variable (hm : Injective m.token)
include hm

theorem arrow (h : Frame m s Y X a) (k : Frame m s Y' X' b)
    {f : Mor X X'} (q : Token.arr s f ∈ range m.token) :
    ∃ g, (s.functor m).map g ≫ₐ b = a ≫ₐ f := by
  cases h with | lift e =>
    cases k with | lift i =>
      obtain ⟨g,rfl⟩ := (m.arr_mem_range_iff hm _ _).mp q
      refine ⟨e.hom ≫ₐ g ≫ₐ i.inv, ?_⟩
      simp [← AF.map_seq]

theorem unitAny {u : IsoA (tUnit (s.cat S)) X}
    (q : Token.unit s u ∈ range m.token) (hx : Token.obj s X ∈ range m.token) :
    Frame m s _ _ ((s.functor m).unit.inv ≫ₐ u.hom) := by
  obtain ⟨Z,rfl⟩ := (m.obj_mem_range_iff _ _).mp hx
  obtain ⟨e,rfl⟩ := (m.unit_mem_range_iff hm _ _).mp q
  rw [IsoA.trans_hom, IsoA.inv_hom_seq]
  exact lift e

theorem mulAny (h : Frame m s Y X a) (k : Frame m s Y' X' b)
    {W} {u : IsoA (X ⊗ₒ X') W} (q : Token.mul s u ∈ range m.token)
    (hw : Token.obj s W ∈ range m.token) :
    Frame m s _ _ (((s.functor m).mul ..).inv ≫ₐ a ⊗ₐ b ≫ₐ u.hom) := by
  cases h with | lift e =>
    cases k with | lift i =>
      obtain ⟨Z,rfl⟩ := (m.obj_mem_range_iff _ _).mp hw
      obtain ⟨j,rfl⟩ := (m.mul_mem_range_iff hm _ _).mp q
      rw [IsoA.trans_hom, ← Mor.seq_assoc (_ ⊗ₐ _), STFun.mul_nat, Mor.seq_assoc,
        IsoA.inv_hom_seq, AF.iso_hom, ← AF.map_seq]
      exact lift ((e.tensor i).trans j)

theorem fiberAny {Y : Side.c.cat R} {X : Side.c.cat S}
    {a : Mor ((Side.c.functor m) Y) X}
    (h : Frame m .c Y X a) {W} {u : IsoA (S.η X) W} (q : Token.fiber u ∈ range m.token)
    (hw : Token.obj .g W ∈ range m.token) :
    Frame m .g (R.η Y) _ ((m.fiber.app Y).inv ≫ₐ S.η.map a ≫ₐ u.hom) := by
  cases h with | lift e =>
    obtain ⟨Z,rfl⟩ := (m.obj_mem_range_iff _ _).mp hw
    obtain ⟨j,rfl⟩ := (m.fiber_mem_range_iff hm _).mp q
    have k : S.η.map ((Side.c.functor m).map e.hom) ≫ₐ (m.fiber.app _).hom =
        (m.fiber.app Y).hom ≫ₐ m.g.map (R.η.map e.hom) := m.fiber.natural e.hom
    rw [IsoA.trans_hom, ← Mor.seq_assoc (S.η.map _), k, Mor.seq_assoc, IsoA.inv_hom_seq,
      AF.iso_hom, ← AF.map_seq]
    exact lift (m := m) (s := .g) ((R.η.iso e).trans j)

end Frame

end Helix

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
