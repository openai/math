module

public import OAI.NumberTheory.Langlands.PPHom
public import OAI.NumberTheory.Langlands.PacketArray
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Apart

/-!
# Array systems with symmetry and rectangle law

The rank target can be an ordered ring (allowing nilpotents). This layer does not
assume completeness.

The renaming action does **not** touch array coordinates, even on shapes that refer
to the very same names. Thus there are two commuting actions: this action on predicate
content and the reindexings by permutation matrices.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- An array system with length-preserving renaming action. -/
structure MobilePP (R : Type) [CommRing R] [LinearOrder R] extends UnitPP R where
  rename : Sym → toRawPP.Hom toRawPP
  rename_one {a} (p : pred a) : rename 1 p = p
  rename_mul (g h) {a} (p : pred a) : rename (g*h) p = rename g (rename h p)
  len_rename (g) {a} (p : pred a) : len (rename g p) = len p

section
variable {R : Type} [CommRing R] [LinearOrder R]

instance : CoeOut (MobilePP R) (UnitPP R) := ⟨MobilePP.toUnitPP⟩

instance (S : MobilePP R) (a : Mat) : MulAction Sym (S.pred a) where
  smul g p := S.rename g p
  one_smul := S.rename_one
  mul_smul g h := S.rename_mul g h

theorem MobilePP.rename_eq_smul (S : MobilePP R) (g : Sym) {a} (p : S.pred a) :
    S.rename g p = g • p := rfl

@[simp]
theorem MobilePP.len_smul (S : MobilePP R) (g : Sym) {a} (p : S.pred a) :
    S.len (g • p) = S.len p :=
  S.len_rename g p
end



namespace MobilePP

variable {R : Type} [CommRing R] [LinearOrder R] (S : MobilePP R)

def HasLocal : Prop :=
  ∀ {a} (p : S.pred a), ∃ s, Local s ∧ Supports s p

def HasRectLen : Prop :=
  ∀ {a b} (p : S.pred a) (q : S.pred b),
    Apart p q → S.len (S.rect p q) = S.len p * S.len q

end MobilePP

/-- Raw nominal space. Rectangles on disjoint supports have multiplicative length. -/
structure RawSpace (R : Type) [CommRing R] [LinearOrder R] extends MobilePP R where
  exists_local : toMobilePP.HasLocal
  len_rect : toMobilePP.HasRectLen

variable {R : Type} [CommRing R] [LinearOrder R]

instance : CoeOut (RawSpace R) (MobilePP R) := ⟨RawSpace.toMobilePP⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
