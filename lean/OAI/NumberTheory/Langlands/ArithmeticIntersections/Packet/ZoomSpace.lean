module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomRing
public import OAI.NumberTheory.Langlands.CutsPi
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Magnified spaces

Rank quotient of sequence predicates, taking ranks in ZRank k.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Sequence arrays. A cut in here is a sequence living in a common
finite key frame. -/
abbrev zSeq (S : Space) := PP.pi fun _ : ZIdx => S.toPP

/-- Diagonal into sequences. -/
def zDiag (S : Space) : S.Hom (zSeq S) :=
  RawPP.Hom.pi fun _ => RawPP.Hom.id _

structure ZoomData (S : Space) (k : ℕ) where
  space : RawSpace (ZRank k)
  cls : (zSeq S).Hom space
  surj {a} : Function.Surjective (cls.app (X := a))
  len {a} (p : (zSeq S).pred a) : space.len (cls p) = ZRank.cls k (fun i => S.len (p i))
  rename {a} (g : Sym) (p : (zSeq S).pred a) : g • cls p = cls (fun i => g • p i)

/-- Existence theorem interface. -/
class Zoom : Prop where
  exists_data (S k) : Nonempty (ZoomData S k)

variable [Zoom]

def zoomData (S : Space) (k : ℕ) : ZoomData S k :=
  Classical.choice (Zoom.exists_data S k)

/-- Magnified space at precision k. -/
def zoom (S : Space) (k : ℕ) : RawSpace (ZRank k) := (zoomData S k).space

variable {S : Space}

/-- Sequence image. -/
def zCls (k : ℕ) : (zSeq S).Hom (zoom S k) := (zoomData S k).cls

/-- Embedding. -/
def zStd (k : ℕ) : S.Hom (zoom S k) := (zCls k).comp (zDiag S)

variable {k l : ℕ} {a : Mat}

theorem zCls_surj (p : (zoom S k).pred a) : ∃ q, zCls k q = p :=
  (zoomData S k).surj p

theorem len_zCls (p : (zSeq S).pred a) :
    (zoom S k).len (zCls k p) = ZRank.cls k (fun i => S.len (p i)) :=
  (zoomData S k).len p

theorem smul_zCls (g : Sym) (p : (zSeq S).pred a) :
    g • zCls k p = zCls k (fun i => g • p i) :=
  (zoomData S k).rename g p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
