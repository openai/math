module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistBasic

/-!
# Physical twist type used by coefficient models
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

/-- Ordinary poles, smooth seams, and leg twists on named axes. -/
abbrev TT (I : Type) := LegTwist I Pole Seam Leg

namespace LegTwist
variable {I P S L : Type*}
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [AddCommGroup L] [PartialOrder L]

@[simp] lemma plain_le_plain (x y : Twist I P S) :
    plain (L := L) x ≤ plain y ↔ x ≤ y :=
  ⟨fun h => h.1, fun h => ⟨h, le_rfl⟩⟩

def plainCut (p : Cut (Twist I P S)) : Cut (LegTwist I P S L) :=
  ⟨plain p, map_nonneg _ p.2⟩

@[simp] lemma coe_plainCut (p : Cut (Twist I P S)) :
    (plainCut (L := L) p).1 = plain p.val := rfl

def unary (i : I) : P →+o LegTwist I P S L :=
  plain.comp (Twist.unaryHom i)

def pair (i j : I) : S →+o LegTwist I P S L :=
  plain.comp (Twist.pairHom i j)

def rectangle : (I → P) →+o LegTwist I P S L :=
  plain.comp Twist.rectangleHom

def pinCut (i : I) (p : Cut P) : Cut (LegTwist I P S L) :=
  plainCut (unaryCut i p)

def edgeCut (i j : I) (s : Cut S) : Cut (LegTwist I P S L) :=
  plainCut (seamCut i j s)

variable (i j : I)

lemma rectangle_eq_plain (x : I → P) :
    rectangle (S := S) (L := L) x = plain (Twist.rectangle x) := rfl

@[simp] lemma twist_rectangle (x : I → P) :
    (rectangle (S := S) (L := L) x).twist = Twist.rectangle x := rfl

@[simp] lemma leg_rectangle (x : I → P) :
    (rectangle (S := S) (L := L) x).leg = 0 := rfl

@[simp] lemma rectangle_le_rectangle (x y : I → P) :
    rectangle (S := S) (L := L) x ≤ rectangle y ↔ x ≤ y := by
  simp [rectangle_eq_plain]

lemma unary_eq_plain (x : P) :
    unary (S := S) (L := L) i x = plain (Twist.unary i x) := rfl

@[simp] lemma twist_unary (x : P) :
    (unary (S := S) (L := L) i x).twist = Twist.unary i x := rfl

@[simp] lemma leg_unary (x : P) :
    (unary (S := S) (L := L) i x).leg = 0 := rfl

@[simp] lemma unary_le_unary (x y : P) :
    unary (S := S) (L := L) i x ≤ unary i y ↔ x ≤ y := by
  simp [unary_eq_plain]

@[simp] lemma coe_pinCut (p : Cut P) :
    (pinCut (S := S) (L := L) i p).1 = unary i p.val := rfl

lemma pair_eq_plain (x : S) :
    pair (P := P) (L := L) i j x = plain (Twist.pair i j x) := rfl

@[simp] lemma twist_pair (x : S) :
    (pair (P := P) (L := L) i j x).twist = Twist.pair i j x := rfl

@[simp] lemma leg_pair (x : S) :
    (pair (P := P) (L := L) i j x).leg = 0 := rfl

@[simp] lemma pair_le_pair (h : i ≠ j) (x y : S) :
    pair (P := P) (L := L) i j x ≤ pair i j y ↔ x ≤ y := by
  simp [pair_eq_plain, h]

@[simp] lemma coe_edgeCut (p : Cut S) :
    (edgeCut (P := P) (L := L) i j p).1 = pair i j p.val := rfl


@[simp] lemma pair_self (s : S) : pair (P := P) (L := L) i i s = 0 := by
  simp [pair_eq_plain]

@[simp] lemma pair_rev (s : S) :
    pair (P := P) (L := L) i j (rev s) = pair j i s := by
  simp [pair_eq_plain]

@[simp] lemma edgeCut_rev (s : Cut S) :
    edgeCut (P := P) (L := L) i j (revCut s) = edgeCut j i s :=
  congrArg plainCut (seamCut_rev _ _ _)

end LegTwist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
