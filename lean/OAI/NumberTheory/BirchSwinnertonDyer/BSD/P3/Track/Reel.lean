module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Tray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs

/-!
Readouts for the pinned sections. Interface to abstract tray screen,
giving access to its refined kernels and projectors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat
open scoped Cut RootOrder
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} [Finite I]
variable {C A : Type*} [Category* C] [Preadditive C]
variable [Category* A] [Abelian A] [LengthInf A]

section
variable (p : Nat.Primes) (b : ℝ)
variable (X : Sh (Option I) (Root I) (Obj C))

/-- Sections in the reserved slot. -/
abbrev Rows := Γ (QSlot X [seat p b])

/-- Passage to the reserved slot. -/
abbrev seatπ : Γ X ⟶ Rows p b X := Γmap (QSlot.π X [seat p b])

structure Reel where
  read (D : Root I) (n : ℕ) : Partition ((Rows p b X).obj D) (PhaseBlock p n)
  natural {D E n} (h : D ⟶ E) (B) :
    (read D n).e B ≫ (Rows p b X).map h = (Rows p b X).map h ≫ (read E n).e B
  absorb_left {m n} (D) (h : n ≤ m) (B : PhaseBlock p m) :
    (read D n).e (B.lower h) ≫ (read D m).e B = (read D m).e B
  absorb_right {m n} (D) (h : n ≤ m) (B : PhaseBlock p m) :
    (read D m).e B ≫ (read D n).e (B.lower h) = (read D m).e B
  wedge_zero {n} (D) (B : PhaseBlock p n) :
    (Rows p b X).map (homOfLE (sub_le_self D (wedge b B).property)) ≫ (read D n).e B = 0

end

variable {p : Nat.Primes} {b : ℝ}
variable {X : Sh (Option I) (Root I) (Obj C)}

abbrev Reel.tray (F : Reel p b X) (r : Pole) (s : ℝ) (P : Obj C ⥤ A)
    (h : ∀ D, elen (P.obj ((Rows p b X).obj D)) ≠ ⊤) : Tray p I P where
  ref := r
  b := b
  scale := s
  V := Rows p b X
  read := F.read
  finite := h

variable (p b X) (r : Pole) (s : ℝ) (P : Obj C ⥤ A) [P.Additive]

/-- The ordinary diagram supports tracking (for any phase readout);
the passive comparison agrees with passage to the slot. -/
structure Plays : Prop where
  finite (D) : elen (P.obj ((Rows p b X).obj D)) ≠ ⊤
  clean (F : Reel p b X) : (F.tray r s P finite).Clean
  passive {d : Plain I} : Fits (shape d) → IsIso ((seatπ p b X).app (hang r d))
  near (D q) : ∃ c, ∀ F : Reel p b X, (F.tray r s P finite).E.Near D q c

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
