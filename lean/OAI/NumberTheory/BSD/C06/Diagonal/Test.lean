module

public import OAI.NumberTheory.BSD.C04.Wall.Marker
public import OAI.NumberTheory.BSD.C04.Herm.Pad
public import OAI.NumberTheory.BSD.Cat.Cyl.Corr

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness Stage Obj HeckeWeil.AR
open scoped Corr

variable {α β : Type} [Finite α] {C : Stage}

/-- Candidate action at prescribed marker axes `e`. -/
def RawActs (M : MarkAlg) (e : α ↪ β) (X : Herm β ℚ → C.Obj) :=
  ∀ (s : M.Lbl α) {A B}, A + s.wt.pad e = B → (X A ×ₒ X B).Cut

namespace RawActs

/-- Individual tests, indexed by the widths in which the error is measured. -/
inductive Probe (M : MarkAlg) (e : α ↪ β) : Herm β ℚ → Herm β ℚ → Type where
  | total {A B} (s : M.Lbl α) (h : A + s.wt.pad e = B) : Probe M e A B
  | indet {A B} (s : M.Lbl α) (h : A + s.wt.pad e = B) : Probe M e A B
  | scalar (A) (r : Kalg) : Probe M e A A
  | add {A B} (s t u : M.Lbl α) (h : s.AddRel t u)
      (hs : A + s.wt.pad e = B)
      (ht : A + t.wt.pad e = B)
      (hu : A + u.wt.pad e = B) : Probe M e A B
  | mul {A B E} (s t : M.Lbl α) (ps : 0 ≤ s.wt) (pt : 0 ≤ t.wt)
      (ht : A + t.wt.pad e = B)
      (hs : B + s.wt.pad e = E)
      (hm : A + (s * t).wt.pad e = E) : Probe M e A E
  | wall {A B A' B'} (s : M.Lbl α) (p : WallPos β ℚ)
      (h : A + s.wt.pad e = B)
      (h' : A' + s.wt.pad e = B')
      (hA : A + WallPos.weight p = A')
      (hB : B + WallPos.weight p = B') : Probe M e A B'
  | cover {A B} (s t : M.Lbl α) (hp : s.Pencil t)
      (hs : A + s.wt.pad e = B)
      (ht : A + t.wt.pad e = B)
      (hPD : (B - s.wt.pad e - t.wt.pad e).PD) : Probe M e A B

/-- Type of tests (independent of stage). -/
structure Test (M : MarkAlg) (e : α ↪ β) where
  src : Herm β ℚ
  tgt : Herm β ℚ
  probe : Probe M e src tgt

variable {M : MarkAlg} {e : α ↪ β} {X : Herm β ℚ → C.Obj}

def Probe.test {A B} (p : Probe M e A B) : Test M e := ⟨_, _, p⟩

variable (r : RawActs M e X)
  (D : WallAct WallPos.weight X)
  (η : ∀ A, Kalg → (X A ⟶ₒ X A))

/-- Evaluate both cuts of a test. -/
def pair : ∀ {A B}, Probe M e A B →
    (X A ×ₒ X B).Cut × (X A ×ₒ X B).Cut
  | _, _, .total s h =>
      (⊤, r s h ⊔ ((X _).fst _).ker)
  | _, _, .indet s h =>
      (r s h ⊓ ((X _).fst _).ker, ⊥)
  | _, _, .scalar A c =>
      ((η A c).graph, r (M.scalar α c) (by simp))
  | _, _, .add s t u _ hs ht hu =>
      ((Corr.ofCut (r s hs) + Corr.ofCut (r t ht)).cut, r u hu)
  | _, _, .mul s t _ _ ht hs hm =>
      ((Corr.ofCut (r t ht) ;;ₒ Corr.ofCut (r s hs)).cut, r (s * t) hm)
  | _, _, .wall s p h h' _ _ =>
      ((Corr.ofCut (r s h) ;;ₒ ((D p).run _ _).corr).cut,
        (((D p).run _ _).corr ;;ₒ Corr.ofCut (r s h')).cut)
  | _, _, .cover s t _ hs ht _ =>
      (⊤, r s hs ⊔ r t ht ⊔ ((X _).snd _).ker)

def left (t : Test M e) : (X t.src ×ₒ X t.tgt).Cut :=
  (r.pair D η t.probe).1

def right (t : Test M e) : (X t.src ×ₒ X t.tgt).Cut :=
  (r.pair D η t.probe).2

/-- One-sided defect (zero if left ≤ right). -/
def err (t : Test M e) : ℝ :=
  gap (r.left D η t) (r.right D η t)

theorem err_nonneg (t : Test M e) : 0 ≤ r.err D η t := gap_nonneg _ _

end RawActs
end OAI.NumberTheory.BSD
