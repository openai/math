module

public import OAI.NumberTheory.BSD.C10.Local.Sites
public import OAI.NumberTheory.BSD.C10.Match.Layout
public import OAI.NumberTheory.BSD.C08.Slot.Core
import OAI.NumberTheory.BSD.C08.Slot.Nary
import OAI.NumberTheory.BSD.Cat.NVol

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR
variable {C : Stage} [C.Tensor]

variable {pos row : Type}

/-- Jointness of the slots for pairs in a matching. -/
theorem Schedule.joint_pairs (S : Schedule pos row) (r : row)
    {X : pos × Bool → C.Obj} {A : C.Obj}
    {s : ∀ i, Slot (X i) A} (hs : Slot.Joint s) :
    Slot.Joint (fun i => hs.pair (i, false) (S.mate r i, true) (by simp)) := by
  refine hs.of_supported _ ?_ (fun i => hs.supported_pair _ _ _)
  intro i j hij
  simp [hij.symm]

namespace Sites

variable (s : Sites C) {I : Type} [Finite I]

section
variable [Slot.Core C] (θ : I → Θ) (E : C.Obj)

theorem joint_slot : Slot.Joint (s.slot θ E) :=
  (Slot.joint_single (fun i => s.H (θ i))).post (Slot.left _ _)

theorem apart_slots {i j : I} (h : i ≠ j) : (s.slot θ E i).Apart (s.slot θ E j) :=
  (s.joint_slot θ E).apart h

theorem apart_outside (i : I) : (s.slot θ E i).Apart (s.outside θ E) :=
  (Slot.apart_left_right _ _).pre_left _

abbrev pairSlot {i j : I} (h : i ≠ j) :=
  (s.joint_slot θ E).pair i j h

theorem pair_eq (top : Bool) {i j : I} (h : i ≠ j) :
    s.pair top E i j θ = (s.pairSlot θ E h).cut (s.endpoint top (θ i) (θ j)) :=
  s.pairCut_of_apart _ (s.apart_slots θ E h)

end

variable {s} [C.Full]

def Good.span (hs : s.Good) (x y : Θ) : Span (s.H x ⊗ₒ s.H y) where
  lo := s.k x y
  hi := s.t x y
  le := hs.k_le_t x y

theorem Good.vol_span (hs : s.Good) (x y : Θ) :
    (hs.span x y).obj.vol = s.success x y :=
  (Cut.vol_interval _ _).trans (gap_of_ge (hs.k_le_t x y))

variable [C.TensorVol]

theorem Good.vol_pair (hs : s.Good) (x y : Θ) :
    (s.H x ⊗ₒ s.H y).vol = 1 := by
  rw [TensorVol.vol_tens, hs.vol_H, hs.vol_H, mul_one]

theorem Good.vol_host (hs : s.Good) (θ : I → Θ) :
    (s.host θ).vol = 1 := by
  let := Fintype.ofFinite I
  simp [host, hs.vol_H]

theorem Good.vol_ambient (hs : s.Good) (θ : I → Θ) (E : C.Obj) :
    (s.ambient θ E).vol = E.vol := by
  rw [TensorVol.vol_tens, hs.vol_host, one_mul]

end Sites

namespace Letter

variable (L : Letter C pos row) (s : Sites C) [Finite pos]
variable (θ : pos × Bool → Θ) (r : row)

def rowSpan [C.Full] : Span (s.ambient θ (L.coeff r)) where
  lo := L.rowK s θ r
  hi := L.rowT s θ r
  le := L.rowK_le_rowT s θ r

variable [Slot.Core C]

abbrev rowSlot (i : pos) :=
  s.pairSlot θ (L.coeff r) (i := (i, false)) (j := (L.mate r i, true)) (by simp)

theorem joint_rowSlot : Slot.Joint (L.rowSlot s θ r) :=
  L.schedule.joint_pairs r (s.joint_slot θ _)

variable [C.Full]

theorem rowSpan_box (hs : s.Good) :
    L.rowSpan s θ r = Span.box fun i =>
      (hs.span _ _).cyl (L.rowSlot s θ r i) := by
  unfold rowSpan rowK rowT
  simp only [s.pair_eq θ _ _ (i := (_, false)) (j := (_, true)) (by simp)]
  rfl

theorem rowObj_box (hs : s.Good) :
    L.rowObj s θ r =
      (Span.box fun i => (hs.span _ _).cyl (L.rowSlot s θ r i)).obj := by
  rw [← L.rowSpan_box s θ r hs]
  rfl

end Letter
end OAI.NumberTheory.BSD.C10
