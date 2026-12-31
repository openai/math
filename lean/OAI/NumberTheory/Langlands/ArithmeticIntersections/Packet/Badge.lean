module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutPocket

/-!
# Marking film pieces by an external cut
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl

variable {S : Space}

def badge (I : Ivl S) (X E : Cut S) : Cut S :=
  X ⊗ᵤ E ⊔ I.lo

variable {I J : Ivl S} {X E : Cut S}

theorem badge_le (x : I.Has X) (e : E ≤ Cut.unit) : I.badge X E ≤ X :=
  sup_le (Cut.tensor_le_of_le_unit e X) x.1

theorem badge_has (x : I.Has X) (e : E ≤ Cut.unit) : I.Has (I.badge X E) :=
  ⟨le_sup_right, (badge_le x e).trans x.2⟩

theorem badge_rect :
    I.badge X E = I.rect Cut.unit.ivl X E := by simp [badge, rect]


theorem apart_unit_ivl {α : Type*} [SMul Sym α] {x : α} (h : Supported x) :
    Apart x (Cut.unit.ivl : Ivl S) :=
  h.apart (by intro g _; ext <;> simp)

theorem badge_hi :
    I.badge I.hi E = Cut.unit.ivl.cyl I E := by rw [badge_rect, rect_comm]

theorem badge_eq (x : I.Has X) (e : E ≤ Cut.unit) :
    I.badge X E = X ⊓ I.badge I.hi E := by
  rw [badge_hi, badge_rect,
    rect_eq x (show Cut.unit.ivl.Has E from ⟨bot_le,e⟩)
      Cut.bare_unit (apart_unit_ivl I.supported).symm, cyl_unit x]

theorem size_badge (x : I.Has X) (e : E ≤ Cut.unit) (d : Apart E (I,X)) :
    I.size (I.badge X E) = I.size X * E.rk := by
  rw [badge_rect]
  simpa using size_rect x (show Cut.unit.ivl.Has E from ⟨bot_le,e⟩)
    Cut.bare_unit ((apart_unit_ivl d.supported_right).prod d.symm).symm

theorem cyl_badge_hi (e : E ≤ Cut.unit) (i : I.Bare) (j : J.Bare)
    (d : Apart I J) (e₁ : Apart I E) (e₂ : Apart J E) :
    I.cyl J (I.badge I.hi E) = (I ⊗ᵥ J).badge (I ⊗ᵥ J).hi E := by
  rw [badge_hi, badge_hi]
  simpa using cyl_cyl (show Cut.unit.ivl.Has E from ⟨bot_le,e⟩)
    i j (apart_unit_ivl I.supported) (apart_unit_ivl J.supported) e₁ e₂ d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Ivl

variable {S : Space} {I : Ivl S} {X E : Cut S}

theorem Supports.badge {u} (x : Supports u X) (j : Supports u I) (e : Supports u E) :
    Supports u (I.badge X E) :=
  (x.tensorK e).supK j.loK

theorem Apart.badge {α : Type*} [MulAction Sym α] {z : α}
    (x : Apart z X) (j : Apart z I) (e : Apart z E) :
    Apart z (I.badge X E) :=
  (x.tensorK e).supK j.loK

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
