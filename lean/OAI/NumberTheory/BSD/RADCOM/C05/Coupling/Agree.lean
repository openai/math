module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic

/-!
# Agreement API for tensor wall systems

Including changing the trailing system of a padded system.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

variable {T : Tower} {C : Sheet} {Y Y' Y'' : TensorWalls C}
  {pool : Set ℕ} {D E : Finset ℕ → WallDom}
  {s : Finset ℕ} {A : HMat ℕ}

namespace TensorWalls

namespace Agree

theorem X (h : Y.Agree pool D Y') (hs : ↑s ⊆ pool) (ha : (D s).Valid A) :
    Y.X s A = Y'.X s A :=
  (h.wall hs).X ha

theorem d (h : Y.Agree pool D Y') (hs : ↑s ⊆ pool) (ha : (D s).Valid A)
    {p : Wall ℤ} (hp : (D s).Step p) :
    Y.d s p A = Y'.d s p A :=
  (h.wall hs).d ha hp

theorem refl (Y : TensorWalls C) (pool D) : Y.Agree pool D Y :=
  ⟨fun _ => .refl .., fun _ _ _ _ _ => rfl⟩

theorem symm (h : Y.Agree pool D Y') : Y'.Agree pool D Y :=
  ⟨fun hs => (h.wall hs).symm, fun hs ht st ha hb => (h.mul hs ht st ha hb).symm⟩

theorem trans (h : Y.Agree pool D Y') (g : Y'.Agree pool D Y'') : Y.Agree pool D Y'' :=
  ⟨fun hs => (h.wall hs).trans (g.wall hs),
    fun hs ht st ha hb => (h.mul hs ht st ha hb).trans (g.mul hs ht st ha hb)⟩

theorem mono (h : Y.Agree pool D Y') {pool' : Set ℕ} (hsub : pool' ⊆ pool) :
    Y.Agree pool' D Y' :=
  ⟨fun hs => h.wall (hs.trans hsub),
   fun hs ht => h.mul (hs.trans hsub) (ht.trans hsub)⟩

end Agree

theorem RightAction.agree_right [C.Tensor] {W : TensorWalls C}
    (h : W.RightAction pool D E Y) (g : Y.Agree pool E Y') :
    W.RightAction pool D E Y' where
  on hs ht st ha hb := by
    rw [← g.X ht hb]
    exact h.on hs ht st ha hb
  iso := h.iso
  mul_unit := h.mul_unit
  assoc hs ht hu st su tu ha hb hx := by
    rw [← g.X hu hx, ← g.mul ht hu tu hb hx]
    exact h.assoc hs ht hu st su tu ha hb hx
  d_left hs ht st ha hb hp := by
    rw [← g.X ht hb]
    exact h.d_left hs ht st ha hb hp
  d_right hs ht st ha hb hp := by
    rw [← g.d ht hb hp]
    exact h.d_right hs ht st ha hb hp

end TensorWalls

namespace C05.Padded

variable [C.Tensor] {W : Padded T C} {P : Finset ℕ → HMat ℕ → Prop}

theorem MarkCompat.agree_right (h : W.MarkCompat pool D E P Y)
    (g : Y.Agree pool E Y') : W.MarkCompat pool D E P Y' := by
  intro s t A B H u hs ht st ha hb hx hu
  rw [← g.X ht hb]
  exact h hs ht st ha hb hx hu

variable [C.Linear KB]

theorem Laws.agree_right (h : W.Laws pool D E P Y)
    (g : Y.Agree pool E Y') : W.Laws pool D E P Y' :=
  ⟨h.action.agree_right g, h.compat.agree_right g, h.laws, h.markLaws, h.linear⟩

theorem CoverLaws.agree_right (h : W.CoverLaws pool D E P Y)
    (g : Y.Agree pool E Y') : W.CoverLaws pool D E P Y' :=
  ⟨h.toLaws.agree_right g, h.cover, h.markCover⟩

theorem LexLaws.agree_right (h : W.LexLaws pool D E P Y)
    (g : Y.Agree pool E Y') : W.LexLaws pool D E P Y' :=
  ⟨h.toLaws.agree_right g, h.lex, h.markLex⟩

theorem IsExtension.agree_right [C.Length] {z p} (h : W.IsExtension z p Y)
    (g : Y.Agree p WallDom.rat Y') : W.IsExtension z p Y' :=
  ⟨h.toCoverLaws.agree_right g, h.rk⟩

end C05.Padded
end OAI.NumberTheory.BSD.RADCOM
