module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Sound
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BundleDefs
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
variable {T : Tower} {W : Coh}

/-- Rank at 0. -/
def rk (F : Pen T W.C) : ℝ := W.r (F.obj 0)

variable [W.C.Linear KB]

/-- Elliptic family. -/
structure Family (F : Pen T W.C) : Prop extends F.Ex, F.Linear where
  bun : F.Bun
  dom : F.dom = Pen.all F.supp

namespace Family
variable {F : Pen T W.C} (h : F.Family) {u : HMat ℕ}
include h

lemma ex : F.Ex := h.toEx
lemma lex : F.Lex := h.toLex
lemma act : F.Act := h.toAct
lemma linear : F.Linear := h.toLinear
lemma domain : Domain F.supp F.dom := h.toDomain

lemma mem_iff : u ∈ F.dom ↔ u.Width F.supp := by rw [h.dom]; rfl

lemma mem (hu : u.Width F.supp) : u ∈ F.dom := h.mem_iff.mpr hu

lemma zero_mem : 0 ∈ F.dom := h.mem .zero

lemma nonempty : F.dom.Nonempty := ⟨_, h.zero_mem⟩

lemma fine : F.Fine := ⟨h.ex, h.linear, h.nonempty⟩

lemma sound : F.Sound W.Bundle := h.fine.sound h.bun

end Family

lemma Sound.family {F : Pen T W.C} (h : F.Sound W.Bundle)
    (hd : F.dom = Pen.all F.supp) : F.Family :=
  ⟨h.ex, h.linear, h.all, hd⟩

end OAI.NumberTheory.BSD.RADCOM.Pen
