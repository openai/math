module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.Basic
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Standard
import OAI.NumberTheory.BSD.RADCOM.Pencil.Linearity
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-! Positive definite pencil of a marked wall system. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.WallRep

open Sheet Pen HMat

variable {T : Tower} {C : Sheet} {J : Type}

section
variable (W : WallRep C J) (m : MarkMap T C) (s : Finset ℕ)

@[simp] theorem wallPD_dom : (W.wallPD m s).dom = pdDom s :=
  hull_wallDom s

/-- Penetration of the wall-PD grid into a full pencil module:
the action of the marker extends. -/
structure WallPencil [C.Linear KB] (F : Pen T C) : Prop extends F.PD s where
  obj {A} : A.WallPD s → F.obj A = W.X A
  map {A B x} : A.WallPD s → B.WallPD s → x ∈ T.H (B-A) → F.map A B x = m (B-A) A x
end

variable {W : WallRep C J} {m : MarkMap T C} {s : Finset ℕ}

lemma IsRat.bottom_constant [C.Length] [C.Ranked] {c : ℝ} (hr : W.IsRat s c)
    {A : HMat ℕ} (ha : A.WallPD s) :
    (W.X A).full = ⊥ ↔ c = 0 := by
  rw [← Ob.rk_eq_zero, hr.rk ha.valid, mul_eq_zero,
    or_iff_left (detP_pos.mpr ha.pd.restr).ne']

variable [C.Linear KB]

variable [C.Reg] [T.Laws] [Pen.Laws]

variable (hm : W.MarkLaws (.rat s) (WallDom.rat s).Valid m)
variable (hlin : W.MarkLinear (.rat s) m)
variable (hc : W.MarkCover (.rat s) (WallDom.rat s).Valid m)
variable (hlex : m.Lex (.rat s) (WallDom.rat s).Valid)

include hm hlin hc hlex

lemma MarkLaws.wallPencil_of_bottom
    (hz : ∀ A B : HMat ℕ, A.WallPD s → B.WallPD s →
      (W.X A).full = ⊥ → (W.X B).full = ⊥) :
    W.WallPencil m s (W.wallPD m s) := by
  have hs := WallDom.MarkSlice.wall s
  have hr := hm.markPen_rawEx hs (wall_grid s) hlex hc
    (by simpa only [zero_add, mem_wallDom] using fun A ha B hb => hz A B ha hb)
  have he := hr.rawLex.up_eqOn
  refine
    { toPD := { hr.up_ex with
        map_sca := (hr.rawLex.up_linear (hm.markPen_linear hs hlin)).map_sca
        supp := rfl
        dom := wallPD_dom .. }
      obj := ?_
      map := ?_ }
  · intro A ha
    rw [wallPD, he.obj ha, markPen_obj, zero_add]
  · intro A B x ha hb hx
    rw [wallPD, he.map ha hb hx, hm.markPen_map hs ha hb hx, zero_add]

lemma MarkLaws.wallPencil [C.Length] [C.Ranked] {c : ℝ} (hr : W.IsRat s c) :
    W.WallPencil m s (W.wallPD m s) :=
  hm.wallPencil_of_bottom hlin hc hlex (fun _ _ ha hb =>
    (hr.bottom_constant hb).mpr ∘ (hr.bottom_constant ha).mp)

end OAI.NumberTheory.BSD.RADCOM.WallRep
