module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.CurtainImpl

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Raw.Sheet
open P2 P4 Common

variable {C : Context} {v : Place ℚ} {y : ℝ} {α : Type*} {z : GQ → α}

/-- Detect equality by monochromatic restrictions, splitting the color
at a single leaf of a star. -/
lemma deck_detect {D : Sheet C} {A : Primary} {a : Spokes}
    {c p n} {X : C.R.sat.RAb}
    {f g : X ⟶ ((D.deck a A c p n).band v).L}
    (ha : Valid C a) (hy : a.Leaf y)
    (hz : IsLocallyConstant z)
    (check : ∀ b : Spokes, Valid C b → a ≤ b →
      b.root = a.root → b.face = a.face → b.spoke y ≤ a.spoke y →
      ∀ h, (∀ k, b.wind y k ≠ 0 → z k = z h) →
      let t := ((D.deckRes D a b A c c p n).localMap v).mapL
      f ≫ t = g ≫ t) : f = g := by
  exact deck_detect_impl ha hy hz check

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
