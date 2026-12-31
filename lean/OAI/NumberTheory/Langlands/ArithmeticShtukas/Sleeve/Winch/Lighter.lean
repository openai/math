module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Winch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Gait
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Winch.Igniter
import OAI.NumberTheory.Langlands.Price.Display

/-! Firing from full dial. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open _root_.CategoryTheory UpperHalfPlane LatticeModifications.Sweep

variable {X Y : Davit} {t : ℚ} {d : ℕ}

lemma Winch.flares (w : Winch X Y t)
    {c : Cable d X.dial Y.dial} {b : Bow X.dial.C.triCat}
    {m : Meter} {η g δ : ℝ} {k : ℕ} {π : X.dial.C ⟶ X.dial.C}
    [X.enter.Full] [X.enter.Faithful]
    (dress : X.dial.Shows X.dial π c.r)
    (square : ∀ v, IsoArrow (b.β.app v) (π.h.map (c.α.app v)))
    (clutch : m.Clutches X.dial X.dial c.U.obj c.a c.offset c.r)
    (small : m.Small I c.a c.offset δ) (le : δ ≤ η)
    (q : ∃ f, Detect.Signal.Quick (X.dial.price I) b η g k f ∧
      ∀ v, |X.fee v - f v| ≤ η * (X.dial.price I).mass v)
    (passive : (X.dial.price I).Sends (X.dial.price I) b.A 0)
    (ga : Gait X X b.A) (gt : Gait X X b.T) :
    ∃ a, w.Fires c a η g k := by
  obtain ⟨A, ea, pa, ⟨i⟩⟩ := ga
  obtain ⟨T, et, pt, ⟨j⟩⟩ := gt
  obtain ⟨β, βeq⟩ := Gait.pull (i.hom ≫ Functor.whiskerLeft X.enter b.β ≫ j.inv)
  refine ⟨⟨A, T, β, ea, et⟩, w.fires ?_ dress square clutch small le q ?_ pa pt⟩
  · refine ⟨i, fun v => ⟨j.app v, ?_⟩⟩
    erw [βeq v, NatTrans.comp_app, NatTrans.comp_app,
      Category.assoc, Category.assoc, (j.app v).inv_hom_id, Category.comp_id]
    rfl
  · constructor
    · intro p v h
      apply (X.view I).ge_iff.mp
      intro a ha
      exact (X.dial.price I).high_iso (passive.ge ((X.view I).ge_iff.mpr h) ha) (i.app v).symm
    · intro p v h
      exact (X.view I).low_iff.mp
        ((X.dial.price I).low_iso (passive.low ((X.view I).low h)) (i.app v).symm)
