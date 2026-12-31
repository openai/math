module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Dispatch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Gait
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Inboard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Winch.Cravat

/-! Dispatch against a cable. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Dispatch

open LatticeModifications.Sweep _root_.CategoryTheory

variable {X Y : Davit} {t : ℚ} {p : Dispatch X Y t}

lemma ride [Y.enter.Full] [Y.enter.Faithful] (g : Gait X Y p.S) : Nonempty p.Ride := by
  obtain ⟨S, e, s, ⟨i⟩⟩ := g
  obtain ⟨β, eq⟩ := Gait.pull (p.β ≫ i.inv)
  refine ⟨S, β, e, s, i, fun v => ?_⟩
  erw [eq, NatTrans.comp_app, Category.assoc, i.inv_hom_id_app, Category.comp_id]

lemma Ride.coupled {d : ℕ} {c : Cable d X.dial Y.dial} (r : p.Ride)
    (board : Inboard X.Q (Y.home t) (p.L ⋙ Y.enter))
    (source : ∀ u : ℚ, |(u:ℝ)| ≤ 1 → ∀ v,
      Nonempty (Y.enter.obj (p.L.obj ((p.readX u).obj v)) ≅
        (tap d Y.dial.C u).obj (c.A (X.enter.obj v))))
    (square : ∀ v, IsoArrow (p.β.app v) ((tap d Y.dial.C c.t).map (c.β (X.enter.obj v)))) :
    r.winch.Coupled c where
  exact := r.exact
  source := source
  square v :=
    Winch.via ⟨Iso.refl _, r.iso.app v, (r.travels v).trans (Category.id_comp _).symm⟩ (square v)
  gives h := by
    subst t
    refine Inboard.gives (F := p.L ⋙ Y.enter) ?_ ?_ ?_
    · exact Y.view
    · exact board
    · exact fun _ => ⟨Iso.refl _⟩
