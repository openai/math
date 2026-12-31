module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Dispatch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bracket
import OAI.NumberTheory.Langlands.Price.Display

/-! The record condition need only be checked in full, on the dispatch. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Dispatch

open _root_.CategoryTheory UpperHalfPlane Filter

variable {X Y : Davit} {t : ℚ}

def deliver (p : Dispatch X Y t) {m : X.Coef} {v : X.Act}
    (q : m ⟶ (p.readX t).obj v) :
    Y.enter.obj (p.L.obj m) ⟶ p.S.obj (X.enter.obj v) :=
  Y.enter.map (p.L.map q) ≫ p.β.app v

def Covers (p : Dispatch X Y t) (τ : ℝ) (m : X.Coef) (v : X.Act) : Prop :=
  ∀ q : m ⟶ (p.readX t).obj v,
    Safe (Y.dial.price I) Y.fee τ (p.deliver q)

variable {p : Dispatch X Y t}

lemma Covers.pull {τ : ℝ} {m m' : X.Coef} {v v' : X.Act}
    (h : p.Covers τ m' v') (i : m ≅ m') (j : v ≅ v') :
    p.Covers τ m v := by
  intro q
  refine (h (i.inv ≫ q ≫ (p.readX t).map j.hom)).pull
    ((p.L ⋙ Y.enter).mapIso i) ((X.enter ⋙ p.S).mapIso j) ?_
  change p.deliver _ ≫ (X.enter ⋙ p.S).map j.hom = (p.L ⋙ Y.enter).map i.hom ≫ p.deliver _
  change ((p.L ⋙ Y.enter).map q ≫ p.β.app _) ≫ _ = _ ≫ (p.L ⋙ Y.enter).map _ ≫ p.β.app _
  erw [← Category.assoc ((p.L ⋙ Y.enter).map i.hom), ← (p.L ⋙ Y.enter).map_comp,
    i.hom_inv_id_assoc, (p.L ⋙ Y.enter).map_comp, Category.assoc, Category.assoc, ← p.β.naturality]
  rfl

lemma Ride.finishes {μ : Mesh} {M : ℕ → X.Coef} {u : ℕ → X.Act}
    (r : p.Ride)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in μ.along, p.Covers (ε * (μ.d j : ℝ)) (M j) (u j)) :
    r.winch.Finishes μ M u := by
  intro ε hε
  filter_upwards [h ε hε] with j h
  intro q V g tri
  have safe : Safe (Y.dial.price I) Y.fee (ε * (μ.d j : ℝ))
      (Y.enter.map (p.L.map q ≫ r.β.app _)) := by
    refine (h q).pull (Iso.refl _) (r.iso.app _) ?_
    erw [Y.enter.map_comp, Category.assoc, r.travels, Iso.refl_hom, Category.id_comp]
    rfl
  change Bracket (Y.P I) Y.y _ V
  exact (safe ((Y.view I).exact tri)).change fun b =>
    Y.charge.iso ((Y.view I).lower b V).some
