module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Arrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Sys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Verdict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade.Sunrise


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

variable {C : Context}

namespace Fat

private theorem solution (C : Context) :
    ∃ e : ∀ (X : Ribbon), X.Fat → X.Valid C → (s : Set ℝ) → Wide.Epic (res C (X.keep s) X),
      (∀ X h hx s, (e X h hx s).ceil = X.ceil C + X.bonus) ∧
      (∀ X h hx s a ha, ((e X h hx s).split (a := a) ha).section_.over (C.inBlock (X.axes C))) ∧
      ∀ {I : Type} {u : I → ℝ} {X : I → Ribbon} (hx : Ctrl C u X)
        (h : ∀ i, (X i).Fat) (_ : Gapped u X) (s : I → Set ℝ),
        Wide.Epic.Tame C.tame Place.sizeR u (fun i => e _ (h i) (hx.valid i) (s i)) := by
  exact Cascade.sunrise (Cascade.lite C)

variable {X : Ribbon} (h : X.Fat) (hx : X.Valid C) (s : Set ℝ)

def epic (h : X.Fat) (hx : X.Valid C) (s : Set ℝ) : Wide.Epic (res C (X.keep s) X) :=
  (solution C).choose _ h hx s

theorem epic_ceil : (h.epic hx s).ceil = X.ceil C + X.bonus :=
  (solution C).choose_spec.1 ..

theorem epic_over (a ha) :
    ((h.epic hx s).split (a := a) ha).section_.over (C.inBlock (X.axes C)) :=
  (solution C).choose_spec.2.1 X h hx s a ha

theorem valid (h : X.Fat) (hx : X.Valid C) (s) : (X.keep s).Valid C :=
  hx.keep_of s fun i hi _ => (Spoke.mass_nonneg _).trans (h i hi).le

end Fat

variable {I : Type} {u : I → ℝ} {X : I → Ribbon}

theorem Ctrl.fat_epic (hx : Ctrl C u X) (h : ∀ i, (X i).Fat) (hg : Gapped u X)
    (s : I → Set ℝ) :
    Wide.Epic.Tame C.tame Place.sizeR u (fun i => (h i).epic (hx.valid i) (s i)) :=
  (Fat.solution C).choose_spec.2.2 hx h hg s

theorem Ctrl.fat_keep (hx : Ctrl C u X) (h : ∀ i, (X i).Fat) (s : I → Set ℝ) :
    Ctrl C u (fun i => (X i).keep (s i)) :=
  hx.keep_of s fun i j hj _ => (Spoke.mass_nonneg _).trans (h i j hj).le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
