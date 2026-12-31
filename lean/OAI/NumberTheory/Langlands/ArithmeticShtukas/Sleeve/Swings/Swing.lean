module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Winch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Loom.Tight
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.House
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Scale

/-!
# Swinging between effective stations

Move units and/or stations; respect all homes and prices of the dial
and the reading, up to a common scale. Pass tightness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open DG LatticeModifications.Sweep _root_.CategoryTheory UpperHalfPlane

variable {X Y Z : Davit}

structure Swings (F : X.Act ⥤ Y.Act) (π : X.dial.C ⟶ Y.dial.C) (r : ℝ) : Prop where
  exact : TriCat.Exact F
  square : Nonempty (F ⋙ Y.enter ≅ X.enter ⋙ π.h)
  shows : X.dial.Shows Y.dial π r
  scales (v) : Y.fee (π.obj v) = r * X.fee v
  home (t) : ∀ v ∈ X.home t, ∃ w ∈ Y.home t, Nonempty (π.obj v ≅ w)
  passes : X.loom.Passes Y.loom F

namespace Swings

variable {F : X.Act ⥤ Y.Act} {π : X.dial.C ⟶ Y.dial.C} {r : ℝ}

lemma pos (h : Swings F π r) : 0 < r := (h.shows I).pos

lemma agree (h : Swings F π r) (v) :
    Nonempty (Y.enter.obj (F.obj v) ≅ π.obj (X.enter.obj v)) :=
  ⟨h.square.some.app v⟩

lemma read (h : Swings F π r) (v) : Y.y (F.obj v) = r * X.y v :=
  (Y.charge.iso (h.agree v).some).trans (h.scales _)

lemma display (h : Swings F π r) (z) : ((X.P z).scale r 0).Display (Y.P z) F := by
  have d := (((X.view z).scale h.pos 0).trans (h.shows z).display).of_iso h.square.some.symm
  exact {
    exact := h.exact
    charge := fun v => ((Y.view z).charge _).symm.trans (d.charge v)
    high := fun _ _ e => (Y.view z).high_iff.mp (d.high e)
    low := fun _ _ e => (Y.view z).low_iff.mp (d.low e)
  }

lemma lower (h : Swings F π r) (z b v) :
    Nonempty ((Y.P z).lower b (F.obj v) ≅ F.obj ((X.P z).lower b v)) := by
  simpa only [Price.scale_lower, sub_zero] using (h.display z).lower b v

lemma mass (h : Swings F π r) (z v) :
    (Y.P z).mass (F.obj v) = r * (X.P z).mass v :=
  ((h.display z).mass v).trans ((X.P z).scale_mass h.pos 0 v)

lemma low (h : Swings F π r) {z b v} (i : (X.P z).Low b v) : (Y.P z).Low b (F.obj v) :=
  (h.display z).low (by simpa only [Price.scale_low, sub_zero] using i)

lemma trans {G : Y.Act ⥤ Z.Act} {ρ : Y.dial.C ⟶ Z.dial.C} {s : ℝ}
    (h : Swings F π r) (k : Swings G ρ s) :
    Swings (F ⋙ G) (π ≫ ρ) (r * s) where
  exact := h.exact.comp k.exact
  square := ⟨Functor.isoWhiskerLeft F k.square.some ≪≫ Functor.isoWhiskerRight h.square.some ρ.h ≪≫
    Functor.isoWhiskerLeft X.enter (DMap.hComp π ρ).symm⟩
  shows z := (h.shows z).trans (k.shows z)
  scales v := by
    rw [Z.charge.iso (DMap.objComp ..), k.scales, h.scales]
    ring
  home t v hv := by
    obtain ⟨u, m, ⟨i⟩⟩ := h.home t v hv
    obtain ⟨w, n, ⟨j⟩⟩ := k.home t u m
    exact ⟨w, n, ⟨DMap.objComp .. ≪≫ ρ.h.mapIso i ≪≫ j⟩⟩
  passes := h.passes.comp k.passes

lemma spreads (h : Swings F π 1) : Spreads F := by
  have d (z) : (X.P z).Display (Y.P z) F := by
    simpa only [Price.scale_one] using h.display z
  intro R n Γ Γ'
  refine ⟨d I, fun v => (h.read v).trans (one_mul _), h.passes, ?_⟩
  intro _ _ _ t
  exact Inn.widen (X := X.inn Γ) (Y := Y.inn Γ') t h.shows (h.home _) d
    (fun v => ⟨(h.agree v).some.symm⟩)

end Swings
