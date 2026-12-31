module

public import OAI.CategoryTheory.Langlands.Slicing.Tube
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Screens in a batch limit
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open _root_.MeasureTheory Set Filter Topology
open Skew Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I}

variable [Serre.Available.{0}]

lemma subPi_tensor (L : B.Limit U) (X Y : L.P.cat)
    (s : ∀ i j, Sb (X.rep i j)) (t : ∀ i j, Sb (Y.rep i j)) :
    L.P.subPi (X ⊗ₒ Y) (fun i j => (s i j).tensor (t i j)) =
      (L.P.subPi X s).tensor (L.P.subPi Y t) := by
  rw [← L.P.range_inclPi X, ← L.P.range_inclPi Y, ← Mor.range_tensor,
    ULPlan.inclPi, ULPlan.inclPi, ← L.P.mapPi_tensor, ← L.P.subPi_range]
  rfl

namespace Tube

variable (X Y : Tube M) (L : B.Limit U)

abbrev Buttons :=
  ∀ i j, Mor (X.raw i j ⊗ₒ Y.raw i j) (X.raw i j ⊗ₒ Y.raw i j)

abbrev board (d) := X.W L d ⊗ₒ Y.W L d

def downL {d b : ℝ≥0} (h : d ≤ b) :
    Mor (X.board Y L b) (X.board Y L d) :=
  down (X.limit L ⊗ₒ Y.limit L) h

lemma down_board {d b : ℝ≥0} (h : d ≤ b) :
    L.P.mapPi (X.board Y L b) (X.board Y L d)
        (fun i j => down (X.raw i j ⊗ₒ Y.raw i j) h) =
      X.downL Y L h :=
  L.P.mapPi_tensor (X.W L b) (X.W L d) (Y.W L b) (Y.W L d)
    (fun i j => down (X.raw i j) h) (fun i j => down (Y.raw i j) h)

variable (f g : X.Buttons Y)

def panel (d : ℝ≥0) :=
  L.P.mapPi (X.board Y L d) (X.board Y L d)
    (fun i j => (win d).map (f i j))

lemma panel_down {d b : ℝ≥0} (h : d ≤ b) :
    X.panel Y L f b ≫ₐ X.downL Y L h =
      X.downL Y L h ≫ₐ X.panel Y L f d := by
  unfold panel
  rw [← X.down_board, ← L.P.mapPi_seq, ← L.P.mapPi_seq]
  exact L.P.mapPi_congr _ _ (fun i j => natural (f i j) h)

def press :
    Mor (X.limit L ⊗ₒ Y.limit L) (X.limit L ⊗ₒ Y.limit L) :=
  assemble (X.panel Y L f) (X.panel_down Y L f)

lemma win_press (d : ℝ≥0) : (win d).map (X.press Y L f) = X.panel Y L f d := rfl

lemma press_aid :
    X.press Y L (fun _ _ => aid _) = aid _ := by
  apply win_ext
  intro d
  rw [AF.map_aid]
  change X.panel Y L (fun _ _ => aid _) d = aid (X.board Y L d)
  rw [panel, ← L.P.mapPi_aid]
  exact L.P.mapPi_congr _ _ (fun i j => (win d).map_aid _)

lemma press_sub :
    X.press Y L (fun i j => f i j - g i j) =
      X.press Y L f - X.press Y L g := by
  apply win_ext
  intro d
  rw [AF.map_sub]
  change X.panel Y L (fun i j => f i j - g i j) d = X.panel Y L f d - X.panel Y L g d
  unfold panel
  rw [← L.P.mapPi_sub]
  exact L.P.mapPi_congr _ _ (fun i j => (win d).map_sub (f i j) (g i j))

lemma press_seq :
    X.press Y L (fun i j => f i j ≫ₐ g i j) =
      X.press Y L f ≫ₐ X.press Y L g := by
  apply win_ext
  intro d
  rw [AF.map_seq]
  change X.panel Y L (fun i j => f i j ≫ₐ g i j) d =
    X.panel Y L f d ≫ₐ X.panel Y L g d
  unfold panel
  rw [← L.P.mapPi_seq]
  exact L.P.mapPi_congr _ _ (fun i j => (win d).map_seq (f i j) (g i j))

lemma press_screen (d : ℝ≥0) (s : ∀ i j, Sb (win d (X.raw i j))) :
    L.P.subPi (X.board Y L d) (fun i j => screen (f i j) (s i j)) =
      screen (d := d) (X.press Y L f) (L.P.subPi (X.W L d) s) := by
  change _ = (X.panel Y L f d).push ((L.P.subPi (X.W L d) s).tensor (⊤ : Sb (Y.W L d)))
  rw [← L.P.subPi_top, ← subPi_tensor, panel, ← L.P.subPi_push]
  rfl

end Tube

end OAI.CategoryTheory.Langlands.Slicing
