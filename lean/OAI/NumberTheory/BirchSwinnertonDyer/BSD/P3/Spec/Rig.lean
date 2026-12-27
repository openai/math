module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Weights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Plaza
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline.Mount

/-!
# Rig via sheet wiring

We work with any finite subset I of available live axes (infinite set in ℝ).
The positive rectangle d on I extends by reference to a sheet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec Laurent SAC

variable (C : P4.Context) {I : Finset ℝ} (live : ↑I ⊆ C.model.axes)

def mount (C : P4.Context) {I : Finset ℝ} (live : ↑I ⊆ C.model.axes) :
    Headline.Mount C I :=
  ⟨.subtype _, fun i => live i.property⟩

variable (d : Chart weights I)

def sheet : Raw.Sheet C :=
  (mount C live).sheet (fun i => poles (d.val i)) d.property

theorem sheet_hit (i : I) :
    sheet C live d i = poles (d.val i) :=
  (mount C live).sheet_hit ..

theorem sheet_miss {x} (hx : x ∉ I) : sheet C live d x = C.R.ref :=
  (mount C live).sheet_miss _ _ (by rintro ⟨i,rfl⟩; exact hx i.property)

theorem sheet_width (i : I) :
    (sheet C live d).width i = weights.width (d.val i) :=
  (mount C live).sheet_width ..

theorem sheet_volume :
    (sheet C live d).volume = ∏ i, (weights.width (d.val i) / C.R.b) :=
  (mount C live).sheet_volume ..

theorem sheet_rect :
    (sheet C live d).rect =
      P2.Box.window C.R.ref ((Function.Embedding.subtype _).trans P4.realAxis)
        (fun i => poles (d.val i)) :=
  (mount C live).sheet_rect ..


theorem sheet_mono : Monotone (sheet C live) := by
  intro d e h x
  by_cases hx : x ∈ I
  · change sheet C live d (⟨x,hx⟩ : I) ≤ sheet C live e (⟨x,hx⟩ : I)
    rw [sheet_hit, sheet_hit]
    exact (poles_le ..).mpr (h _)
  · rw [sheet_miss _ _ _ hx, sheet_miss _ _ _ hx]

abbrev rig : Rig (plaza C) weights I where
  W d := (sheet C live d).W
  inc h := Raw.Sheet.inc (sheet_mono C live h)
  inc_refl _ := Raw.Sheet.inc_refl _
  inc_trans _ _ := Raw.Sheet.inc_inc _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
