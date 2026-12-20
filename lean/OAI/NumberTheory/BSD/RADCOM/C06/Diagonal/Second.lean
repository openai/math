module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Services
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Freeze
import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Naturality

/-!
# Diagonal transfer preserving images of translated systems
-/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

open Sheet

private theorem ink_transfer [UPTheory] [WallFreezeTheory]
    {T : Tower} [T.BasicLaws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Linear KB]
    {g : Chart} {W : ℕ → WallRep C ℤ} {B : Batch g g.r W}
    {m : ℕ → MarkMap T C} (I : B.Ink m) (U : Ultrafilter ℕ) [FreeUl U] :
    Transfer U g.l g.r W m (I.transfer U) where
  acts := I.acts_transfer U
  preserves := by
    intro D _ _ _ F _ _ G _ lift b hb c _ N std f hom kept A H u ha h hu
    obtain ⟨L⟩ := Batch.build g.minScope hb std
    let P : Comparison U D L B :=
      { l := .id U D
        r := { F := F, G := G, lift := lift }
        sub := Finset.Subset.refl _
        z := 0
        valid := WallDom.valid_zero ..
        f := f
        hom := fun i => by rw [WallRep.shift_zero]; exact hom i }
    have k : P.Keeps m := by
      intro i A H u ha h hu
      rw [show P.z = 0 from rfl, zero_add]
      exact kept i ha h hu
    have e := P.transfer_im I k ha h hu
    rw [show P.z = 0 from rfl, zero_add, Comparison.thinMap, Comparison.thinMap,
      ← UP.cut_im (P.fits ha), ← UP.cut_im (P.fits (ha.add h))] at e
    exact e

public theorem second [UPTheory] [WallFreezeTheory] : Second where
  transfer := by
    intro T _ C _ _ _ _ U _ l r W m pair std acts
    obtain ⟨g, rfl, rfl, _⟩ := pair.chart (Finset.Subset.refl r) pair.disj
    obtain ⟨B⟩ := Batch.build_std g.minScope std
    obtain ⟨I⟩ := B.ink acts
    exact ⟨_, ink_transfer I U⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
