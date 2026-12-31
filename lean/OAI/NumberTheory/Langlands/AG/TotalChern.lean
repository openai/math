module

public import OAI.NumberTheory.Langlands.AG.Chern
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Total Chern class
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open PowerSeries

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {X Y : Space k} {E F G : QC X}

/-- Total Chern class. -/
def totalChern (E : QC X) : PowerSeries (A X) :=
  PowerSeries.mk (chern E)

@[simp] lemma coeff_totalChern (E : QC X) (i : ℕ) :
    coeff i (totalChern E) = chern E i := coeff_mk ..

variable [ChernAPI k]

lemma totalChern_iso (h : E.IsBundle) (e : E ≅ F) :
    totalChern E = totalChern F := by
  apply PowerSeries.ext
  simp only [coeff_totalChern]
  exact chern_iso h e

lemma totalChern_pull (h : E.IsBundle) (f : Y ⟶ X) :
    totalChern ((QC.pull f).obj E) =
      PowerSeries.map (A.pull f).toRingHom (totalChern E) := by
  apply PowerSeries.ext
  simp only [coeff_map, coeff_totalChern]
  exact chern_pull h f

lemma constantCoeff_totalChern (h : E.IsBundle) :
    constantCoeff (totalChern E) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_totalChern, chern_zero h]

lemma totalChern_isUnit (h : E.IsBundle) : IsUnit (totalChern E) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_totalChern h]
  exact isUnit_one

lemma totalChern_line (L : QC.Line X) :
    totalChern L.sheaf = 1 + C (c1 L) * PowerSeries.X := by
  apply PowerSeries.ext
  intro i
  rw [coeff_totalChern, map_add, coeff_one, coeff_C_mul, coeff_X]
  match i with
  | 0 => simp [chern_zero L.isLine.isBundle]
  | 1 => simp [c1]
  | i+2 =>
    rw [chern_above L.isLine (by omega)]
    simp

lemma totalChern_ses (he : E.IsBundle) (hf : F.IsBundle) (hg : G.IsBundle)
    (f : E ⟶ F) (g : F ⟶ G)
    (h : ∀ ⦃R⦄ (x : X R), Function.Injective (f.app x) ∧
      Function.Exact (f.app x) (g.app x) ∧ Function.Surjective (g.app x)) :
    totalChern F = totalChern E * totalChern G := by
  apply PowerSeries.ext
  simp only [coeff_mul, coeff_totalChern]
  exact chern_ses he hf hg f g h

end OAI.NumberTheory.Langlands.AG
