module

public import OAI.CategoryTheory.Langlands.Skew.Batch.Limit.Shift

/-!
# Transporting transitions on skew shifts

For the dictionary (inversion of transitions) it suffices to transport
natural transitions from backward shifts, with specified range.
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open Depths _root_.MeasureTheory Filter
open scoped Ac Topology

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I}
variable [Serre.Available.{0}]

namespace Batch.Limit

variable (L : B.Limit U) (s : ∀ i j, Shift (M i j))
variable (η : ∀ i j (X : (M i j).C), Mor ((s i j).F X) X)

def eta (X : L.P.cat) : Mor ((L.shift s).F X) X :=
  L.P.mapPi _ _ (fun i j => η i j (X.rep i j))

theorem eta_natural (h : ∀ i j {X Y} (f : Mor X Y),
    (s i j).F.map f ≫ₐ η i j Y = η i j X ≫ₐ f)
    {X Y : L.P.cat} (f : Mor X Y) :
    (L.shift s).F.map f ≫ₐ L.eta s η Y = L.eta s η X ≫ₐ f := by
  have hmap (X Y : L.P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
      (L.shift s).F.map (L.P.map X Y f) ≫ₐ L.eta s η Y =
        L.eta s η X ≫ₐ L.P.map X Y f := by
    change (L.F s).map _ ≫ₐ _ = _
    unfold eta ULPlan.mapPi
    erw [F_map, ← ULPlan.map_seq, ← ULPlan.map_seq]
    exact L.P.map_congr _ _ fun i => Mor.pi_ext fun j => h i j ((f i).coord j)
  obtain ⟨Z, a, b, ia, ea⟩ := L.P.roof f
  apply ((L.shift s).F.map_isIso ia).epic.cancel.mp
  rw [← Mor.seq_assoc, ← AF.map_seq, ea]
  rw [hmap]
  conv_rhs => rw [← Mor.seq_assoc, hmap, Mor.seq_assoc, ea]

theorem eta_range (d : ℝ) (h : ∀ i j X, (η i j X).range = D d X)
    (X : L.P.cat) :
    (L.eta s η X).range = D d X := by
  unfold eta
  rw [← ULPlan.subPi_range]
  rw [← L.subPi_D]
  exact congrArg _ (funext fun i => funext fun j => h i j _)

end Batch.Limit

end OAI.CategoryTheory.Langlands.Skew
