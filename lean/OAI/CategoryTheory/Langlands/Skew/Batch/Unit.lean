module

public import OAI.CategoryTheory.Langlands.Skew.Batch.Tensor

/-!
# Packet-level virtual units
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew.Batch

open NumberTheory.Langlands

open Depths _root_.MeasureTheory Filter
open scoped Ac Topology

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I}
variable [Serre.Available.{0}]
variable (B U)

@[instance_reducible]
def unit (d : ℝ) : B.cat U := (B.plan U).obj _ (Moderate.unit d)

@[simp] theorem rep_unit (d : ℝ) (i) (j) :
    (B.unit U d).rep i j = (M i j).w.I d := rfl

def drop {d b : ℝ} (h : d ≤ b) : Mor (B.unit U b) (B.unit U d) :=
  (B.plan U).mapPi _ _ fun i j => (M i j).w.drop h

variable {B U}

def χ (d : ℝ) (X : B.cat U) : Mor X (X ⊗ₒ B.unit U d) :=
  (B.plan U).mapPi _ _ fun i j => (M i j).w.χ d (X.rep i j)

def tail (d : ℝ) (X : B.cat U) : Sb X :=
  (B.plan U).subPi X fun i j => D d (X.rep i j)

theorem χ_epic (d : ℝ) (X : B.cat U) : (χ d X).Epic :=
  (B.plan U).mapPi_epic _ _ fun i j => (M i j).w.χ_epic _ _

theorem χ_ker (d : ℝ) (X : B.cat U) : (χ d X).ker = tail d X := by
  rw [χ, ← ULPlan.subPi_ker, tail]
  simp only [ModelData.χ_ker]

theorem χ_nat (d : ℝ) {X Y : B.cat U} (f : Mor X Y) :
    f ≫ₐ χ d Y = χ d X ≫ₐ f ▷ₐ B.unit U d := by
  refine (B.plan U).natural (AF.id _) (tRight (B.unit U d)) (χ d) ?_ f
  intro X Y g
  change (B.plan U).map X Y g ≫ₐ _ = _ ≫ₐ (B.plan U).map X Y g ▷ₐ _
  unfold χ ULPlan.mapPi
  rw [← ULPlan.map_whiskerRight, ← ULPlan.map_seq, ← ULPlan.map_seq]
  exact (B.plan U).map_congr _ _ fun i => Mor.pi_ext fun j =>
    (M i j).w.χ_nat d ((g i).coord j)

theorem χ_triangle (d : ℝ) (X Y : B.cat U) :
    χ d X ▷ₐ Y ≫ₐ (tAssoc X (B.unit U d) Y).hom =
      X ◁ₐ (χ d Y ≫ₐ (tBraid Y (B.unit U d)).hom) := by
  unfold χ ULPlan.mapPi
  rw [← ULPlan.map_tAssoc_hom, ← ULPlan.map_tBraid_hom,
    ← ULPlan.map_whiskerRight, ← ULPlan.map_seq, ← ULPlan.map_seq,
    ← ULPlan.map_whiskerLeft]
  exact (B.plan U).map_congr _ _ fun i => Mor.pi_ext fun j =>
    (M i j).w.χ_triangle d (X.rep i j) (Y.rep i j)

theorem χ_drop {d b : ℝ} (h : d ≤ b) (X : B.cat U) :
    χ b X ≫ₐ X ◁ₐ B.drop U h = χ d X := by
  unfold χ drop ULPlan.mapPi
  rw [← ULPlan.map_whiskerLeft, ← ULPlan.map_seq]
  exact (B.plan U).map_congr _ _ fun i => Mor.pi_ext fun j =>
    (M i j).w.χ_drop h (X.rep i j)

variable (B U)

theorem drop_seq {d b c : ℝ} (h : d ≤ b) (k : b ≤ c) :
    B.drop U k ≫ₐ B.drop U h = B.drop U (h.trans k) := by
  unfold drop
  rw [← ULPlan.mapPi_seq]
  exact (B.plan U).mapPi_congr _ _ fun i j => (M i j).w.drop_seq h k

theorem drop_epic {d b : ℝ} (h : d ≤ b) : (B.drop U h).Epic :=
  (B.plan U).mapPi_epic _ _ fun i j => (M i j).w.drop_epic h

theorem drop_ker {d b : ℝ} (h : d ≤ b) :
    (B.drop U h).ker = tail d (B.unit U b) := by
  rw [drop, ← ULPlan.subPi_ker, tail]
  exact congrArg _ (funext fun i => funext fun j => (M i j).w.drop_ker h)

end OAI.CategoryTheory.Langlands.Skew.Batch
