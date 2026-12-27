module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lit

/-!
# Scaling a discrepancy witness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern

open Plate Sing

variable {X : QP ℚ} {l : Lantern X} {A : Scene (X.pt here)}
variable {Y : Type} [TopologicalSpace Y] {B : Scene Y} {e : Y}
  {f : X.pt here → Y} {t : ℕ} {h : A.Feeds B t e f} {p : Nat.Primes}

lemma Lit.scale {a b z} (hz : l.Lit h p a b z) (q r : ℚ) :
    l.Lit h p (q • a) (r • b) ((q * r) • z) := by
  have eq : l.spark (q • a) (r • b) = (q * r) • l.spark a b := by
    rw [spark, spark, map_rat_smul, map_rat_smul _ r, (bCup_bilinear _ ℚ).smul_left,
      (bCup_bilinear _ ℚ).smul_right, ← mul_smul q]
    exact smul_comm ..
  obtain ⟨u, hu, h⟩ := hz
  refine ⟨(q*r) • u, by rw [eq, map_rat_smul, map_rat_smul, hu], fun g => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h g
  exact ⟨(q*r) • x,
    by rw [map_rat_smul, map_rat_smul, ← hx, smul_sub, smul_comm],
    by rw [map_rat_smul, hx', Pi.smul_apply]⟩
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern
