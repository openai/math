module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Mesh.Caliper
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirTip
import OAI.NumberTheory.Langlands.Reservoir.ReservoirCost

/-! Attachment panels at fixed auxiliary. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Mesh

open Filter Reservoir DG

variable {I : Type} (μ : Mesh) (U : UFrame I) (P : I → Cloud) (w : Width)
  [Serre.Available.{0}] [∀ i, QLinear (P i).C] [Brew] (k : ℕ) (R : (U.brew P).N)

def pin (k : ℕ) (R : (U.brew P).N) (j : ℕ) : (Eff U P w).Obj :=
  tip U P w (μ.stop w k j) R

lemma mass_pin [Db.Law] (h : μ.Thin) (pos : 0 < (U.brew P).W.rank R) :
    ∃ B : ℝ, 0 < B ∧
      ∀ᶠ j in μ.along, (effPrice U P w).mass (μ.pin U P w k R j) = B * (μ.d j : ℝ) := by
  refine ⟨((k:ℝ) + 1) / w * (U.brew P).W.rank R, by have := w.2; positivity, ?_⟩
  filter_upwards [h.eventually w k 1 zero_lt_one] with j hj
  rw [pin, tip_mass (μ.caliper w k j).2.le, hj.2]
  ring

lemma tight_pin
    {Y : TriCat.{0}} {Q : Price Y} {loom : Loom Q} (L : (Eff U P w).Obj → Y)
    (b : ∀ r : ℝ, ∃ l, ∀ d e : Width, (d : ℝ) ≤ r * e → ∀ h : d ≤ w,
      loom.Tight e l (L (tip U P w h R))) :
    ∃ l, ∀ᶠ j in μ.along, loom.Tight (μ.d j) l (L (μ.pin U P w k R j)) := by
  obtain ⟨l, b⟩ := b ((k:ℝ) + 1)
  exact ⟨l, Eventually.of_forall fun j =>
    b (μ.caliper w k j) _ (μ.short ..) (μ.stop ..)⟩
