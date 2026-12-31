module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Cost
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps

/-!
# Monotonicities of the energy cost
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.FarCost

set_option autoImplicit false

public section
open SmoothBranching
open SmoothBranching.Ultra Filter
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Jet d.zone E} {w : V 4 → ℝ} {weak : Bool} {n m : ℕ}
    {ε δ : Hy ℝ} {θ : Bool} {t r : d.Time}

lemma restrict (h : FarCost u w weak n ε θ t) (hr : r ≤ t) :
    FarCost u w weak n ε θ r where
  slice s hs := h.slice s (hs.trans hr)
  bulk := h.bulk.filter_mono (Drum.Time.bulk_mono hr)

lemma initial
    (h : ∀ᶠ p in (0 : d.Time).slice.probes, Ev (x p.x ≤ 1 / 8) →
      Jet.Cap d.vec p.x n θ u (ε * p.A / √(w p.x))) :
    FarCost u w weak n ε θ 0 where
  slice r hr := by
    have he : Ev (r.val = (0 : d.Time).val) :=
      ((Drum.Time.le_iff.mp hr).and (Drum.Time.le_iff.mp r.nonneg)).mono
        fun h => le_antisymm h.1 h.2
    rw [Drum.Time.slice_ee he]
    exact h
  bulk := by simp

lemma monoOrder (h : FarCost u w weak n ε θ t) (hm : m ≤ n) :
    FarCost u w weak m ε θ t where
  slice s hs := (h.slice s hs).mono fun _ hp hx => (hp hx).mono hm
  bulk := h.bulk.mono fun _ hp hx => (hp hx).mono hm

lemma weaken (h : FarCost u w weak n ε θ t) :
    FarCost u w weak n ε false t where
  slice s hs := (h.slice s hs).mono fun _ hp hx => (hp hx).bound
  bulk := h.bulk.mono fun _ hp hx => (hp hx).bound

lemma of_little (h : FarCost u w weak n ε true t) :
    FarCost u w weak n ε θ t where
  slice s hs := (h.slice s hs).mono fun _ hp hx => (hp hx).of_little
  bulk := h.bulk.mono fun _ hp hx => (hp hx).of_little

lemma monoScale (h : FarCost u w weak n ε θ t) (hδε : ε ≲ δ) :
    FarCost u w weak n δ θ t where
  slice s hs := (h.slice s hs).mono fun _ hp hx => (hp hx).trans (by
    simp only [div_eq_mul_inv]; exact (hδε.mul .rfl).mul .rfl)
  bulk := h.bulk.mono fun _ hp hx => (hp hx).trans (by
    simp only [div_eq_mul_inv]; exact (hδε.mul .rfl).mul .rfl)

lemma zero : FarCost (0 : Jet d.zone E) w weak n ε θ t where
  slice _ _ := Eventually.of_forall fun _ _ => Jet.Cap.zero
  bulk := Eventually.of_forall fun _ _ => Jet.Cap.zero

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.FarCost
