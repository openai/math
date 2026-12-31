module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

/-! # Embedding from the foot -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {L M : Type*} [CompleteLattice L] [Ranked L]
    [CompleteLattice M] [Ranked M]

/-- Rank and meet preserving (not necessarily preserving the top element). -/
structure Foot (f : L → M) : Prop where
  rank x : rk (f x) = rk x
  inf x y : f (x ⊓ y) = f x ⊓ f y

namespace Foot

variable {f : L → M} (h : Foot f)
include h

lemma gap (x y) : gap (f x) (f y) = gap x y := by
  rw [Langlands.gap,← h.inf,h.rank,h.rank,← Langlands.gap]

lemma le {x y} : f x ≤ f y ↔ x ≤ y := by rw [← gap_eq_zero,h.gap,gap_eq_zero]
lemma mono : Monotone f := fun _ _ => h.le.mpr

lemma dist (x y) : rdist (f x) (f y) = rdist x y := by
  rw [rdist,h.gap,h.gap,← rdist]

lemma inj : Function.Injective f := fun x y e =>
  rdist_eq_zero.mp (by rw [← h.dist,e,rdist_self])

lemma sup (x y) : f (x ⊔ y) = f x ⊔ f y := by
  refine (eq_of_le_of_rk_ge (sup_le (h.mono le_sup_left) (h.mono le_sup_right)) ?_).symm
  have t := rk_sup_add_rk_inf (f x) (f y)
  rw [← h.inf,h.rank,h.rank,h.rank] at t
  rw [h.rank]; linarith [rk_sup_add_rk_inf x y]

variable [CutOK L] [CutOK M]

lemma bot : f ⊥ = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (by simp [h.rank])).symm

variable {ι : Type} [Fintype ι] (c : Chart M ι)

def read (ht : c.reg (f ⊤)) : Chart L ι where
  reg x := c.reg (f x)
  deg x := c.deg (f x)
  reg_bot := by rw [h.bot]; exact c.reg_bot
  reg_top := ht
  reg_sup hx hy := by rw [h.sup]; exact c.reg_sup hx hy
  reg_inf hx hy := by rw [h.inf]; exact c.reg_inf hx hy
  deg_bot := by rw [h.bot,c.deg_bot]
  deg_sym hx := c.deg_sym hx
  bounded X hx := (c.bounded X hx).imp (fun _ g _ => g _)
  supermod X hx _ _ ga gb := by rw [h.sup,h.inf]; exact c.supermod X hx ga gb

lemma closed (ht) (hc : c.Closed) : (h.read c ht).Closed := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace M
  have e : Isometry f := isometry_iff_dist_eq.mpr h.dist
  intro X hx
  obtain ⟨D,g⟩ := hc X hx
  exact Models.of_level ((h.read c ht).goodRaw (interior_subset hx))
    fun r => (g.level r).preimage e.continuous

end Foot
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
