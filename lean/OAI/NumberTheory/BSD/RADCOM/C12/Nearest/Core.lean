module
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
import OAI.NumberTheory.BSD.RADCOM.C12.Nearest.Limit
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Set

variable (W : Coh)

/-- Distance to the clear locus of a neutral bundle. -/
@[expose] def clearDist (A : W.C.Ob) (X : W.G.Cut) : ℝ :=
  Metric.infDist X {Y | W.Clear A Y}

theorem clearDist_nonneg (A : W.C.Ob) (X : W.G.Cut) :
    0 ≤ W.clearDist A X :=
  Metric.infDist_nonneg

variable {A : W.C.Ob} {X Y : W.G.Cut}

theorem clearDist_le (h : W.Clear A Y) (X) :
    W.clearDist A X ≤ dist X Y :=
  Metric.infDist_le_dist_of_mem h

variable [W.Metric]

private theorem attainment (h : W.Neutral A) (X) :
    (∃ Y, W.Clear A Y ∧ dist X Y = W.clearDist A X) ∧
    IsLUB ((fun t => (W.D A).pinCost X t t / t) '' Ioi 0) (W.clearDist A X) := by
  have good : (W.D A).Good := {
    bot := h.bundle.reg_bot
    deg_bot := h.bundle.deg_bot
    sup := Reg.sup
    inf := Reg.inf
    supermod := W.supermod
    closed := Metric.closed h.bundle
    bdd := Metric.bdd h.bundle
    host := ⟨_, fun _ h => Reg.toHost h |>.le⟩ }
  obtain ⟨Y, reg, flat, lub⟩ := good.exists_flat_pinCost Cut.isComplete_Iic (fun _ => h.le) X
  have clear : W.Clear A Y := ⟨reg, h, flat⟩
  have eq : dist X Y = W.clearDist A X := by
    refine le_antisymm ?_ (W.clearDist_le clear _)
    refine (Metric.le_infDist (s := {Y | W.Clear A Y}) ⟨Y, clear⟩).mpr ?_
    intro Z (hz : W.Clear A Z)
    apply lub.2
    rintro _ ⟨t, (ht : 0 < t), rfl⟩
    rw [div_le_iff₀' ht, Cut.dist_eq]
    simpa only [D_deg, hz.eq, neg_zero, zero_add] using good.feasible.pinCost_le_d1 X t hz.reg
  exact ⟨⟨Y, clear, eq⟩, eq ▸ lub⟩

theorem exists_nearestClear (h : W.Neutral A) (X) :
    ∃ Y, W.Clear A Y ∧ dist X Y = W.clearDist A X :=
  (attainment W h X).1

theorem clearDist_isLUB (h : W.Neutral A) (X) :
    IsLUB ((fun t => (W.D A).pinCost X t t / t) '' Ioi 0) (W.clearDist A X) :=
  (attainment W h X).2

theorem clearDist_eq_zero (h : W.Neutral A) :
    W.clearDist A X = 0 ↔ W.Clear A X := by
  constructor
  · intro h0
    obtain ⟨Y, clear, eq⟩ := W.exists_nearestClear h X
    rwa [dist_eq_zero.mp (eq.trans h0)]
  · intro clear
    exact le_antisymm ((W.clearDist_le clear X).trans_eq (dist_self _))
      (W.clearDist_nonneg A X)

theorem clearDist_of_pinCost {V : Coh} [V.Metric] {B : V.C.Ob} {Y : V.G.Cut}
    {c : ℝ} (hA : W.Neutral A) (hB : V.Neutral B) (hc : 0 ≤ c)
    (he : ∀ t : ℝ, 0 < t → (V.D B).pinCost Y t t = c * (W.D A).pinCost X t t) :
    V.clearDist B Y = c * W.clearDist A X := by
  apply (V.clearDist_isLUB hB Y).unique
  convert (W.clearDist_isLUB hA X).mul_left hc using 1
  rw [image_image]
  exact image_congr fun t ht => by rw [he t ht, mul_div_assoc]

end OAI.NumberTheory.BSD.RADCOM.Coh
