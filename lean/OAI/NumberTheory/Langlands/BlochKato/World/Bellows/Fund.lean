module

public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Barrel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Separate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OverlapAlg

/-!
# Funding thermal stairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open ArithmeticIntersections Price GaloisReciprocity.Winding ProbabilityTheory _root_.MeasureTheory

variable {F : GField} {f : Recipe F} {w T s M : ℝ} {b : ℝ → ℝ}
open scoped NNReal

variable {E : Base} [E.R.Full]
variable (p : Nat.Primes) (X Y : E.R.Bundle)
variable (P : Profile F.G → X.Cut)
variable (m : F.G → Score2 Y.Cut)
variable (j : (X.tensor Y).Cut → ℝ)

abbrev coatCut (f : Recipe F) (b : ℝ → ℝ) : F.G → (X.tensor Y).Cut :=
  Air.rows X Y P f b (fun i => (m i).toScore)

local notation "coat" => coatCut X Y P m
local notation "v" => E.prime p

structure Funding (w L : ℝ) : Prop where
  slots : LossSlots (v).canSpec X 1 w P (fun e => E.sector p e F)
  read : (v).canSpec.ReadPair (v).len X Y
  pays : Paying X Y P m (v).canSpec.loss j (logPrime p) w L
  credible : (v).canSpec.Credible (v).len (X.tensor Y) j
  free (i) (x : ℝ → X.Cut) : j ((Sb.pair X.gen Y.gen).wound x (m i).toScore) = 0

variable {p X Y P m j}
variable (h : Barrel w T s M f b)
variable (pay : Funding p X Y P m j w (T * s))
include h pay


private theorem raw_cost (I : Stepper) (t : ℝ) :
    (v).canSpec.loss X (same X P I (fun i => b t * tread f I i)) =
    Air.cost E p (pane f I) * (b t)^2 := by
  have bt := h.range t
  unfold same
  simp_rw [pane_smul _ _ _ bt.1]
  rw [pay.slots.loss (h.pane_fits I bt.2)]
  simp only [one_mul]
  rw [mul_comm _ ((b t)^2)]
  have h := smoke_smul E p (pane f I) (b t).toNNReal
  rw [Real.coe_toNNReal _ bt.1] at h
  exact h

theorem one_pane (I : Stepper) :
    Air.cost E p (pane f I) * (∫ t, b t ^ 2 ∂gaussianReal 0 1) ≤ (v).canSpec.credit (v).len (X.tensor Y) j (coat (pane f I) b) := by
  have e := (pay.pays I (I.len_le.trans (log_two_le p)) (h.eligible I)).pays
  simp only [raw_cost h pay,integral_const_mul] at e
  have z : pieces X Y P I (fun i t => b t * tread f I i) m = coat (pane f I) b := by
    unfold pieces piece
    simp only [pane_smul _ _ _ (h.range _).1]
    rfl
  rw [z] at e
  exact e

variable {c : ℝ → ℝ}

omit h in
theorem coat_bound (g : Recipe F) (hc : ∀ t, c t ≤ M) (i : F.G) :
    coat g c i ≤ (Sb.pair X.gen Y.gen).left (P ((M.toNNReal • g) i)) := by
  refine IndepPair.wound_le_left _ _ (fun t => pay.slots.mono ?_)
  exact recipe_smul_mono (Real.toNNReal_le_toNNReal (hc t)) (le_refl g) i

theorem floor_bound (u : Finset Stepper) (hu : Mesh u) :
    ∑ I : u, Air.cost E p (pane f I) * (∫ t, b t ^ 2 ∂gaussianReal 0 1) ≤
      (v).canSpec.credit (v).len (X.tensor Y) j (⨆ I : u, coat (pane f I) b) := by
  refine (Finset.sum_le_sum (fun I _ => one_pane h pay I.val)).trans
    (pay.slots.credit_iSup .total pay.read pay.credible (h.stair_fits hu) ?_ ?_ ?_)
  · intro i I J n
    rw [← pane_smul f _ _ h.nonneg, ← pane_smul f _ _ h.nonneg,
      (disjoint_stamp (.inr (hu n))).eq_bot]
    exact Profile.mass_zero
  · intro i e I J n
    rw [Pi.smul_apply,Pi.smul_apply,overlap_smul_left,overlap_smul_right,
      pane_overlap h.recipe (hu n),mul_zero,mul_zero]
  · exact fun I => coat_bound pay (pane f I) (fun t => (h.range t).2)

theorem paid [E.Regular] [E.R.GroupingKit] (hc : ∀ t, c t ≤ M) (hbc : ∀ t, b t ≤ c t) :
    Air.cost E p f * (∫ t, b t ^ 2 ∂gaussianReal 0 1) ≤
      (v).canSpec.loss (X.tensor Y) (coat f c) + j (⨆ i, coat f c i) := by
  have proper := pay.slots.proper_tensor .total pay.read h.fits (coat_bound pay f hc)
  refine smoke_bound h.recipe fun u hu => (floor_bound h pay u hu).trans
    (pay.credible.mono proper ?_ ?_)
  · refine iSup_le fun I i => IndepPair.wound_mono _ (fun t => pay.slots.mono ?_) le_rfl
    exact recipe_smul_mono (Real.toNNReal_le_toNNReal (hbc t)) (pane_le f I) i
  · intro i
    unfold coatCut Air.rows
    rw [iSup_apply, ← IndepPair.wound_iSup_family,pay.free,pay.free]

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
