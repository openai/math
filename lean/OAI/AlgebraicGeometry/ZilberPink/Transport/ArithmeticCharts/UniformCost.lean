module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.AdelicBounds
public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.Networks

/-!
One common pool: shelter plus overhead, plus wild fuel, scaled by 25.

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.PuiseuxBounds HodgeBounds.CompositeHeights
open Arith Port
open VolumeComparison.Puiseux

open Real

section

variable (d : ℕ) (L : TensorBand) (a : AdelicCost)

abbrev lcard (L : TensorBand) := Nat.card (ReturnEstimates L)
abbrev hcard (L : TensorBand) := Nat.card (High L)

def draft : AdelicCost :=
  brace d a +
  lcard L • ((2 : ℕ) • weight (lcard L).factorial + (2 : ℕ) • weight (hcard L))

theorem draft_eq (v : Town) :
    draft d L a v = brace d a v + Port.overhead (lcard L) (hcard L) v := by
  unfold Port.overhead
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by simp]
  rfl

def wash : AdelicCost := draft d L a + (lamp + weight (hcard L))
def dye : AdelicCost := (25 : ℕ) • wash d L a

theorem wash_eq (v : Town) :
    wash d L a v = draft d L a v + wild v.base (hcard L) := by
  rw [wild_partition Nat.card_pos]
  rfl

theorem dye_eq (v : Town) : dye d L a v = 25 * wash d L a v := by
  rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by simp]
  rfl

theorem dye_up : wash d L a ≤ dye d L a := by
  intro v
  rw [dye_eq]
  exact le_mul_of_one_le_left ((wash d L a).nonneg v) (by norm_num)

theorem dye_brace : brace d a ≤ dye d L a := by
  have e : brace d a ≤ draft d L a := (pair_cost ..).1
  exact e.trans ((pair_cost ..).1.trans (dye_up d L a))

theorem dye_lamp : lamp ≤ dye d L a := by
  exact (pair_cost ..).1.trans ((pair_cost ..).2.trans (dye_up d L a))

def basin (c : ℕ) : Adapter.Pool where
  e := ⟨hcard L, Nat.card_pos⟩
  w := ⟨dye d L a,dye d L a,fun _ => le_rfl,
    fun v => (lamp_eq v).symm.trans_le (dye_lamp d L a v)⟩
  tax := c

theorem fuel (c : ℕ) :
    Port.AdelicReserve (basin d L a c).e (basin d L a c).w (draft d L a) := by
  refine ⟨wash d L a,fun v => ⟨?_,?_,(dye_eq d L a v).ge⟩⟩
  · rw [wash_eq]
    exact add_le_add le_rfl (infinity_le_wild ..)
  · rw [wash_eq]
    exact le_add_of_nonneg_left ((draft d L a).nonneg v)

end

def lead (k b₀ : ℝ) := min (k^b₀) (k/4)

theorem cooperative {O : VariationTuple} {I : Type} {F : HodgeBounds.Leaf I} {L : TensorBand}
    {d c N : ℕ} {a : AdelicCost} {x y k C b₀ b₁ : ℝ}
    (s : ArityBounds O F.D (moves F) d)
    (f : Covers O d a)
    (sight : Sight (moves F) x y (dye d L a) N)
    (hx : 1 ≤ x) (hk : 1 ≤ k) (hC : 1 ≤ C)
    (lead_ok : N * y < lead k b₀) :
    Provision O F L d c k C b₀ b₁ x (basin d L a c) (limitHoles d) (N + 2*c) := by
  have fort : FieldBounds O F.D (moves F) d L (basin d L a c) (exp (-lead k b₀)) := by
    constructor
    · intro P u cost
      exact ⟨dvd_refl _,_,_,f.shelter u cost,fuel d L a c,fun v => (draft_eq d L a v).ge⟩
    · intro J φ h q cost u base ne z close
      refine f.sturdy cost u base ne φ z fun i => (close i).trans_lt ?_
      rw [exp_lt_exp,neg_lt_neg_iff]
      exact (dye_brace d L a (perch φ)).trans_lt ((sight.high φ h).trans_lt lead_ok)

  refine ⟨rfl,s.networks fort ?_ ?_, ⟨?_,hx,?_⟩, ?_⟩
  · rw [exp_le_exp,neg_le_neg_iff]
    exact min_le_left ..
  · rw [exp_le_exp,neg_div,neg_le_neg_iff]
    exact min_le_right ..
  · simp [Adapter.Pool.cutback,Adapter.Pool.rate,basin]
  · exact sight.mean.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right ..)) (zero_le_one.trans hx))
  · intro φ h β w j
    refine ((sight.high φ h).trans_lt lead_ok).trans_le ?_
    cases j
    · exact (min_le_right ..).trans ((show k/4 ≤ k by linarith only [hk]).trans
        (le_mul_of_one_le_left (zero_le_one.trans hk) hC))
    · exact (min_le_left ..).trans (rpow_le_rpow_of_exponent_le hk w.1)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps
