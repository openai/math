module

public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Ensemble

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Rect

open Frost Real NumberField Module DeskTheory Usher

variable {K L J : Type} [Field K] [NumberField K] {S : Scene}
  {P : Setup K S} {α : Type}

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)
local notation "ΣK" => Gal(K/ℚ)

variable {k : Kit K} {d : 𝓞 K} {g q v : ℝ}

theorem fits_scalar {x : Rod K L} (h : Frost.Fits k v x) :
    Frost.Fits k (v + house (d : K) + 2*k.surcharge) (d • x) := by
  rintro ⟨i,j⟩
  rw [show v + house (d : K) + 2*k.surcharge =
    k.surcharge + (house (d : K) + (k.surcharge + v)) by ring]
  apply k.size_bwd (x := d * x i)
  intro σ
  rw [exp_add]
  push_cast
  rw [map_mul,norm_mul]
  exact mul_le_mul (le_house _ _) (k.size_fwd (fun j => h ⟨i,j⟩) σ)
    (norm_nonneg _) (exp_nonneg _)

/-- Log-width budget `q` for cleared columns and cleared output,
before combining or paying for the integral basis. -/
structure Room (a : Cols K L J) (d : 𝓞 K) (u : J → ℝ) (v q : ℝ) : Prop where
  ok : Coherent a d
  nn : 0 ≤ q
  left (j σ) : u j + rowHt ((d:K) • a j σ) ≤ q
  right : v + house (d:K) ≤ q

def curtain (k : Kit K) (J : Type) (q g : ℝ) :=
  q + 2*k.surcharge + log (Nat.card J + 1) + g + 10

theorem curtain_ge : q + g + 10 ≤ curtain k J q g := by
  unfold curtain
  linarith [k.surcharge_nonneg, log_nonneg
    (show 1 ≤ (Nat.card J : ℝ) + 1 by simp)]

variable [Fintype J] [Fintype L] {a : Cols K L J} {u : J → ℝ}

theorem Room.size (h : Room a d u v q) {p : Letter K L J}
    (bd : bound k u v p) (σ : ΣK) :
    Frost.Fits k (curtain k J q g - g - 4) (form a d σ p) := by
  intro i
  let t := q + 2*k.surcharge
  have left j : Frost.Fits k t (Track.act ((d:K) • a j σ) (p.1 j)) :=
    fits_mono (k.size_act (h.ok.2 j σ) (bd.1 j)) (add_le_add (h.left ..) le_rfl)
  have right : Frost.Fits k t (d • p.2) :=
    fits_mono (fits_scalar bd.2) (add_le_add h.right le_rfl)
  change |(k.coord L (d • p.2 - ∑ j, Track.act ((d:K) • a j σ) (p.1 j)) i : ℝ)| ≤ _
  rw [map_sub,Pi.sub_apply,Int.cast_sub,_root_.map_sum,Finset.sum_apply,Int.cast_sum]
  calc
    _ ≤ exp t + ∑ _j : J, exp t :=
      (abs_sub ..).trans (add_le_add (right i) ((Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun j _ => left j i)))
    _ = exp (t + log (Nat.card J + 1)) := by
      rw [exp_add t,exp_log (by positivity)]
      simp; ring
    _ ≤ _ := exp_le_exp.mpr (by unfold curtain t; linarith)

end Rect
end OAI.NumberTheory.EllipticRank.Casting
