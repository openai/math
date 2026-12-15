module

public import OAI.NumberTheory.Beal.SpectralBound.Setup
public import OAI.NumberTheory.Beal.SpectralBound.CostBounds
public import OAI.NumberTheory.Beal.Calibration.Primed
import OAI.NumberTheory.Beal.Packet.Sees

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Cell

variable (L : ScaledModel v S.κ) (l : ℝ) (j : A × Fin q) (b : Bool)

/-- One leaf window. -/
def win (i : Letter s.m) (o : Slot K) : Read L.series (fun _ => S.P.env) :=
  (S.P.markerWin (j.1,i) o b j.2).read L (S.P.angle.leaf o.band) l 0

def live : Read L.series (fun _ => S.P.env) :=
  Finset.univ.sup fun τ : Gal(K/ℚ) =>
    win L l j b (.inl (.inl (s.slot τ))) ⟨τ, S.band⟩

def full : Read L.series (fun _ => S.P.env) :=
  (Finset.univ.sup fun o : S.old j.1 =>
    Finset.univ.sup fun i => win L l j b i o) ⊔ live L l j b

theorem shallow_le (ht : 0 < S.top) :
    (shallow S l).read L ≤ Finset.univ.sup fun j => Finset.univ.sup fun b => full L l j b := by
  rw [shallow, State.marks, S.oldMarks_eq_sum, S.newMarks_eq_sum]
  simp only [map_add, map_sum, Packet.scale_marker, div_mul_cancel₀ _ ht.ne',
    Test.read_add, Test.read_sum, Packet.read_marker, sup_le_iff, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  constructor
  · intro x o i b k
    refine Finset.le_sup_of_le (Finset.mem_univ (x,k)) (Finset.le_sup_of_le
      (Finset.mem_univ b) (le_sup_of_le_left (Finset.le_sup_of_le
        (Finset.mem_univ o) (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))))
  · intro x τ b k
    refine Finset.le_sup_of_le (Finset.mem_univ (x,k)) (Finset.le_sup_of_le
      (Finset.mem_univ b) (le_sup_of_le_right (Finset.le_sup_of_le
        (Finset.mem_univ τ) le_rfl)))

/-- Allowed capacity of each window after dividing by side mass. -/
def limit (S : State s q A) (l : ℝ) :=
  (s.band.len + 3 * S.P.angle.η) * l

structure Plan (d : ℝ) (coupon : Slot K → ℝ) : Prop where
  live_cost (j : A × Fin q) (b : Bool) :
    Afford (live L l j b) ⊥ (S.P.angle.ω * (Module.finrank ℚ K * limit S l - d))
  use_coupon (j : A × Fin q) (b : Bool) (o : Slot K) (hlen : o.band.len = s.band.len) :
    ∃ i, Afford (win L l j b i o) (live L l j b)
      (S.P.angle.ω * (limit S l - coupon o))

omit [Fintype A] in
private theorem length_limit (hl : 0 ≤ l) (o : Slot K)
    (hlen : o.band.len = s.band.len) :
    (S.P.angle.leaf o.band).len * l ≤ limit S l := by
  apply mul_le_mul_of_nonneg_right _ hl
  rw [← hlen]
  exact S.P.angle.leaf_len_le _

theorem win_save [L.WindowLaws] (hl : 0 ≤ l) (i : Letter s.m) (o : Slot K)
    (hlen : o.band.len = s.band.len)
    {B : Read L.series (fun _ => S.P.env)}
    {g : ℝ → ℝ} (hg : Window 0 g)
    (hle : ∀ r, 0 < r → g r ≤ (S.P.angle.leaf o.band).up 0 l r)
    (hs : ∀ (W : World L.series) x, W.Sees B x →
      L.RealizesProfile W (.full (S.P.angle.side b)) g
        (o.σ⁻¹ • fun n w => S.P.sig (j.1,i) b j.2 (x n w))) :
    Afford (win L l j b i o) B (S.P.angle.ω * (limit S l - ∫ r, g r ∂logHaar)) := by
  refine (Afford.win _ _ hl hg hle hs).weaken ?_
  simp only [Packet.markerWin, Win.marker, Cut.full, Angle.mass_side]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (length_limit l hl o hlen) _) S.P.angle.omega_pos.le

variable [L.WindowLaws]

theorem win_full (hl : 0 ≤ l) (i : Letter s.m) (o : Slot K)
    (hlen : o.band.len = s.band.len) :
    Afford (win L l j b i o) ⊥ (S.P.angle.ω * limit S l) := by
  refine Afford.weaken (Win.read_ub_bot L _ hl le_rfl) ?_
  simp only [Packet.markerWin, Win.marker, Cut.full, Angle.mass_side, zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left (length_limit l hl o hlen) S.P.angle.omega_pos.le

namespace Plan

variable {L l} {z : Scene s} {m : ℕ} {H : ℝ} {d : ℝ} {coupon : Slot K → ℝ}
variable (h : Plan L l d coupon) (hl : 0 ≤ l) (hr : Ready z S m H)
include h hl hr

private theorem old_cost (o : S.old j.1) :
    Afford (Finset.univ.sup fun i => win L l j b i o) (live L l j b)
      (S.P.angle.ω * (Fintype.card (Letter s.m) * limit S l - coupon o)) := by
  have hlen := hr.len _ _ (show o.1 ∈ _ from Multiset.coe_mem)
  rw [mul_sub, mul_left_comm]
  refine Afford.one (fun i => (win_full L l j b hl i o hlen).mono le_rfl bot_le) ?_
  rw [← mul_sub]
  exact h.use_coupon j b o hlen

private theorem full_cost :
    Afford (full L l j b) ⊥
      (S.P.angle.ω * ((Multiset.card (S.old j.1) * (Fintype.card (Letter s.m) * limit S l)
        - ∑ o : S.old j.1, coupon o) + (Module.finrank ℚ K * limit S l - d))) := by
  rw [mul_add]
  refine Afford.trans (Afford.attach ?_) (h.live_cost j b)
  rw [← Multiset.card_coe, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Afford.sum (h.old_cost j b hl hr)

theorem bound [Nonempty A] :
    S.cost L.testPrice (shallow S l) ≤
      capAt S l - 2*d - 2 * 𝔼 x, ∑ o : S.old x, coupon o := by
  rw [State.cost, div_le_iff₀' hr.denom_pos, ← Asymptotic.const_le (u := L.U), L.const_testPrice]
  have ub := Afford.sum fun j => Afford.many fun b => h.full_cost j b hl hr
  have ua := ub.mono (shallow_le L l hr.top_pos) le_rfl
  have uc := Read.UB.cost ua
  rw [Read.cost_bot, zero_add] at uc
  refine uc.trans (Asymptotic.const_le.mpr (le_of_eq ?_))
  rw [Fintype.card_bool, Nat.cast_ofNat, ← Finset.mul_sum]
  let old := (Fintype.card (Letter s.m) : ℝ) * limit S l
  let net := (Module.finrank ℚ K : ℝ) * limit S l - d
  let rebate (x : A) := ∑ o : S.old x, coupon o
  rw [S.sum_j_denom (fun x => Multiset.card (S.old x) * old - rebate x + net)]
  dsimp only [old, net, rebate]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty, ← Finset.expect_mul, ← State.h]
  unfold capAt limit
  ring

end Plan
end Cell
end OAI.NumberTheory.Beal.SpectralBound
