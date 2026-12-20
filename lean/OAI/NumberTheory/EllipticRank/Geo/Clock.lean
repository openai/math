module

public import OAI.NumberTheory.EllipticRank.Geo.Base
public import OAI.NumberTheory.EllipticRank.SAM.Clock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq

/-- Phase period (twice the number of phase positions in the register). -/
def phase : ℕˢ := 2 ^ (bit * idx ^ 3)

theorem phase_bound : phase ≤ EjN 1 := by
  have h : (bit : ℝˢ) * (idx : ℝˢ)^3 ≤ Ejbits 1 := by trop
  unfold phase EjN
  standardize with h
  exact pow_le_pow_right₀ (by decide) (by exact_mod_cast h)

private theorem gossip_bound : (2 : ℕˢ) ^ ((bit * idx)^2) ≤ EjN 2 := by
  have h : ((bit : ℝˢ) * (idx : ℝˢ))^2 ≤ Ejbits 2 := by trop
  unfold EjN
  standardize with h
  exact pow_le_pow_right₀ (by decide) (by exact_mod_cast h)

private theorem spare : (n : ℝˢ) ^ 11 ≤ logHorizonCore := by
  have np := n_trigger.1
  have h : 11 * hlog (n : ℝˢ) ≤ 57 / 100000 * hlog (Q 510000000) := by
    xtrop
  unfold logHorizonCore
  standardize with np h
  rw [←Real.log_le_log_iff (pow_pos np _) (Real.exp_pos _), Real.log_exp, Real.log_pow]
  simpa

theorem room : (2 : ℕˢ) ^ (n ^ 10) ≤ horizonN := by
  have h : (n : ℝˢ) ^ 10 ≤ logHorizonCore := by trop [spare]
  have hb := horizonH_bounds.1
  change hexp _ ≤ (horizonN : ℝˢ) at hb
  standardize with h hb
  have q : (2 : ℝ) ^ _ ≤ _ :=
    (show (2 : ℝ) ^ (_ ^ 10) ≤ Real.exp _ from
      (pow_le_pow_left₀ zero_le_two (show 2 ≤ Real.exp 1 by
        linarith [Real.add_one_le_exp (1:ℝ)]) _).trans (by
        rw [←Real.exp_nat_mul, Real.exp_le_exp]
        push_cast; simpa using h)).trans hb
  exact_mod_cast q

variable {G : Scale}

/-- Our specialization. -/
def clock (h : EjS 2 ≤ G) : SAM.Clock G where
  L := bit
  g := idx
  g_inf := by trop
  g_le := by exact_mod_cast (show (idx : ℝˢ) ≤ bit by trop)
  N_mod := by
    change G.Mod phase
    have : (phase : ℝˢ) ≤ EjN 1 := hnatCast_le.mpr phase_bound
    trop
  room := room

instance (h : EjS 2 ≤ G) : (clock h).Fast :=
  ⟨by
    change G.Mod ((2 ^ ((bit * idx)^2) : ℕˢ) : ℝˢ)
    have : ((2 ^ ((bit * idx)^2) : ℕˢ) : ℝˢ) ≤ EjN 2 := hnatCast_le.mpr gossip_bound
    trop⟩

theorem q_clock (h : EjS 2 ≤ G) : (clock h).q = n := rfl
theorem N_clock (h : EjS 2 ≤ G) : (clock h).N = phase := rfl

end OAI.NumberTheory.EllipticRank.Geo
