module

public import OAI.NumberTheory.EllipticRank.Geo.Env
public import OAI.NumberTheory.EllipticRank.Geo.Clock
public import OAI.NumberTheory.EllipticRank.Geo.Stage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq

/-- Coupling a stage to the governing clock. -/
structure Live (p : ★(Stage)) : Prop where
  size : ★(p.n) = N0
  turn : ★(2 * p.half) = phase

private theorem is_dyadic : ∃ i : ℕˢ, N0 = 2^i := by
  unfold N0 n
  standardize
  exact ⟨_,(pow_mul ..).symm⟩

private theorem phase_even : ∃ m : ℕˢ, 1 ≤ (m : ℝˢ) ∧ 2*m = phase := by
  have h : 1 ≤ (bit : ℝˢ) * (idx : ℝˢ)^3 := by trop
  unfold phase
  standardize with h
  norm_cast at h
  rw [← Nat.sub_add_cancel h, pow_succ']
  exact ⟨_, by exact_mod_cast one_le_pow₀ (show (1:ℕ) ≤ 2 by decide),rfl⟩

theorem realize {L : ℝˢ} (h : Large L) :
    ∃ p : ★(Stage), Live p ∧ ★(p.L) = L ∧ ★(p.e) = env L := by
  suffices h' : ∃ p : ★(Stage), ★(p.n) = N0 ∧ ★(2 * p.half) = phase ∧
      ★(p.L) = L ∧ ★(p.e) = env L by
    obtain ⟨p,hn,v,hl⟩ := h'
    exact ⟨p,⟨hn,v⟩,hl⟩
  obtain ⟨m,hm,he⟩ := phase_even
  rcases h with ⟨hp,hg,hc⟩
  have lo : 2^40 ≤ (N0 : ℝˢ) := by trop
  have gap : ((N0 : ℝˢ)^500)^10000 ≤ L := by trop
  have high : L ≤ hexp N0 := by
    have h' : hlog L ≤ (N0 : ℝˢ) := by trop
    standardize with h' hp
    exact (Real.log_le_iff_le_exp hp).mp h'
  have mul : (m : ℝˢ) ≤ L := by
    have : (2:ℝˢ)*m ≤ EjN 1 := by exact_mod_cast he.trans_le phase_bound
    trop
  have dy := is_dyadic
  standardize with lo gap high hm mul he dy
  exact ⟨⟨_,_,_,lo,dy,gap,high,hm,mul⟩,rfl,he,rfl,rfl⟩

end OAI.NumberTheory.EllipticRank.Geo
