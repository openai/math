module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Lease
public import OAI.NumberTheory.Langlands.BlochKato.EngineSplit

/-!
# Booked venues

Anchor venues on a leased screen. In addition to basic goodness,
we ask for a coverage fraction δ for the digits. Our initial stake
is large enough to enforce recovery already with this fraction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

structure Venue.Booked (A : Venue T) : Prop extends A.Good where
  leased : T.Leased
  split_ok o i : (T.view o i).SplitOK
  recovery : ∃ δ : ℝ, 0 < δ ∧ 1 ≤ δ * A.s.C ∧ ∀ i, (A.pair i).Recovers δ A.p


lemma Movie_venues {b} (h : B.SR S b) (ħ : T.Leased)
    (hs : ∀ o i, (T.view o i).SplitOK) :
    ∃ C : ℝ, ∀ j : ℕ, ∃ A : Venue T, A.Booked ∧ A.s.C = C ∧ j ≤ A.s.K ∧ j ≤ A.s.P := by
  obtain ⟨δ,hd,ha⟩ := h.anchors
  obtain ⟨_,_,l⟩ := id ħ
  let C := δ⁻¹
  have hc : 0 < C := inv_pos.mpr hd
  refine ⟨C, fun j => ?_⟩
  obtain ⟨p,hp,hbig⟩ := ha (max (j : ℝ) (4 * stakeW C j / T.d))

  obtain ⟨hj,hpw⟩ := max_le_iff.mp hbig.le
  rw [div_le_iff₀' l.d_pos] at hpw
  have hcj := stakeW.mono hc (Nat.zero_le j)
  rw [stakeW.zero] at hcj
  obtain ⟨s,c,P,d⟩ := Stakes.exists_of_large hc l.d_pos
    ((mul_le_mul_of_nonneg_left hcj (by norm_num)).trans hpw)
  choose R g using fun i => hp.pairs (T.k i)
  refine ⟨⟨p,R,s⟩, ⟨⟨l.toRunning,hp.good,fun i => (g i).1,fun i => (g i).2.1,P,d⟩,
    ħ,hs,δ,hd,?_,fun i => (g i).2.2⟩,c,
    s.active (by rw [c,d,P]; exact hpw), P.symm ▸ hj⟩
  change 1 ≤ δ * s.C
  rw [c]
  exact (mul_inv_cancel₀ hd.ne').ge

end OAI.NumberTheory.Langlands.BlochKato.SR
