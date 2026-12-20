module

public import OAI.NumberTheory.BSD.C08.Kernel
public import OAI.NumberTheory.BSD.C08.Core.UPDegree
public import OAI.NumberTheory.BSD.C08.Core.Red
public import OAI.NumberTheory.BSD.C08.Core.Defs
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.HeckeWeil.AR.Rank

/-!
# Profile kernels at high and low frequencies

Two families in the rank ultrapower: fixed profiles and profiles translated
down. Their supports separate, so codimensions in a mixed intersection
add (truncated). No cross-frequency reduction exactness is claimed.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD

variable {A : AC} {G : PhaseGroup}

namespace Kernel

variable (T : Kernel A G)

def high (w : ℝ) (P : Profile G) : (T.tape w).UP :=
  (T.tape w).fix (T.K w P)

def low (w : ℝ) (P : Profile G) : (T.tape w).UP :=
  (T.tape w).up (fun n => T.K w (P.tr (Rot.τ n)))

end Kernel

theorem Profile.eventually_inf_tr_τ (P Q : Profile G) :
    ∀ᶠ n in atTop, P ⊓ Q.tr (Rot.τ n) = 0 := by
  obtain ⟨a,ha⟩ := (P.compact.image Z.continuous_t).bddBelow
  obtain ⟨b,hb⟩ := (Q.compact.image Z.continuous_t).bddAbove
  filter_upwards [eventually_gt_atTop (b - a)] with n hn
  ext z
  rw [Profile.inf_apply, Profile.tr_apply, Profile.zero_apply]
  refine le_antisymm (not_lt.mp ?_) (le_min (P.nonneg _) (Q.nonneg _))
  intro h
  obtain ⟨hp,hq⟩ := lt_min_iff.mp h
  have hza : a ≤ z.t := ha ⟨_, subset_tsupport P hp.ne', rfl⟩
  have hzb : (z * (Rot.τ n)⁻¹).t ≤ b := hb ⟨_, subset_tsupport Q hq.ne', rfl⟩
  simp only [Z.t_mul, Z.t_inv, Rot.t_τ, neg_neg] at hzb
  cash only [hn,hza,hzb]

theorem Profile.eventually_mass_sup_tr_τ (P Q : Profile G) :
    ∀ᶠ n in atTop, (P ⊔ Q.tr (Rot.τ n)).mass = P.mass + Q.mass := by
  filter_upwards [P.eventually_inf_tr_τ Q] with n hn
  simpa [hn] using P.mass_sup_add_mass_inf (Q.tr (Rot.τ n))

namespace Kernel.Base
variable {T : Kernel A G} (h : T.Base) (w : ℝ) (P Q : Profile G)
include h

theorem high_sup :
    T.high w (P ⊔ Q) = T.high w P ⊓ T.high w Q := by
  rw [high, h.K_sup, AC.Bundle.fix_inf]
  rfl

theorem low_sup :
    T.low w (P ⊔ Q) = T.low w P ⊓ T.low w Q := by
  simp only [low, Profile.tr_sup, h.K_sup, AC.Bundle.up_inf]

theorem high_anti : Antitone (T.high w) := fun _ _ hpq =>
  (AC.Bundle.fix_le _).mpr (h.K_anti w hpq)

theorem low_anti : Antitone (T.low w) := by
  intro P Q hpq
  rw [← sup_eq_right.mpr hpq, h.low_sup]
  exact inf_le_left

theorem high_zero : T.high w 0 = ⊤ := by simp [high, h.K_zero]
theorem low_zero : T.low w 0 = ⊤ := by simp [low, h.K_zero, AC.Bundle.up_top]

theorem eventually_len_inf :
    ∀ᶠ n in atTop, len (T.K w P ⊓ T.K w (Q.tr (Rot.τ n))) =
      T.rho * max (w - (P.mass + Q.mass)) 0 := by
  filter_upwards [P.eventually_mass_sup_tr_τ Q] with n hn
  rw [← h.K_sup, h.rank_K, hn]

theorem eventually_sup_eq_top (hw : P.mass + Q.mass ≤ w) :
    ∀ᶠ n in atTop, T.K w P ⊔ T.K w (Q.tr (Rot.τ n)) = ⊤ := by
  filter_upwards [P.eventually_mass_sup_tr_τ Q, P.eventually_inf_tr_τ Q] with n hm hi
  rw [← h.K_inf _ _ _ (hm.trans_le hw), hi, h.K_zero]

theorem len_high_inf_low :
    len (T.high w P ⊓ T.low w Q) = T.rho * max (w - (P.mass + Q.mass)) 0 := by
  rw [high, low, AC.Bundle.fix, ← AC.Bundle.up_inf]
  refine tendsto_nhds_unique ((T.tape w).up_len _) ?_
  exact tendsto_const_nhds.congr' (EventuallyEq.symm (Rot.up_le (h.eventually_len_inf w P Q)))

theorem high_sup_low (hw : P.mass + Q.mass ≤ w) :
    T.high w P ⊔ T.low w Q = ⊤ := by
  rw [high, low, AC.Bundle.fix, ← AC.Bundle.up_sup, ← AC.Bundle.up_top]
  exact (T.tape w).up_congr (Rot.up_le (h.eventually_sup_eq_top w P Q hw))

theorem len_high : len (T.high w P) = T.rho * max (w - P.mass) 0 := by
  simpa [h.low_zero] using h.len_high_inf_low w P 0

theorem len_low : len (T.low w P) = T.rho * max (w - P.mass) 0 := by
  simpa [h.high_zero] using h.len_high_inf_low w 0 P

theorem gap_low_eq :
    gap (T.low w P) (T.low w Q) = gap (T.high w P) (T.high w Q) := by
  rw [gap_eq, gap_eq, ← h.low_sup, ← h.high_sup, h.len_low, h.len_low, h.len_high, h.len_high]

theorem dist_low_eq :
    dist (T.low w P) (T.low w Q) = dist (T.high w P) (T.high w Q) := by
  simp only [dist_eq_d1, d1_eq, h.gap_low_eq]

theorem dist_high_le :
    dist (T.high w P) (T.high w Q) ≤ T.rho * dist P Q := by
  simpa only [high, AC.Bundle.dist_fix] using h.dist_K_le w P Q

theorem dist_low_le :
    dist (T.low w P) (T.low w Q) ≤ T.rho * dist P Q :=
  (h.dist_low_eq w P Q).trans_le (h.dist_high_le w P Q)

theorem continuous_high : Continuous (T.high w) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_,h.rho_nonneg⟩) (h.dist_high_le w)).continuous

theorem continuous_low : Continuous (T.low w) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_,h.rho_nonneg⟩) (h.dist_low_le w)).continuous

end Kernel.Base

theorem Kernel.Good.cheap_low [A.Tensor] [UPRelax]
    {pr : Set Nat.Primes} {V : PlaceEnv A pr} {T : Kernel A G} {R : Rot V G}
    (h : T.Good R) (w : ℝ) (P : Profile G) :
    (T.low w P).Cheap :=
  ((T.tape w).cheap_up (h.neutral w)).mpr (h.cheap w P)

end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD

class KernelCrossAPI : Prop where
  /-- Both inputs: after projection, **both** output conditions hold.
  Pointwise conditions are needed only where S is nonzero. -/
  cross {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
      {G : PhaseGroup} {T : Kernel A G} {R : Rot V G} (h : T.Good R)
      (g : R.Germ) (w : ℝ) {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b)
      (P Q S : Profile G)
      (hcros : ∀ z, 0 < S z →
        z.freq * (P z + Q (z * g.θ⁻¹)) ≤ b ∧
        c ≤ z.freq * (P z + Q (z * g.θ⁻¹) - S z)) :
      g.proj hcb (g.red b (T.high w P) ⊓ g.red b (T.low w Q)) ≤
        g.red c (T.high w S) ⊓ g.red c (T.low w (S.tr g.θ⁻¹))

  /-- High input only. -/
  cross_high {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
      {G : PhaseGroup} {T : Kernel A G} {R : Rot V G} (h : T.Good R)
      (g : R.Germ) (w : ℝ) {c : ℝ} (hc : 0 ≤ c) (P S : Profile G)
      (hcros : ∀ z, 0 < S (z * g.θ⁻¹) → c ≤ z.freq * (P z - S (z * g.θ⁻¹))) :
      g.red c (T.high w P) ≤ g.red c (T.low w S)

  /-- Low input only. -/
  cross_low {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
      {G : PhaseGroup} {T : Kernel A G} {R : Rot V G} (h : T.Good R)
      (g : R.Germ) (w : ℝ) {c : ℝ} (hc : 0 ≤ c) (Q S : Profile G)
      (hcros : ∀ z, 0 < S z → c ≤ z.freq * (Q (z * g.θ⁻¹) - S z)) :
      g.red c (T.low w Q) ≤ g.red c (T.high w S)

  /-- Leakage estimate for short durations at label 1. Here we
  intersect **before** reduction. -/
  red_gap_small {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
      {G : PhaseGroup} {T : Kernel A G} {R : Rot V G} (h : T.Good R)
      (g : R.Germ) (hg : g.θ = 1) (w : ℝ) (P Q : Profile G) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ b in 𝓝[>] (0 : ℝ),
        gap (g.red b (T.high w P ⊓ T.low w Q)) (g.red b (T.high w (P + Q))) ≤ b * ε

  core_K {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
      {G : PhaseGroup} {T : Kernel A G} {R : Rot V G} (h : T.Good R)
      (w : ℝ) (P : Profile G) :
      R.Core (T.tape w) (T.K w P)

  tr_K {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
      {G : PhaseGroup} {T : Kernel A G} {R : Rot V G} (h : T.Good R)
      (w : ℝ) (P : Profile G) (z : Z G) :
      R.tr (T.tape w) (T.K w P) z = T.K w (P.tr z)

namespace Kernel.Good

export KernelCrossAPI (cross cross_high cross_low red_gap_small core_K tr_K)

end Kernel.Good
end OAI.NumberTheory.BSD
