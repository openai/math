module

public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Core.UPDegree
public import OAI.NumberTheory.BSD.C08.Core.Red
public import OAI.NumberTheory.BSD.C08.Core.UPTensor
import OAI.NumberTheory.BSD.C08.Core.GermAPI
import OAI.NumberTheory.ShaFiniteness.Flags.Sub

/-!
# Low translates in the ultrapower

A second copy of the core lattice via low translates. Approximate
matching to the fixed copy at short duration is uniform in the label
and germ for a given cut (`matches_low_near`).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.Rot

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup}
variable (R : Rot V G) (B : A.Bundle)

def low (X : B.Cut) : B.UP :=
  B.up fun n => R.tr B X (τ n)

variable {B} {X Y : B.Cut}

theorem Core.cheap_low [UPRelax] {R : Rot V G} (hx : R.Core B X) : (R.low B X).Cheap := by
  apply (B.cheap_up hx.neutral).mpr
  simpa only [one_mul] using hx.cheap 1

variable [CoreAPI] [R.EqDist]

theorem low_clear (h : B.Clear X) : R.low B X = B.fix X := by
  simp only [low, R.tr_clear h, B.up_const]

theorem low_bot (h : B.Neutral) : R.low B ⊥ = ⊥ := by
  simp only [low, R.tr_bot h, B.up_bot]

theorem low_top (h : B.Neutral) : R.low B ⊤ = ⊤ := by
  simp only [low, R.tr_top h, B.up_top]

variable {R}

namespace Core

theorem low_tr (hx : R.Core B X) (z) :
    R.low B (R.tr B X z) = B.up fun n => R.tr B X (z * τ n) := by
  simp only [low, hx.tr_tr]

theorem low_inf (hx : R.Core B X) (hy : R.Core B Y) :
    R.low B (X ⊓ Y) = R.low B X ⊓ R.low B Y := by
  simp only [low, hx.tr_inf hy, B.up_inf]

theorem low_sup (hx : R.Core B X) (hy : R.Core B Y) :
    R.low B (X ⊔ Y) = R.low B X ⊔ R.low B Y := by
  simp only [low, hx.tr_sup hy, B.up_sup]

theorem len_low (hx : R.Core B X) : len (R.low B X) = len X :=
  tendsto_nhds_unique (B.up_len _)
    (tendsto_const_nhds.congr fun _ => (hx.len_tr _).symm)

theorem gap_low (hx : R.Core B X) (hy : R.Core B Y) :
    gap (R.low B X) (R.low B Y) = gap X Y :=
  tendsto_nhds_unique (B.up_gap _ _)
    (tendsto_const_nhds.congr fun _ => (hx.gap_tr hy _).symm)

theorem dist_low (hx : R.Core B X) (hy : R.Core B Y) :
    dist (R.low B X) (R.low B Y) = dist X Y :=
  tendsto_nhds_unique (B.up_dist _ _)
    (tendsto_const_nhds.congr fun _ => (hx.dist_tr hy _).symm)

theorem low_le_low (hx : R.Core B X) (hy : R.Core B Y) :
    R.low B X ≤ R.low B Y ↔ X ≤ Y := by
  rw [← gap_eq_zero, hx.gap_low hy, gap_eq_zero]

theorem tendsto_low {ι : Type*} {l : Filter ι} {x : ι → B.Cut}
    (hX : R.Core B X) (hx : ∀ᶠ i in l, R.Core B (x i))
    (ht : Tendsto x l (𝓝 X)) :
    Tendsto (fun i => R.low B (x i)) l (𝓝 (R.low B X)) := by
  rw [tendsto_iff_dist_tendsto_zero] at ht ⊢
  exact ht.congr' (hx.mono fun i hi => (hi.dist_low hX).symm)

theorem gap_fix_low (hy : R.Core B Y) (hx : B.Visible X) :
    gap (B.fix X) (R.low B Y) = ⨆ z, gap X (R.tr B Y z) := by
  apply tendsto_nhds_unique (B.up_gap (fun _ => X) _)
  simpa only [one_mul] using hy.tendsto_gap hx 1

/-- Uniform matching even after a small label error. -/
theorem matches_low_near (hx : R.Core B X) : ∀ ε > 0, ∃ d > 0,
    ∀ (g : R.Germ) (y z : Z G), dist (y * g.θ) z ≤ d → ∀ b > 0, b ≤ d * z.freq →
      dist (g.red b (B.fix (R.tr B X z))) (g.red b (R.low B (R.tr B X y))) ≤ b * ε := by
  intro ε hε
  obtain ⟨d, hd, hm⟩ := matches_iff.mp hx.family.aligns _ (half_pos hε)
  obtain ⟨r, hr, hc⟩ := Metric.uniformContinuous_iff.mp hx.uniformContinuous _ (half_pos hε)
  refine ⟨min d (r/2), lt_min hd (half_pos hr), fun g y z hy b hb hb' => ?_⟩
  let y' := z * g.θ⁻¹
  have hy' : dist y' y < r := by
    rw [dist_comm, ← dist_mul_right _ _ g.θ, show y' * g.θ = z by simp [y']]
    exact hy.trans_lt ((min_le_right ..).trans_lt (half_lt_self hr))
  refine (dist_triangle _ (g.red b (R.low B (R.tr B X y'))) _).trans ?_
  rw [show b * ε = b * (ε/2) + b * (ε/2) by ring]
  apply add_le_add
  · rw [hx.low_tr]
    exact hm g z b hb (hb'.trans (mul_le_mul_of_nonneg_right (min_le_left ..) z.freq_pos.le))
  · refine (g.dist_red_le ..).trans ?_
    rw [max_eq_left hb.le, (hx.tr y').dist_low (hx.tr y)]
    exact mul_le_mul_of_nonneg_left (hc hy').le hb.le

variable [A.Conv] {D : A.Bundle} {W : D.Cut}

theorem low_tens (hx : R.Core B X) (hw : R.Core D W) :
    R.low (B ⊗ᵦ D) (X ⊗ₛ W) = (B.upRect D).box (R.low B X) (R.low D W) := by
  simp only [low, hx.tr_tens hw, B.up_tens D]

theorem low_cross (hx : R.Core B X) (hw : R.Core D W) :
    R.low (B ⊗ᵦ D) (X.cross W) = (B.upRect D).cross (R.low B X) (R.low D W) := by
  simp only [low, hx.tr_cross hw, B.up_cross D]

end Core

variable {ι : Type*} (h : B.Neutral) {x : ι → B.Cut}
include h

theorem low_finset_inf (s : Finset ι) (hx : ∀ i ∈ s, R.Core B (x i)) :
    R.low B (s.inf x) = s.inf fun i => R.low B (x i) := by
  unfold low
  rw [← B.up_finset_inf]
  simp only [tr_finset_inf h s hx]

theorem low_iInf (hx : ∀ i, R.Core B (x i)) :
    R.low B (⨅ i, x i) = ⨅ i, R.low B (x i) :=
  tendsto_nhds_unique
    (((Core.iInf h hx).tendsto_low
      (.of_forall fun s => Core.finset_inf h s fun i _ => hx i)
      (ShaFiniteness.tendsto_finset_inf x)).congr fun s => low_finset_inf h s (fun i _ => hx i))
    (ShaFiniteness.tendsto_finset_inf _)

theorem low_finset_sup (s : Finset ι) (hx : ∀ i ∈ s, R.Core B (x i)) :
    R.low B (s.sup x) = s.sup fun i => R.low B (x i) := by
  unfold low
  rw [← B.up_finset_sup]
  simp only [tr_finset_sup h s hx]

theorem low_iSup (hx : ∀ i, R.Core B (x i)) :
    R.low B (⨆ i, x i) = ⨆ i, R.low B (x i) :=
  tendsto_nhds_unique
    (((Core.iSup h hx).tendsto_low
      (.of_forall fun s => Core.finset_sup h s fun i _ => hx i)
      (ShaFiniteness.tendsto_finset_sup x)).congr fun s => low_finset_sup h s (fun i _ => hx i))
    (ShaFiniteness.tendsto_finset_sup _)

end OAI.NumberTheory.BSD.Rot
