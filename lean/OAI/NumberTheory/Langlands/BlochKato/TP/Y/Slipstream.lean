module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Mark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tack

/-!
# Auxiliary places admissible along both wings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

theorem coin_badge (i t) : coin K i t = badge K i t := map_smul ..

structure Slip (p : Pole K) (i : Place ℚ) : Prop where
  nonneg : 0 ≤ p
  scaled {q t : ℝ} : 0 ≤ q → 0 ≤ t →
    (q • p ⊓ badge K i t = 0) ∧ Miss (q • p) (badge K i t)

namespace Slip

theorem self {p : Pole K} {i : Place ℚ} (s : Slip p i)
    {t : ℝ} (ht : 0 ≤ t) :
    p ⊓ badge K i t = 0 ∧ Miss p (badge K i t) := by
  simpa using s.scaled zero_le_one ht

theorem anchor {u : Anchor K} (hu : 0 ≤ u) (i) : Slip (Pole.anchor u) i where
  nonneg := (Pole.anchor_nonneg _).mpr hu
  scaled := by
    intro q t hq ht
    rw [← map_smul, ← coin_badge,coin]
    have h := smul_nonneg ht (Pin.base_nonneg i)
    exact ⟨Prod.ext (inf_eq_left.mpr h) (inf_eq_right.mpr (smul_nonneg hq hu)),
      .anchor _ _ h⟩

theorem away (v : Place ℚ) {b : ℝ} (hb : 0 ≤ b) :
    Slip (badge K v b) (berth v) where
  nonneg := badge_nonneg K v hb
  scaled := by
    intro q t hq ht
    have sep := badge_inf K (berth_ne v) zero_le_one ht
    rw [badge,one_smul] at sep
    have e : q • badge K v b = badge K v (q*b) := (mul_smul q b _).symm
    rw [e]
    refine ⟨badge_inf K (berth_ne v) (mul_nonneg hq hb) ht,?_⟩
    rw [← coin_badge]
    exact .coin _ _ _ sep

end Slip

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
