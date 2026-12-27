module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.EllipticQuotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Clock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Fresh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Minimal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# Leading coefficient transfer
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open BSD.Common Cubic BSDSpec.Elliptic CategoryTheory Filter Topology
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

theorem arithmetic (m : Minimal E) [Finite (ec E).Sha] : Arithmetic E where
  finite_torsion := torsion_finite E
  exists_basis := has_basis E
  finite_sha := Finite.of_equiv _ (shaEquiv E).symm
  hasLimit x := by rw [canonical_eq]; exact naive_tendsto E x
  pairing_add_right _ _ _ := by simp [pairing_eq]
  pairing_diag _ := by rw [pairing_eq,canonical_eq]
  isPeriod := ⟨_,(period_iff m _).mpr rfl,(ec E).period_pos⟩
  mem p := (component m p).1
  finite := by
    simp_rw [fun p => (component m p).2]
    exact (ec E).finite_mulSupport_tamagawa

theorem arithmeticValue_eq (m : Minimal E) {r : ℕ} {P : Fin r → MW E} (g : IsBasis E P)
    {Ω : ℝ} (w : IsPeriod E Ω) :
    arithmeticValue E P Ω = (ec E).B := by
  rw [arithmeticValue, (period_iff m _).mp w, regulator_eq E P g, Nat.card_congr (shaEquiv E),
      torsCount, AV.B, (ec E).dual_torsCount, pow_two]
  simp_rw [fun p => (component m p).2]
  rfl

theorem ascent (h : ∀ E : EC ℚ, Finite E.Sha ∧
    ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f {s | 3/2 < s.re ∨ (s.im = 0 ∧ 1 ≤ s.re)} ∧
      (∀ s : ℂ, 3/2 < s.re → f s = E.L s) ∧
      analyticOrderAt f 1 = E.rank ∧
      iteratedDeriv E.rank f 1 / E.rank.factorial = E.B) :
    BSDSpec.Elliptic.Strong := by
  intro E _
  have s := comparison E (ec E).toAV (Iso.refl _)
  refine ⟨fun _ g => (s _ g).1, exists_minimal E, invariant E, fun m => ?_⟩
  obtain ⟨hs,f,ha,hf,n,b⟩ := h (ec E)
  refine ⟨arithmetic E m, f, ha, fun z hz => (hf z hz).trans (s z hz).2.symm, ?_⟩
  intro r P g
  have t := rank_eq E g
  subst r
  refine ⟨n,fun Ω w => ?_⟩
  rw [b, ← arithmeticValue_eq E m g w]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
