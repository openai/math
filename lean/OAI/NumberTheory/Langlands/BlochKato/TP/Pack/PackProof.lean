module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.YPack
import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.PackGlue
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeAct

/-!
# Packing theorem
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pack

open ED Cap

/-- Radius with extra slack. -/
theorem halved :
    ∀ {R U : Type} [CommRing R] [Algebra K0 R]
      [AddCommGroup U] [Lattice U] [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
      {B : Budget R U} [B.Scalar]
      [Quartic] [Package]
      (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [SMulCommClass K0 E.R R]
      [B.FiniteLength E]
      [Label.Stage E B.Trunc] [Color.Safe E B.quiet]
      {ι κ : Type} (P : Pack B ι κ) {w : ℝ},
      P.Regular → P.Width E w →
      ∀ {M : ℕ} [NeZero M] {H r : ℝ}, 1 < H → 0 < r →
      P.Interpolates ((r / M) ^ 2) →
      ∀ {y : Pulse B (J M)}, P.Target y → (P.Reads r y ∨ P.Capped ((r / M) ^ 2) y) →
      E.Force (32 * w / H) (fun m => B.Gauge P.v (50 * H * r) (m • y)) := by
  intro R U _ _ _ _ _ _ _ B _ _ _ E _ _ _ _ _ _ ι κ P w h hw M _ H r hH hr solve y hy hx
  have hc := h.left.costs_closed
  have hmem := h.left.pulse_le_budget _ _ _ hy.left
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hb : 0 < (r / M) ^ 2 := by positivity
  have hH0 := one_pos.trans hH
  by_cases hrM : M ≤ r
  · have gauge : B.Gauge P.v (50 * H * r) y :=
      (Budget.Gauge.all hc hmem).mono hc (hrM.trans (le_mul_of_one_le_left hr.le (by linarith)))
    exact (Point.Force.zero (fun m => gauge.act E hc m)).mono (by have := hw.nonneg; positivity)
  have hu : (r / M) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one hM).mpr (le_of_not_ge hrM))
  obtain ⟨ℓ, rfl, p, hp, ha⟩ := h.common hb hu solve hy (hx.elim (h.capped hr hy) id)
  have budget : H * (100 * (r / M) ^ 2) ≤ (50 * H * r / M) ^ 2 := by
    rw [mul_div_assoc (50 * H), mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  refine ((Point.Force.pi fun i => Point.Force.pi fun j =>
    (ha i j).low h hw (by positivity) hH).mono ?_).imp ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · intro m hm
    refine Budget.gauge_act_of_caps E hc m (by positivity) hmem hp (fun i j =>
      (Budget.mem_low (by positivity)).mpr ⟨?_, (hm i j).mono budget⟩)
    exact Budget.stable_ear E hc _ m (h.left.route_le_ear _ _ (ha i j).left)

theorem proved : Statement := by
  intro R U _ _ _ _ _ _ _ B _ _ _ E _ _ _ _ _ _ ι κ P w h hw M _ H r hH hr solve y hy hx
  exact (halved E P h hw hH hr solve hy hx).imp fun _ hg =>
    hg.mono h.left.costs_closed (mul_le_mul_of_nonneg_right (by linarith) hr.le)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pack
