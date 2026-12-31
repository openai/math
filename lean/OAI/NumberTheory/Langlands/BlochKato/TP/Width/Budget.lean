module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Weight
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tail
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Limits

/-!
# Tail argument for spectator splitting

This module provides elementary estimates on the fees needed to put
vectors in gauge balls. They will let us use pressure to pay for pulling
a solution apart into the two pieces corresponding to complementary
poles. The issue is that pointwise cost estimates alone do not control
an infinite sequence, and pulling incurs losses depending on the stage.
Here multiples of the summable sequence called `debit` cover the fees in the tail.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Width
open Filter Concerto Amp
open scoped NNReal ENNReal

variable {E : Point}

section

variable {X Y : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
  (V : ACloud E X) (W : ACloud E Y)

/-- Testing a linear map on bounded vectors suffices to test if it takes
tame vectors into tame vectors. -/
theorem maps_tame (f : X →ₗ[E.R] Y)
    (h : ∀ r, Set.MapsTo f (V.ball r) W.tame) : Set.MapsTo f V.tame W.tame := by
  intro x hx c hc
  have pos := ENNReal.half_pos hc.ne'
  obtain ⟨r, hr⟩ := hx _ pos
  obtain empty | ⟨a, all⟩ := V.compact r
  · exact (show False by simpa [empty] using V.zero r).elim
  obtain ⟨s, hs⟩ := h r (show a ∈ V.ball r from all ▸ MulAction.mem_orbit_self _) _ pos
  refine ⟨s, le_trans (E.payBind hr ?_) (ENNReal.add_halves c).le⟩
  intro m hm
  obtain ⟨n, hn⟩ := all.symm ▸ hm
  simp only [mul_smul, ← E.equivar_linearMap f m x, ← hn, E.equivar_linearMap f n a]
  exact (W.fee_smul n (f a) s).trans hs

end

/-- A uniform tail estimate per coordinate suffices for tameness of a
stream, provided each individual coordinate is tame. -/
theorem stream_tail {J : Type} [Fintype J] {X : ℕ → Type}
    [∀ k, AddCommGroup (X k)] [∀ k, Module E.R (X k)]
    (V : ∀ k, ACloud E (X k))
    (x : ∀ k, J → X k) (pointwise : ∀ k j, x k j ∈ (V k).tame)
    (tail : ∀ᶠ k in atTop, ∀ j, (V k).fee (x k j) (w k) ≤ debit k + debit k) :
    x ∈ (ACloud.pi fun k =>
      (ACloud.pi (fun _ : J => V k)).reweight _ (w_pos k)).tame := by
  refine ACloud.pi_tame_tail _ x ?_ (r := 1)
    (fun k => Fintype.card J * (debit k + debit k)) ?_ ?_
  · intro k
    rw [ACloud.reweight_tame]
    exact ACloud.pi_tame_finite _ .univ _ (fun j _ => pointwise k j) (by simp)
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨debit_fin, debit_fin⟩)
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [tail] with k h
    change (ACloud.pi (fun _ : J => V k)).fee (x k) (w k * 1) ≤ _
    rw [mul_one]
    exact (ACloud.pi_fee ..).trans <|
      (ENNReal.tsum_le_tsum h).trans (by simp [tsum_fintype, mul_add])

/-- Choose the cutoff parameter H so the map loss (H to a fixed power)
is covered by pressure, and its fee bound (with factor 1/H) by debit. -/
theorem cutoff (L : ℕ) (C : ℝ) :
    ∀ᶠ k in atTop, ∃ H : ℝ, 2 ≤ H ∧
      (H^L * (↑(w k / g k) : ℝ)).toNNReal ≤ w k ∧
      ENNReal.ofReal (L * (C * (2^k)^10) / H) ≤ debit k := by
  have t : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [g_beats_real 1 (12*L), t.eventually (eventually_ge_atTop 2),
    t.eventually (eventually_ge_atTop (L*C))] with k hg two cash
  rw [one_mul, pow_mul] at hg
  refine ⟨_, two.trans (le_self_pow₀ (one_le_two.trans two) (by decide : 12 ≠ 0)), ?_, ?_⟩
  · rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_div]
    exact (mul_le_mul_of_nonneg_right hg (by positivity)).trans
      (mul_div_cancel₀ _ (NNReal.coe_pos.mpr (g_pos k)).ne').le
  · have d : L * (C * (2^k)^10) / (2^k)^12 ≤ ((2:ℝ)^k)⁻¹ := by
      have : 0 < (2:ℝ)^k := by positivity
      field_simp
      exact cash
    exact (ENNReal.ofReal_le_ofReal d).trans (by
      simp [ENNReal.ofReal_inv_of_pos, debit])

end OAI.NumberTheory.Langlands.BlochKato.TP.Width
