module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Droplet.NumBarrel

/-! # Real matrix dries on selected rows -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo
variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

set_option autoImplicit false

namespace Droplet

open Scale Filter

variable {p : ℕ} [Fact p.Prime]

private theorem dilute (a : ℕ → ℤ)
    (ha : ∀ᶠ n in uf.f, |(a n : ℝ)| ≤ bin p n) :
    ∃ z : raindrop, ∀ n, (a n : ℝ) = bin p n * z.val n := by
  have hp (n) : 0 < (bin p n : ℝ) := by exact_mod_cast bin_pos (p := p) n
  let t := fun n => (a n : ℝ) / bin p n
  have ht : QP' t := by
    apply qp_one.of_abs_le
    ultra
    filter_upwards [ha] with n hn
    rw [show t n = _ from rfl, abs_div, abs_of_pos (hp n), div_le_one (hp n)]
    exact hn
  exact ⟨⟨t, ht⟩, fun n => (mul_div_cancel₀ _ (hp n).ne').symm⟩

private theorem dry (C : ℕ) (z : ℕ → ℝ)
    (hz : ∀ᶠ n in uf.f, |bin p n * z n| ≤ dropSize p n ^ C) :
    QP (topCut * uf.cls z) := by
  have hp : 0 < (uf.cls (bin p)).intReal := zero_lt_one.trans_le den_bin.one_le
  have hq : 0 ≤ topCut := zero_le_one.trans topCut_ge
  apply qp_one.of_abs_le
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one, abs_mul, abs_of_nonneg hq, mul_left_comm]
  apply le_trans _ (drop_small C)
  apply mul_le_mul_of_nonneg_left _ hq
  rw [← abs_of_pos hp, ← abs_mul]
  ultra
  exact hz

variable {A : Type} [Fintype A] {Mode : Type}

theorem droplets (C : ℕ) (T : ℕ → Matrix A A ℤ) (e : Matrix A Mode ℝ)
    (size : ∀ᶠ n in uf.f, ∀ i k, |(T n i k : ℝ)| ≤ bin p n)
    (face : ∀ᶠ n in uf.f, ∀ i k,
      |((T n).map (Int.cast : ℤ → ℝ) * e) i k| ≤ dropSize p n ^ C) :
    ∃ t : Matrix A A raindrop,
      (∀ i j, (uf.cls fun n => T n i j).intReal =
        (uf.cls (bin p)).intReal * uf.cls (t i j).val) ∧
      ∀ i k, QP (topCut * uf.cls ((t * e.map raindrop.const) i k).val) := by
  choose u hu using fun i k => dilute (fun n => T n i k) (size.mono fun _ h => h i k)
  let t := Matrix.of u
  refine ⟨t, fun i j => ?_, fun i k => dry C _ (p := p) ?_⟩
  · ultra with n
    exact hu i j n
  filter_upwards [face] with n hn
  let f := (Pi.evalRingHom _ n).comp raindrop.subtype
  change |(bin p n : ℝ) * f ((t * e.map raindrop.const) i k)| ≤ _
  simpa only [Matrix.mul_apply, Matrix.map_apply, hu, mul_assoc, ← Finset.mul_sum, map_sum,
      map_mul]
    using! hn i k

end Droplet
end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
