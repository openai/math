module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.CertifiedProbes
public import OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeScales
import OAI.NumberTheory.EffectiveVojta.Obstruction.SimulationPrimes
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Choosing helpers

Construction of the fixed inputs for the obstruction. The helpers are chosen only once:
there is no dependence here on the probe degree parameter or on the auxiliary Witt prime.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

variable (g : JetAgreement)

@[expose] public section

/-- The scale, with distinguished and helper vectors. Choose even an extra simulation
prime at the distinguished label (this prime will never be used). -/
structure Labels where
  star : Fin g.scale.N
  prime : Fin g.scale.N → ℕ
  prime_prime : ∀ i, (prime i).Prime
  prime_inj : Function.Injective prime
  prime_lo : ∀ i, exp (-400 * g.size) * g.height ≤ log (prime i)
  prime_hi : ∀ i, log (prime i) ≤ exp (-399 * g.size) * g.height
  z : Fin g.scale.N → g.σ → ℤ
  label : ∀ i, g.label (z i)
  at_star : z star = g.z₀
  sim : ∀ i t, (prime i : ℤ) ^ g.s ∣ z i t - g.z₀ t
  tiny : ∀ i, i ≠ star → ∀ t, |(z i t : ℝ)| ≤ exp (exp (-390 * g.size) * g.height)

end

private lemma helper {ℓ : ℕ} (pr : ℓ.Prime) (good : ¬ (ℓ : ℤ) ∣ g.e)
    (hi : log ℓ ≤ exp (-399 * g.size) * g.height) :
    ∃ z, g.label z ∧
      (∀ t, (ℓ : ℤ) ^ g.s ∣ z t - g.z₀ t) ∧
      (∀ t, |(z t : ℝ)| ≤ exp (exp (-390 * g.size) * g.height)) := by
  obtain ⟨z, hz, dvd, le⟩ := g.lift ℓ pr good
  refine ⟨z, hz, dvd, fun t ↦ (le t).trans (Real.exp_le_exp.mpr ?_)⟩
  change g.R * _ ≤ _
  scl only [g.R_large, g.R_size, g.tower_big, g.H_le, g.H_pos, hi]

private lemma count_le :
    (g.scale.N : ℝ) + 2 * (g.C * g.H) ≤ exp (exp (-400 * g.size) * g.height) := by
  have hN : g.scale.N = ⌈exp (1000 * g.size)⌉₊ := by
    unfold OAI.NumberTheory.ABC.Scale.N size
    rw [← mul_assoc]
  have hCH : g.C * g.H = g.height / 4 := by unfold height; ring
  rw [hN, hCH]
  scl only [g.size_large, g.height_big]

public theorem labels : Nonempty g.Labels := by
  let star : Fin g.scale.N := ⟨0, by unfold OAI.NumberTheory.ABC.Scale.N; positivity⟩
  have hL : 10 ≤ exp (-400 * g.size) * g.height := by scl only [g.size_large, g.height_big]
  obtain ⟨f, inj, hf⟩ := Probe.helper_primes hL g.e_ne g.e_le g.count_le
  have hi (i) : log (f i) ≤ exp (-399 * g.size) * g.height := by
    refine (hf i).2.2.2.trans ?_
    scl only [g.size_large, g.height_pos]
  choose z hz dvd tiny using fun i ↦ g.helper (hf i).1 (hf i).2.1 (hi i)
  refine ⟨{
    star := star
    prime := f
    prime_prime := fun i ↦ (hf i).1
    prime_inj := inj
    prime_lo := fun i ↦ (hf i).2.2.1
    prime_hi := hi
    z := fun i ↦ if i = star then g.z₀ else z i
    label := ?_
    at_star := ite_eq_left rfl
    sim := ?_
    tiny := ?_
  }⟩
  · intro i
    split
    · exact g.good
    · exact hz i
  · intro i t
    split
    · rw [sub_self]; exact dvd_zero _
    · exact dvd i t
  · intro i hne
    rw [ite_eq_right hne]
    exact tiny i

namespace Labels

variable {g} (v : g.Labels)

@[expose] public section

/-- The obstruction parameters. -/
def params : ProbeParameters where
  σ := g.scale
  s := g.s
  s_lo := g.hs
  s_hi := g.hs'.trans (by rw [g.scale_S]; scl only [g.hC])
  K := g.K
  K_lo := g.K_lo
  n_lo := g.n_lo
  H := g.height
  H_lo := g.H_lo
  star := v.star
  prime := v.prime
  prime_prime := fun i _ ↦ v.prime_prime i
  prime_distinct := fun _ _ _ _ ↦ v.prime_inj.ne
  prime_lo := fun i _ ↦ v.prime_lo i
  prime_hi := fun i _ ↦ v.prime_hi i

/-- Inputs to the obstruction at these parameters. -/
def inputs [DecidableEq g.σ] : Inputs v.params where
  Axis := g.σ
  Q := g.Q
  two_le_Q := by scl only [g.R_large, g.Q_big]
  power_two := ⟨_, rfl⟩
  card_le_Q := by scl only [g.card_le, g.R_large, g.Q_big]
  n_mult := dvd_refl _
  z := v.z
  small := by
    intro t
    change |(v.z v.star t : ℝ)| ≤ exp (2 * g.height / g.K)
    rw [v.at_star]
    refine (g.small t).trans ?_
    scl only [g.K_pos, g.K_H, g.H_le]
  tiny := v.tiny
  sim := by
    intro i _ t
    change _ ∣ _ - v.z v.star t
    rw [v.at_star]
    exact v.sim i t

end

end Labels

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
