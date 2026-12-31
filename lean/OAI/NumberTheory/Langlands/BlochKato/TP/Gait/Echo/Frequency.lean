module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Dial

/-!
# Frequency guarantees
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

open Scale Filter

variable {p : ℕ → ℕ}

lemma Juiced.min (h : Juiced p) : ∀ᶠ n in uf.f, n ≤ 10 * p n :=
  h.choose_spec.mono fun _ hn => hn.1

lemma Juiced.large (h : Juiced p) (k : ℕ) : ∀ᶠ n in uf.f, k ≤ p n := by
  filter_upwards [uf_le (eventually_ge_atTop (10 * k)), h.min] with n hn hpn using by omega

lemma Juiced.factor [Burst] (h : Juiced p) :
    ∀ᶠ n in uf.f, q n ≤ factor (p n) := by
  filter_upwards [h.min, h.large 1] with n hn hk
  exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (factor_le _)

lemma Juiced.factor_le [Burst] (h : Juiced p) : Q.intReal ≤ (Factor p).intReal := by
  unfold Q Factor
  ultra
  filter_upwards [h.factor] with n hn
  exact_mod_cast hn

lemma Juiced.bound (h : Juiced p) :
    ∀ᶠ n in uf.f, 20 * p n ≤ roof n := by
  obtain ⟨d, hd⟩ := h
  have : ∀ᶠ n in uf.f, 20 * n ^ d ≤ roof n := by growth unfold [roof] [huge_N]
  filter_upwards [this, hd] with n hn hpn using le_trans (Nat.mul_le_mul_left _ hpn.2) hn

lemma Juiced.bound_tempo [Burst] (h : Juiced p) :
    ∀ᶠ n in uf.f, 20 * tempo (p n) ≤ roof n := by
  apply Juiced.bound
  obtain ⟨d, hd⟩ := h
  refine ⟨d * 10, ?_⟩
  filter_upwards [hd] with n hn
  refine ⟨hn.1.trans (Nat.mul_le_mul_left _ (le_tempo _)), ?_⟩
  rw [pow_mul]
  unfold tempo
  split
  · exact Nat.pow_le_pow_left hn.2 _
  · exact hn.2.trans (Nat.le_self_pow (by decide) _)

lemma Juiced.den [Burst] (h : Juiced p) : Den (Factor p) := by
  apply den_D.of_dvd
  · unfold Factor
    ultra with n
    unfold Echo.factor
    positivity
  · apply (cls_dvd _ _).2
    filter_upwards [h.bound_tempo] with n hn
    apply Int.ofNat_dvd.mpr
    have := le_roof n
    exact pow_dvd_dg _ (by omega) (by omega) hn

variable {K : Type} [Group K] [TopologicalSpace K]
  {I : ℕ → Type} {D : Dial K I}

lemma Dial.OK.cost (h : D.OK) :
    HB.natScale ^ 2 * (D.index ^ 2) ≤ D.index ^ 5 := by
  apply (((HB.draw_natScale.pow 2).mul (h.draw.pow 2)).le (h.draw.pow 5)).2
  filter_upwards [h.juiced.min, h.juiced.large 100] with n hn hk i
  have hn' : (n : ℝ) ≤ 10 * D.p n := by exact_mod_cast hn
  have hk' : (100 : ℝ) ≤ D.p n := by exact_mod_cast hk
  calc
    _ ≤ ((10 : ℝ) * D.p n)^2 * (D.p n)^2 := by gcongr
    _ = 100 * (D.p n : ℝ)^4 := by ring
    _ ≤ _ := by rw [pow_succ' _ 4]; gcongr

variable [Burst]

lemma Dial.OK.cost' (h : D.OK) :
    HB.natScale ^ 2 * (D.index ^ 2) ≤ D.index ^ Echo.cost := by
  refine h.cost.trans (((h.draw.pow 5).le (h.draw.pow Echo.cost)).2 ?_)
  filter_upwards [h.juiced.large 1] with n hn i
  exact pow_le_pow_right₀ (by exact_mod_cast hn) le_cost

variable [GalCompact K] [MeasurableSpace K] [BorelSpace K]

lemma Dial.OK.envoy (h : D.OK) (S : Finset (Place ℚ)) :
    Envoy S D.x D.y D.E (D.fee S) :=
  h.dab.choose_spec.envoy h.ne h.cost'

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
