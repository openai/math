module

public import OAI.NumberTheory.Beal.Sensor.Noises

/-! The combined transmission and its recovery bounds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open World

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]

variable {W : World L.series} {z : W.Val R.Data}

theorem sees_transcript (f : ∀ i, P.Piece i → ℝ → ℝ) :
    W.Sees (R.transcript f) z ↔
      W.Sees R.pageBase (fun k w => (z k w).1) ∧
      W.Sees R.noiseBase (fun k w => (z k w).2) ∧
      ∀ i a, W.Has (L.view (focus P i a) .id 0 (f i a))
        (R.sMix W (fun k w => (z k w).1) i + R.nMix W (fun k w => (z k w).2) i) := by
  have he i :
      (fun k w => R.mix i k (z k w)) =
      (R.sMix W (fun k w => (z k w).1) i + R.nMix W (fun k w => (z k w).2) i) := by
    funext k w
    simp [mix, nMix, nBlock, sMix]
  rw [transcript, sees_sup, ← and_assoc, ← sees_prod]
  refine and_congr_right (a := W.Sees R.base z) fun h => ?_
  simp only [send, sees_finset_sup, sees_read (R.mix_typed _), he, h.assigns,
    Finset.mem_univ, forall_true_left, true_and]

variable [Profiles]

/-- Sending through the cap costs at most the upper pages plus noise base. -/
theorem cap_upper :
    R.transcript R.cap ≤ (R.pages false).prod R.noiseBase := by
  refine Read.le_iff.mpr fun W z hz => ?_
  obtain ⟨hx, hy⟩ := sees_prod.mp hz
  exact (R.sees_transcript _).mpr ⟨((R.sees_pages _).mp hx).1, hy,
    fun i a => (R.signal_upper hx i a).add (R.auto_cap hy i a)⟩

/-- Lower pages recovered. -/
theorem pages_lower :
    (R.pages true).left R.seedEnv ≤ R.transcript R.full := by
  refine Read.le_iff.mpr fun W z hz => sees_left.mpr ⟨hz.assigns, ?_⟩
  obtain ⟨hb, hy, h⟩ := (R.sees_transcript _).mp hz
  refine R.signal_lower hb fun i a => ?_
  exact (has_add_right (R.auto_cap hy i a)).mp
    ((h i a).mono (L.view_mono (R.radial_cap i a) (R.radial_full i a)
      (fun r _ => (S.curve T i a).cap_le_full r)))

/-- Noise recovery. -/
theorem recover :
    (R.noises R.winMode).right R.pageEnv ≤ R.padded ⊔ R.side.left R.seedEnv := by
  refine Read.le_iff.mpr fun W z hz => sees_right.mpr ⟨hz.assigns, ?_⟩
  rw [padded, sees_sup, sees_sup, R.sees_transcript, sees_right, sees_left] at hz
  have hs := hz.2.2
  have ha := hs.assigns
  simp only [side, sees_finset_sup, sees_read (R.sigMix_typed _), ha, true_and,
    Finset.mem_univ, forall_true_left] at hs
  exact R.noise_recover hz.1.2.2 (fun i a => (has_add_left (hs i a)).mp (hz.1.1.2.2 i a))

theorem padded_lower :
    (R.pages true).cost + (R.noises R.winMode).cost ≤ R.padded.cost :=
  Read.cost_decouple' (R.pages_lower.trans le_sup_left) R.side R.recover

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
