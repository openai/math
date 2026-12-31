module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Rigidity

/-! # Stillness at equality -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter _root_.MeasureTheory Response
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

lemma Response.eq_zero_of_hsSq {D : Response R} (h : D.hsSq ≤ 0) : D = 0 := by
  have e : array D = 0 := by
    simpa [hsSq] using h.antisymm (hsSq_nonneg D)
  apply (basis ι).toBasis.ext
  intro j
  exact congrArg (fun a : Response.Array R ↦ a j) e

theorem Admiss.still [Nonempty ι] {b i K : ℝ} {C : Response R} {z : ℕ → Shot R K}
    (h : Admiss b i atTop z) (bcn : SkyBeacon b C) (hk : 0 < K) :
    ∀ᵐ p ∂law2, ∀ D, Variation z p.1 p.2 D ↔ D = -((√(profile p.1 p.2)/2) • C) := by
  have nn := h.allowance_ae bcn hk
  have eq := (integral_eq_zero_iff_of_nonneg_ae nn (h.allowance_integrable b)).mp <|
    le_antisymm (by simpa using h.allowance_integral b) (integral_nonneg_of_ae nn)
  filter_upwards [eq,law2_neg,h.low_finite] with ⟨s,r⟩ e hp fin D
  have key (D) (v : Variation z s r D) :=
    eq_neg_of_add_eq_zero_left <| eq_zero_of_hsSq <|
      (h.rigid bcn hk hp.1 hp.2 v).trans_eq e
  obtain ⟨D',v⟩ := h.variation hk hp.1 hp.2 fin
  exact ⟨key D, fun e' => ((key D' v).trans e'.symm) ▸ v⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
