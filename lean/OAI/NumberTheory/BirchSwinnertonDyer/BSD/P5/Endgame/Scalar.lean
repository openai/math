module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.ZeroFree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Realizes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Center

/-!
# Zero-free case
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open Set Filter Real MeasureTheory
open Common P3.Potential Behavior

namespace Endgame


variable {P : ℂ → ℝ} {L L' : ℂ → ℂ} {r : ℕ} {B : ℝ}

lemma realizes_of_base (h : Base P L (1/2) r B) : Realizes P L (1/2) :=
  ⟨h.atomic, h.match_ae, h.analytic, h.nonzero⟩

lemma base_congr (h : Base P L (1/2) r B)
    (he : EqOn L L' {z | 1/2 < z.re}) : Base P L' (1/2) r B :=
  let h' := (realizes_of_base h).transfer he
  ⟨h'.atomic, h'.analytic, h'.nonzero, h'.matches_log,
    h.residue_zero, h.regular_zero, h.pos⟩

lemma hasLead (h : Base P L (1/2) r B) (hz : ZeroFree L) :
    ∃ c, HasLead L r c ∧ ‖c‖ = B := by
  obtain ⟨F, hF, hnz, he⟩ := hz
  obtain ⟨u, hu, hFu, hlog⟩ :=
    (realizes_of_base h).unit (by norm_num) h.residue_zero hF hnz he
  refine ⟨u 0, ⟨u, hu, ?_, rfl⟩, ?_⟩
  · intro z hzr
    rw [zpow_natCast, ← he hzr, hFu z (by linarith)]
  · exact log_injOn_pos (norm_pos_iff.mpr (hu _ (.inr rfl)).2) h.pos
      (hlog.trans h.regular_zero)

open scoped ComplexOrder in
lemma hasLead_pos (h : Base P L (1/2) r B) (hz : ZeroFree L)
    (hp : ∀ x : ℝ, 1/2 < x → 0 < L x) :
    HasLead L r B := by
  obtain ⟨c, hc, he⟩ := hasLead h hz
  rw [← he, show (‖c‖ : ℂ) = c from RCLike.norm_of_nonneg' (hc.pos hp).le]
  exact hc

lemma mero {σ : ℝ} (h : Realizes P L σ) :
    ∃ q, MeromorphicOn q univ ∧ EqOn q (logDeriv L) {z | σ < z.re} :=
  ⟨Q P, Q_meromorphicOn h.atomic,
    fun z hz => Q_eq_logDeriv (h.analytic z hz) (h.nonzero z hz)
      (h.matches_log.germ (Chart.isOpen_half _) hz)⟩

end Endgame

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
