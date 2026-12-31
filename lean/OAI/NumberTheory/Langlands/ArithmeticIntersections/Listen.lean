module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Blends

public import OAI.NumberTheory.Langlands.RankLimit.Reaches
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Fare
import OAI.NumberTheory.Langlands.Wave
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tune
import OAI.NumberTheory.Langlands.Search.SearchOutput.Landing
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Reception on repeated scores, at the common search cut
-/

set_option autoImplicit false

open Filter hiding map_top
open MeasureTheory

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Probability.Langlands

open Search

variable {I : Type} (d : Setup I)
  {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {X : I → Type} [∀ i, CompleteLattice (X i)] [∀ i, Ranked (X i)] [∀ i, CutOK (X i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)] [∀ w, CutOK (S w)]
  (H : ∀ w : d.Ω, Score (X w.2) → Score (S w))
  (h : ∀ w, S w → EReal)
  (x : ∀ w : d.Ω, Tray d.g (d.n w.2) (X w.2))
  (u : ∀ i, RankHom L (X i))

  {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
  {t : d.Ω → ℝ} (dest : RankLimit d.W (Harbor d H x) t M)

private theorem normalized_call (l : RankHom L M) (hl : 0 < l.scale) (f : Score L) (a : ℝ) :
    callPayoff (l.mapScore f).law a / den M = callPayoff f.law a / den L := by
  have hm : den M = l.scale * den L := by simpa [den] using l.rk_apply ⊤
  rw [callPayoff, callPayoff, RankHom.law_mapScore, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hl.le, hm, mul_div_mul_left _ _ hl.ne']

public theorem listen (hrc : SearchOutput d H h x) (hu : ∀ᶠ i in d.U.f, 0 < (u i).scale)
    (r : ℝ) (hr : 0 < r) (hm : den M = r * den L) (hp : 0 < den M) :
    ∃ R : Receiver L M, R.pair.ratio = r ∧ (∀ d, R.pair.Blends d) ∧
      (∀ f : Score L, f.Bounded →
        dest.Reaches (fun w => restricted d H x w ((u w.2).mapScore f)) (R.sig f)) ∧
      ∀ f, Fare d H h x u f → R.Clear f := by
  obtain ⟨O, _, _, _, s, orig, l, rfl, he⟩ := exists_source u hu r hr.le
  have hmass : den O = den M := by simpa [hm, den] using l.rk_apply ⊤
  have recpt := hrc.reception orig dest hmass (hmass.symm ▸ hp)
  obtain ⟨R, hr, bl, hs, hc⟩ := receiver_of_signal recpt.signal hr he
  refine ⟨_, hr, bl, fun f hf => ?_, fun f hf => ?_⟩
  · rw [hs]
    exact hrc.reaches hp (repeated_bounded hf) ((hs f) ▸ (R.tests hf).bq)
  refine hc _ hf.bounded <| recpt.of_credit (repeated_bounded hf.bounded)
    (.of_forall fun i => ?_) hf.split ?_
  · rw [← RankHom.mapScore_zero (u i)]
    exact (u i).mapScore_mono hf.nonneg
  · intro a ha
    rw [he, normalized_call _ ‹0 < l.scale›]
    exact hf.credit _ ha

end OAI.NumberTheory.Langlands.ArithmeticIntersections
