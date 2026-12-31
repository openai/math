module

public import OAI.NumberTheory.Langlands.LatticeModifications.FlagWeave
public import OAI.NumberTheory.Langlands.DiffLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian error propagation on the loom

A bound `Flutter` means the difference law is centered Gaussian and its
variance (not standard deviation) is at most the given real. Such bounds
pass to a weave of flags with additive error by exact convolution in
independent cylinders.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory NNReal

namespace OAI.NumberTheory.Langlands.Score

variable {L : Type*} [CompleteLattice L] [Ranked L]

def Flutter (x y : Score L) (ε : ℝ) : Prop :=
  ∃ v : ℝ≥0, ↑v ≤ ε ∧ x.diffLaw y = gaussianReal 0 v

variable {x x' : Score L} {ε δ : ℝ}

theorem Flutter.mono (h : x.Flutter x' ε) (he : ε ≤ δ) : x.Flutter x' δ := by
  obtain ⟨v, hv, l⟩ := h
  exact ⟨v, hv.trans he, l⟩

theorem Flutter.nonneg (h : x.Flutter x' ε) : 0 ≤ ε := by
  obtain ⟨v, hv, _⟩ := h
  exact v.coe_nonneg.trans hv

variable [CutOK L]

theorem Flutter.refl (x : Score L) (h : rk (⊤ : L) = 1) : x.Flutter x 0 := by
  refine ⟨0, le_rfl, ?_⟩
  rw [x.realizes.diffLaw x.realizes]
  have : x.law Set.univ = 1 := by
    rw [← ofReal_measureReal (measure_ne_top _ _), law_real_univ, h, ENNReal.ofReal_one]
  simp [Measure.map_const, this]

theorem Flutter.symm (h : x.Flutter x' ε) : x'.Flutter x ε := by
  obtain ⟨v, hv, l⟩ := h
  refine ⟨v, hv, ?_⟩
  rw [← map_neg_diffLaw, l, gaussianReal_map_neg, neg_zero]

theorem Flutter.scale (h : x.Flutter x' ε) {t : ℝ} (ht : 0 ≤ t) :
    (x.scale t).Flutter (x'.scale t) (t ^ 2 * ε) := by
  have e : (x.scale t).diffLaw (x'.scale t) = (x.diffLaw x').map (t * ·) := by
    rw [((x.realizes_fst x').scale ht).diffLaw ((x.realizes_snd x').scale ht),
      (x.realizes_fst x').diffLaw (x.realizes_snd x'),
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, mul_sub]
  obtain ⟨v, hv, l⟩ := h
  rw [l, gaussianReal_map_const_mul, mul_zero] at e
  refine ⟨_, ?_, e⟩
  simpa [sq_nonneg] using mul_le_mul_of_nonneg_left hv (sq_nonneg t)

variable {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]

theorem Flutter.map (h : x.Flutter x' ε) (f : RankHom L M) (hf : f.scale = 1) :
    (f.mapScore x).Flutter (f.mapScore x') ε := by
  obtain ⟨v, hv, l⟩ := h
  refine ⟨v, hv, ?_⟩
  rw [← l, diffLaw, RankHom.pairLaw_mapScore, hf, ENNReal.ofReal_one, one_smul]
  rfl

variable {N : Type*} [CompleteLattice N] [Ranked N] [CutOK N]

theorem Flutter.tensor {y y' : Score M} (hx : x.Flutter x' ε) (hy : y.Flutter y' δ)
    (P : IndepPair L M N) :
    (P.tensor x y).Flutter (P.tensor x' y') (ε + δ) := by
  have e : (P.tensor x y).diffLaw (P.tensor x' y') =
      (x.diffLaw x').conv (y.diffLaw y') := by
    rw [Measure.conv, diffLaw, diffLaw, diffLaw, P.pairLaw_tensor,
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    exact add_sub_add_comm ..
  obtain ⟨v, hv, l⟩ := hx
  obtain ⟨w, hw, l'⟩ := hy
  exact ⟨v + w, add_le_add hv hw, by rw [e, l, l', gaussianReal_conv_gaussianReal, add_zero]⟩

end OAI.NumberTheory.Langlands.Score

namespace OAI.NumberTheory.Langlands.LatticeModifications.KitRep

open Lab

variable {N : Ac.{0}} [Tensor N] {K : LabelKit} (R : KitRep K N)
  {S : WireSys N} [S.Complete] [S.Independent]
  {A B : Lab K}

theorem flutter_flags_act (g : Gate A B) {x x' : S.Flag (R.wire A)} {ε : ℝ}
    (h : x.Flutter x' ε) :
    ((R.flags S).act g x).Flutter ((R.flags S).act g x') ε :=
  h.map (S.rankIso (R.gate g)) rfl

theorem flutter_flags_mul {x x' : S.Flag (R.wire A)} {y y' : S.Flag (R.wire B)}
    {ε δ : ℝ} (hx : x.Flutter x' ε) (hy : y.Flutter y' δ) :
    ((R.flags S).mul x y).Flutter ((R.flags S).mul x' y') (ε + δ) :=
  (hx.tensor hy (S.pair _ _)).map (S.rankIso (R.tensIso A B)) rfl

theorem flutter_flags_weave {ι : Type*} [Fintype ι] {D : ι → Lab K}
    (p : Parts A D) {x x' : ∀ i, S.Flag (R.wire (D i))} {ε : ι → ℝ}
    (h : ∀ i, (x i).Flutter (x' i) (ε i)) :
    ((R.flags S).weave p x).Flutter ((R.flags S).weave p x') (∑ i, ε i) := by
  refine (R.flags S).weave_induct₂ (R.flags S) p x x'
    (fun s _ a b => a.Flutter b (∑ i ∈ s, ε i)) ?_ ?_ ?_
  · rw [Finset.sum_empty]
    apply Score.Flutter.refl
    exact R.mass_unit S
  · intro i _ _ _ _ _ ih
    rw [Finset.sum_cons]
    exact R.flutter_flags_mul (h i) ih
  intro _ _ _ g _ _ ih
  exact R.flutter_flags_act g ih

end OAI.NumberTheory.Langlands.LatticeModifications.KitRep
