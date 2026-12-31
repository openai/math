module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Threshold
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Opt.Variance
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Fee and prize for a single score

Pass the prize estimate to a flag, reading the fee via a monotone transform `stamp`.
`bill`: pairing the transformed flag and the threshold cut against a nonnegative flag,
estimate a combination by the pairing for the original flag.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

open NumberTheory.Langlands

open MeasureTheory

variable (τ : ℝ)

lemma fee_mono (δ : ℝ) : Monotone (fee τ δ) := fun _ _ h =>
  add_le_add (min_le_min h le_rfl) (max_le_max (sub_le_sub h le_rfl) le_rfl)

variable {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]

def stamp (δ : ℝ) (F : Score A) : Score A :=
  F.map (fee τ δ) (fee_mono τ δ)

variable {F : Score A}

omit [Ranked A] [CutOK A] in
lemma stamp_bounded (h : F.Bounded) (δ) : (stamp τ δ F).Bounded := h.map ..

lemma cutLaw_map (F : Score A) (x : A) (g : ℝ → ℝ) (h : Monotone g) :
    (F.map g h).cutLaw x = (F.cutLaw x).map g := by
  have f := F.realizes_fst (.ind x)
  have s := F.realizes_snd (.ind x)
  let D := F.pairGrid (.ind x)
  let u : Set (ℝ × ℝ) := {p | 1 ≤ p.2}
  have e : D.cut u = x := by simpa [not_le.mpr zero_lt_one] using s.cut_ge 1
  suffices a : (F.map g h).cutLaw (D.cut u) = (F.cutLaw (D.cut u)).map g by rwa [e] at a
  rw [(f.map g h).cutLaw (s.event_ge 1), f.cutLaw (s.event_ge 1),
    Measure.map_map h.measurable f.meas]
  rfl

lemma map_ind (F : Score A) (x : A) (g : ℝ → ℝ) (h : Monotone g) :
    (F.map g h).pair (.ind x) = ∫ t, g t ∂(F.cutLaw x) := by
  rw [Score.pair_ind, cutLaw_map]
  exact integral_map h.measurable.aemeasurable measurable_id.aestronglyMeasurable

set_option backward.isDefEq.respectTransparency.types false in
lemma addConst_ind (hf : F.L1) (x : A) (c : ℝ) :
    (F.addConst c).pair (.ind x) = F.pair (.ind x) + c * rk x := by
  rw [Score.addConst, map_ind, integral_add (hf.integrable_cutLaw x) (integrable_const _),
    Score.pair_ind, integral_const, smul_eq_mul, Score.cutLaw_real_univ, mul_comm]

lemma prize_rate (hf : F.Bounded) {x : A} {k : ℝ} (hk : 0 ≤ k) (hm : k * rk x = 1)
    (f : ℝ) {δ η : ℝ} (hδ : 0 < δ) (he : 0 < η) (hn : noise F x k ≤ η ^ 2) :
    f + δ * prize τ δ f ≤ rate (stamp τ δ F) x k
      + (if τ < f then 2 * δ else 0) * rate (.ind (F.ge (τ + δ))) x k
      + 3 * (max (f - rate F x k) 0 + η) := by
  have i := (stamp_bounded τ hf δ).l2.l1.integrable_cutLaw x
  rw [stamp, cutLaw_map] at i
  have i' := (integrable_map_measure measurable_id.aestronglyMeasurable
    (fee_mono τ δ).measurable.aemeasurable).mp i
  have fee_eq : rate (stamp τ δ F) x k = ∫ t, k * fee τ δ t ∂(F.cutLaw x) := by
    rw [rate, stamp, map_ind, integral_const_mul]
  have hit_eq : rate (.ind (F.ge (τ + δ))) x k =
      ∫ t, k * (Set.Ici (τ + δ)).indicator (fun _ => (1 : ℝ)) t ∂(F.cutLaw x) := by
    rw [rate, Score.ind_pair_ind, integral_const_mul, integral_indicator measurableSet_Ici,
      setIntegral_const, smul_eq_mul, mul_one, Score.cutLaw_real_Ici]
  obtain ⟨l, e⟩ := loss hf.l2 hm
  rw [fee_eq, hit_eq]
  refine prize_pin τ (d := id) (w := fun _ => k) f hδ he (.of_forall fun _ => hk) ?_
    (i'.const_mul k) ?_ l (e.le.trans hn)
  · rwa [integral_const, smul_eq_mul, Score.cutLaw_real_univ, mul_comm]
  · exact ((integrable_const _).indicator measurableSet_Ici).const_mul k

private lemma local_fee {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    fee τ δ t + δ * (if τ + δ ≤ t then 1 else 0) ≤ t := by
  unfold fee
  split
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
  · rw [max_eq_right (by linarith), mul_zero, add_zero, add_zero]
    exact min_le_left ..

lemma bill {G : Score A} (hf : F.Bounded) (hg : G.L2) (hg₀ : 0 ≤ G)
    {δ : ℝ} (hδ : 0 < δ) :
    G.pair (stamp τ δ F) + δ * G.pair (.ind (F.ge (τ + δ))) ≤ G.pair F := by
  have g := G.realizes_fst F
  have f := G.realizes_snd F
  let D := G.pairGrid F
  have h := D.realizes_ind (f.event_ge (τ + δ))
  rw [f.cut_ge] at h
  have v := f.map _ (fee_mono τ δ)
  have i := g.integrable_mul v hg (stamp_bounded τ hf δ).l2
  have j := (g.integrable_mul h hg (Score.bounded_ind _).l2).const_mul δ
  rw [stamp, g.pair v, g.pair h, g.pair f, ← integral_const_mul, ← integral_add i j]
  refine integral_mono_ae (i.add j) (g.integrable_mul f hg hf.l2) ?_
  filter_upwards [(D.realizes_zero.le_iff g).mp hg₀] with p hp
  rw [mul_left_comm δ, ← mul_add]
  exact mul_le_mul_of_nonneg_left (local_fee τ hδ p.2) hp

end OAI.ArithmeticGeometry.Langlands.Viaduct.Opt
