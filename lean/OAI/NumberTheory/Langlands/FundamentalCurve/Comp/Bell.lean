module

public import OAI.NumberTheory.Langlands.Etch
public import OAI.NumberTheory.Langlands.Score.SbScore
import OAI.NumberTheory.Langlands.Score.ThresholdSum
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ScoreTensorSpace
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The marker-switching cost after etching. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Shutter _root_.MeasureTheory
open scoped Ac
variable {R : Arith} [Coherent R] {ι : Type} (A E : R.Bundle)
  (r : Facets A.gen ι)

namespace Etch

lemma sup (x y) :
    etch A E r x ⊔ etch A E r y = etch A E r (fun i => x i ⊔ y i) := by
  simp [etch,Sb.tensor_sup,iSup_sup_eq]

lemma weights [Fintype ι] : (∑ i, rk (r.part i)) = A.rank := by
  rw [← r.rk_iSup (fun i => le_refl (r.part i)),r.full,Sb.rk_top]; rfl

lemma const [Fintype ι] (x) : etch A E r (fun _ => x) = ambR A E x := by
  apply eq_of_le_of_rk_ge (iSup_le fun i => (Sb.tensor_mono le_top le_rfl).trans (ambR_eq A E x).ge)
  change _ ≤ rk (etch A E r (fun _ => x))
  rw [size,← Finset.sum_mul,weights,ambR_eq,Sb.rk_tensor,Sb.rk_top]; exact le_rfl

lemma inf (x y) :
    etch A E r x ⊓ etch A E r y = etch A E r (fun i => x i ⊓ y i) := by
  rw [← (mount A E r).pieces (fun i => (holds A E r x i).inf (holds A E r y i))]
  refine iSup_congr fun i => ?_
  rw [← inf_idem ((mount A E r).part i), inf_inf_inf_comm,part,part]
  simp only [← amb_inf A E,map_inf]
  rw [inf_inf_inf_comm,inf_idem]

lemma dist [Fintype ι] (x y) {d} (h : ∀ i, rdist (x i) (y i) = d) :
    rdist (etch A E r x) (etch A E r y) = A.rank * d := by
  rw [← weights A r,Finset.sum_mul]
  unfold rdist gap
  simp only [inf,size,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← h i]; unfold rdist gap; ring

end Etch

variable {E}
def ringBell (f : Score E.Cut) (p : ℝ) (x : E.Cut) := f + (Score.ind x).scale p

namespace Bell
variable (f : Score E.Cut)

lemma outer (g : Score A.Cut) (p x) :
    ringBell (E := A.tensor E) (g.tensor f) p (ambR A E x) =
    g.tensor (ringBell f p x) := by
  let P := Sb.pair A.gen E.gen
  have k : P.tensor 0 ((Score.ind x).scale p) = (Score.ind (ambR A E x)).scale p := by
    rw [IndepPair.zero_tensor,RankHom.mapScore_scale,RankHom.mapScore_ind]
    rfl
  rw [ringBell,←k]
  change P.tensor _ _ + _ = _
  rw [← IndepPair.tensor_add,add_zero g]
  rfl

lemma toll (g : Score A.Cut) (p x y) :
    (ringBell (E := A.tensor E) (g.tensor f) p (ambR A E x)).d1
      (ringBell (E := A.tensor E) (g.tensor f) p (ambR A E y)) =
    A.rank * (ringBell f p x).d1 (ringBell f p y) := by
  rw [outer,outer]
  have h := (Sb.pair A.gen E.gen).d1_tensor_right g (ringBell f p x) (ringBell f p y)
  rw [Sb.rk_top] at h
  exact h

variable [Fintype ι] {p : ℝ}

lemma pieces (hp : 0 ≤ p) (x a) :
    (ringBell (E := A.tensor E) (f.lcyl A.gen) p (etch A E r x)).ge a =
    etch A E r (fun i => (ringBell f p (x i)).ge a) := by
  have k (t) : (f.lcyl A.gen).ge t = etch A E r (fun _ => f.ge t) :=
    (Etch.const ..).symm
  simp only [ringBell,Score.ge_add_scale_ind _ _ hp,k,Etch.inf,Etch.sup]

lemma echo (hp : 0 ≤ p) (x y) (g h : Score E.Cut)
    (c : ∀ i a, rdist ((ringBell f p (x i)).ge a) ((ringBell f p (y i)).ge a) =
      rdist (g.ge a) (h.ge a)) :
    (ringBell (E := A.tensor E) (f.lcyl A.gen) p (etch A E r x)).d1
      (ringBell (E := A.tensor E) (f.lcyl A.gen) p (etch A E r y)) = A.rank * g.d1 h := by
  rw [Score.d1_eq_integral,Score.d1_eq_integral,←integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a => by
    dsimp only
    rw [pieces A r f hp,pieces A r f hp,Etch.dist]
    exact fun i => c i a)

lemma scaled (g : Score E.Cut) {c : ℝ} (hc : 0 < c) :
    (f.scale c).d1 (g.scale c) = c * f.d1 g := by
  rw [Score.d1_eq_integral,Score.d1_eq_integral]
  simp only [Score.ge_scale _ hc]

  simpa [abs_of_pos hc] using Measure.integral_comp_div (fun t => rdist (f.ge t) (g.ge t)) c

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bell
