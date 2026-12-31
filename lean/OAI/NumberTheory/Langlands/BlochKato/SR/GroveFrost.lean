module

public import OAI.NumberTheory.Langlands.BlochKato.GroveBasic
public import OAI.NumberTheory.Langlands.BlochKato.SR.Line
import OAI.NumberTheory.Langlands.Concave.MoreauMap

/-!
# Cold-line bounds on envelopes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open Cal
namespace Grove.Law

open Probability.Langlands

variable {κ : Type} {E : κ → Type} {G : Grove E} {a b c : Rack E}

lemma env_cold (H : G.Law) (j : Join a b c) (i) {l : ℝ → G.X c}
    (x : G.X a) {p : ℝ → Cov.Point b.ι}
    (cold : Chills l (fun s => G.ins j x (p s))) {t} (ht : 0 < t) :
    Tendsto (fun s => (side (G.d c) i).M t (l s))
      atTop (𝓝 ((side (G.d a) i).M t x)) := by
  let z s := G.ins j x (p s)
  let C := (dist x ((side (G.d a) i).prox t x) + 1) / t
  have e : Tendsto (fun s => C * dist (l s) (z s)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Tendsto.const_mul C cold
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ e
  filter_upwards [Tendsto.eventually_le_const zero_lt_one cold] with s hs
  have hh : dist ((side (G.d c) i).M t (l s)) ((side (G.d c) i).M t (z s)) ≤
      (dist (z s) ((side (G.d c) i).prox t (z s)) + 1) / t * dist (l s) (z s) :=
    ((side (G.d c) i).lipschitzOn_M ht (z s) zero_le_one).dist_le_mul _ hs _
      (Metric.mem_closedBall_self zero_le_one)
  simpa only [z,H.env_ins j i _ _ ht,H.prox_ins j i _ _ ht,H.ins_dist] using hh

lemma env_mono (H : G.Law) (j : Join a b c) (i) {l : ℝ → G.X c}
    (x : G.X a) {p : ℝ → Cov.Point b.ι}
    {q} (ruler : Ruler l q) (cold : Chills l (fun s => G.ins j x (p s)))
    {t} (ht : 0 < t) :
    Monotone fun s => (side (G.d c) i).M t (l s) := by
  obtain ⟨_, hc⟩ := exists_lt ((side (G.d a) i).M t x)
  refine uphill ?_ ((H.env_cold j i x cold ht).eventually_const_le hc)
  intro u v
  rw [ruler.mid]
  linarith [((side (G.d c) i).geoConcaveOn_M ht).2
    (Set.mem_univ (l u)) (Set.mem_univ (l v)) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)]

lemma env_le (H : G.Law) (j : Join a b c) (i) {l : ℝ → G.X c}
    (x : G.X a) {p : ℝ → Cov.Point b.ι}
    {q} (ruler : Ruler l q) (cold : Chills l (fun s => G.ins j x (p s)))
    {t} (ht : 0 < t) (s) :
    (side (G.d c) i).M t (l s) ≤ (side (G.d a) i).M t x :=
  ge_of_tendsto (H.env_cold j i x cold ht)
    ((eventually_ge_atTop s).mono fun _ h => H.env_mono j i x ruler cold ht h)

lemma env_eq (H : G.Law) (j : Join a b c) (i) {l : ℝ → G.X c}
    (x : G.X a) {p : ℝ → Cov.Point b.ι}
    {h} (faces : Faces l h) (cold : Chills l (fun s => G.ins j x (p s)))
    (g : ∀ r, 0 ≤ r → Raises (side (G.d c) i) (side (G.d c) i) (h.ray · r))
    {t} (ht : 0 < t) (s) :
    (side (G.d c) i).M t (l s) = (side (G.d a) i).M t x := by
  refine le_antisymm (H.env_le j i x faces.ruler cold ht s)
    (le_of_tendsto (H.env_cold j i x cold ht) ?_)
  filter_upwards [eventually_ge_atTop s] with u hu
  have carry : Concave.Carries (side (G.d c) i) (side (G.d c) i) (h.ray · (u-s)) :=
    ⟨fun _ _ => h.ray_dist_le .., fun _ he => (g _ (sub_nonneg.mpr hu) _ he).1,
      fun _ he => (g _ (sub_nonneg.mpr hu) _ he).2⟩
  rw [←faces hu]
  exact carry.M_le ht _

end Grove.Law

lemma prox_commute {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [CAT0 X] [CAT0 Y] [CompleteSpace X] [CompleteSpace Y]
    {f : Concave X} {g : Concave Y} {T : X → Y} (iso : Isometry T)
    (e : ∀ t, 0 < t → ∀ x, g.M t (T x) = f.M t x)
    (x : X) {t} (ht : 0 < t) :
    g.prox t (T x) = T (f.prox t x) :=
  (Concave.carries_of_M_le (fun _ _ => (iso.dist_eq ..).le)
    (fun r hr y => (e r hr y).ge)).prox_of_ge ht (e t ht x).le

end OAI.NumberTheory.Langlands.BlochKato.SR
