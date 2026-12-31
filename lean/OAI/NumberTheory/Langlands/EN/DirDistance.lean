module

public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.Tits.BusemannDefect
import OAI.NumberTheory.Langlands.Tits.TitsCone
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Asymptotic isometry

Under the augmented convexity condition, specialization is asymptotically
isometric between finite height points at positive weight places. This uses
the midpoint case with a single place.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open _root_.Filter Topology

variable {V : Type}

section

variable {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X]
  {Y : V → Type} [∀ v, MetricSpace (Y v)] [∀ v, Zero (Y v)]
  {wt : V → ℝ} {height : X → EReal} {R : ∀ v, SunMap X (Y v)}

theorem CostConvex.dist_dir (hc : CostConvex wt height R)
    (hne : ∀ x, height x ≠ ⊥)
    {v : V} [CompleteSpace (Y v)] [CAT0 (Y v)] (hv : 0 < wt v)
    {x y : X} (hx : height x ≠ ⊤) (hy : height y ≠ ⊤) :
    dist ((R v).dir x) ((R v).dir y) = dist x y := by
  classical
  refine le_antisymm ((R v).dist_dir_le ..) (Tits.dist_le_of_convex (p := 0)
    (R v).dir (R v).dir_speed height hne hv ?_ hx hy)
  intro z
  have k := hc {v} (Function.update 0 v z)
  unfold baseCost at k
  simpa only [Finset.sum_singleton, Function.update_self, SunMap.J, mul_neg, EReal.coe_neg,
    sub_eq_add_neg, neg_neg] using k

end

namespace World

variable {K : LabelKit} (W : World K V) [WorldLaw W]
  {A : Lab K} {v : V} {x y : State W.gen A}

lemma sun_dir_dist_eq (hv : 0 < W.wt v) (hx : W.height x ≠ ⊤) (hy : W.height y ≠ ⊤) :
    dist (((W.sun v).atLab A).dir x) (((W.sun v).atLab A).dir y) = dist x y :=
  (WorldLaw.convex A).dist_dir (fun _ =>
    (lt_of_lt_of_le (by simp) (WorldLaw.height_nonneg _)).ne') hv hx hy

lemma sun_dir_interp (hv : 0 < W.wt v) (hx : W.height x ≠ ⊤) (hy : W.height y ≠ ⊤)
    (t : ℝ) :
    ((W.sun v).atLab A).dir (interp x y t) =
      interp (((W.sun v).atLab A).dir x) (((W.sun v).atLab A).dir y) t :=
  map_interp_of_dist_eq ((W.sun v).atLab A).dist_dir_le (W.sun_dir_dist_eq hv hx hy) t

lemma sun_dir_coneAdd (hv : 0 < W.wt v) (hx : W.height x ≠ ⊤) (hy : W.height y ≠ ⊤) :
    ((W.sun v).atLab A).dir (coneAdd x y) =
      coneAdd (((W.sun v).atLab A).dir x) (((W.sun v).atLab A).dir y) := by
  rw [coneAdd, SunMap.dir_dilate, W.sun_dir_interp hv hx hy]
  rfl

lemma sun_ratio (hv : 0 < W.wt v) (hx : W.height x ≠ ⊤) (hy : W.height y ≠ ⊤) :
    Tendsto (fun t => dist ((W.sun v).atLab A (dilate t x))
      ((W.sun v).atLab A (dilate t y)) / t) atTop (𝓝 (dist x y)) := by
  rw [← W.sun_dir_dist_eq hv hx hy]
  simpa only [SunMap.dir_ray] using
    ((((W.sun v).atLab A).dir x).tendsto_ratio (((W.sun v).atLab A).dir y) 0 0)

end OAI.NumberTheory.Langlands.EN.World
