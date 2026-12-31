module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.Defs

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope

set_option autoImplicit false

open Set Filter Topology

/-!
## Affine normalization of the slope flow

If `z` is the slope data at (cylinder) time `s`, then `t ↦ aff g s z t` is an affine
parameter on that geodesic and `theta` is its derivative. See the coordinate geodesic
API also.
-/

lemma theta_pos (g : V 4 → Mat 4 4) (s : ℝ) (z : Z) (t : ℝ) : 0 < theta g s z t :=
  Real.exp_pos _

lemma theta_refl (g : V 4 → Mat 4 4) (s : ℝ) (z : Z) : theta g s z s = 1 := by
  simp [theta]

lemma aff_refl (g : V 4 → Mat 4 4) (s : ℝ) (z : Z) : aff g s z s = 0 := by
  simp [aff]

class AffAPI : Prop where
  theta_deriv {g : V 4 → Mat 4 4} {s t : ℝ} {z : Z} (h : Lives g s z t) :
    HasDerivAt (theta g s z) (theta g s z t * q g t (flow g s z t)) t
  aff_deriv {g : V 4 → Mat 4 4} {s t : ℝ} {z : Z} (h : Lives g s z t) :
    HasDerivAt (aff g s z) (theta g s z t) t
  theta_comp {g : V 4 → Mat 4 4} {s t u : ℝ} {z : Z} (ht : Lives g s z t) (hu : Lives g s z u) :
    theta g s z u = theta g s z t * theta g t (flow g s z t) u
  aff_comp {g : V 4 → Mat 4 4} {s t u : ℝ} {z : Z} (ht : Lives g s z t) (hu : Lives g s z u) :
    aff g s z u = aff g s z t + theta g s z t * aff g t (flow g s z t) u
  b_flow {g : V 4 → Mat 4 4} {s t : ℝ} {z : Z} (h : Lives g s z t) :
    b g t (flow g s z t) = b g s z * theta g s z t ^ 2
  aff_pos {g : V 4 → Mat 4 4} {s t : ℝ} {z : Z} (h : Lives g s z t) (hst : s < t) :
    0 < aff g s z t
  theta_window {g : V 4 → Mat 4 4} {a L s t : ℝ} {z : Z} (hL : L ≠ 0) :
    theta (Coord.window g a L) s z t = theta g (a + s) z (a + t)
  aff_window {g : V 4 → Mat 4 4} {a L s t : ℝ} {z : Z} (hL : L ≠ 0) :
    aff (Coord.window g a L) s z t = aff g (a + s) z (a + t)
  tendsCAt_theta {ι : Type} {l : Filter ι} {f : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}
      {s t : ℝ} {z : Z} (h : Lives g s z t) (ha : Along 2 l f g s z t) :
    TendsCAt 1 l (fun i x => theta (f i) x.1 x.2.1 x.2.2)
      (fun x => theta g x.1 x.2.1 x.2.2) (s, z, t)
  tendsCAt_aff {ι : Type} {l : Filter ι} {f : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}
      {s t : ℝ} {z : Z} (h : Lives g s z t) (ha : Along 2 l f g s z t) :
    TendsCAt 1 l (fun i x => aff (f i) x.1 x.2.1 x.2.2)
      (fun x => aff g x.1 x.2.1 x.2.2) (s, z, t)

export AffAPI (theta_deriv aff_deriv theta_comp aff_comp b_flow aff_pos
  theta_window aff_window tendsCAt_theta tendsCAt_aff)

namespace Lives
export AffAPI (theta_deriv aff_deriv theta_comp aff_comp b_flow aff_pos
  tendsCAt_theta tendsCAt_aff)

variable [AffAPI] {ι : Type} {l : Filter ι} {f : ι → V 4 → Mat 4 4} {g : V 4 → Mat 4 4}
    {s t : ℝ} {z : Z} {si ti : ι → ℝ} {zi : ι → Z}

lemma tendsto_theta (h : Lives g s z t) (ha : Along 2 l f g s z t)
    (hs : Tendsto si l (𝓝 s)) (hz : Tendsto zi l (𝓝 z)) (ht : Tendsto ti l (𝓝 t)) :
    Tendsto (fun i => theta (f i) (si i) (zi i) (ti i)) l (𝓝 (theta g s z t)) := by
  have hlim := (h.tendsCAt_theta ha).tendsto_apply (hs.prodMk_nhds (hz.prodMk_nhds ht))
  exact hlim

lemma tendsto_aff (h : Lives g s z t) (ha : Along 2 l f g s z t)
    (hs : Tendsto si l (𝓝 s)) (hz : Tendsto zi l (𝓝 z)) (ht : Tendsto ti l (𝓝 t)) :
    Tendsto (fun i => aff (f i) (si i) (zi i) (ti i)) l (𝓝 (aff g s z t)) := by
  have hlim := (h.tendsCAt_aff ha).tendsto_apply (hs.prodMk_nhds (hz.prodMk_nhds ht))
  exact hlim

end Lives

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope
