module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesCylAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Local gravity errors — Mg2, Mh2

Contract for:

* gravity Hessian estimates used by Nash (here secant and remainder);
* patch pair estimates in the adjoint;
* sharper linearization gain for the weak regime.

No periodicity needed in this file. Background pair `Backdrop g G θ`
consists of the colder (macroscopic) field g defining norms, and the
unperturbed field G with shell errors of strength θ.
Trials are based at G. All `Fine`, i.e., Cd membership through every
standard order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open MeasureTheory Set Micro Cyl Gauge Ultra Zoom
open scoped ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

open Render

structure Backdrop [Zoom] [Depth] (g G : Hy Tensor) (θ : Hy ℝ) : Prop where
  ref : GoodMetric (met g)
  fine : Fine G
  shield : Shield (met g) (G - g) θ
  small : θ ≲[subp] b ^ (0.39 : ℝ)

/-- Localized pairing against a difference of linearizations. -/
def interaction (G₁ G₂ : Tensor) (j : ℤ) (η : V 4 → ℝ) (z u : Tensor) : ℝ :=
  ∫ x, η x * (z x ⬝ᵥ
    (gravLin (recenter j G₁) u x - gravLin (recenter j G₂) u x))

/-- Bounds on an atom interaction and sharper bounds when separated.
`k l` are the two frequencies in either order. Prices evaluated at
`max k l`. -/
structure PairCost (B : Budget) (k l interaction P Q : Hy ℝ) : Prop where
  any : interaction ≲[B] P
  sep : Ev ((2^40) * min k l ≤ max k l) → interaction ≲[B] Q

section

variable [Zoom] [Depth]

structure ShellKit (g G : Hy Tensor) (θ : Hy ℝ) : Prop where
  pair {η} (hη : TestMask η) (n : ℕ) (j : Hy ℤ)
      {z u : Hy Tensor} {k l t s : Hy ℝ}
      (hz : Ev (Atom (torInv (met g) j) 1000 k t z))
      (hu : Ev (Atom (torInv (met g) j) 1000 l s u)) :
    PairCost poly k l (interaction G g j η z u)
        (θ * tau r (max k l)) (θ / tau r (max k l) ^ n) ∧
    (1 ≺[poly] k → 1 ≺[poly] l →
      PairCost subp k l (interaction G g j η z u)
        (θ * tau r (max k l)) (θ / tau r (max k l) ^ n))
  change (n : ℕ) {u : Hy Tensor} (fu : Fine u) {A : Hy ℝ}
      (h : u ≲g[poly, X (met g) (tw r (n+2))] A) :
    gravLin G u - gravLin g u ≲g[poly, Y (met g) (tw r n)] θ * A

structure TrialKit (g G : Hy Tensor) (N : Hy ℝ) (J m : ℕ) : Prop where
  secant {u v : Hy Tensor} (fu : Fine u) (fv : Fine v)
      (hu : u ≲g[poly, X (met g) (wt r N J m 0)] r ^ (1.79 : ℝ))
      (hv : v ≲g[poly, X (met g) (wt r N J m 0)] r ^ (1.79 : ℝ))
      {A : Hy ℝ} (hd : u - v ≲g[poly, X (met g) (wt r N J m 0)] A)
      {w : Hy Tensor} (fw : Fine w)
      {D : Hy ℝ} (hw : w ≲g[poly, X (met g) (wt r N J m 0)] D) :
    gravLin (G+u) w - gravLin (G+v) w ≲g[poly, Y (met g) (wt r N J m (-10))]
      r ^ (-1.5 : ℝ) * A * D
  remainder {u v : Hy Tensor} (fu : Fine u) (fv : Fine v)
      (hu : u ≲g[poly, X (met g) (wt r N J m 0)] r ^ (1.79 : ℝ))
      (hv : v ≲g[poly, X (met g) (wt r N J m 0)] r ^ (1.79 : ℝ))
      {A : Hy ℝ} (hd : u - v ≲g[poly, X (met g) (wt r N J m 0)] A) :
    grav (G+u) - grav (G+v) - gravLin (G+v) (u-v)
      ≲g[poly, Y (met g) (wt r N J m (-10))] r ^ (-1.5 : ℝ) * A^2
  pair {v : Hy Tensor} (fv : Fine v)
      (hv : v ≲g[poly, X (met g) (wt r N J m 200)] r ^ (1.79 : ℝ))
      {η} (hη : TestMask η) (j : Hy ℤ)
      {z u : Hy Tensor} {k l t s : Hy ℝ}
      (hz : Ev (Atom (torInv (met g) j) 1000 k t z))
      (hu : Ev (Atom (torInv (met g) j) 1000 l s u)) :
    PairCost subp k l (interaction (G+v) G j η z u)
      (r ^ (0.25 : ℝ) * tau r (max k l)^5)
      (r ^ (0.25 : ℝ) / wt r N J m 100 (max k l))

end

class GravityAPI : Prop where
  shell [Zoom] [Depth] [Early] [Slow] [Deep] {g G : Hy Tensor} {θ : Hy ℝ}
    (h : Backdrop g G θ) : ShellKit g G θ
  trial [Zoom] [Depth] [Early] [Slow] [Deep] {g G : Hy Tensor} {θ : Hy ℝ}
    (h : Backdrop g G θ) {N : Hy ℝ} (hN : Ev (1 ≤ N)) {J : ℕ} (hJ : 30 ≤ J) (m : ℕ) :
    TrialKit g G N J m

namespace Backdrop

export GravityAPI (shell trial)

end Backdrop

/-! ## Retaining slicability -/

open Topology EAlg

lemma near_std_sliced [Zoom] {g : Hy Tensor} (h : GoodMetric (met g)) {x : Hy (V 4)}
    (hx : Ev (x ≠ 0)) : ∃ a : Hy (Ten ℝ),
      Std 2 a ∧ Ev (Sliced (mat a)) ∧ dist (g x) a ≺[Zoom.mac] 1 := by
  obtain ⟨K, hk, h⟩ := h.range
  obtain ⟨A, ha, hK, hn⟩ := nearAt_of_isCompact hk h.left
    (x := met g x) (filter_all _ => (¡h).2.2 _ ¡hx)
  have hs : Ev (Sliced A) := filter_all _ => (¡h).2.1 _ ¡hK
  have hat := ha.map ten
  refine ⟨_, hat, ?_, (nearAt_nhds_iff hat).mp ?_⟩
  · filter_upwards [hs] with _ hs
    rwa [mat_ten_of_isSymm hs.1.1]
  · simpa only [met, ten_mat] using hn.map (.const ⇑ten)
      (l' := 𝓝 (ten A)) (.of_forall fun h => ten.continuous.continuousAt h)

lemma GoodMetric.base_mac [Zoom] {g : Hy Tensor} (h : GoodMetric (met g)) : Mac g := by
  have e (g : Tensor) : ten ∘ met g = g := funext fun _ => ten_mat _
  simpa only [e] using h.mac.clm ten

lemma good_of_close [Zoom] {g g' : Hy Tensor} (h : GoodMetric (met g))
    (hc : ∀ x : Hy (V 4), Ev (x ≠ 0) → dist (g' x) (g x) ≺[Zoom.mac] 1) :
    Ev (Good g') := by
  unfold Good
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨a, ha, hs, hn⟩ := near_std_sliced h hx
  have d : NearAt 2 (𝓝 a) (g' x) := by
    rw [nearAt_nhds_iff ha]
    ugrow [hc x hx, hn, show Ev (dist (g' x) a ≤ _) from
      .of_forall (dist_triangle _ (g x) _), show Ev (0 ≤ dist (g' x) a) from
      .of_forall dist_nonneg]
  refine d.ev (.const fun h => Sliced (mat h)) ?_
  filter_upwards [hs] with _ hs
  filter_upwards [mat.continuous.continuousAt.eventually hs.eventually_symm]
    with x h using h (isSymm_mat x)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Hy (V 4 → E)}

lemma sup_via_spotBand {B : Budget} {P : Hy ℝ}
    (h : ∀ (j : Hy ℤ) (x : Hy (V 4)), Ev (x ∈ spotBand) → ‖recenter j u x‖ ≲[B] P)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) : ‖u x‖ ≲[B] P := by
  obtain ⟨j, hj⟩ := ev_exists.mp (hx.mono fun hx => exists_spotSeed_one hx)
  have hh : Ev (dy (-j) x ∈ spotBand) :=
    hj.mono fun hj => support_spotSeed (hj.trans_ne one_ne_zero)
  simpa only [recenter_apply, ← dy_add, add_neg_cancel, dy_zero] using h j _ hh

variable [Zoom] [Depth] [Early] [Slow]

lemma Shield.sup {g : Hy Coeff} {θ : Hy ℝ} (h : Shield g u θ) {x : Hy (V 4)}
    (hx : Ev (x ≠ 0)) : ‖u x‖ ≲[subp] θ := by
  refine sup_via_spotBand (fun j y hy => ?_) hx
  simpa only [jnorm_zero, pow_zero, div_one] using
    h.bound isCompact_spotBand spot_subset j hy 0

lemma x_sup [CylAPI] [FiniteDimensional ℝ E] {g : Hy Coeff} (hg : GoodMetric g)
    {B : Budget} (hb : subp ≤ B)
    {A : Hy ℝ} (h : u ≲g[B, X g (tw r 2)] A) (x : Hy (V 4)) :
    ‖u x‖ ≲[B] A/r := by
  by_cases hx : Ev (x ≠ 0)
  · refine sup_via_spotBand (fun j y hy => ?_) hx
    have b := (spaces hb).x_boost hg 0 h.xCd (by simpa using h) j
    have hyr := hy.mono fun hy => interior_subset (spot_subset hy)
    simpa only [zoomJet, jnorm_zero, smul_zero, add_zero] using b.sup hyr
  · have hz : Ev (x = 0) := not_not.mp (mt ev_not.mpr hx)
    have he : Ev (‖u x‖ = 0) := by
      filter_upwards [hz, h.xCd] with _ hz hc
      rw [hz, hc.at_zero, norm_zero]
    ugrow [he]

end

namespace Backdrop

variable [Zoom] [Depth] {g G : Hy Tensor} {θ : Hy ℝ} (h : Backdrop g G θ)

include h

lemma mono {θ' : Hy ℝ} (le : θ ≲[subp] θ') (sm : θ' ≲[subp] b ^ (0.39 : ℝ)) :
    Backdrop g G θ' :=
  ⟨h.ref, h.fine, h.shield.mono le, sm⟩

variable [Early] [Slow]

lemma close (x : Hy (V 4)) (hx : Ev (x ≠ 0)) : dist (G x) (g x) ≺[Zoom.mac] 1 := by
  simp only [dist_eq_norm]
  have hd := h.shield.sup hx
  simp only [Pi.sub_apply] at hd
  tempoB [hd, h.small]

lemma good : Ev (Good G) := good_of_close h.ref h.close

variable [Deep] [CylAPI] {u : Hy Tensor}
    (hu : u ≲g[poly, X (met g) (tw r 2)] r ^ (1.79 : ℝ))
include hu

lemma close_add (x : Hy (V 4)) (hx : Ev (x ≠ 0)) :
    dist ((G+u) x) (g x) ≺[Zoom.mac] 1 := by
  have d : Ev (dist ((G+u) x) (g x) ≤ ‖u x‖ + dist (G x) (g x)) := by
    refine .of_forall ?_
    intro
    simpa only [dist_eq_norm, Pi.add_apply, add_sub_cancel_left] using
      dist_triangle ((G+u) x) (G x) (g x)
  tempo [h.close x hx, d, x_sup h.ref subp_poly hu x,
    show Ev (0 ≤ dist ((G+u) x) (g x)) from .of_forall dist_nonneg]

lemma good_add : Ev (Good (G+u)) := good_of_close h.ref (h.close_add hu)

end Backdrop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces
