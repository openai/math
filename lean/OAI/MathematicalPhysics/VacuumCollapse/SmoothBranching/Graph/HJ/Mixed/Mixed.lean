module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Mixed endpoint maps

Ingredient of the null graph construction (cf. the block graph transform, proof of `lem:horizon-plaque`).

Split phase space into base and fibre `X × Y` (in the application:
ambient angle; height and momentum). We need a convenient form of
the flow map

`F_t : (x₀,y₀) ↦ (x,y)`.

Instead of both start coordinates, prescribe `(x,y₀)`. Where solvable
uniquely this gives the two *mixed* maps

* `mixX(t,x,y₀) = x₀`
* `mixY(t,x,y₀) = y`

allowing a particularly simple implicit formula & estimates for
the graph transform.

This file contains definitions, basic API (including a ball invariance
lemma for fields frozen in `X` outside a ball), and the `Contract`
for the stability theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Mixed

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (v : ℝ × X × Y → X × Y) (q : ℝ × X × Y)

def Frozen : Prop :=
  ∀ r : ℝ × X × Y, 8 ≤ ‖r.2.1‖ → (v r).1 = 0

def Root (x₀ : X) : Prop :=
  (odeC v).Lives 0 (x₀, q.2.2) q.1 ∧ ((odeC v).flow 0 (x₀, q.2.2) q.1).1 = q.2.1

open Classical in
def mixX : X :=
  if h : ∃ x₀, Root v q x₀ then h.choose else q.2.1

def mixY : Y :=
  ((odeC v).flow 0 (mixX v q, q.2.2) q.1).2

structure Valid : Prop where
  lives : (odeC v).Lives 0 (mixX v q, q.2.2) q.1
  flow : (odeC v).flow 0 (mixX v q, q.2.2) q.1 = (q.2.1, mixY v q)
  uniq {x₀} :
    (odeC v).Lives 0 (x₀, q.2.2) q.1 → ((odeC v).flow 0 (x₀, q.2.2) q.1).1 = q.2.1 →
      x₀ = mixX v q

/-- Global hypotheses on the limiting vector field, including
mixed solvability and triangularity. -/
structure Model : Prop where
  complete : ∀ t z, (odeC v).Lives 0 z t
  frozen : Frozen v
  valid : ∀ r, Valid v r
  indep : ∀ t x y, mixX v (t, x, y) = mixX v (t, x, 0)
  smooth : ContDiff ℝ 1 (mixX v)

lemma mixX_zero (x : X) (y : Y) : mixX v (0, x, y) = x := by
  unfold mixX
  split
  · rename_i h
    have e := h.choose_spec.2
    rwa [(odeC v).flow_self] at e
  · rfl

lemma mixY_zero (x : X) (y : Y) : mixY v (0, x, y) = y := by
  simp only [mixY, Evolution.flow_self]

variable {v q}

lemma Valid.root (h : Valid v q) : Root v q (mixX v q) :=
  ⟨h.lives, by rw [h.flow]⟩

lemma Valid.unique (h : Valid v q) {a : X} (ha : Root v q a) : a = mixX v q :=
  h.uniq ha.1 ha.2

lemma valid_of_single (a : X) (ha : Root v q a) (hu : ∀ x, Root v q x → x = a) : Valid v q := by
  have h : ∃ x, Root v q x := ⟨a, ha⟩
  have r : Root v q (mixX v q) := by
    rw [mixX, dite_eq_left h]
    exact h.choose_spec
  exact ⟨r.1, Prod.ext r.2 rfl, fun hl he => (hu _ ⟨hl, he⟩).trans (hu _ r).symm⟩

-- Local constancy outside the ball implies the larger balls are invariant.

private lemma invariant {I : Set ℝ} (hI : Convex ℝ I)
    (f f' : ℝ → X) (hd : ∀ t ∈ I, HasDerivWithinAt f (f' t) I t)
    (hz : ∀ t, 8 ≤ ‖f t‖ → f' t = 0)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) {R : ℝ} (hR : 8 < R) :
    ‖f a‖ < R ↔ ‖f b‖ < R := by
  refine hI.isPreconnected.induction₂ (fun s t => ‖f s‖ < R ↔ ‖f t‖ < R) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ha hb
  intro s hs
  have hc := (hd s hs).continuousWithinAt.norm
  rcases lt_or_ge ‖f s‖ R with h | h
  · exact (hc.eventually (gt_mem_nhds h)).mono fun _ ht => iff_of_true h ht
  obtain ⟨ε, hε, hu⟩ := Metric.mem_nhdsWithin_iff.mp
    (hc.eventually (lt_mem_nhds (hR.trans_le h)))
  let B := Metric.ball s ε ∩ I
  have hB : Convex ℝ B := (convex_ball s ε).inter hI
  have hsB : s ∈ B := ⟨Metric.mem_ball_self hε, hs⟩
  have hder : ∀ u ∈ B, HasDerivWithinAt f (f' u) B u :=
    fun u h => (hd u h.2).mono inter_subset_right
  have bound : ∀ u ∈ B, ‖f' u‖ ≤ 0 := by
    intro u hm
    have h8 : 8 < ‖f u‖ := hu hm
    rw [hz u h8.le, norm_zero]
  have he : ∀ᶠ t in 𝓝[I] s, t ∈ B :=
    Metric.mem_nhdsWithin_iff.mpr ⟨ε, hε, Subset.rfl⟩
  refine he.mono fun t ht => ?_
  have l := hB.norm_image_sub_le_of_norm_hasDerivWithin_le hder bound hsB ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at l
  rw [l]

lemma Frozen.flow_norm_lt (hf : Frozen v) {s t : ℝ} {z : X × Y}
    (hl : (odeC v).Lives s z t) {R : ℝ} (hR : 8 < R) :
    ‖z.1‖ < R ↔ ‖((odeC v).flow s z t).1‖ < R := by
  obtain ⟨γ, hγ, hs, ht⟩ := hl.exists_sol
  rw [← ht, ← hs]
  refine invariant (convex_uIcc s t)
    (fun u => (γ u).1) (fun u => (v (u, γ u)).1) ?_
    (fun u => hf (u, γ u)) left_mem_uIcc right_mem_uIcc hR
  exact fun u hu =>
    (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivWithinAt u (hγ u hu).2

lemma Frozen.norm_lt (hf : Frozen v) (hv : Valid v q) (hx : ‖q.2.1‖ < 10) :
    ‖mixX v q‖ < 10 := by
  apply (hf.flow_norm_lt hv.lives (by norm_num : (8 : ℝ) < 10)).mpr
  rwa [hv.flow]

end

/-- Stability of the mixed endpoint maps near the model field.

For vector fields converging `C^J` on compacts to the model, both
maps tend to the corresponding model maps `C^J` and are eventually
valid (in both cases on arbitrary compacts). Moreover, smoothness of
the fields with slowly growing higher jets carries over to both maps;
this hypothesis need only hold near the trajectory in question.
-/
class Contract : Prop where
  stability {X Y ι : Type}
      [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
      {v : ℝ × X × Y → X × Y}
      {w : ι → ℝ × X × Y → X × Y} {l : Filter ι}
      {J : ℕ∞ω}
      (h : Model v)
      (hJ : 1 ≤ J) (hJ' : J ≤ ∞)
      (hc : ∀ r, TendsCAt J l w v r)
      (hf : ∀ᶠ i in l, Frozen (w i))
      (q : ℝ × X × Y) :
      TendsCAt J l (fun i => mixX (w i)) (mixX v) q ∧
      TendsCAt J l (fun i => mixY (w i)) (mixY v) q ∧
      (∀ᶠ p in l ×ˢ 𝓝 q, Valid (w p.1) p.2) ∧
      ∀ τ : ι → ℝ,
        (∀ s ∈ uIcc 0 q.1,
          SlowCAt l τ w (s, (odeC v).flow 0 (mixX v q, q.2.2) s)) →
        SlowCAt l τ (fun i => mixX (w i)) q ∧
        SlowCAt l τ (fun i => mixY (w i)) q

namespace Model
export Contract (stability)
end Model

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Mixed
