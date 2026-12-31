module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualFlux
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualMachine
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Reciprocity at aligned slabs

The local Green identity and delayed actuation identity give
reciprocity for a machine and its transpose. Here we only assume
basic classical regularity and layout. In particular the equations
use `raw`; for the `op` form of a Cauchy problem one can use
`Machine.Ready.op_eq`. No bounds at negative Sobolev orders
are required.

Pairings in these statements use a *common* clock, i.e. the field
for the dual machine (which runs with clock reversed) is first
viewed in the primal clock.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Branching.WJ Stabilization MeasureTheory SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching

class ReciprocityAPI : Prop where
  pairing {I : Type} [Fintype I] [DecidableEq I]
      {m : Machine I} {P a b : ℝ} {u v : Ground (I → ℝ)}
      (lay : m.Shiny P 2)
      (h : a < b) (ha : m.Aligned a) (hb : m.Aligned b)
      (hu : u.Class 2 (Icc a b)) (up : u.Per (Icc a b))
      (hv : v.Class 2 (Icc a b)) (vp : v.Per (Icc a b)) :
      brickPair a b (m.raw u) v = brickPair a b u (m.formal v) +
        (LC.flux m.lc b (u.pair b) (v.pair b) - LC.flux m.lc a (u.pair a) (v.pair a))

  dual {I : Type} [Fintype I] [DecidableEq I]
      {m : Machine I} {P a b : ℝ} {v : Ground (I → ℝ)}
      (lay : m.Shiny P 2)
      (h : a < b) (ha : m.Aligned a) (hb : m.Aligned b)
      (hv : v.Class 2 (Icc a b)) :
      EqOn (m.dual.raw v.rev).rev (m.formal v) (Icc a b)

  cont_raw {I : Type} [Fintype I]
      {m : Machine I} {P a b : ℝ} {v : Ground (I → ℝ)}
      (lay : m.Shiny P 2)
      (hv : v.Class 2 (Icc a b)) :
      (m.raw v).Class 0 (Icc a b)
  cont_formal {I : Type} [Fintype I] [DecidableEq I]
      {m : Machine I} {P a b : ℝ} {v : Ground (I → ℝ)}
      (lay : m.Shiny P 2)
      (hv : v.Class 2 (Icc a b)) :
      (m.formal v).Class 0 (Icc a b)

variable {I : Type} [Fintype I] {c d : Shop}
  {u v : Ground (I → ℝ)} {t : ℝ}

lemma vanishes {t'} (cdn : c.BackToBack d) (hv : v.Class 2 {t}) (safe : d.Safe t' (v t))
    {x : V 3} (hx : x ∉ c.out) : v t x = 0 := by
  have h : Continuous (v t) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have ht : ContinuousAt (tx t) x :=
      ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    simpa only [Function.comp_def, uncurry_tx] using (hv t rfl x).continuousAt.comp ht
  exact EqOn.closure (s := d.inner t') safe h continuous_const
    (by rw [(cdn t').2]; exact hx)

lemma brickPair_congr_shop {a b} {u' : Ground (I → ℝ)}
    (cdn : c.BackToBack d) (hv : v.Class 2 (Icc a b))
    (safe : ∀ t ∈ Icc a b, ∃ t', d.Safe t' (v t))
    (h : ∀ t ∈ Icc a b, EqOn (u t) (u' t) c.out) :
    brickPair a b u v = brickPair a b u' v := by
  refine brickPair_congr fun x hx => ?_
  simp only [Ground.uncurry]
  by_cases hc : sp x ∈ c.out
  · rw [h _ hx.1 hc]
  obtain ⟨_,hs⟩ := safe _ hx.1
  rw [vanishes cdn (hv.mono (singleton_subset_iff.mpr hx.1)) hs hc]
  simp

variable [ReciprocityAPI] [DecidableEq I] {m : Machine I} {P a b : ℝ}
  {f g : Ground (I → ℝ)}
/-- Exchange for equations on complementary chambers. -/
lemma reciprocity (cdn : c.BackToBack d)
    (lay : m.Shiny P 2) (h : a < b) (ha : m.Aligned a) (hb : m.Aligned b)
    (hu : u.Class 2 (Icc a b)) (up : u.Per (Icc a b))
    (hv : v.Class 2 (Icc a b)) (vp : v.Per (Icc a b))
    (us : ∀ t ∈ Icc a b, ∃ t', c.Safe t' (u t))
    (vs : ∀ t ∈ Icc a b, ∃ t', d.Safe t' (v t))
    (ue : ∀ t ∈ Icc a b, EqOn (m.raw u t) (f t) c.out)
    (ve : ∀ t ∈ Icc a b, EqOn (m.formal v t) (g t) d.out) :
    brickPair a b f v = brickPair a b u g +
      (LC.flux m.lc b (u.pair b) (v.pair b) - LC.flux m.lc a (u.pair a) (v.pair a)) := by
  have q := ReciprocityAPI.pairing lay h ha hb hu up hv vp
  rw [brickPair_congr_shop cdn hv vs ue, brickPair_comm _ _ u,
    brickPair_congr_shop cdn.symm hu us ve, brickPair_comm _ _ g] at q
  exact q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
