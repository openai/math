module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Stitch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.MendDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedPrepared
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Routing the stabilization energy proof

A `Parcel` reduces a retarded estimate to a nonfocusing parametrix.
Outside node patches the geometry provides such parcels locally.
For the long estimate a single parcel suffices, thanks to support
in a thin cusp region. We modify coefficients for this purpose:
`p` is a replacement for the actual operator which agrees where we
need it. In a parcel, `q` is a comparison operator: different potential,
extends to the torus with mild coefficients.

See Amber for the clipping reduction to finding packets. For how
`Route` and other hypotheses give both target gains in the
stabilization case, see Retarded.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Accelerate

open Wave Wave.Energy Aug ER Set Focus Train

/-- Windowing, with its leakage condition. -/
structure Opening (r t : ℝ) (W : Set (X 4)) (p : LinearEq IdS) : Prop where
  window : Energy.Window (Icc r t) W
  escapes : Escapes (fun x => (p.wp x).metric) 1 W

/-- Ambient wave equation with an ordinary budget `M`. -/
structure Port (q : LinearEq IdS) (M : ℝ) : Prop where
  ambient : Budget q univ M
  spatial : ∀ t, Torus.Per (slice q t)
  reg : COn 6 q univ

/-- Setting for mending. Compare with `Frame` and `CanMend`.
`W` is the window. `M` is to be ordinary and `H` unlimited.
`p` is the wave operator to invert. Here are criteria so
an approximate response can be obtained by solving with `q`,
then correcting the potential error.
The metrics `b`, `g` and settings `d`, `s` are the models giving
the potential error on packets; moreover the effect of `p` on
corrections supported on the packets can be measured using
`s.linF g`. -/
structure Packing (k H M r t : ℝ) (W : Set (X 4)) (p q : LinearEq IdS)
    (b g : TenF) (d s : Frozen) (ps : Finset Packet) : Prop extends Port q M where
  finite : ∃ N, Budget p (closure W) N
  opening : Opening r t W p
  frame : Frame k H r t (closure W) b g d s ps q.wp
  diff : ∀ v h, h ∈ ps → ∀ x ∈ closure W ∩ h.image,
    residual p v x - residual q v x = pot d b v x - pot s g v x
  away : ∀ v : TenF, ∀ x ∈ closure W, (∀ h ∈ ps, x ∉ h.image) →
    ‖residual p v x - residual q v x‖ ≤ k ^ (-(1/100 : ℝ)) * ‖v x‖
  family : ∀ x ∈ closure W, ∀ h ∈ ps, x ∈ h.image → p x = s.eWave g x
  family_cts : ContinuousOn (s.eWave g) (closure W)
  residual_model : ∀ x ∈ closure W, ∀ y : TenF, CAt 2 y x →
    residual (s.eWave g) y x = s.linF g y x

/-- A parcel for retarded estimates with actual operator `a` on support `S`. -/
def Parcel (K : Scale) (a : ℋ (LinearEq IdS))
    (r t : ℋ ℝ) (W S : ℋ (Set (X 4))) : Prop :=
  ∃ (M : ℝ) (H : ℋ ℝ),
    (∀ R : ℝ, Ev (R ≤ H)) ∧ Ev (CanMend K.val H) ∧
    Ev (∃ p q b g d s ps,
      EqOn a p (closure W ∩ S) ∧
      Packing K.val H M r t W p q b g d s ps)

variable {c : Source.Config}

/-- Availability of parcels for the two kinds of estimates,
with basic hypotheses for localization and stitching. -/
structure Route (j : Job c) (K : Scale) (a : ℋ (LinearEq IdS)) : Prop where
  charged : Charged K j.base.toStage a
  periodic : Ev (Cyl.Periodic a j.root.L)
  compact (x : ℋ (X 4)) : Ev (x ∈ j.D.wedge) → ∃ e : WP, e.Good ∧ Cv (a.wp x) e
  patch : ∀ z ∈ j.D.wedge, z ∉ j.nodes →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (r t : ℋ ℝ),
      Ev (z 0 - δ < r ∧ r < t ∧ t < z 0 + δ) →
      ∀ W : ℋ (Set (X 4)), Ev (Opening r t W a) →
        Ev (closure W ⊆ j.D.wedge ∩ Metric.closedBall z δ) →
        Parcel K a r t W univ
  long : ∃ w : ℝ, 0 < w ∧ ∀ r t : ℋ ℝ, Ev (r < t) →
    Parcel K a r t (spaceTime j.base.slice (Icc r t)) (tailSet j.D w t)

/-- The gain conclusions needed in the bridge. -/
structure BothGains (j : Job c) (K : Scale) (a : ℋ (LinearEq IdS)) : Prop where
  short : ∀ r t : ℋ ℝ, Ev (r ≤ t) → Ev (t ≤ r + j.root.L) →
    Gain K j.base.toStage a r t univ
  long : ∃ w : ℝ, 0 < w ∧ ∀ (M : ℝ) (r t : ℋ ℝ), Ev (r ≤ t) →
    Ev (t ≤ r + M * Real.log K.val) →
    Gain K j.base.toStage a r t (tailSet j.D w t)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
