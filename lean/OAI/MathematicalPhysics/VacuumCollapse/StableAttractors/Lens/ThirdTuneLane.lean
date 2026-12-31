module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensAir
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Front
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Stable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# Comparison in a tube

Two short flights. Ordinary bounds to low order are needed only
on a narrow tube around the reference flight. Compare values
(from metric comparison along the reference curve and
ordinary Lipschitz in the tube) and derivatives (metric
comparison in the tube; interpolate on a thinner tube).
For value comparisons see `Lane` (also a more basic `Paired`
lemma for slopes alone). For first-derivative comparisons,
`Corridor`. Key: we can also use the reference metric with
perturbed data as a new reference (`Corridor.sharp`), then have
an extra order of comparison when starting from the same data;
combine with bounds through two derivatives to interpolate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance Est VDom

open Filter Set Gauge Ray Tune
open Ep (K)
open scoped Accelerate

/-! ## Comparing metric jets and vector fields at a pair of poses -/

variable {g f : ℋ Field} {s t u : ℋ ℝ} {x y : ℋ (X 4)} {z w : ℋ Pose}
  {P : Gauge} {R e : ℋ ℝ}

/-- Metric tame to low order here. We have global temporal bounds. -/
structure SoftWind (k : ℕ∞) (g : ℋ Field) (x : ℋ (X 4)) : Prop where
  adm (y : ℋ (X 4)) : ordinary.Adm (g y)
  low : ordinary.Sym k g x 1 1

abbrev Mild := SoftWind 3

theorem SoftWind.time {k : ℕ∞} (h : SoftWind k g x) :
    Ev (∀ᶠ y in nhds x, Temporal (g y)) :=
  (Ev.forall_iff.mpr (fun y => (h.adm y).temporal)).mono fun t => .of_forall t

theorem ClearAir.mild (h : ClearAir g) (x : ℋ (X 4)) : Mild g x :=
  ⟨h.adm, h.low x⟩

theorem Mild.temporal (h : Mild g x) : Ev (TemporalAt 2 g x) :=
  ((h.low.uc 2 (by decide)).and h.time).mono fun e => ⟨e.1, e.2⟩

theorem Mild.size (h : Mild g x) : ordinary.Dom (Ray.size g x) 1 :=
  ((h.adm x).size.add (h.low.D_one 1).val.norm).add ((h.low.D_one 1).D_one 0).val.norm

theorem SoftWind.admissible {k : ℕ∞} (h : SoftWind k g x) : P.Adm (g x) :=
  ⟨(h.adm x).temporal, .of_ordinary (h.adm x).size⟩

theorem Mild.good (h : Mild g (event t z)) (hz : SoundPose z) : Ev (Good g 0 t z) := by
  evt [h.temporal, (show Ev (z.2 ≠ 0) by dominance only [hz.lo])] with a b
  exact good_null.mpr ⟨a, b⟩

theorem SoundPose.pitch (hz : SoundPose z) : Tuneful z :=
  ⟨hz.bd.snd.len, hz.lo.trans (Dom.of_len (x := z.2) .refl).norm⟩

theorem event_gap (d : P.Dom (w-z) e) (t : ℋ ℝ) : P.Dom (event t w - event t z) e :=
  ((Dom.self_pair t).cons d.fst).congr (.all (X.cons_sub ..))

/-- Comparison data at the two poses, ordered actual then reference. -/
structure Paired (P : Gauge) (e : ℋ ℝ) (f g : ℋ Field) (t : ℋ ℝ) (w z : ℋ Pose) : Prop where
  first : Mild f (event t w)
  second : Mild g (event t z)
  here : SoundPose w
  there : SoundPose z
  close : P.Dom (w-z) e
  value : P.Mates e (f (event t w)) (g (event t z))
  deriv : P.Mates e (fderiv ℝ f (event t w)) (fderiv ℝ g (event t z))

namespace Paired

variable (h : Paired P e f g t w z)
include h

theorem pose : P.Mates e w z :=
  ⟨.of_ordinary h.here.bd, .of_ordinary h.there.bd, h.close⟩

theorem good : Ev (Good f 0 t w) := h.first.good h.here

theorem slope : P.Mates e (rhs f 0 t w) (rhs g 0 t z) := by
  refine (h.value.rhsJet h.first.admissible h.second.admissible h.pose.snd
    (.of_ordinary h.here.lo) (.of_ordinary h.there.lo) h.deriv).congr ?_ ?_
  · evt [h.good] with a
    rw [a.rhs_eq]; simp
  · evt [h.second.good h.there] with a
    rw [a.rhs_eq]; simp

theorem cov : P.Mates e (pCov f t w) (pCov g t z) :=
  h.value.cov h.first.admissible h.second.admissible h.pose.snd
    (.of_ordinary h.here.lo) (.of_ordinary h.there.lo)

end Paired

theorem Paired.seed (h : Paired K.g e f g t w z) :
    K.g.Mates e (frontSeed f t w) (frontSeed g t z) := by
  have gam := mates_christ (h.value.inv_adm h.first.admissible h.second.admissible) h.deriv
  unfold frontSeed
  est [h.cov, gam]

theorem pair (hz : SoundPose z) (hw : SoundPose w)
    (hg : Mild g (event t z))
    (hf : ∀ x : ℋ (X 4), P.Dom (x - event t z) e → Mild f x)
    (gap : P.Sym 1 (f-g) (event t z) (fun _ => 1) e)
    (d : P.Dom (w-z) e) :
    Paired P e f g t w z := by
  have d' := event_gap d t
  have lo := (hf (event t z) (.self_pair _)).low
  refine ⟨hf _ d', hg, hw, hz, d, ?_, ?_⟩
  · exact (mates_one d' fun _ hd => .of_ordinary (hf _ hd).low).trans
      ⟨.of_ordinary lo.val, .of_ordinary hg.low.val, gap.val⟩
  · refine (mates_one d' (fun _ hd => .of_ordinary ((hf _ hd).low.D_one 1))).trans
      ⟨.of_ordinary (lo.D_one 1).val, .of_ordinary (hg.low.D_one 1).val,
        (gap.D_one 0).val.congr ?_⟩
    evt [lo.uc.diff (by decide), hg.low.uc.diff (by decide)] with a b
    exact (a.hasFDerivAt.sub b.hasFDerivAt).fderiv

/-! ## Stability on a short flight -/

/-- Reference flight with low costs along it. -/
structure SegmentData (g : ℋ Field) (s t : ℋ ℝ) (z : ℋ Pose) : Prop where
  safe : Safe g s t z
  sound : SoundPose z
  mild (u : ℋ ℝ) : Ev (u ∈ uIcc s t) → Mild g (Shot.pt g s (u, z))

namespace SegmentData

variable (h : SegmentData g s t z)
include h

theorem along (hu : Ev (u ∈ uIcc s t)) : SoundPose (flow g 0 s u z) :=
  ⟨by vdom [h.sound.bd, (h.safe.mono hu).move, (h.safe.mono hu).time],
    (h.safe.mono hu).tune.hi⟩

/-- Twice differentiable dependence on initial data. -/
theorem smooth : K.g.Sym 2 (flow g 0 s t) z (fun _ => 1) 1 := by
  have h2 := (h.safe.low (k := 2) (by decide) fun _ hu => (h.mild _ hu).low).pose
  have b := h.along (u := t) (.all right_mem_uIcc)
  exact .of_ordinary ((h2.mono (by dominance only)).sym b.bd).curryR.curryR

end SegmentData

lemma runs (h : Ev (Ode.Flows (rhs g 0) s t z))
    (good : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → Ev (Good g 0 u (flow g 0 s u z))) :
    Ev (Flows g 0 s t z) := by
  have all : Ev (∀ u ∈ uIcc s t, Good g 0 u (flow g 0 s u z)) :=
    Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr (good u)
  evt [h, all]
  exact ⟨_, ⟨all, fun u hu => (h.sol u hu).2⟩, flow_self⟩

/-- Error e, tube of strictly larger radius R around the reference. -/
structure Lane (g : ℋ Field) (s t : ℋ ℝ) (z : ℋ Pose) (f : ℋ Field) (R e : ℋ ℝ) : Prop where
  reference : SegmentData g s t z
  air (u : ℋ ℝ) : Ev (u ∈ uIcc s t) → ∀ x : ℋ (X 4), K.g.Dom (x - Shot.pt g s (u, z)) R → Mild f x
  gap (u : ℋ ℝ) : Ev (u ∈ uIcc s t) →
    K.g.Sym 1 (f-g) (Shot.pt g s (u, z)) (fun _ => 1) e
  tiny : ¬ K.Lo 0 R
  margin : ¬ K.g.Dom R e

namespace Lane

variable (h : Lane g s t z f R e)
include h

theorem slack : K.g.Dom e R := by dominance only [h.margin]

theorem paired (hu : Ev (u ∈ uIcc s t)) (d : K.g.Dom (w - flow g 0 s u z) e) :
    Paired K.g e f g u w (flow g 0 s u z) :=
  pair (h.reference.along hu)
    ((h.reference.along hu).close (by vdom [d, h.tiny, h.slack]))
    (h.reference.mild u hu) (fun _ hd => h.air u hu _ (hd.trans h.slack)) (h.gap u hu) d

private theorem lip (hu : Ev (u ∈ uIcc s t)) (d : Ev (‖w - flow g 0 s u z‖ ≤ |R|)) :
    Paired ordinary ‖w - flow g 0 s u z‖ f f u w (flow g 0 s u z) := by
  have hs := h.reference.along hu
  refine pair hs (hs.close (by vdom [d, h.tiny])) (h.air u hu _ (.self_pair _))
    (fun x hd => h.air u hu x ?_) ?_ (by dominance only)
  · exact (Dom.of_ordinary hd).trans (by dominance only [d])
  · simp only [sub_self]
    exact .zero

private theorem stable (hw : K.g.Dom (w-z) e) :
    Ev (Ode.Flows (rhs f 0) s t w) ∧
      ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → K.g.Dom (flow f 0 s u w - flow g 0 s u z) e := by
  have m := Ode.Mass.one h.reference.safe.time
  have hf := h.reference.safe.flows
  refine Ode.stable_gronwall (g := fun u => rhs g 0 u (flow g 0 s u z))
    (z := fun u => flow g 0 s u z) ?_ ?_ m.1 ?_ (m.gauge _) h.margin ?_ ?_ ?_
  · exact hf.mono fun a => a.sol.deriv
  · exact hf.mono fun a => a.ode.sol.continuousOn_velocity.intervalIntegrable
  · simp only [abs_one]
    exact m.exp
  · simpa only [flow_self] using hw
  · intro u hu
    simp only [one_mul]
    exact (h.paired hu (.self_pair _)).slope.diff
  · intro u hu y dy
    have p := h.lip hu dy
    simp only [one_mul]
    exact ⟨p.good.mono fun a => a.regular, p.slope.diff⟩

theorem match_at (hw : K.g.Dom (w-z) e) (hu : Ev (u ∈ uIcc s t)) :
    Paired K.g e f g u (flow f 0 s u w) (flow g 0 s u z) :=
  h.paired hu ((h.stable hw).2 _ hu)

theorem launch (hw : K.g.Dom (w-z) e) : Paired K.g e f g s w z := by
  simpa only [flow_self] using h.match_at hw (.all left_mem_uIcc)

theorem finish (hw : K.g.Dom (w-z) e) : Paired K.g e f g t (flow f 0 s t w) (flow g 0 s t z) :=
  h.match_at hw (.all right_mem_uIcc)

theorem data (hw : K.g.Dom (w-z) e) : SegmentData f s t w := by
  have sound := (h.launch hw).here
  have mild (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s t)) := (h.match_at hw hu).first
  refine ⟨⟨?_, h.reference.safe.time, sound.pitch, fun _ hu => (mild _ hu).size⟩, sound, mild⟩
  exact runs (h.stable hw).1 fun _ hu => (h.match_at hw hu).good

end Lane

/-! ## Interpolating the phase derivative -/

/-- Stronger than Lane: both metrics tame in the tube, metric error e² there. -/
structure Corridor (g : ℋ Field) (s t : ℋ ℝ) (z : ℋ Pose) (f : ℋ Field) (R e : ℋ ℝ) : Prop where
  reference : SegmentData g s t z
  tube (u : ℋ ℝ) : Ev (u ∈ uIcc s t) → ∀ x : ℋ (X 4), K.g.Dom (x - Shot.pt g s (u, z)) R →
    Mild g x ∧ Mild f x ∧ K.g.Sym 1 (f-g) x (fun _ => 1) (e*e)
  tiny : ¬ K.Lo 0 R
  margin : ¬ K.g.Dom R e
  ne : Ev (e ≠ 0)

namespace Corridor

variable (h : Corridor g s t z f R e)
include h

theorem small : ¬ K.Lo 0 e := by dominance only [h.margin, h.tiny]
theorem shrink : K.g.Dom (e*e) e := by dominance only [h.small]

private theorem same : Lane g s t z g R e := by
  refine ⟨h.reference, fun _ hu _ dx => (h.tube _ hu _ dx).1, fun _ _ => ?_, h.tiny, h.margin⟩
  simp only [sub_self]
  exact .zero

theorem lane : Lane g s t z f R e := by
  refine ⟨h.reference, fun _ hu _ dx => (h.tube _ hu _ dx).2.1, ?_, h.tiny, h.margin⟩
  intro u hu
  exact (h.tube _ hu _ (.self_pair _)).2.2.mono h.shrink

theorem sharp (hw : K.g.Dom (w-z) e) : Lane g s t w f R (e*e) := by
  have path (u : ℋ ℝ) (hu : Ev (u ∈ uIcc s t)) :
      K.g.Dom (Shot.pt g s (u, w) - Shot.pt g s (u, z)) R :=
    (event_gap (h.same.match_at hw hu).close u).trans h.same.slack
  exact
    { reference := h.same.data hw
      air := fun u hu _ dx => (h.tube u hu _ (dx.via (path u hu))).2.1
      gap := fun u hu => (h.tube u hu _ (path u hu)).2.2
      tiny := h.tiny
      margin := fun d => h.margin (d.trans h.shrink) }

theorem deriv (hw : K.g.Dom (w-z) e) :
    K.g.Mates e (fderiv ℝ (flow f 0 s t) w) (fderiv ℝ (flow g 0 s t) z) := by
  refine (mates_one hw (fun _ d => (h.lane.data d).smooth.D_one 1)).trans ?_
  exact mates_D2 h.ne (fun _ d => (h.lane.data d).smooth)
    (fun _ d => (h.same.data d).smooth) fun _ d => ((h.sharp d).finish (.self_pair _)).close

theorem front {c : ℋ Pose} (hc : K.g.Dom (c-z) e) (hw : K.g.Dom (w-z) e) :
    K.g.Mates e (frontD f s w t (frontSeed f s c)) (frontD g s z t (frontSeed g s z)) := by
  unfold frontD
  est [(h.lane.launch hc).seed, h.deriv hw]

end Corridor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
