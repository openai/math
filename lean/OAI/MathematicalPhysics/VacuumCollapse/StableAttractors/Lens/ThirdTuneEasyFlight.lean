module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensShot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Simple -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODERhythm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Safe rays

A `Safe` ray sees ordinary low geometry, starts with order one
Euclidean frequency (`Tuneful`) and travels for bounded time.
This gives tunefulness throughout, and regularity:

`Safe.pose_of_rhs`: Suppose in addition that along this ray
the velocity field (on phase space) has higher derivatives at
cost c in all variables — starting with one derivative for free.
Then the flow map obeys the same estimates, in start and end
times and starting phase point.

The gauge for higher derivatives may be weaker (typically allowing
subpower losses). See `Flight` for starting instead with higher
derivatives of the metric, and estimating parallel transport too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance

open Set Ray Gauge
open scoped Accelerate

/-- Frequency bounded above and below (ordinary bounds). -/
structure Tuneful (z : ℋ Pose) : Prop where
  bd : ordinary.Dom (freq z) 1
  lo : ordinary.Dom (1 : ℋ ℝ) (freq z)

/-- Short, safe shot: metric regular along the ray with bounded
size (including nondegeneracy and estimates through two derivatives),
order one starting frequency. -/
structure Safe (g : ℋ Field) (s t : ℋ ℝ) (z : ℋ Pose) : Prop where
  flows : Ev (Flows g 0 s t z)
  time : ordinary.Dom (t - s) 1
  pitch : Tuneful z
  along (u : ℋ ℝ) : Ev (u ∈ uIcc s t) →
    ordinary.Dom (size g (Shot.pt g s (u, z))) 1

variable {g : ℋ Field} {s t : ℋ ℝ} {z : ℋ Pose}

namespace Tuneful

variable (h : Tuneful z)
include h

theorem snd : ordinary.Dom z.2 1 := /-impl-/
  .of_len h.bd

theorem hi : ordinary.Dom (1 : ℋ ℝ) ‖z.2‖ := /-impl-/
  h.lo.trans (.len (by dominance only))

theorem ne : Ev (z.2 ≠ 0) := /-impl-/ by dominance only [h.hi]

theorem near {w : ℋ Pose} (hw : Cv (w.2 - z.2) 0) : Tuneful w := /-impl-/ by
  have hn := cv_zero_iff.mp hw
  refine ⟨.len ?_, Dom.trans ?_ (Dom.of_len (x := w.2) .refl).norm⟩
  · dominance only [hn, h.snd]
  · dominance only [hn, h.hi]

/-- Get a safe shot from global regularity. -/
theorem safe (hg : ∀ x : ℋ (X 4), Ev (TemporalAt 2 g x) ∧ ordinary.Dom (size g x) 1)
    (ht : ordinary.Dom (t - s) 1) : Safe g s t z := /-impl-/ by
  refine ⟨?_, ht, h, fun u _ => (hg _).2⟩
  obtain ⟨C, -, hc⟩ := Dom.uniform_ordinary_one (p := fun _ => True) (x := size g)
    (fun _ _ => (hg _).2)
  have hm : Ev (∀ x, TemporalAt 2 g x) := Ev.forall_iff.mpr (fun _ => (hg _).1)
  evt [hm, hc, h.ne] with hm hc hn
  exact Regular.flows (C := C)
    (fun x => ⟨hm x, (le_abs_self _).trans (hc x trivial)⟩) _ _ hn

end Tuneful

-- begin internal
/- The pose Jacobi equation has ordinary bounded propagators if
the linearized ray field has an ordinary-bounded mass majorant. The weighted
version is used in Tune.Strip for longer flights in moving coordinates. -/

private structure Variation (g : ℋ Field) (s t : ℋ ℝ) (z : ℋ Pose) : Prop where
  bound : ordinary.Dom (fderiv ℝ (flow g 0 s t) z) 1
  prop (G : Gauge) : Ode.PropSmall G (Ode.jacPath (rhs g 0) s z) s t

private theorem vary {w : ℋ (ℝ → ℝ)} (hw : Ode.Mass ordinary w s t) (f : Ev (Flows g 0 s t z))
    (h : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → ordinary.Dom (Ode.jacPath (rhs g 0) s z u) (w u)) :
    Variation g s t z := by
  obtain ⟨c, e⟩ := Ode.jacPath_variation (f.mono fun h => h.ode) fun r hr => by
    evt [f, hr]
    exact joint_of_contDiffAt (f.mono hr).good.reg_rhs
  refine ⟨?_, fun _ => hw.propSmall c h⟩
  exact (hw.propSmall c h t (.all right_mem_uIcc) s (.all left_mem_uIcc)).congr
    (e.mono fun h => h.symm)

-- end internal

namespace Safe

variable {G : Gauge} {k : ℕ∞} {c : ℋ ℝ}
variable (h : Safe g s t z)
include h

theorem size : ordinary.Dom (Ray.size g (Shot.pt g s (t, z))) 1 := /-impl-/
  h.along t (Ev.all fun {_} => right_mem_uIcc)

theorem mono {u : ℋ ℝ} (hu : Ev (u ∈ uIcc s t)) : Safe g s u z := /-impl-/ by
  refine ⟨?_, (Dom.of_le ?_).trans h.time, h.pitch, fun v hv => h.along v ?_⟩
  · evt [hu, h.flows] with hu hf
    exact hf.mono hu
  · evt [hu] with hu
    exact abs_sub_left_of_mem_uIcc hu
  · exact Ode.mem_of_prefix hu hv

theorem tune : Tuneful (flow g 0 s t z) := /-impl-/ by
  obtain ⟨C, -, hm⟩ := Dom.uniform_ordinary_one (p := fun u => u ∈ uIcc s t)
    (x := fun u => Ray.size g (Shot.pt g s (u, z))) h.along
  obtain ⟨B, -, hb⟩ := flow_bounds 3 C
  have b : ordinary.Dom (Real.log (factor g s t z)) 1 := by
    refine (Dom.of_const (C := B) ?_).trans h.time
    evt [hm, h.flows] with hm f
    have e := (hb g s t z f (fun u hu => (le_abs_self _).trans (hm u hu))).1
    exact (le_add_of_nonneg_left dist_nonneg).trans e
  obtain ⟨a, ha⟩ := b.exists_cv
  have c : Cv (factor g s t z) (Real.exp a) :=
    (ha.post Real.continuous_exp.continuousAt).congr'
      (h.flows.mono fun f => Real.exp_log f.factor_pos)
  have e := h.flows.mono fun f => f.freq_flow
  constructor
  · dominance only [e, c.dom, h.pitch.bd]
  · dominance only [e, c.lower_dom (Real.exp_ne_zero _), h.pitch.lo]

-- begin internal

private theorem temp :
    Ev (TemporalAt 2 g (Shot.pt g s (t, z))) := h.flows.mono fun {_} hf => hf.good.metric

private theorem rhs_one :
    ordinary.Sym 1 (Function.uncurry (rhs g 0)) (t, flow g 0 s t z) (fun _ => 1) 1 :=
  sym_one_rhs h.temp h.size h.tune.snd h.tune.hi

-- end internal

theorem move : ordinary.Dom (flow g 0 s t z - z) (t - s) := /-impl-/ by
  simpa only [flow_self, mul_one] using Dom.mvt_gap (s := s) (t := t)
    (f := fun u => flow g 0 s u z) (fun _ hu =>
      have r := h.mono hu
      ⟨_, r.flows.mono fun f => f.hasDerivAt, r.rhs_one.val⟩)

/-- Transfer a higher derivative cap from velocity to flow. -/
theorem pose_of_rhs (hk : 1 ≤ k) (hc : G.Dom (1 : ℋ ℝ) c)
    (hcap : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) →
      G.Drift k (Function.uncurry (rhs g 0)) (u, flow g 0 s u z) (fun _ => c) c⁻¹) :
    G.Drift k (fun q : ℝ × ℝ × Pose => flow g 0 q.1 q.2.1 q.2.2) (s, t, z)
      (fun _ => c) c⁻¹ := /-impl-/ by
  have v := vary (Ode.Mass.one h.time) h.flows fun _ hu =>
    (h.mono hu).rhs_one.curryR.drift.d1_one le_rfl
  refine (Ode.drift_of_prop hk (h.flows.mono fun f => f.ode)
    (τ := c) (d := c) (by dominance only [hc]) (Ode.Mass.one (G := G) h.time.of_ordinary)
    ?_ (v.prop G) t (.all right_mem_uIcc)).cost (by rintro (_ | (_ | _)) <;> exact Dom.refl)
  intro u hu
  have hd := (hcap u hu).cost (c' := Sum.elim (fun _ => c) (fun _ => c))
    (by rintro (_ | _) <;> exact Dom.refl)
  simp only [one_div]
  exact ⟨(hd.mono (by dominance only [hc])).sym
    ((h.mono hu).rhs_one.val.of_ordinary.trans (by dominance only [hc])),
    hd.curryRight (fun _ _ => trivial)⟩

end Safe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
