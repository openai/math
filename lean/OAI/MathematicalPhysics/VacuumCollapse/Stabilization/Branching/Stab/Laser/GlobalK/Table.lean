module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserPlan
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Pin
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Request
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK

/-!
# Parameters for matching

At the fixed planned wedge and layout, we have the geometry and modulation
columns for building laser cells. The local controller device will be chosen
at small logarithmic-scale width.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.GlobalK

open Filter
open scoped Topology ContDiff

noncomputable section
open scoped SmoothBranching.Ultra.Grow

open SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray

variable [Plan] [Keys] [Album.Base] [Base] [Layout] {e : Cal.Env}

/-- Geometry key at specified wedge level. -/
def keyAt (e : Cal.Env) (u : ℝ) : Key :=
  Key.station (Base.show0 e) (Layout.fleet e)
    ((Plan.mold e).D (Base.show0 e).view u u) pulse

/-- Working geometry key. -/
def key (e : Cal.Env) : Key := keyAt e 1

class TableAPI [Requested] : Prop where
  core {e : Cal.Env} (he : Requested.valid e) : (key e).Core
  larger {e : Cal.Env} (he : Requested.valid e) : (keyAt e 1.5).Core

export TableAPI (core larger)

def width : Hy ℝ := (Real.log pulse.K)⁻¹

omit [Plan] [Keys] [Album.Base] [Base] [Layout] in
lemma narrow : Narrow pulse.slim width where
  pos := pulse.log_pos.mono inv_pos.mpr
  tiny := by unfold width; ugrow [pulse.huge.log.one_strict]
  inv := by unfold width; ugrow [pulse.log_slim]

omit [Plan] [Keys] [Album.Base] [Base] [Layout] in
lemma narrow_sub : Narrow pulse.sub width :=
  ⟨narrow.pos,narrow.tiny,narrow.inv.mono pulse.slim_le⟩

namespace Request

abbrev Accepted (r : Request e) := r.Good (Album.Base.R e)

def nlRole (p : Hy (Cue e)) : Chorus (Base.count e) where
  kind := .nonlinear
  gain i := Base.level e i p.1
  force := 0
  column := (Album.Base.beam e p).band.u.uncurry

/-- Nominal column. Duplicated in nonlinear roles. -/
def column (r : Request e) (j : Bool) : Hy (Album e.θ) :=
  match r.kind, r.spur with
  | .nonlinear, _ => Album.Base.beam e r.point
  | .nil, some i => Album.Base.echo e r.twist i (probe j)
  | _, _ => 0

def cast (r : Request e) : Cast (Base.count e) where
  kind := r.kind
  gain := r.gain
  force j := (r.force (probe j)).uncurry
  column j := (r.column j).band.u.uncurry

omit [Plan] [Layout] in
lemma cast_nl (p : Hy (Cue e)) : (nl p).cast = (nlRole p).dup := rfl

end Request

open SmoothBranching.Micro

omit [Plan] [Keys] [Album.Base] [Base] [Layout] in
lemma Request.Spun.timed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ} {z : Hy ℂ} {F : Hy (Cx (Ground E))}
    (h : Request.Spun P z F)
    (w : Hy ℂ) (x : Hy (V 4)) (hw : ‖w‖ ≲ 1) (hx : x 0 ≲ 1) :
    AllJetAt pulse.sub 1 (F w).uncurry x := by
  let k : Hy (Λ 3) := fun i => -round (sp x i)
  let a : Hy (V 4) := tx 0 (grid k)
  have ha : ‖a + x‖ ≲ 1 := by
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hx.abs.add (.const (1/2)))
    apply Ev.of_forall
    intro
    have he : a + x = tx (x 0) (grid k + sp x) := by
      simpa only [tx_sp, zero_add] using (tx_add 0 (x 0) (grid k) (sp x)).symm
    rw [he, norm_tx, Real.norm_eq_abs]
    refine max_le (le_add_of_nonneg_right (by norm_num)) ?_
    refine le_trans ?_ (le_add_of_nonneg_left (abs_nonneg _))
    rw [pi_norm_le_iff_of_nonempty]
    intro i
    change |((-round (sp x i) : ℤ) : ℝ) + _| ≤ _
    rw [Int.cast_neg, neg_add_eq_sub]
    exact abs_sub_round _
  refine ((h.jet w _ hw ha).comp_add_left a).congr ?_
  filter_upwards [h.profile] with _ hp
  apply Eventually.of_forall
  intro y
  change (F w).uncurry y = (F w).uncurry (a + y)
  simpa [Ground.uncurry, a, sp_add, add_comm] using ((hp w).per _ _ k).symm

omit [Keys] [Album.Base] in
lemma twined_iff {z : Hy ℂ} {F : Hy (Cx (Ground (Ten ℝ)))} :
    (key e).Twined z F ↔ Request.Spun (Base.show0 e).P z F := by
  refine ⟨fun h => ⟨h.shift,h.profile,?_⟩, fun h => ⟨h.profile,h.twist,h.timed⟩⟩
  intro w x hw hx
  exact h.jets w x hw (.trans (.of_abs_le (.of_forall
    ((norm_le_pi_norm x 0).trans (le_abs_self _)))) hx)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK
