module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pool.Pool
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Axis
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Rider -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellWave -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailArbor

-- internal

/-!
# Wave models at the tip of a deck

After the wedge upgrade. Desk fields use actual station metric for
the model axis; this has low enough order to agree with the regular part.
This is the station face of the model analysis in `Rack`; `Arbor` for access
at *closed* spots via a larger deck.

* Wave models and axial bounds.
* `bandleader`: the corresponding conductor in source notation.
  In particular its `axialE` matches `Pool.ind` for the Einstein model.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

open Filter Topology

open Wedge Tail Aug

variable {c : Source.Config}

def pool (s : Station c) (D : Drum) : Pool :=
  ⟨ordinary, c, s.v, ⟨D, D.tail, 1, 1⟩, Set.univ⟩

def tip (s : Station c) : Wedge.Desk c := ⟨s.orbit.par.base, s.slots⟩

def bandleader (s : Station c) : Source.Conductor c where
  f := s.tip.f
  g := s.orbit.G ∘ s.tip.psi
  v := s.v
  s := s.slots

namespace Deck

variable [c.Ready] {s : Station c} {D : Drum} (h : s.Deck D)
include h

theorem pool_good : (s.pool D).Good := /-impl-/
  h.court.unit_scene.pool

theorem models_e (z : (s.pool D).Spot) (hz : z.Closed) :
    z.Models (s.tip.eWave s.orbit.G) (s.tip.eAxis s.orbit.G) := /-impl-/ by
  obtain ⟨_, r⟩ := h.roof
  exact (r.exact_wide z hz).model_e

theorem models_c (z : (s.pool D).Spot) (hz : z.Closed) :
    z.Models (s.tip.cWave s.orbit.G) (s.tip.cAxis s.orbit.G) := /-impl-/ by
  obtain ⟨_, r⟩ := h.roof
  exact (r.exact_wide z hz).model_c

theorem growth_e : (s.pool D).Growth (s.tip.eAxis s.orbit.G) (s.v.κ * Source.m s.v) := /-impl-/
  h.court.growthE (P := (s.alcove D).unit) le_rfl

theorem growth_c : (s.pool D).Growth (s.tip.cAxis s.orbit.G) 0 := /-impl-/
  h.court.growthC (P := (s.alcove D).unit) (by norm_num)

/-! The cross coefficient and indicial matrix on-axis are regular.
Through each time there's a (closed) spot — build one with nonzero
comoving angular position, slide vertically to the lower wall — so
we can test this with wave models alone.
-/

section
open scoped EvRW
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Wave.LinearEq ι} {a : ℝ → Wave.Coeff ι}
    (hm : ∀ z : (s.pool D).Spot, z.Closed → z.Models L a)

-- begin internal

open Cyl

private lemma closed_spot (t : ℋ ℝ) :
    ∃ z : (s.pool D).Spot, z.Closed ∧ Ev (z.t = t) := by
  let r : ℋ ℝ := t + Cur.n
  let x : ℋ (X 4) := X.cons t (X.cons 0 1)
  have pos : ordinary.Dom (X.tail x) 1 := .const (X.cons 0 1)
  have lit : ordinary.Dom (1 : ℋ ℝ) ‖X.tail (X.tail x)‖ := by
    change ordinary.Dom _ ‖(1 : X 2)‖
    rw [norm_one]
    exact .refl
  have past : Follows (t - r) atBot := by
    simp only [r, sub_add_cancel_left]
    exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp follows_n)
  have d : Cv (depth s.v r t) 0 :=
    Real.tendsto_exp_atBot.comp (past.const_mul_atBot h.pool_good.rates.pos)
  let z : (s.pool D).Spot :=
    ⟨r, x, pos, lit, fun hh => cv_zero_iff.mp d (hh.trans .self_norm), .all trivial⟩
  obtain ⟨w, e, _, f⟩ := z.shift h.pool_good (v := D.lo (D.θ z.y)) (h.court.unit_scene.graph_dom z)
  refine ⟨w, (w.closed_iff h.pool_good).mpr ?_, Ev.all (congrFun e _)⟩
  evt [f]
  rw [f, Drum.v_pt, Drum.θ_pt]
  exact h.sound.lo_le_hi _

include hm in
private lemma axial_test (t : ℋ ℝ) :
    Ev (0 < Source.crossCoeff (a t)) ∧
    ordinary.Sym ⊤ (Source.crossCoeff ∘ a) t 1 1 ∧
    ordinary.Sym ⊤ (Pool.ind s.v a) t 1 1 := by
  obtain ⟨z, hz, e⟩ := h.closed_spot t
  evrw [← e]
  obtain ⟨_, _, model⟩ := hm z hz
  have ok := (z.cradle h.pool_good).toOk
  exact ⟨(model.positive ok).1.mono (·.1), Shell.sym_freeze (model.cross ok),
    (Shell.sym_freeze (model.indicial ok)).clm matOp⟩

-- end internal

include hm in
theorem axis_reg (t : ℝ) :
    0 < Source.crossCoeff (a t) ∧ CAt ⊤ (Source.crossCoeff ∘ a) t ∧
    CAt ⊤ (Pool.ind s.v a) t := /-impl-/ by
  obtain ⟨p, q, r⟩ := h.axial_test hm t
  exact ⟨Ev.const_iff.mp p, UCAt.cAt q.uc, UCAt.cAt r.uc⟩

end

theorem bandleader_plays (t : ℝ) : s.bandleader.Plays t := /-impl-/ by
  apply Ev.const_iff.mp
  have e : Ev (s.orbit.G ∘ s.tip.psi = s.orbit.g) := h.court.lab_G
  evt [e, h.court.runner_plays] with e g
  rw [bandleader, e]
  exact g t

theorem axial_bound (t : ℋ ℝ) :
    ordinary.Sym ⊤ s.bandleader.axialE t 1 1 := /-impl-/
  (h.axial_test h.models_e t).2.2

end Deck

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
