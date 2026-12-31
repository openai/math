module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Porch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleWindows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonNorthSouth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.IVBaseTrack
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cyl.Base
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

open scoped Names

open_stabilization_methods

/-!
Two chamber fronts determine a course basic geometry in the filled metric.
Together with near-axis track tests they give a course.
-/

set_option autoImplicit false

open SmoothBranching

open SmoothBranching.Geometry Branching.Cyl SmoothBranching.Cyl SmoothBranching.PRS SmoothBranching.PRS.Flight
open scoped ContDiff

variable [SiteCore] {φ : Farm} {s : Shell}

variable [Sheet.PoleAPI] [DiskPastAPI] [Course.API]

namespace IFront
open scoped SmoothBranching.Ultra.UPar

variable {h : Sheet} {q r : ℝ → V 3} {κ : ℝ} {b : V 2} {k : ℝ}
  (f : IFront φ s h q r κ b k) (hs : Porch φ s)
include f hs

omit [DiskPastAPI] [Course.API] in
public lemma gentle : h.Gentle s.fi (-1) κ :=
  f.pole_f.laws.gentle hs.farm.porch_common (hs.farm.porch_κ f.planned)

omit [Sheet.PoleAPI] [DiskPastAPI] [Course.API] in
lemma κ_lt : κ < Flight.cap (φ.θ.S / 2) := by
  have h₁ : (φ.θ.S : ℝ)/2 + 1 < κ⁻¹ := by
    upar at hs.farm.turf.tower [(abs_lt.mp f.planned).1]
  have h₂ : ((φ.θ.S / 2 : ℕ) : ℝ) ≤ (φ.θ.S : ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self _ _
  have h₃ := (add_le_add_left h₂ 1).trans_lt h₁
  rw [Flight.cap, one_div]
  exact (lt_inv_comm₀ (by positivity) f.pole_f.numbers.valid.κ_pos).mp h₃

omit [Course.API] in
lemma arena : h.Arena s.fi s.P radius κ :=
  hs.base_f.arena_resize (hs.cd_f.of_le hs.farm.porch_three) hs.p_pos hs.echo_f
    ⟨f.setting_f, f.gentle hs, f.only_f⟩
    (fun t x => (f.band t x).2.trans (by norm_num))
    (by norm_num [Sector.R]) (by norm_num [radius])

public lemma sheet_eq : sheet s.f false = h :=
  Course.sheet_eq (f.arena hs)

lemma small (t : ℝ) (x : V 3) : (sheet s.f false).r t x < 0.11 := by
  rw [f.sheet_eq hs]
  exact (f.band _ _).2.trans (by norm_num)

lemma course_arena : ∃ ξ < Flight.cap (φ.θ.S / 2),
    (sheet s.f false).Arena s.fi s.P radius ξ := by
  rw [f.sheet_eq hs]
  exact ⟨_, f.κ_lt hs, f.arena hs⟩

public lemma poles : Poles s.f false s.p r q where
  ns := by rw [f.sheet_eq hs]; exact f.pole_f.ns.neg
  q_period := f.pole_f.laws.periodic_sink
  r_period := f.pole_f.laws.periodic_src

end IFront

variable (hs : Porch φ s) (hs' : Porch φ s.rev)
  (hf : ∃ h q r κ b k, IFront φ s h q r κ b k)
  (hf' : ∃ h q r κ b k, IFront φ s.rev h q r κ b k)
include hs hs' hf hf'

public lemma course_basic : Course.Basic (φ.θ.S / 2) s.p s.f := by
  obtain ⟨_,_,_,_,_,_, f⟩ := hf
  obtain ⟨_,_,_,_,_,_, f'⟩ := hf'
  exact {
    pos := hs.p_pos
    echo := hs.echo_f
    cd := hs.isCd_f.of_le (le_trans hs.farm.porch_five
      (le_trans (by norm_cast; omega) hs.farm.porch_high))
    base := Bool.rec hs.base_f hs'.base_f
    arena := Bool.rec (f.course_arena hs) (f'.course_arena hs')
    small := Bool.rec (f.small hs) (f'.small hs')
  }

public lemma course_of (ht : Track s.f false 0) (ht' : Track s.rev.f false 0) :
    Course (φ.θ.S / 2) s.p s.f := by
  have hb := course_basic hs hs' hf hf'
  refine ⟨⟨hb, Bool.rec ht ((track_face s.f false 0).mp ht')⟩, fun b => ?_⟩
  suffices ∃ q r, Poles s.f b s.p q r by
    obtain ⟨q, r, p⟩ := this
    rw [(hb.poles_eq p).1, (hb.poles_eq p).2]
    exact p
  cases b
  · obtain ⟨_,_,_,_,_,_, f⟩ := hf
    exact ⟨_, _, f.poles hs⟩
  · obtain ⟨_,_,_,_,_,_, f⟩ := hf'
    have p := f.poles hs'
    exact ⟨_, _, p.ns, p.q_period, p.r_period⟩

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
