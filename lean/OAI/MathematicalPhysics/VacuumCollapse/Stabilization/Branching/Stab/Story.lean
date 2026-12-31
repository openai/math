module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Story

open scoped Names

open_stabilization_methods

/-!
# Station reference

Interface: the west alignment of station geometry gives the
reference properties of the play wedge.
-/

set_option autoImplicit false

@[expose] public section

open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Cyl Cal Branching.Wedge SmoothBranching.Wedge _root_.Frame SmoothBranching.Frame
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

variable [SiteCore] [SiteData] {e : Env} {laser : Bool} {s : Show e.θ}
  (h : Story e laser s)

include h

lemma framed : s.Framed where
  period := h.period.symm
  aligned := h.aligned
  red := h.seam
  high _ :=
    let hn : e.θ.a + 20 ≤ e.θ.display := by
      unfold Turf.display Turf.xt
      upar at h.legit.farm.turf.tower
    (contDiffAt_back (by exact WithTop.coe_le_coe.mpr le_top)
      (h.display.contDiffAt (place_ne _ _))).of_le (by exact_mod_cast hn)

lemma ref_ok [ReferenceAPI] : s.ref.OK :=
  h.posture.header.ref_ok h.framed

variable [HeaderFace] [ReadingAPI]

lemma ray_eq (t) : Bichar.normed (s.ref.s t).ray = s.site.shell.red t :=
  let f := h.framed
  (f.aligned.facts.pRay_eq t).trans
    ((congrArg (fun z => Bichar.pRay _ 0 z t) f.red).trans (h.posture.header.pRay_red ..))

lemma zero_eq (t) : (s.ref.s t).X 0 = (s.site.shell.red t).1 :=
  congrArg Prod.fst (h.ray_eq t)

lemma coord_zero_iff (x : V 4) : s.view.coord x = 0 ↔ sp x = (s.site.shell.red (x 0)).1 := by
  have ho := (h.framed.aligned.good (x 0)).ok
  rw [← h.zero_eq]
  change (s.ref.s _).inv _ = 0 ↔ _
  exact ⟨fun he => (ho.X_inv _).symm.trans (congrArg _ he), fun he => he.symm ▸ ho.inv_X _⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Story
