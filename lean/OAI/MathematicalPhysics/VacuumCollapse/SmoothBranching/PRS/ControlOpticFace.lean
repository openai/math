module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.OpticFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlStageFrame

/-!
# Zooming an exterior expansion

The laser games mediate between exterior and interior. Here are

* `Site.eView`, the view we use on each overlap,
* `venue`, `force` and `Ask.kind`, game settings,
* `Style`, `Legible`: when the game `radar` corresponds to given
  exterior sources.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK
open Control Control.Optic Control.Games

/-- View at a diamond. -/
def Site.eView (s : Site) (i : UnitID) : Film →ₗ[ℝ] View where
  toFun h := (s.way.liftU i h.g, s.way.liftPhi i h.p, s.way.liftV i h.v)
  map_add' := by
    intros
    simp only [map_add, Prod.mk_add_mk]
    refine Prod.ext (funext fun _ => ?_) (Prod.ext rfl (funext fun _ => ?_)) <;>
      simp only [Way.liftU, Way.liftV, Pi.add_apply, Matrix.mulVec_add]
  map_smul' := by
    intro r u
    simp only [map_smul, Prod.smul_mk, RingHom.id_apply]
    refine Prod.ext (funext fun _ => ?_) (Prod.ext rfl (funext fun _ => ?_)) <;>
      simp only [Way.liftU, Way.liftV, Pi.smul_apply, Matrix.mulVec_smul]

lemma Site.eView_apply (s : Site) (i : UnitID) (h : Film) :
    s.eView i h = (s.way.liftU i h.g, s.way.liftPhi i h.p, s.way.liftV i h.v) := rfl

namespace Control.Optic

def Ask.kind : Ask → Kind
  | .run => .nonlinear
  | .reply j => if j.pin then .pin else .control

def venue (w : Theater) (r : Ask) : Venue UnitID :=
  w.venue.set (r.cue.uses w.site)

def force (w : Theater) : Ask → Hy (Multi UnitID MeanFn)
  | .run => 0
  | .reply j => fun q => w.site.way.liftR q.1 (j.f q.2)

variable (w : Theater) (r : Ask)

/-- Acceptable exterior sources at one log value. -/
structure Style (n : ℕ) (S : Hy (Duo View)) : Prop where
  mean : Slow w r (fun b => (S b).1)
  phase : Slow w r (fun b => (S b).2.1)
  wave : Wave w r n (fun b => (S b).2.2)

/-- Lift an exterior source triple onto a diamond. -/
def display (s : Site) (i : UnitID) (S : View) : View :=
  (s.way.liftR i S.1, s.way.liftSe i S.2.1,
    fun z => s.way.liftR i (fun x => S.2.2 (x, z.2)) z.1)

/-- A reading of sources on each overlap. -/
def Legible (T : ℝ) (S : Hy (Duo View)) (P : HSlot UnitID → Hy View) : Prop :=
  ∀ q : HSlot UnitID, (venue w r).Live q →
    Ev (Games.Face (w.site.inlet q.idx) T (P q) (display w.site q.idx (S q.bit)))

/-- The radar family read from an exterior history. -/
def screen (T : ℝ) (n : ℕ) (bg : Hist Film) (h : Hist (Duo Film))
    (ℓ : ℝ) (q : HSlot UnitID) : Hy View :=
  Games.radar ((venue w r).harbor q.idx) T r.kind (force w r q.val) n
    (fun b => w.site.eView q.idx (bg b))
    (fun b => w.site.eView q.idx (h b q.bit)) ℓ

end Control.Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
