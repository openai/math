module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.FolioRoute
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PbPress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Entering a metric and moves in a pocket-width ledger
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

public section
noncomputable section

section
namespace Cloud

open scoped Matrix
open Ultra ZoomCalc Silo Rotate

variable [Zoom] {c : Cloud} {v : ℝ} {g : K → Cloth K}

theorem pose_pull (g : K → Cloth K) (z : Sky) (x) :
    Orbit.pose g z x = z.turn.pull (fun y => (g (z 2) y).map KC.ofK) x := by
  let L : RM →+* KM := (algebraMap K KC).mapMatrix
  change L (z.turn.mᵀ * g (z 2) (z.turn.pos x) * z.turn.m) = _
  rw [map_mul, map_mul]; rfl

theorem Valid.pose_iff [Press] (h : c.Valid v) :
    c.Clad g ↔ ∀ i j, c.Cool (fun z => Orbit.pose g z.1 z.2 i j) := by
  simp only [pose_pull]
  exact h.pull

private theorem Cool.det {f : Sky × K4 → KM} (h : ∀ i j, c.Cool (fun z => f z i j)) :
    c.Cool (fun z => (f z).det) where
  axial x hx a b ha hb := congrArg Matrix.det (Matrix.ext fun i j => (h i j).axial x hx a b ha hb)
  wx p d hp t z u _ ha ma :=
    Arc.detZ (fun i j => (h i j).wx p d hp t z u ha ma)

variable {f : Sky × K4 → KC}

private theorem Cool.inv [ArcTheory] (h : c.Cool f) (ex : ∀ z, ExactPrice 0 (f z)) :
    c.Cool (fun z => (f z)⁻¹) where
  axial x hx a b ha hb := congrArg Inv.inv (h.axial x hx a b ha hb)
  wx p d hp t z u _ ha ma :=
    (h.wx p d hp t z u ha ma).inv (fun _ _ => (ex _).price) (ex _).low

private theorem Cool.sqrt [ElemTheory] (h : c.Cool f) (ex : ∀ z, ExactPrice 0 (f z))
    (pos : ∀ z, 0 < (-f z).re) :
    c.Cool (fun z => (-f z).sqrt) where
  axial x hx a b ha hb := congrArg (fun w : KC => (-w).sqrt) (h.axial x hx a b ha hb)
  wx p d hp t z u _ ha ma :=
    (h.wx p d hp t z u ha ma).neg.csqrt (ex _).low.neg
      (fun _ _ => (ex _).price.neg.sub (ex _).price.neg) (fun _ _ => pos _)

theorem pose_lifts (hg : Lifts (Function.uncurry (Passport.base g))) :
    Lifts (Function.uncurry (Orbit.pose g)) :=
  LiftsOn.matrix (fun i j => (hg.entry i j).ofK)

/-- Enter a clothed metric in the plain pocket tape. Ordinary lifting
is enough unless also asking for isotropic weather. -/
theorem Valid.entry [Press] [ArcTheory] [ElemTheory] (h : c.Valid v)
    (good : c.Clad g) (hg : Lifts (Function.uncurry (Passport.base g)))
    (healthy : ∀ v x, Healthy (g v x)) :
    Orbit.Entry c.tape g := by
  have met := h.pose_iff.mp good
  have lift := pose_lifts hg
  let d (z : Sky × K4) := (Orbit.pose g z.1 z.2).det
  have ld : Lifts d := ⟨fun z => (lift.model z).det, fun _ hm _ hz => (lift.models hm hz).det⟩
  have cd : c.Cool d := Cool.det met
  have b := Passport.healthy_base healthy
  have eq z : d z = ((Passport.base g z.1 z.2).det : KC) :=
    ((algebraMap K KC).map_det _).symm
  have pos z : 0 < (-d z).re := by
    rw [eq, KC.neg_re, KC.ofK_re]
    exact neg_pos.mpr (b _ _).det_neg
  have ex z : ExactPrice 0 (d z) := by
    rw [eq]
    exact ExactPrice.ofK ⟨by simpa only [mul_zero] using (b z.1 z.2).price.detZ, (b _ _).det_low⟩
  exact {
    met i j := ⟨fun _ => lift.entry i j, met i j⟩
    det := ⟨fun _ => ld.inv (fun _ _ => (ex _).low.ne_zero), cd.inv ex⟩
    vol := ⟨fun _ => ld.neg.csqrt (fun _ _ => pos _), cd.sqrt ex pos⟩
  }

end Cloud
end

/-! ## Entering moves via aura -/

namespace Orbit

open ZoomCalc Silo DSL

variable [Request] [Design] [Forecast] [Zoom]
variable [E.Size] [G.Office]
variable [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]

theorem Costs.clear [ChartTheory] {o : Orbit} (h : o.Costs) (a : o.terrain.Aura o.t) :
    o.path.Clear (fun z : Unit × Sky => z.2) := by
  constructor
  · exact fun _ he => he.elim
  rintro E ⟨c, m, hm, rfl⟩
  obtain ⟨p,i,g⟩ := a.token c
  have q : Palette.Quality o.t.charge o.t.η o.t.charge ⟨o.t.wide, p⟩ :=
    {g with band := h.toll.wide_nonneg}
  change Hull.IsNormal (Palette.act ⟨0, (o.terrain.palette o.t c).rule⟩ m)
  rw [i.act_eq]
  exact (ChartTheory.vision q).normal_act hm

end Orbit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
