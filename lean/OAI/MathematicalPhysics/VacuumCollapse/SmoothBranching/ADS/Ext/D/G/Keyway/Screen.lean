module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Credit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.CampaignJoinString
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac

/-!
# Screens for the transition packet

Focus on a single sleeve. We use anisotropic radii: in boosted coordinates they
can be very large in the transverse directions, giving the useful "still"
condition and also leaving room for an optical slit tangent to one coordinate in
particular.

See also the legacy Gallery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Classical Matrix

variable [Request] [Design] [Forecast]

open DSL Lyre Head D.Geo DSL.Geo T.Glide

section Fees

/-- Dilation fee. Compare `Solo.Tariff.N`, the hard frequency fee. -/
abbrev dilation (m : Menu) (f : ℝ) := f * Spice.dilation m

namespace Curtain

abbrev width (m : Menu) (f : ℝ) : Fin 4 → ℝ :=
  bands (dilation m f) (tariff m f).w

/-- Width for aperture continuity. -/
abbrev narrow (m : Menu) (f : ℝ) : Fin 4 → ℝ :=
  fun j => if j = 0 then -dilation m f else (tariff m f).N / 4

end Curtain

end Fees

variable [Zoom]

/-- A podium and inputs to its pose geometry. -/
structure Screen (i : Issue) where
  e : EChi
  h : Hue i.menu
  y : SkyYard i.menu
  L : KC
  p : Podium y h

namespace Screen

variable {i : Issue} (x : Screen i)

abbrev skin := x.y.skin
abbrev b := x.y.b
abbrev v := x.skin.old x.h x.p.l
abbrev full := x.skin.scene i.ann x.h x.L x.p.l
abbrev s := x.p.s
abbrev A (_ : Screen i) := dilation i.menu i.y.f
abbrev width (_ : Screen i) := Curtain.width i.menu i.y.f

/-- Raw Jacobian, before boost. -/
abbrev J (z : K4) := x.b.jac x.h (x.p.a z)

variable [Pen.Press] [Flute]

/-- Geometry on a screen; it concerns the wide annular construction,
not just the long chords. -/
structure Bright : Prop where
  credible : i.Credible
  skin : x.skin = i.alter x.e
  gallery : Gallery x.v x.full i.ann.gCart x.A
  scene : x.s = focus x.full x.width
  pass : x.p.Pass
  cost : x.p.r.cost = x.width
  ready : x.p.r.Ready
  room : x.p.Room i.post
  motion {z z'} : z ∈ x.s.D → z' ∈ box x.width z →
    Price 0 (x.p.hit z' - x.p.hit z)

namespace Bright

variable {x} (a : x.Bright)
include a

theorem yard : x.y.skin = i.alter x.e := a.skin

theorem fee : x.skin.f = i.y.f := by rw [a.skin]; rfl

theorem roll : x.b = i.roll := congrArg Skin.b a.skin

theorem tariff : x.s.toTariff = Lyre.tariff i.menu i.y.f := by
  rw [a.scene, ← a.fee]
  rfl

theorem kit_unit : x.y.kit.unit = i.ann.pocketUnit := by
  rw [Yard.kit, a.yard]; rfl

theorem warp : x.p.a = x.v.warp := a.pass.a

theorem sub : x.s.D ⊆ x.full.D := by rw [a.scene]; exact focus.sub

theorem hit : x.p.hit = x.v.hit := by
  unfold Mount.hit; rw [a.warp]; rfl

theorem jac : x.p.jac = x.v.jac := by
  unfold Podium.jac; rw [a.warp]; rfl

theorem well [Camera] [Heads] : x.b.Well i.y.f i.ann := by
  rw [a.roll]
  exact a.credible.receipt.well

theorem bg (z) :
    x.s.bg z = ((unit x.y) ^ 2 : KC)⁻¹ •
      ((x.p.jac z)ᵀ * i.ann.gCart (x.p.hit z) * x.p.jac z).map (algebraMap K KC) := by
  rw [a.scene, a.hit, a.jac]
  refine Matrix.ext fun j k => ?_
  change ((↑(((unit x.y)^2)⁻¹ * _) : KC)) = ((unit x.y : KC)^2)⁻¹ * ↑(_ : K)
  rw [KC.ofK_mul, KC.ofK_inv, KC.ofK_pow]

theorem good : x.s.Good := a.room.setup.ready.scene

theorem n : x.s.n = (x.b.hard x.h : KC) :=
  a.room.setup.reel.n_eq

theorem screen {z} (hz : z ∈ x.s.D) :
    x.s.G z = (x.b.gInv x.h (x.p.a z)).map (algebraMap K KC) :=
  a.room.setup.reel.screen hz

theorem alpha : ExactPrice x.A x.b.alpha := a.gallery.beta

/-- Relative size of the dilation and hard fees. -/
theorem dilation : 100 * x.s.N ≤ x.A := by
  rw [a.tariff]
  change 100 * (i.y.f * Spice.hard i.menu) ≤ _
  eprice [i.y.pos]

theorem width_le_narrow : x.width ≤ Curtain.narrow i.menu i.y.f := by
  change bands x.A _ ≤ fun j => if j = 0 then -x.A else _
  rw [← a.tariff]
  have h := a.good.tariff
  have hh := a.dilation
  have n := h.N_pos
  have := h.w_lt_h
  have := h.hN
  intro j
  fin_cases j <;> simp [bands] <;> linarith

variable {d : Pole.Slit}

theorem slit_width (n : d.N = x.s.N) (q : d.Q ≤ x.A) :
    d.room ⊆ box (Curtain.narrow i.menu i.y.f) d.z := by
  refine box_anti (fun j => ?_)
  simp only [Curtain.narrow, Pole.Slit.xFee, ← a.tariff, n]
  split
  · exact le_trans (neg_le_neg q) (by linarith [a.good.tariff.N_pos])
  exact le_rfl

theorem slit_room (n : d.N = x.s.N) (q : d.Q ≤ x.A) :
    d.room ⊆ box x.p.r.cost d.z := by
  rw [a.cost]
  exact (a.slit_width n q).trans (box_anti a.width_le_narrow)

theorem hit_hol {z} (hz : z ∈ x.s.D) : HolAt x.p.hit z := by
  rw [a.hit]
  exact (a.gallery.hit z (a.sub hz)).at_box mem_box_self

theorem jac_det {z} (hz : z ∈ x.s.D) : (x.p.jac z).det ≠ 0 := by
  rw [a.jac]
  exact (a.gallery.jac_det z (a.sub hz)).ne_zero

theorem plate [ArcTheory] (hz : d.z ∈ x.s.D) (n : d.N = x.s.N) (q : d.Q ≤ x.A) :
    x.p.plate.Good d := by
  have stable := (a.slit_room n q).trans (x.p.r.stable hz)
  exact {
    nonzero := pow_ne_zero _ (by exact_mod_cast (a.pass.fits hz).ne)
    hit h := a.hit_hol (stable h)
    regular h := (a.room.jac (stable h)).at_box mem_box_self
    jac {z} h v := by
      change difZ x.p.hit z v = x.p.jac z *ᵥ v
      rw [← jac_mulVec (a.hit_hol (stable h)),a.jac,a.hit]
      congr 1
      exact Matrix.ext (a.gallery.derivative z (a.sub (stable h))) |>.symm
    unit h := a.jac_det (stable h)
  }

theorem raw_J : x.J = fun z => x.v.J (x.v.warp z) := by
  unfold Screen.J; rw [a.warp]; rfl

theorem J_price {z} (hz : z ∈ x.s.D) : Price (-x.s.g) (x.J z) := by
  rw [a.raw_J, a.scene]
  exact a.gallery.J _ (a.sub hz)

theorem Ji_price {z} (hz : z ∈ x.s.D) : Price (-x.s.g) (x.J z)⁻¹ := by
  rw [a.raw_J, a.scene]
  exact a.gallery.J_inv _ (a.sub hz)

theorem J_ne {z} (hz : z ∈ x.s.D) : (x.J z).det ≠ 0 := by
  intro e
  apply a.jac_det hz
  rw [Podium.jac, Matrix.det_mul,e,zero_mul]

theorem lit {z} (hz : z ∈ x.s.D) : x.b.Lit x.h (x.p.a z) :=
  (a.room.setup.frame hz).lit

theorem pitch [Camera] [Heads] : x.b.pitch = i.y.nextDial.pi := by
  rw [a.roll]
  exact a.credible.receipt.pitch

theorem unit_price : Price (-x.s.g) i.ann.pocketUnit := by
  rw [← a.kit_unit, a.scene]
  exact a.gallery.unit

theorem unit_low : Low x.s.g i.ann.pocketUnit := by
  rw [← a.kit_unit,a.scene]
  exact a.gallery.unit_low

end Bright
end Screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
