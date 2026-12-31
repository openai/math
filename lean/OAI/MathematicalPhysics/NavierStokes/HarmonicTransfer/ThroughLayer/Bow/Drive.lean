module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.Inertia
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Column.Realize
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.SpoolAlgebra
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Resize
import OAI.Analysis.AsymptoticField.Scalar

/-!
# Air over a pin; the exact local system through flux jumps

Estimate the vacuum bills through the collar, then express the sheet
system with inner air in drive form and give criteria for the remaining
outer air conditions (to be satisfied at the Schwarz fixed point).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer.Bow
open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack FastEnds
-- Maintain a common background throughout this file.
variable [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

variable {s : Segment}

local notation "G#" => reel s
local notation "P#" => s.page
local notation "J#" => s.weakColumn
local notation "W#" => s.weakSurface

open Column
local notation "S#" => Column.wall J# W#

/-! ## Air bills -/

section
namespace Bill

variable {p : Pin s} {f : Cloud s} {m : ℝ}

section

variable {F : Type} [NormedCommRing F] [NormedAlgebra 𝓒 F] [Meter p F]

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem square {v : Trip F} (r : Bill p v.r m) (z : Bill p v.z m) (a : Bill p v.a m) :
    Bill p v.square (m ^ 2) :=
  ((r.pow 2).add' (z.pow 2)).add' (a.pow 2)

end

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem viaC {g z} (h : Bill p f m) (hz : z ∈ nhds p.x) (e : J#.Over z g f) :
    Bill p g m := fun _ hh => (h _ hh).congr (Filter.eventually_of_mem
      (prod_mem_nhds hz (heightTile.isOpen.mem_nhds hh)) fun _ k => e _ k.1 _ k.2)

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem frac {f : s.Ground} (h : Bill p f m) (n : ℕ) :
    Bill p (((n + 1 : ℕ) : 𝓒)⁻¹ • f) m :=
  (h.smul _).mono (by rw [norm_inv, norm_natCast_col (Nat.succ_ne_zero _), inv_one, one_mul])

variable {r : s.Ground}

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds]

private theorem term (hf : Bill p f m) (hr : Bill p r reach) (n : ℕ) :
    Bill p (J#.term r n f) m := by
  induction n generalizing f m with
  | zero => rw [Tube.term_zero]; exact hf.tr
  | succ n ih =>
    rw [Tube.term_succ, Tube.intTerm_apply]
    exact ((hr.mul (ih hf.dh)).frac n).mono (by trop [hf.nonneg])

theorem eval (hf : Bill p f m) (low : ‖r‖ < reach) (hr : Bill p r reach) :
    Bill p (J#.eval r f) m := series (hf.term hr) (J#.hasSum_eval low f)

theorem prim (hf : Bill p f m) (low : ‖r‖ < reach) {a} (hr : Bill p r a) (ha : a ≤ reach) :
    Bill p (J#.prim r f) (a * m) := by
  refine series ?_ (J#.hasSum_prim low f)
  intro n
  rw [Tube.intTerm_apply]
  exact (hr.mul (hf.term (hr.mono ha) n)).frac n

end

end Bill

namespace Pin
variable (p : Pin s)

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem H : Bill p J#.H reach := by
  intro h hh
  have j : PositiveOrderJetBound p.skyDir Prod.snd (p.x, h) heightTile.cap :=
    (PositiveOrderJetBound.id (P' := p.skyDir) ⟨p.zero, heightTile.zero_mem_cap⟩ (Subset.refl _)).snd
  have e : heightTile.cap ⊆ {y | ‖y‖ ≤ reach} := fun y h => le_of_lt (show ‖y‖ < reach from h)
  exact ((j.mono e).cjet (le_of_lt hh)).ofReal.congr
    (Filter.eventually_of_mem (s.flimsy.sky.isOpen.mem_nhds ⟨p.hx, hh⟩) fun _ hx => fld_H _ _ _ hx)

section

omit [Layout] [LayoutBounds]

theorem cnr : Bill p S#.nr 1 := p.nr.liftC
theorem cnz : Bill p S#.nz 1 := p.nz.liftC

theorem radius : Bill p (S#.r J#.H) p.rad :=
  (p.r.liftC.add (p.H.mul p.cnr)).mono (by trop [p.facts])

end

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem dxLift {f : s.Ground} {m} (hf : Bill p (P#.dx f) m) :
    Bill p (J#.dx (J#.lift f)) m := by
  rw [show _ = _ from D_lift (c := J#) (p := P#) .space f]
  exact hf.liftC

section

omit [Layout] [LayoutBounds]

theorem er : Bill p (S#.er J#.dx J#.H) 1 :=
  ((p.dxLift p.dx_r).add (p.H.mul (p.dxLift p.dx_nr))).mono (by trop [])

theorem ez : Bill p (S#.ez J#.dx J#.H) 1 :=
  ((p.dxLift p.dx_z).add (p.H.mul (p.dxLift p.dx_nz))).mono (by trop [])

theorem cg : Bill p (S#.g J#.dx J#.H) 1 :=
  (p.cnr.act p.ez).sub' (p.cnz.act p.er)

end

end Pin

/-- Bill across the collar, controlling velocity but not potential. -/
structure Wind (p : Pin s) (v : Haze s) (m : ℝ) : Prop where
  r : Bill p v.v.r m
  z : Bill p v.v.z m
  a : Bill p v.v.a m

variable {p : Pin s} {v : Haze s}

namespace Wind
variable {m : ℝ} (h : Wind p v m)
include h

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem nonneg : 0 ≤ m := h.r.nonneg

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem mono {n} (hm : m ≤ n) : Wind p v n := ⟨h.r.mono hm, h.z.mono hm, h.a.mono hm⟩

section

omit [Layout] [LayoutBounds]

theorem normal : Bill p (S#.normal v.v) m :=
  (p.cnr.act h.r).add' (p.cnz.act h.z)

theorem fluxX : Bill p (J#.fluxX W# v.v) (p.rad * m) :=
  p.radius.mul ((p.cnr.act h.z).sub' (p.cnz.act h.r))

theorem fluxA : Bill p (J#.fluxA W# v.v) m :=
  p.cg.act h.a

theorem fluxH : Bill p (J#.fluxH W# v.v) (p.rad * m) :=
  p.radius.mul ((p.ez.act h.r).sub' (p.er.act h.z))

theorem N : Bill p (J#.N W# v.v) (p.rad * m) := h.fluxH.tr

end

variable {u : s.Ground} (low : ‖u‖ < reach) {n} (hu : Bill p u n) (hn : n ≤ reach)
include low hu hn

section

omit [Layout] [LayoutBounds]

theorem K : Bill p (J#.K W# u v.v) (n * (p.rad * m)) := h.fluxX.prim low hu hn

theorem G : Bill p (J#.G W# u v.v) (n * m) := h.fluxA.prim low hu hn

theorem b : Bill p (J#.b W# u v.v) (max (n * (m * p.slow)) (m ^ 2)) := by
  have j := hu.mono hn
  have sq : Bill p (v.v.via (J#.eval u)).square (m ^ 2) :=
    Bill.square (h.r.eval low j) (h.z.eval low j) (h.a.eval low j)
  unfold Column.b
  with_reducible exact (h.normal.dtC.prim low hu hn).neg.sub ((sq.smul _).mono (by simp))

end

omit low hu hn
variable {z} (hz : z ∈ nhds p.x) (vac : s.weakColumn.Vacuum z s.weakSurface v)
include hz vac

omit [Layout] [LayoutBounds] in
theorem gx : Bill p (J#.dx v.φ) m :=
  ((p.er.act h.r).add' (p.ez.act h.z)).viaC hz vac.gx

omit [Layout] [LayoutBounds] in
theorem ga : Bill p (J#.da v.φ) (p.rad * m) :=
  (p.radius.mul h.a).viaC hz vac.ga

end Wind

/-- Far wind estimate. -/
abbrev Breeze (p : Pin s) (v : Haze s) := Wind p v (cost (-1.7))

namespace Breeze
variable (h : Breeze p v) {u : s.Ground} (low : ‖u‖ < reach)
include h low

omit [LayoutBounds] in
theorem flux (hu : Bill p u reach) :
    Bill p (G#.flux P# J# v u) (p.rad * cost (-1.6)) := by
  exact ((h.N.sub (h.K low hu le_rfl).dx).sub (h.G low hu le_rfl).da).mono (by trop [p.facts])

variable [PagesTheory] (hu : Bill p u sinks)
include hu

omit [PagesTheory] [Layout] [LayoutBounds] in
theorem bern : Bill p (J#.b W# u v.v) (cost (-2.18) / p.time) :=
  (h.b low hu sinks_reach.le).mono (by trop [p.facts])

variable {z} (hz : z ∈ nhds p.x) (vac : s.weakColumn.Vacuum z s.weakSurface v)
include hz vac

omit [LayoutBounds] in
theorem px : Bill p (P#.dx (G#.pressure P# J# v u)) (Mild.sharp p) := by
  rw [Reel.pressure, map_sub, ← Page.dt_dx,
    ← tr_D (c := J#) (p := P#) .space]
  exact ((h.bern low hu).dx.sub (h.gx hz vac).tr.dt).mono (by trop [p.facts])

omit [LayoutBounds] in
theorem pa : Bill p (P#.da (G#.pressure P# J# v u)) (Mild.sharp p * p.rad) := by
  rw [Reel.pressure, map_sub, ← Page.dt_da,
    ← tr_D (c := J#) (p := P#) .angle]
  exact ((h.bern low hu).da.sub (h.ga hz vac).tr.dt).mono (by trop [p.facts])

variable {f : s.Bulk} (hf : Bill p f (scalePowerNorm (-1.5)))
include hf

omit [LayoutBounds] in
theorem full_px :
    Bill p (P#.dxL (P#.lift (G#.pressure P# J# v u) + f)) (Mild.sharp p) := by
  rw [map_add, Page.dxL_lift]
  exact ((h.px low hu hz vac).lift.add hf.dxL).mono (by trop [p.facts])

omit [LayoutBounds] in
theorem full_pa :
    Bill p (P#.daL (P#.lift (G#.pressure P# J# v u) + f)) (Mild.sharp p * p.rad) := by
  rw [map_add, Page.daL_lift]
  exact ((h.pa low hu hz vac).lift.add hf.daL).mono (by trop [p.facts])

end Breeze

/-- Drive with its flux provided by the inner air. -/
def oar (a : Cord) (v : Haze s) (S : s.Tale) : State s :=
  G#.drive P# (s.weight a) S (G#.flux P# J# v S.inner.h)

variable [PagesTheory]

/-- Drive estimate with local wind and global vacuum. -/
theorem Placed.oar_bill {a g y S} (h : Placed a v g y S) (hp : p.grade = g)
    (wind : Breeze p v) (vac : J#.Vacuum P#.dom W# v) :
    Fits p (oar a v S) (cost (-0.01) / p.time) := by
  have low := h.low.rim .inner
  have hr := h.height hp .inner
  have dom := s.flimsy.isOpen.mem_nhds p.hx
  have film := (h.source hp).mount
  refine h.drive hp ?_ ?_ (wind.flux low (hr.mono sinks_reach.le))
  · rw [h.built.press, h.built.pi]
    exact wind.full_px low hr dom vac film
  · rw [h.built.press, h.built.pi]
    exact wind.full_pa low hr dom vac film

/-! ## Story bounds -/

omit [LayoutBounds] in
theorem radial_pos {z : 𝓒} {x : Face} (hx : x ∈ P#.dom) (b i) {y q}
    (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom) :
    0 < cre (P#.lev x b i y q (G#.R P#) * z) ↔ 0 < cre z := by
  have e : P#.lev x b i y q (G#.R P#) = (EmissionCurve.r x.1.2 : 𝓒) :=
    (Page.lev_lift _ _ _ hx hy hq).trans ((EmissionCurve.stamp_R _).apply hx)
  rw [e, cre_mul, cre_ofReal, cim_ofReal, zero_mul, sub_zero,
    mul_pos_iff_of_pos_left (EmissionCurve.r_pos _)]

namespace Bill

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem fast {f : s.Ground} {m} (h : ‖f‖ ≤ m) {x hx} :
    Bill (Pin.mk (s := s) x hx .fast) f m := (f.jet hx).mono h

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem fastC {f : Cloud s} {m} (h : ‖f‖ ≤ m) {x hx} :
    Bill (Pin.mk (s := s) x hx .fast) f m := fun _ hh => (f.jet ⟨hx, hh⟩).mono h

end Bill

omit [PagesTheory] [LayoutBounds] in
theorem norm_pressure (hv : ‖v‖ ≤ scalePowerNorm 1) {u} (low : ‖u‖ < reach) :
    ‖G#.pressure P# J# v u‖ ≤ scalePowerNorm 3 := by
  refine TrigonometricField.norm_le fun x hx => ?_
  let p : Pin s := ⟨x, hx, .fast⟩
  apply JetBound.norm ∘ Bill.jet (p := p)
  rw [air_norm_le] at hv
  have w : Wind p v (scalePowerNorm 1) := ⟨Bill.fastC hv.r, Bill.fastC hv.z, Bill.fastC hv.ang⟩
  exact ((w.b low (Bill.fast low.le) le_rfl).sub (Bill.fastC hv.φ).tr.dt).mono (by trop [p.facts])

namespace Placed
variable {a y S} (h : Placed a v .sharp y S) (hv : ‖v‖ ≤ scalePowerNorm 1)
include h hv

omit [PagesTheory] [LayoutBounds] in
private theorem rim : ‖S.inner.p‖ ≤ scalePowerNorm 3 := by
  rw [h.built.pi]
  exact norm_pressure hv (h.low.rim .inner)

private abbrev here {x} (hx : x ∈ s.skin.dom) : Pin s := ⟨x, hx, .sharp⟩

theorem bounds : s.EndBounds S where
  w := h.built.w
  wq := h.built.wq
  u _ hx := (h.holds (p := here hx) rfl).w.mono (one_mul _).le
  v _ hx := h.vel (p := here hx) rfl
  h _ hx := (h.tight (p := here hx) rfl).height
  height i _ hx := h.height (p := here hx) rfl i
  m _ hx := h.dens (p := here hx) rfl
  wx _ hx := (h.tight (p := here hx) rfl).wx
  wa _ hx := (h.tight (p := here hx) rfl).wa
  k _ hx := h.k_err (p := here hx) rfl
  positive x hx b i _ hy _ hq := by
    have k := h.branch.k x hx b i _ hy _ hq
    rw [map_sub, map_one, map_mul] at k
    exact (radial_pos hx b i hy hq).mp (cre_unit_pos k)
  pressure := by
    rw [h.built.press]
    apply um_add
    · exact (Works.page_norm_lift (c := J#) _).trans (h.rim hv)
    · exact ceilingL .sharp fun _ e => (h.source e).mount.mono (by trop [])
  rimPressure i := by
    cases i
    · exact h.rim hv
    · change ‖S.outer.p‖ ≤ _
      rw [h.built.po]
      apply um_add (h.rim hv)
      exact ceiling .sharp fun _ e => (h.source e).total.mono (by trop [])

end Placed

end

/-! ## Weakening the vacuum to the smaller sheet cap -/

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem weaken_mul (f g) : s.weaken (f * g) = s.weaken f * s.weaken g :=
  rfl

abbrev fog (c : s.Atmosphere) : Side → Haze s :=
  fun i => s.weakenAir (c i)

omit [FarApart] [Layout] [LayoutBounds] in
theorem same_surface {a b : Tile Face} [EmissionCurve.Fits a]
    [EmissionCurve.Fits b] {z} (r : SameArea z a b) :
    SameWall z (EmissionCurve.surface a) (EmissionCurve.surface b) :=
  EmissionCurve.same_surface r.left r.right

variable {z z' : Set Face}

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem space (hz : P#.Patch z) : SameArea z s.skin s.flimsy :=
  ⟨hz.isOpen, hz.sub, hz.sub⟩

omit [Layout] [LayoutBounds] in
theorem thin_vac (hz : P#.Patch z) {v} (h : s.column.Vacuum z s.surface v) :
    J#.Vacuum z W# (s.weakenAir v) :=
  (space hz).vacuum (same_surface (space hz)) (weaken_same_air hz.sub v) h

omit [Layout] [LayoutBounds] in
theorem thick_vac (hz : P#.Patch z) {v} (h : J#.Vacuum z W# (s.weakenAir v)) :
    s.column.Vacuum z s.surface v :=
  (space hz).symm.vacuum (same_surface (space hz)).symm (weaken_same_air hz.sub v).symm h

section

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

theorem domain : P#.Patch P#.dom := ⟨s.flimsy.isOpen, Subset.refl _⟩

private theorem weak_eq {f g} (h : Same P#.dom f g) : s.weaken f = g :=
  TrigonometricField.ext fun _ hx => (weaken_apply _ hx).trans (h _ hx)

theorem weak_pd (v f) : s.weaken (TrigonometricField.pd v f) = TrigonometricField.pd v (s.weaken f) :=
  (TrigonometricField.pd_restrict ..).symm

end

omit [Layout] [LayoutBounds] in
theorem weak_r : s.weaken s.surface.R = W#.R := weak_eq (same_surface (space domain)).R

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem weak_pot (v) : s.weaken (s.pot v) = J#.tr (s.weakenAir v).φ :=
  weak_eq (((space (s := s) domain).flatPass Face.et Face.ex Face.ea).tr
    (f := Air.φ v) (g := (s.weakenAir v).φ) (weaken_same_air (Subset.refl _) v).φ)

omit [Layout] [LayoutBounds] in
theorem weak_flux (v) : s.weaken (s.flux v) = J#.N W# (s.weakenAir v).v := by
  have r := space (s := s) domain
  have h := r.flatPass Face.et Face.ex Face.ea
  exact weak_eq (h.tr (h.fluxH (same_surface r) (weaken_same_air (Subset.refl _) v)))

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem thin_norm (f) : ‖s.weakenSky f‖ ≤ ‖f‖ :=
  TrigonometricField.norm_restrict_le ..

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem air_norm (v) : ‖s.weakenAir v‖ ≤ ‖v‖ :=
  max_le_max (thin_norm _) (max_le_max (thin_norm _) (max_le_max (thin_norm _) (thin_norm _)))

variable {p : Pin s}

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem sky_bill {f m} (h : s.SkySmall z f m) (hx : p.x ∈ z) :
    Bill p (s.weakenSky f) m := fun _ hu =>
  ((h _ hx _ hu).mono_set (prod_mono p.far (Subset.refl _))).congr
    (Filter.eventually_of_mem (s.skin.sky.isOpen.mem_nhds ⟨p.hx, hu⟩) fun _ k =>
      weakenSky_apply _ k)

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem wind {v m} (h : s.WindBound v m) (hx : p.x ∈ s.zone Far) :
    Wind p (s.weakenAir v) m := ⟨sky_bill h.r hx, sky_bill h.z hx, sky_bill h.ang hx⟩

/-! ## Sailing -/

abbrev read (S : s.Tale) := G#.read P# S

/-- Exact equations on the patch `z`, except the outer traces. -/
structure Sailing (z : Set Face) (a : Cord) (c : s.Atmosphere) (S : s.Tale) : Prop where
  patch : P#.Patch z
  low : s.Low S
  dry : s.Dry z S
  laws : s.Plays z a S
  clear : s.Clear z c
  touch : s.Touch z S c .inner

variable [PagesTheory]
variable {a : Cord} {c : s.Atmosphere} {S T' : s.Tale}

namespace Sailing
variable (h : Sailing z a c S)
include h

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem mono (hz : P#.Patch z') (hz' : z' ⊆ z) : Sailing z' a c S :=
  ⟨hz, h.low, ⟨h.dry.w.mono hz', h.dry.wq.mono hz'⟩,
   h.laws.mono hz', fun i => (h.clear i).mono hz', h.touch.mono hz'⟩

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem congr (ht : s.Low T') (e : s.Seq z S T') : Sailing z a c T' :=
  ⟨h.patch, ht, ⟨e.film.w.symm.trans h.dry.w, e.thread.wq.symm.trans h.dry.wq⟩,
   h.laws.congr h.patch .refl .refl e, h.clear,
   traces_congr h.patch .refl (h.low.rim .inner) (ht.rim _) e.inner .refl h.touch⟩

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem change {c'} (hc : s.Clear z c') (e : s.column.AirEq z (c .inner) (c' .inner)) :
    Sailing z a c' S :=
  ⟨h.patch, h.low, h.dry, h.laws, hc,
   traces_congr h.patch .refl (h.low.rim _) (h.low.rim _) .refl
     (weaken_airEq h.patch.sub e) h.touch⟩

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
theorem ready : G#.Ready P# (s.weight a) z S := Reel.ready h.laws h.dry.w h.dry.wq

omit [PagesTheory] [Layout] [LayoutBounds] in
theorem vacuum (i) : J#.Vacuum z W# (fog c i) := thin_vac h.patch (h.clear i)

section

omit [LayoutBounds]

theorem rim (i) : G#.Anchor P# J# z (S.rim i) (fog c i) ↔ s.Touch z S c i :=
  Reel.anchor_iff level h.patch (h.low.rim i) (h.vacuum i)

theorem anchor : G#.Anchor P# J# z S.inner (fog c .inner) :=
  (h.rim .inner).mpr h.touch

theorem oar : P#.SpoolEq z (G#.flow P# (read S)) (oar a (fog c .inner) S) :=
  (Reel.drive_iff level h.patch h.ready).mpr ⟨h.laws, h.anchor.flux⟩

theorem same {y g} (br : G#.Branch P# z S)
    (b : Placed a (fog c .inner) g y T') (e : P#.SpoolEq z y (read S)) :
    s.Seq z T' S := by
  refine Reel.unique shape h.patch (b.ready.mono h.patch.sub) h.ready (b.branch.mono h.patch.sub)
    br .refl ((Page.SpoolEq.of_eq b.read).trans e) fun eq => ?_
  rw [b.built.pi]
  refine Page.Base.trans ?_ h.anchor.pressure.symm
  exact (AirEq.refl.b_congr h.patch .refl (b.low.rim .inner) (h.low.rim .inner) eq).sub .refl

end

end Sailing

omit [LayoutBounds] in
theorem Placed.sails {y g} (h : Placed a (fog c .inner) g y S)
    (hz : P#.Patch z) (clear : s.Clear z c)
    (full : P#.SpoolEq z (G#.flow P# y) (oar a (fog c .inner) S)) :
    Sailing z a c S := by
  rw [← h.read] at full
  obtain ⟨laws, flux⟩ := (Reel.drive_iff level hz (h.ready.mono hz.sub)).mp full
  exact ⟨hz, h.low, ⟨.of_eq h.built.w, .of_eq h.built.wq⟩, laws, clear,
    (Reel.anchor_iff level hz (h.low.rim _) (thin_vac hz (clear .inner))).mp
      ⟨.of_eq h.built.pi, flux⟩⟩

/-! ## Jumps -/

/-- Potential jump. -/
def jp (c : s.Atmosphere) := J#.tr (fog c .outer).φ - J#.tr (fog c .inner).φ

/-- Flux jump. -/
def jf (c : s.Atmosphere) := J#.N W# (fog c .outer).v - J#.N W# (fog c .inner).v

/-- Target rate of potential jump. -/
def jr (S : s.Tale) (c) := G#.jRate J# S (fog c)
def d0 (S : s.Tale) (c) := G#.d0 P# J# S (fog c)
def d1 (S : s.Tale) (c) := G#.d1 J# S (fog c)

def fuse (f g : s.Ground) := f + P#.dx (W#.R * g)

def target (S : s.Tale) (c) := G#.d P# J# S (fog c)

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] [PagesTheory] in
theorem target_eq (S : s.Tale) (c) : target S c = fuse (d0 S c) (d1 S c) := rfl

omit [PagesTheory] [Params] [FarApart] [EmissionCurve]
  [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem jp_eq (c : s.Atmosphere) : s.weaken (s.jumpP c) = jp c := by
  rw [Segment.jumpP, map_sub, weak_pot, weak_pot]; rfl

omit [PagesTheory] [Layout] [LayoutBounds] in
theorem jf_eq (c : s.Atmosphere) : s.weaken (s.jumpF c) = jf c := by
  rw [Segment.jumpF, map_sub, weak_flux, weak_flux]; rfl

omit [LayoutBounds] in
/-- Outer traces are equivalent to potential-rate and flux jump matches. -/
theorem Sailing.outer (h : Sailing z a c S) : s.Touch z S c .outer ↔
    P#.Base z (P#.dt (jp c)) (jr S c) ∧ P#.Base z (jf c) (target S c) := by
  rw [← h.rim]
  unfold jp jf jr target
  have vol := (h.ready.rises h.patch.sub).2
  change G#.Anchor P# J# z S.outer _ ↔ _
  with_reducible exact Reel.outer_iff (w := fog c) level h.patch vol h.anchor

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
  [Layout] [LayoutBounds] [PagesTheory] in
theorem jp_congr (hz : z ⊆ P#.dom) {c'} (e : s.Aeq z c c') : P#.Base z (jp c) (jp c') :=
  ((weaken_airEq hz (e _)).φ.tr hz).sub ((weaken_airEq hz (e _)).φ.tr hz)

omit [Params] [FarApart] [EmissionCurve.Props] [LayoutBounds] in
theorem d_congr (hz : P#.Patch z) (l : s.Low S) (l' : s.Low T')
    (e : s.Seq z S T') {c'} (ec : s.Aeq z c c') :
    P#.Base z (d0 S c) (d0 T' c') ∧ P#.Base z (d1 S c) (d1 T' c') := by
  have G i := (weaken_airEq hz.sub (ec i)).G hz (Page.WallEq.refl (f := W#))
    (l.rim i) (l'.rim i) (e.rim i).h
  have K i := (weaken_airEq hz.sub (ec i)).K hz (Page.WallEq.refl (f := W#))
    (l.rim i) (l'.rim i) (e.rim i).h
  exact ⟨((e.film.m.total hz.sub).dt hz).add (((G .outer).sub (G .inner)).da hz),
    Page.Base.refl.mul ((K .outer).sub (K .inner))⟩

/-- Feeds estimates on both pieces (`d0`, `d1`) of the flux jump. The
potential rate requires extra control from the sheet solver on the pressure
drop across the sheet. -/
structure Light (p : Pin s) (S : s.Tale) (c : s.Atmosphere) : Prop where
  low : s.Low S
  height (i) : Bill p (S.rim i).h sinks
  wind (i) : Breeze p (fog c i)
  m : Bill p S.film.m (scalePowerNorm (-2))

omit [LayoutBounds] in
theorem Placed.light {y g} (h : Placed a (fog c .inner) g y S)
    (hp : p.grade = g) (w : ∀ i, Breeze p (fog c i)) : Light p S c :=
  ⟨h.low, h.height hp, w, h.dens hp⟩

omit [Scale] [Params] [FarApart] [EmissionCurve]
  [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem as_inner {B L : Type} (S : Story B L) : S.inner = S.rim .inner := rfl

omit [PagesTheory] [LayoutBounds] in
theorem Light.zero (h : Light p S c) : Bill p (d0 S c) (cost (-2.1)) := by
  have b i := (h.wind i).G (h.low.rim i) (h.height i) sinks_reach.le
  exact (h.m.total.dt.add ((b .outer).sub' (b .inner)).da).mono (by trop [p.facts])

omit [PagesTheory] [LayoutBounds] in
theorem Light.one (h : Light p S c) : Bill p (d1 S c) (cost (-2.1)) := by
  have b i := (h.wind i).K (h.low.rim i) (h.height i) sinks_reach.le
  exact (p.ri.mul ((b .outer).sub' (b .inner))).mono (by trop [p.facts])

theorem Placed.rate {y g} (h : Placed a (fog c .inner) g y S)
    (hp : p.grade = g) (w : ∀ i, Breeze p (fog c i)) :
    Bill p (jr S c) (cost (-2.1) / p.time) := by
  have b i := (w i).bern (h.low.rim i) (h.height hp i)
  rw [jr, Reel.jRate, h.built.po, add_sub_cancel_left]
  exact (((b .outer).sub' (b .inner)).sub (h.source hp).total).mono (by trop [p.facts])

end HarmonicTransfer.ThroughLayer.Bow

end

end OAI.MathematicalPhysics.NavierStokes
