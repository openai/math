module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Zone
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Neck
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets

/-!
# Ring uniqueness and quantitative vacuum determination

## Looking at a point of the neck

The transversal on this patch is exactly radial. Chop the column
equations down to pointwise scalar relations.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer.Bow
open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack
variable [Scale]
-- Common background assumptions for this estimate.
open Column

namespace Eye

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
variable {x : Face}

def base (x : Face) : 𝓒 := EmissionCurve.r x.1.2
def X (x : Face) : 𝓒 := (dirDerivWithin univ 1 EmissionCurve.r x.1.2 : 𝓡)
def Z (x : Face) : 𝓒 := (dirDerivWithin univ 1 EmissionCurve.z x.1.2 : 𝓡)

def R (x : Face) (h : 𝓒) := base x + h

omit [FarApart] in
theorem norm_R (hx : Core x.1.2) {h} (hh : ‖h‖ ≤ reach) : ‖R x h‖ = 1 := by
  have n : ‖base x‖ = 1 := (norm_algebraMap' _ _).trans hx.norm_r
  rw [R]; trop [n, hh]

omit [FarApart] in
theorem norm_Z (hx : Core x.1.2) : ‖Z x‖ = 1 := by
  have n := EmissionCurve.norm_g x.1.2
  rw [EmissionCurve.g, hx.nr, hx.nz, zero_mul, sub_zero, one_mul] at n
  rw [Z, norm_algebraMap', n]

theorem norm_X (hx : Core x.1.2) : ‖X x‖ ≤ scalePowerNorm (-0.8) := by
  rw [X, norm_algebraMap']
  have k := (EmissionCurve.symbol_r.dx.jet x.1.2).norm
  trop [k, hx.norm_r]

/-- Geometry as seen by evaluation. -/
structure Look (x : Face) {A : Type} [CommRing A] (w : Wall A)
    (d : A → A) (e : A →+* 𝓒) : Prop where
  nr : e w.nr = 1
  nz : e w.nz = 0
  base : e w.R = Eye.base x
  slope : e (d w.R) = X x
  axial : e (d w.Z) = Z x
  nr0 : e (d w.nr) = 0
  nz0 : e (d w.nz) = 0

namespace Look
variable {A : Type} [CommRing A] {w : Wall A} {d : A → A} {e : A →+* 𝓒}
variable (l : Look x w d e) (h : A)
include l

section

omit [Params] [FarApart] [EmissionCurve.Props]

theorem r : e (w.r h) = R x (e h) := by
  simp only [Wall.r, map_add, map_mul, l.nr, mul_one, l.base, R]

theorem er : e (w.er d h) = X x := by
  simp only [Wall.er, map_add, map_mul, l.nr0, mul_zero, add_zero, l.slope]

theorem ez : e (w.ez d h) = Z x := by
  simp only [Wall.ez, map_add, map_mul, l.nz0, mul_zero, add_zero, l.axial]

theorem g : e (w.g d h) = Z x := by
  simp only [Wall.g, map_sub, map_mul, l.nr, l.nz, zero_mul, sub_zero, one_mul, l.ez]

end

variable (v : Trip A)

section

omit [Params] [FarApart] [EmissionCurve.Props]

theorem normal : e (w.normal v) = e v.r := by
  simp only [Wall.normal, map_add, map_mul, l.nr, l.nz, zero_mul, add_zero, one_mul]

theorem fluxX : e (w.fluxX h v) = R x (e h) * e v.z := by
  simp only [Wall.fluxX, map_mul, map_sub, l.nr, l.nz, zero_mul, sub_zero, one_mul, l.r]

theorem fluxA : e (w.fluxA d h v) = Z x * e v.a := by
  simp only [Wall.fluxA, map_mul, l.g]

theorem fluxH : e (w.fluxH d h v) =
    R x (e h) * (Z x * e v.r - X x * e v.z) := by
  simp only [Wall.fluxH, map_mul, map_sub, l.ez, l.er, l.r]

end

end Look

variable {b : Tile Face} [EmissionCurve.Fits b]

omit [Params] [FarApart] [EmissionCurve.Props] in
private theorem zero {t : 𝓡} {f : 𝓡 → 𝓡} (ht : Core t) (c)
    (hf : ∀ y, Core y → f y = c) : dirDerivWithin univ 1 f t = 0 := by
  have e := Filter.eventually_of_mem (broad_core.isOpen.mem_nhds ht) hf
  exact (cds_congr_nhds e [1]).trans (dirDerivWithin_const c _)

omit [FarApart] in
theorem look (h : Core x.1.2) (hx : x ∈ b.dom) :
    Look x (EmissionCurve.surface b) (TrigonometricField.pd Face.ex) (TrigonometricField.ev x) where
  nr := ((EmissionCurve.stamp_nr b).apply hx).trans
    (show (EmissionCurve.nr x.1.2 : 𝓒) = _ by rw [h.nr, map_one])
  nz := ((EmissionCurve.stamp_nz b).apply hx).trans
    (show (EmissionCurve.nz x.1.2 : 𝓒) = _ by rw [h.nz, map_zero])
  base := (EmissionCurve.stamp_R b).apply hx
  slope := (EmissionCurve.stamp_R b).dz.apply hx
  axial := (EmissionCurve.stamp_Z b).dz.apply hx
  nr0 := ((EmissionCurve.stamp_nr b).dz.apply hx).trans (by
    change (algebraMap 𝓡 𝓒) (dirDerivWithin univ 1 EmissionCurve.nr x.1.2) = _
    rw [zero h 1 (fun _ k => k.nr), map_zero])
  nz0 := ((EmissionCurve.stamp_nz b).dz.apply hx).trans (by
    change (algebraMap 𝓡 𝓒) (dirDerivWithin univ 1 EmissionCurve.nz x.1.2) = _
    rw [zero h 0 (fun _ k => k.nz), map_zero])

local notation "J#" => Column.fld b Face.et Face.ex Face.ea

/-- One collar point with neck geometry. -/
structure Site (b : Tile Face) (x : Face) (y : 𝓡) : Prop where
  core : Core x.1.2
  mem : (x, y) ∈ b.sky.dom

namespace Site

variable {y : 𝓡} (h : Site b x y)

include h

omit [FarApart] in
theorem look : Look x (J#.wall (EmissionCurve.surface b)) J#.dx (Column.ev J# x y) := by
  have e (f : TrigonometricField b) : Column.ev J# x y (J#.lift f) = TrigonometricField.ev x f :=
    fld_lift Face.et Face.ex Face.ea f h.mem
  have d (f : TrigonometricField b) : Column.ev J# x y (J#.dx (J#.lift f)) =
    TrigonometricField.ev x (TrigonometricField.pd Face.ex f) := by
    change Column.ev J# x y (TrigonometricField.pd (Face.ex, 0) (TrigonometricField.fst f)) = _
    rw [TrigonometricField.pd_fst]
    exact e _
  have l := Eye.look h.core h.mem.1
  exact ⟨(e _).trans l.nr, (e _).trans l.nz, (e _).trans l.base,
    (d _).trans l.slope, (d _).trans l.axial, (d _).trans l.nr0, (d _).trans l.nz0⟩

omit [Params] [FarApart] [EmissionCurve.Props] [EmissionCurve.Fits b] in
theorem H : Column.ev J# x y J#.H = y := fld_H _ _ _ h.mem

omit [EmissionCurve.Fits b] [FarApart] in
theorem radius : ‖R x y‖ = 1 := norm_R h.core (by
  rw [norm_algebraMap']; exact le_of_lt h.mem.2)

section

omit [FarApart]

theorem fluxX (v : Trip (TrigonometricField b.sky)) :
    J#.fluxX (EmissionCurve.surface b) v (x, y) = R x y * v.z (x, y) := by
  simpa only [h.H] using! h.look.fluxX J#.H v

theorem fluxA (v : Trip (TrigonometricField b.sky)) :
    J#.fluxA (EmissionCurve.surface b) v (x, y) = Z x * v.a (x, y) :=
  h.look.fluxA J#.H v

theorem fluxH (v : Trip (TrigonometricField b.sky)) :
    J#.fluxH (EmissionCurve.surface b) v (x, y) = R x y * (Z x * v.r (x, y) - X x * v.z (x, y)) := by
  simpa only [h.H] using! h.look.fluxH J#.H v

end

variable {z : Set Face} {v : Air (TrigonometricField b.sky)}
variable (vac : (Column.fld b Face.et Face.ex Face.ea).Vacuum z (EmissionCurve.surface b) v)
variable (hx : x ∈ z)
include vac hx

section

omit [FarApart]

theorem gh : J#.dh v.φ (x, y) = v.v.r (x, y) :=
  (vac.gh _ hx _ h.mem.2).trans (h.look.normal _)

theorem gx : J#.dx v.φ (x, y) = X x * v.v.r (x, y) + Z x * v.v.z (x, y) := by
  refine (vac.gx _ hx _ h.mem.2).trans ?_
  simp only [map_add, map_mul, h.look.er, h.look.ez]
  rfl

theorem ga : J#.da v.φ (x, y) = R x y * v.v.a (x, y) := by
  refine (vac.ga _ hx _ h.mem.2).trans ?_
  simp only [map_mul, h.look.r, h.H]
  rfl

end

end Site
end Eye

/-!
## Vacuum Cauchy estimate through the neck

A quantitative determination principle: potential and radial velocity
(or collar flux) on one sample height determine the whole collar.
First bound the potential using the radial velocity and the sample;
next use horizontal derivatives of the potential. Also, variation
of collar flux in height is small by divergence. Together these give
a contraction on simultaneous bounds.
-/

open Eye

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
variable {x : Face}
variable {s : Segment}

namespace Fen

/-- Small through a collar. -/
def Modest (z : Set Face) (f : TrigonometricField s.skin.sky) (A : ℝ) :=
  ∀ x ∈ z, ∀ y ∈ heightTile.dom, ‖f (x, y)‖ ≤ A

abbrev Dry (z : Set Face) (v : s.Sky) (A : ℝ) :=
  Airwise (Modest z · A) v

/-- Subcollar. No need for openness, or stability in time. -/
structure Patch (s : Segment) (z : Set Face) : Prop where
  sub : z ⊆ s.zone Core
  stable : ∀ x ∈ z, ∀ u v : 𝓡, ‖u‖ ≤ ‖K‖⁻¹ → ‖v‖ ≤ ‖K‖⁻¹ →
    x + ((0, u), v) ∈ z

variable {z : Set Face} {f : TrigonometricField s.skin.sky} {A H : ℝ} {y : 𝓡}

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem zone {r} (hr : Broad r) (sub : s.zone r ⊆ s.zone Core) : Patch s (s.zone r) where
  sub := sub
  stable x hx u v hu _ := by
    refine ⟨s.skin_mem.mpr ?_, hr ?_ hx.2⟩
    · change x.1.1 + 0 ∈ s.tile.dom
      rw [add_zero]; exact hx.1.1.1
    · change ‖x.1.2 + u - x.1.2‖ ≤ _
      rw [add_sub_cancel_left]
      exact hu.trans (by trop [])

variable (p : Patch s z)
include p

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem Patch.site (hx : x ∈ z) (hy : y ∈ heightTile.dom) : Site s.skin x y :=
  ⟨(p.sub hx).2, (p.sub hx).1, hy⟩

omit [Params] [FarApart] [EmissionCurve.Props] in
private theorem free {u v w : 𝓡} (hu : ‖u‖ ≤ ‖K‖⁻¹) (hv : ‖v‖ ≤ ‖K‖⁻¹)
    (hw : ‖w‖ < reach) :
    TrigonometricField.SafeDir (z ×ˢ heightTile.dom) f (((0, u), v), w) := by
  have k : ‖(0 : 𝓡)‖ ≤ ‖K‖⁻¹ := by trop []
  refine .cap (fun _ h => ⟨(p.sub h.1).1, h.2⟩) ⟨⟨⟨k, hu⟩, hv⟩, hw⟩ (fun x hx t ht hd => ⟨?_, hd.2⟩)
  change x.1 + ((t * 0, t * u), t * v) ∈ z
  rw [mul_zero]
  exact p.stable _ hx.1 _ _ (by trop [hu, ht]) (by trop [hv, ht])

omit p [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
private theorem easy (h : Modest z f A) {v : Face × 𝓡}
    {r : 𝓡} (hr : 0 < ‖r‖) (hv : TrigonometricField.SafeDir (z ×ˢ heightTile.dom) f (r⁻¹ • v)) :
    Modest z (TrigonometricField.pd v f) (‖r‖ * A) := by
  intro x hx y hy
  have k : ‖TrigonometricField.pd (r⁻¹ • v) f (x, y)‖ ≤
    A := hv [] A (fun _ e => h _ e.1 _ e.2) _ ⟨hx, hy⟩
  rw [TrigonometricField.pd_smul_dir, TrigonometricField.smul_apply, norm_smul, norm_inv] at k
  exact (inv_mul_le_iff₀ hr).mp k

namespace Modest

variable (h : Modest z f A)
include h

section

omit [Params] [FarApart] [EmissionCurve.Props]

theorem dx : Modest z (s.column.dx f) (‖K‖ * A) := by
  refine easy h (v := (Face.ex, 0)) (by trop []) ?_
  rw [show K⁻¹ • (Face.ex, (0 : 𝓡)) = (((0, K⁻¹), 0), 0) by simp [Face.ex]]
  exact free p (by trop []) (by trop []) (by trop [])

theorem da : Modest z (s.column.da f) (‖K‖ * A) := by
  refine easy h (v := (Face.ea, 0)) (by trop []) ?_
  rw [show K⁻¹ • (Face.ea, (0 : 𝓡)) = (((0, 0), K⁻¹), 0) by simp [Face.ea]; rfl]
  exact free p (by trop []) (by trop []) (by trop [])

theorem dh : Modest z (s.column.dh f) (‖emissionTimescale‖ * A) := by
  refine easy h (v := (0, 1)) (by trop []) ?_
  rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  exact free p (by trop []) (by trop []) (by trop [])

end

end Modest

omit p [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
theorem height_gap {z y} (hy : y ∈ heightTile.dom) (hz : z ∈ heightTile.dom) :
    ‖z - y‖ < reach := um_sub_lt hz hy

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem vary (h : Modest z (s.column.dh f) A) (hx : x ∈ z)
    {b} (hb : b ∈ heightTile.dom) (hy : y ∈ heightTile.dom) :
    ‖f (x, y) - f (x, b)‖ ≤ ‖y - b‖ * A := by
  have stay r (hr : r ∈ uIcc b y) : r ∈ heightTile.dom :=
    um_pass_lt ((col_step hr).trans_lt (height_gap hb hy)) hb
  have mem r hr := (p.site hx (stay r hr)).mem
  exact (f.reg.comp ((RegularOn.const x).prod .id) (fun _ => mem _)).ni.norm_sub_le'
    (f' := fun r => s.column.dh f (x, r))
    (fun r hr => (f.along ((hasDerivAt_const r x).prodMk (hasDerivAt_id r))
      (mem r hr)).hasDerivWithinAt)
    (fun r hr => h x hx r (stay r hr))

omit p

abbrev ratio : ℝ := reach * ‖K‖

abbrev out (v : s.Sky) := s.column.fluxH s.surface v.v

/-- Given a bound H through the collar, we can improve it at some
height, for potential and one radial quantity. -/
def Sampling (z : Set Face) (v : s.Sky) (A : ℝ) :=
  ∀ H, A ≤ H → Dry z v H →
  ∀ x ∈ z, ∃ y ∈ heightTile.dom,
    ‖v.φ (x, y)‖ ≤ max (A / ‖K‖) (reach * H) ∧
    (‖v.v.r (x, y)‖ ≤ max A (ratio * H) ∨
      ‖out v (x, y)‖ ≤ max A (ratio * H))

variable {v : s.Sky}

namespace Dry
variable (h : Dry z v H)
include h p

private theorem radial (hx : x ∈ z) (hy : y ∈ heightTile.dom)
    {M : ℝ} (m : ratio * H ≤ M) : ‖v.v.r (x, y)‖ ≤ M ↔ ‖out v (x, y)‖ ≤ M := by
  have e := p.site hx hy
  rw [out, e.fluxH, norm_mul, e.radius, one_mul]
  have q : ‖Eye.X x * v.v.z (x, y)‖ ≤ M := by trop [h.z _ hx _ hy, m, norm_X e.core]
  constructor <;> intro k <;> trop [q, k, norm_Z e.core]

theorem radial_modest : Modest z (out v) H :=
  fun _ hx _ hy => (h.radial p hx hy (by trop [h.r _ hx _ hy])).mp (h.r _ hx _ hy)

variable (vac : s.column.Vacuum z s.surface v)
include vac

omit [FarApart] in
private theorem potential : Modest z (s.column.dh v.φ) H := fun _ hx _ hy => by
  rw [(p.site hx hy).gh vac hx]
  exact h.r _ hx _ hy

omit [FarApart] in
private theorem div : Modest z (s.column.dh (out v)) (‖K‖ * H) := by
  let f := s.column.fluxX s.surface v.v
  let g := s.column.fluxA s.surface v.v
  have k : Modest z f H := fun _ hx _ hy => by
    unfold f
    have e := p.site hx hy
    rw [e.fluxX, norm_mul, e.radius, one_mul]
    exact h.z _ hx _ hy
  have l : Modest z g H := fun _ hx _ hy => by
    unfold g
    have e := p.site hx hy
    rw [e.fluxA, norm_mul, norm_Z e.core, one_mul]
    exact h.ang _ hx _ hy
  intro x hx y hy
  have e : s.column.dh (out v) (x, y) + s.column.dx f (x, y) + s.column.da g (x, y) = 0 :=
    vac.div _ hx _ hy
  rw [add_assoc, ← eq_neg_iff_add_eq_zero] at e
  rw [e, norm_neg]
  exact um_add (k.dx p _ hx _ hy) (l.da p _ hx _ hy)

private theorem improve (test : Sampling z v A) (an : 0 ≤ A) (ah : A ≤ H) :
    Dry z v (max A (ratio * H)) := by
  have pot : Modest z v.φ (max (A / ‖K‖) (reach * H)) := by
    intro x hx y hy
    obtain ⟨b, hb, m, _⟩ := test H ah h x hx
    have d := vary p (h.potential p vac) hx hb hy
    trop [d, height_gap hb hy, m, an, ah]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact (pot _ hx _ hy).trans (by trop [an, ah])
  · intro x hx y hy
    obtain ⟨b, hb, _, m⟩ := test H ah h x hx
    rw [h.radial p hx hb (le_max_right ..), or_self] at m
    rw [h.radial p hx hy (le_max_right ..)]
    have d := vary p (h.div p vac) hx hb hy
    trop [d, height_gap hb hy, m, an, ah]
  · intro x hx y hy
    have k := pot.dx p x hx y hy
    have e := p.site hx hy
    rw [e.gx vac hx] at k
    trop [k, norm_X e.core, norm_Z e.core, h.r _ hx _ hy, an, ah]
  · intro x hx y hy
    have k := pot.da p x hx y hy
    have e := p.site hx hy
    rw [e.ga vac hx] at k
    trop [k, e.radius, an, ah]

end Dry

include p

theorem estimate (vac : s.column.Vacuum z s.surface v)
    (test : Sampling z v A) (an : 0 ≤ A) : Dry z v A := by
  let fees := {H | A ≤ H ∧ Dry z v H}
  have modest {f : TrigonometricField s.skin.sky} (hf : ‖f‖ ≤ ‖v‖) : Modest z f (max A ‖v‖) :=
    fun _ hx _ hy => (f.jet (p.site hx hy).mem).norm.trans (hf.trans (le_max_right ..))
  have ex : fees.Nonempty :=
    ⟨_, le_max_left .., (air_norm_le.mp le_rfl).mono fun _ => modest⟩
  have floor := le_csInf ex (fun _ h => h.1)
  have bdd : BddBelow fees := ⟨A, fun _ h => h.1⟩
  have h : Dry z v (sInf fees) :=
    ⟨fun x hx y hy => le_csInf ex (fun _ h => h.2.φ x hx y hy),
      fun x hx y hy => le_csInf ex (fun _ h => h.2.r x hx y hy),
      fun x hx y hy => le_csInf ex (fun _ h => h.2.z x hx y hy),
      fun x hx y hy => le_csInf ex (fun _ h => h.2.ang x hx y hy)⟩
  have k := csInf_le bdd ⟨le_max_left .., h.improve p vac test an floor⟩
  have e : sInf fees = A := by trop [floor, k, an]
  rwa [e] at h

variable {a b : s.Sky}

omit p [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
private theorem eq {g : TrigonometricField s.skin.sky} (h : Modest z (f - g) 0) :
    s.column.Over z f g :=
  fun _ hx _ hy => sub_eq_zero.mp (norm_le_zero_iff.mp (h _ hx _ hy))

theorem coincide (va : s.column.Vacuum z s.surface a) (vb : s.column.Vacuum z s.surface b)
    (test : Sampling z (a - b) 0) : s.column.AirEq z a b :=
  let h := estimate p (va.sub vb) test le_rfl
  ⟨eq h.φ, eq h.r, eq h.z, eq h.ang⟩

omit p

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
theorem pot_sub (a b : s.Sky) : s.pot (a - b) = s.pot a - s.pot b :=
  map_sub s.column.tr a.φ b.φ

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem flux_sub (a b : s.Sky) : s.flux (a - b) = s.flux a - s.flux b :=
  map_sub (s.column.NMap s.surface) a.v b.v

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
theorem pot_at (v : s.Sky) (hx : x ∈ s.skin.dom) : s.pot v x = v.φ (x, 0) :=
  fld_tr _ _ _ _ hx

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem flux_at (v : s.Sky) (hx : x ∈ s.skin.dom) : s.flux v x = out v (x, 0) :=
  fld_tr _ _ _ _ hx

include p in
theorem reference (va : s.column.Vacuum z s.surface a) (vb : s.column.Vacuum z s.surface b)
    (test : ∀ H, 0 ≤ H → Dry z (a - b) H → ∀ x ∈ z,
      ‖s.pot a x - s.pot b x‖ ≤ reach * H ∧ ‖s.flux a x - s.flux b x‖ ≤ ratio * H) :
    s.column.AirEq z a b := by
  refine coincide p va vb (fun H hn h x hx => ?_)
  obtain ⟨t, f⟩ := test H hn h x hx
  rw [← TrigonometricField.sub_apply, ← pot_sub, pot_at _ (p.sub hx).1] at t
  rw [← TrigonometricField.sub_apply, ← flux_sub, flux_at _ (p.sub hx).1] at f
  exact ⟨_, height_zero, t.trans (le_max_right ..), Or.inr (f.trans (le_max_right ..))⟩

/-- Ring uniqueness. -/
theorem collar : CollarLaw where
  ring {s} z hz stable {a b} va vb data := by
    refine coincide ⟨hz, stable⟩ va vb (fun H _ _ x hx => ?_)
    obtain ⟨t, r⟩ := data x hx
    let y := 1 - EmissionCurve.r x.1.2
    have m : y ∈ heightTile.dom := (hz hx).2.offset.trans_lt (by trop [])
    have t0 : (a - b).φ (x, y) = 0 := sub_eq_zero.mpr t
    have r0 : (a - b).v.r (x, y) = 0 := sub_eq_zero.mpr r
    exact ⟨y, m, by rw [t0]; trop [], Or.inl (by rw [r0]; trop [])⟩

end Fen
end HarmonicTransfer.ThroughLayer.Bow

end

end OAI.MathematicalPhysics.NavierStokes
