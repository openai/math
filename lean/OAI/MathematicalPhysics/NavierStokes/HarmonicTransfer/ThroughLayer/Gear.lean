module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.TransferringLayerEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.EquationTransfer
import OAI.Analysis.AsymptoticField.DirectionalDerivative

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer

open Analysis.AsymptoticField FiberEquations Story
open scoped FastPack FastEnds

/-- Old meridian parameter has derivative `j` (reciprocal `k`) in the new one;
old graph height equals new graph height plus `offset`. -/
structure GaugeCoeffs (R : Type) where
  j : R
  k : R
  offset : R

namespace GaugeCoeffs

inductive Kind | scalar | height | speed | mass

def baseKind : BaseVar → Kind
  | .h _ => .height
  | _ => .scalar

def cellKind : CellVar → Kind
  | .u => .speed
  | .wx => .speed
  | .m => .mass
  | .h => .height
  | _ => .scalar

variable {R S : Type} (c : GaugeCoeffs R)

def via (f : R → S) := GaugeCoeffs.mk (f c.j) (f c.k) (f c.offset)

variable [CommRing R]

def flip := GaugeCoeffs.mk c.k c.j (-c.offset)

/-- Action on the value of a field (old to new).
`speed` includes both along-meridian velocity and the meridian
component of a contravariant field; `mass` the volume density. -/
def act : Kind → R → R
  | .height => fun x => x - c.offset
  | .speed => (c.k * ·)
  | .mass => (c.j * ·)
  | .scalar => id

theorem undo (e : c.j * c.k = 1) (v x) : c.flip.act v (c.act v x) = x := by
  have d := (mul_comm ..).trans e
  cases v <;> simp only [act, flip, sub_neg_eq_add, sub_add_cancel, ← mul_assoc, e, d, one_mul, id]

theorem undo' (e : c.j * c.k = 1) (v x) : c.act v (c.flip.act v x) = x := by
  simpa only [flip, neg_neg] using c.flip.undo ((mul_comm ..).trans e) v x

theorem via_act [CommRing S] (f : R →+* S) (v x) :
    f (c.act v x) = (c.via f).act v (f x) := by
  cases v <;> simp [via, act]

end GaugeCoeffs

open GaugeCoeffs
variable [Scale] {s : Segment}

/-- Change of coordinates on a segment's flimsy tile;
`map` takes new to old. -/
structure Gear (s : Segment) where
  map : Face → Face
  maps : s.flimsy.Maps s.flimsy map
  c : GaugeCoeffs s.Ground
  inv : c.j * c.k = 1

namespace Gear

section

variable (g : Gear s)

abbrev lane (x : Lane) : Lane := ((g.map x.1.1, x.1.2), x.2)

theorem maps_lane : s.flimsy.qSlab.Maps s.flimsy.qSlab g.lane :=
  (g.maps.comp_fst.prodMk .snd).comp_fst.prodMk .snd

abbrev lifted : GaugeCoeffs s.Bulk := g.c.via liftF

abbrev base (f) := TrigonometricField.pull g.maps f

abbrev layer := stripMap (TrigonometricField.pull g.maps_lane)

def turn (t : s.Tale) : s.Tale := ofParts
  (fun v => g.c.act (baseKind v) (g.base (t.base v)))
  (fun n => g.lifted.act (cellKind n) (g.layer (t.cell n)))

abbrev value (x : Face) := g.c.via (TrigonometricField.ev x)

variable (t : s.Tale)

theorem turn_base (n) {x} (hx : x ∈ s.flimsy.dom) :
    (g.turn t).base n x = (g.value x).act (baseKind n) (t.base n (g.map x)) := by
  rw [turn, base_ofParts]
  refine (g.c.via_act (TrigonometricField.ev x) ..).trans ?_
  exact congrArg _ (TrigonometricField.pull_apply g.maps _ hx)

theorem lift (f : s.Ground) (b i) {x} (hx : x ∈ s.flimsy.qSlab.dom) :
    liftF f b i x = f x.1.1 := by
  rw [liftF_apply, TrigonometricField.fst_apply _ hx, TrigonometricField.fst_apply _ hx.1]

theorem turn_cell (n b i) {x} (hx : x ∈ s.flimsy.qSlab.dom) :
    (g.turn t).cell n b i x = (g.value x.1.1).act (cellKind n) (t.cell n b i (g.lane x)) := by
  have e : g.lifted.via (stripHom b i (TrigonometricField.ev x)) = g.value x.1.1 :=
    congr (congrArg₂ GaugeCoeffs.mk (lift _ b i hx) (lift _ b i hx)) (lift _ b i hx)
  rw [turn, cell_ofParts, ← e]
  refine (g.lifted.via_act (stripHom b i (TrigonometricField.ev x)) ..).trans ?_
  exact congrArg _ (TrigonometricField.pull_apply g.maps_lane _ hx)

/-- Structure required for Chronicle pullback. -/
def units : UnitsOf s.Ground := ⟨1, 1, g.c.j, g.c.k, g.c.offset⟩

abbrev page (s : Segment) (et) := fld s.flimsy et Face.ex Face.ea

open UnitsOf

private theorem units_cell (et n) :
    (g.units.story (page s et) t).cell n = g.lifted.flip.act (cellKind n) (t.cell n) := by
  simp only [units, story, UnitsOf.film, UnitsOf.thread, height, speed, UnitsOf.via,
    inv_one, one_mul, one_pow, one_smul]
  cases n <;> try rfl
  exact (sub_neg_eq_add ..).symm

private theorem units_base (et n) :
    (g.units.story (page s et) t).base n = g.c.flip.act (baseKind n) (t.base n) := by
  simp only [units, story, UnitsOf.rim, height, speed, inv_one, one_mul, one_pow, one_smul]
  cases n with
  | h i => cases i <;> exact (sub_neg_eq_add ..).symm
  | p i => cases i <;> rfl

def pull (src dst) (z : Set Face) : Pull (page s src) (page s dst) :=
  ⟨z, g.map, fun _ => AlgHom.id _ _⟩

theorem lifted_inv : g.lifted.j * g.lifted.k = 1 := by
  refine funext fun b => funext fun i => TrigonometricField.ext fun x hx => ?_
  change liftF g.c.j b i x * liftF g.c.k b i x = 1
  rw [lift _ _ _ hx, lift _ _ _ hx]
  exact congrArg (TrigonometricField.ev x.1.1) g.inv

theorem storyRel (src dst) {z : Set Face} (h : z ⊆ s.flimsy.dom) :
    (g.pull src dst z).StoryRel t (g.units.story (page s dst) (g.turn t)) := by
  apply Rel.of_all
  · intro n
    rw [units_cell, turn, cell_ofParts, g.lifted.undo g.lifted_inv]
    exact fun x hx b i y hy q hq =>
      (TrigonometricField.pull_apply g.maps_lane (t.cell n b i)
        (show ((x, y), q) ∈ s.flimsy.qSlab.dom from ⟨⟨h hx, hy⟩, hq⟩)).symm
  · intro n
    rw [units_base, turn, base_ofParts, g.c.undo g.inv]
    exact fun x hx => (TrigonometricField.pull_apply g.maps _ (h hx)).symm

private theorem analytic {R : Type} [NormedCommRing R] [NormedAlgebra 𝓡 R]
    [IsUltrametricDist R] {x : 𝓡 → R} (d : Disc x) (c : GaugeCoeffs R) (n) :
    Disc (fun z => c.act n (x z)) := by
  cases n with
  | height => exact d.sub (.const _)
  | scalar => exact d
  | speed | mass => exact (Disc.const _).mul d

theorem disc {p : 𝓡 → s.Tale} (h : Disc p) : Disc (fun z => g.turn (p z)) := by
  rw [disc_iff] at *
  simp only [turn, base_ofParts, cell_ofParts]
  exact ⟨fun n => analytic ((h.1 n).map (g.layer.restrictScalars 𝓡)) _ _,
    fun n => analytic ((h.2 n).map ((TrigonometricField.pull g.maps).restrictScalars 𝓡)) _ _⟩

end

/-! ## Equation change -/

open Set Filter
open scoped Topology

/-- Differential compatibility on `z`, with `src` the previous
chronicle time direction and `dst` the new one. -/
structure Adapts (g : Gear s) (src dst : Face) (z : Set Face) : Prop where
  open_zone : IsOpen z
  valid : z ⊆ s.flimsy.dom
  firm_t : ∀ x ∈ z, TrigonometricField.pd dst g.c.j x = 0
  firm_a : ∀ x ∈ z, TrigonometricField.pd Face.ea g.c.j x = 0
  firm_offset : ∀ x ∈ z, TrigonometricField.pd Face.ea g.c.offset x = 0
  t : ∀ x ∈ z, dirDerivWithin univ dst g.map x = src
  x : ∀ x ∈ z, ∃ k : 𝓡, g.c.k x = k ∧ dirDerivWithin univ (k • Face.ex) g.map x = Face.ex
  a : ∀ x ∈ z, dirDerivWithin univ Face.ea g.map x = Face.ea

variable {g : Gear s} {src dst : Face} {z : Set Face}

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] {a : Tile X}

private theorem pd {m} (mm : a.Maps a m) {f f' : TrigonometricField a}
    {x} (hx : x ∈ a.dom) (e : (fun y => f (m y)) =ᶠ[𝓝 x] f')
    {w v} (h : dirDerivWithin univ w m x = v) :
    TrigonometricField.pd v f (m x) = TrigonometricField.pd w f' x := by
  rw [TrigonometricField.pd_germ hx e.symm, ← h, dirDerivWithin_univ m]
  exact (f.pd_along (mm.cjetMap hx).reg.diff.hasFDerivAt (mm.mapsTo hx) w).symm

private theorem pd_smul (f : TrigonometricField a) (k : 𝓡) (v) (x) :
    TrigonometricField.pd (k • v) f x = k * TrigonometricField.pd v f x := by
  rw [TrigonometricField.pd_smul_dir, TrigonometricField.smul_apply, Algebra.smul_def]

end

private theorem dirDerivWithin_lane {x : Lane} (hx : x.1.1 ∈ s.flimsy.dom)
    {v w} (e : dirDerivWithin univ w g.map x.1.1 = v) (p q) :
    dirDerivWithin univ ((w, p), q) g.lane x = ((v, p), q) := by
  have i := HasRegularDerivAlongAt.id (x := x) (v := ((w, p), q))
  have j := (i.fst.fst.after g.map (g.maps.cjetMap hx).reg).of_eq e
  exact ((j.prod i.fst.snd).prod i.snd).eqn

namespace Adapts

variable (a : g.Adapts src dst z)

include a

private theorem base_pd {f f'} (h : (g.pull src dst z).Base f f')
    {x} (hx : x ∈ z) {v w} (e : dirDerivWithin univ w g.map x = v) :
    TrigonometricField.pd v f (g.map x) = TrigonometricField.pd w f' x :=
  pd g.maps (a.valid hx)
    (mem_of_superset (a.open_zone.mem_nhds hx) fun x hx => h x hx) e

private theorem layer_pd {f f'} (h : (g.pull src dst z).Layer f f')
    {x} (hx : x ∈ z) (b i) {y} (hy : y ∈ yBand.dom) {q} (hq : q ∈ qBand.dom)
    {v w} (e : dirDerivWithin univ w g.map x = v) (r) :
    TrigonometricField.pd ((v, 0), r) (f b i) ((g.map x, y), q) =
      TrigonometricField.pd ((w, 0), r) (f' b i) ((x, y), q) :=
  pd (x := ((x, y), q)) g.maps_lane ⟨⟨a.valid hx, hy⟩, hq⟩
    (mem_of_superset (((a.open_zone.prod yBand.tile.isOpen).prod qBand.tile.isOpen).mem_nhds
      (show ((x, y), q) ∈ _ from ⟨⟨hx, hy⟩, hq⟩))
      fun _ k => h _ k.1.1 b i _ k.1.2 _ k.2)
    (dirDerivWithin_lane (a.valid hx) e _ _)

theorem scales : (g.pull src dst z).Scales g.units where
  patch := ⟨a.open_zone, a.valid⟩
  valid := fun _ hx => g.maps.mapsTo (a.valid hx)
  len := one_ne_zero
  time := one_ne_zero
  inv x _ := congrArg (TrigonometricField.ev x) g.inv
  dt_J := a.firm_t
  da_J := a.firm_a
  da_shift := a.firm_offset
  dt h := by
    rw [show g.units.time = 1 from rfl, inv_one, one_smul]
    exact fun x hx => a.base_pd h hx (a.t x hx)
  dx {f f'} h x hx := by
    obtain ⟨k, ek, e⟩ := a.x x hx
    change TrigonometricField.pd Face.ex f (g.map x) = g.c.k x * TrigonometricField.pd Face.ex f' x
    rw [a.base_pd h hx e, pd_smul, ek]
  da h x hx := a.base_pd h hx (a.a x hx)
  dtL h := by
    rw [show g.units.time = 1 from rfl, inv_one, one_smul]
    exact fun x hx b i _ hy _ hq => a.layer_pd h hx b i hy hq (a.t x hx) 0
  dxL {f f'} h x hx b i y hy q hq := by
    have m : ((x, y), q) ∈ s.flimsy.qSlab.dom := ⟨⟨a.valid hx, hy⟩, hq⟩
    obtain ⟨k, ek, e⟩ := a.x x hx
    let v : Lane := ((Face.ex, 0), 0)
    change TrigonometricField.pd v (f b i) ((g.map x, y), q) =
      liftF g.c.k b i ((x, y), q) * TrigonometricField.pd v (f' b i) ((x, y), q)
    rw [lift _ _ _ m, ek, ← pd_smul, show k • v = ((k • Face.ex, 0), 0) by simp [v]]
    exact a.layer_pd h hx b i hy hq e _
  daL h x hx b i _ hy _ hq := a.layer_pd h hx b i hy hq (a.a x hx) 0
  dq h x hx b i _ hy _ hq :=
    a.layer_pd h hx b i hy hq (dirDerivWithin_zero_dir ..) 1

variable [PagesTheory]
variable {area : Set Face} (m : MapsTo g.map z area)
variable {w w' : Wall s.Ground} (b : (g.pull src dst z).WallRel w (g.units.wall w'))
variable {t : s.Tale}

include m b

theorem laws {p q} (e : (g.pull src dst z).Layer p q) (h : (page s src).Laws area w p t) :
    (page s dst).Laws z w' q (g.turn t) :=
  a.scales.laws m b (g.storyRel t src dst a.valid) (by
    simpa only [units, UnitsOf.accel, UnitsOf.speed, inv_one, mul_one, one_smul]) h

theorem meets {e} {u u' : Air s.Ground}
    (d : ∀ x ∈ z, u.via (TrigonometricField.ev (g.map x)) = u'.via (TrigonometricField.ev x))
    (h : (page s src).Meets area w (t.rim e) u.φ u.v) :
    (page s dst).Meets z w' ((g.turn t).rim e) u'.φ u'.v := by
  have r := g.storyRel t src dst a.valid
  refine a.scales.meets m b ?_ ?_ ?_ h
  · cases e with
    | inner => exact r.inner
    | outer => exact r.outer
  · simp only [units, UnitsOf.speed, inv_one, mul_one, one_smul]
    exact fun x hx => congrArg Air.φ (d x hx)
  · simp only [units, UnitsOf.speed, inv_one, mul_one, one_smul]
    exact ⟨fun x hx => congrArg (fun v => v.v.r) (d x hx),
      fun x hx => congrArg (fun v => v.v.z) (d x hx),
      fun x hx => congrArg (fun v => v.v.a) (d x hx)⟩

end Adapts
end Gear
end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
