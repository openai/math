module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.Valley
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Choral
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Common

/-!
# Boarding, vacuum comparison and solver conclusions

The end solver and a second solution in the cylinder should agree
across the valley—or at least on the belt. The first step is identifying
the story. To use our (local) uniqueness for the Picard update we will
need the second solution to fall into our solver's box on the belt,
at least using the weaker norm (coarse rates). This is done by
transportation estimates using smallness of the inner air and of
density; we also reuse much of the bare estimates of the end solver.

The second step is the vacuum comparison, restoring agreement of
outer air and matching of air to outer rim. This uses a rate
extraction lemma we prove first. Finally we output the end solver
results (Paper II A16, end dynamics and Schwarz comparison).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Algebraic identity for the vacuum comparison -/

namespace HarmonicTransfer.FiberEquations.Column
open Analysis.AsymptoticField
variable [Scale] {X B L C E : Type}
  [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing C] [NormedAlgebra 𝓒 C]
  [NormedCommRing E] (j : Column X B C E) (w : Wall B)

/-- Primitive of normal velocity through the graph displacement. -/
def twist (u : B) (v : Trip C) :=
  j.prim u ((j.wall w).normal v)

private def energy (u : B) (v : Trip C) := (v.via (j.eval u)).square

theorem K_sub (u : B) (v v' : Trip C) :
    j.K w u v - j.K w u v' = j.K w u (v - v') :=
  (map_sub ((j.prim u).comp (j.fluxXMap w)) v v').symm

theorem G_sub (u : B) (v v' : Trip C) :
    j.G w u v - j.G w u v' = j.G w u (v - v') :=
  (map_sub ((j.prim u).comp (j.fluxAMap w)) v v').symm

variable [NormedCommRing L] [NormedAlgebra 𝓒 L]
    [TopologicalSpace X] [NormedAlgebra 𝓒 E] [CompleteSpace B]
    (p : Page X B L E) [p.Sound] [j.Sound] [j.toTube.Sound] [j.Works p]

private theorem twist_dt {u : B} (low : ‖u‖ < reach) (v v' : Trip C) :
    j.b w u v - j.b w u v' + p.dt (j.twist w u (v - v')) =
      p.dt u * j.eval u ((j.wall w).normal (v - v')) -
        (2⁻¹ : 𝓒) • (j.energy u v - j.energy u v') := by
  have n : (j.wall w).normal (v - v') = (j.wall w).normal v - (j.wall w).normal v' :=
    map_sub (j.normalMap w) _ _
  unfold b energy twist
  have t : p.dt (j.twist w u (v - v')) = j.prim u (j.dt ((j.wall w).normal (v - v'))) + _ :=
    (j.pair p .time).prim low ((j.wall w).normal (v - v'))
  rw [← twist, t, n, map_sub j.dt, map_sub, smul_sub]
  abel

end HarmonicTransfer.FiberEquations.Column

/-! ## Boarding -/

namespace HarmonicTransfer.ThroughLayer.Bow
open Analysis.AsymptoticField Set FiberEquations
open scoped FastPack FastEnds
variable [Scale]

variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]
-- Common background assumptions for this final comparison.

variable {s : Segment}

local notation "G#" => reel s
local notation "P#" => s.page
local notation "J#" => s.weakColumn
local notation "W#" => s.weakSurface

variable [PagesTheory]
variable {c : EndCue} {S : s.Tale} {v : s.Atmosphere} {x : Face}

/-- A second solution, with coupling conditions. -/
structure Boarding (c : EndCue) (S : s.Tale) (v : s.Atmosphere) : Prop
    extends Ferry c.cord c.seed S v where
  cue : c.Valid
  tied : Tied c v

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory]

theorem outbound : s.zone Belt ⊆ s.zone Ends := fun _ h => ⟨h.1, h.2.2⟩

theorem inbound : s.zone Belt ⊆ s.zone Mid := fun _ h => ⟨h.1, h.2.1⟩

private theorem near (hx : x ∈ s.zone Belt) : s.zone Belt ∈ nhds x :=
  (crossing s).patch.isOpen.mem_nhds hx

end

omit [FarApart] [Layout] [LayoutBounds] [PagesTheory] in
theorem peg_ring (hx : x ∈ s.zone Belt) : (peg hx).rad = 1 := (into hx).2.1.norm_r

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
theorem peg_time (hx : x ∈ s.zone Belt) : (peg hx).time = tide x := rfl

namespace Boarding
variable (h : Boarding c S v)
include h

omit [Params] [FarApart] [EmissionCurve.Props] [PagesTheory] in
theorem belts : Sailing (s.zone Belt) c.cord v S :=
  h.sails.mono (crossing s).patch into

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem voyage : Sailing (s.zone Belt) c.cord (c.air s) S :=
  h.belts.change (clear h.cue (crossing s).patch.sub) (h.tied.inner.mono inbound)

omit [PagesTheory] in
theorem early (hx : x ∈ s.zone Belt) (he : x ∈ s.overlap) : Fits (peg hx) (read S) 1 :=
  ((incoming_fits (p := peg hx) h.cue.seed (downstream (into hx))).mono (by trop [])).via
    (((narrows s).inter (pool_overlap s)).patch.isOpen.mem_nhds ⟨into hx, he⟩) h.seedStory.read

omit [Params] [FarApart] [EmissionCurve.Props] [PagesTheory] in
theorem air (hx : x ∈ s.zone Belt) (i) : Breeze (peg hx) (fog (c.air s) i) :=
  breeze h.cue (downstream (into hx)) _

/-! ## Volume -/

private theorem flux (hx : x ∈ s.zone Belt) :
    Bill (peg hx) (P#.dt (read S).H) (sinks / tide x) := by
  have k := (h.air hx .inner).flux (h.low.rim .inner) (h.inner (into hx))
  rw [← peg_time hx]
  exact (((peg hx).ri.mul k).mono (by trop [(peg hx).facts])).via (near hx) h.voyage.oar.H

theorem water_level (hx : x ∈ s.zone Belt) : Bill (peg hx) (read S).H sinks := by
  refine sharpen hx broad_belt (fun _ hy _ => h.count (into hy)) (fun y hy _ => ?_)
  exact Flowing.bound
    ⟨hy.1,
     fun _ k e => ((h.early ((crossing s).back k hy) e).H.mono (one_mul _).le).jet.norm,
     fun _ k => stream_dt (h.flux ((crossing s).back k hy)).jet.norm⟩

theorem wall (hx : x ∈ s.zone Belt) (i) : Bill (peg hx) (S.rim i).h sinks :=
  (h.height (into hx) (h.water_level hx) (by trop []) (by trop [])).1 i

theorem displacement (hx : x ∈ s.zone Belt) : Bill (peg hx) S.film.h sinks :=
  (h.height (into hx) (h.water_level hx) (by trop []) (by trop [])).2

/-! ## Propagation through the layer -/

omit [PagesTheory] in
private theorem stream (hx : x ∈ s.zone Belt) {f M} (r : Reed)
    (k : Bill (peg hx) (P#.D S.film f) M) : Stream x (r.pull f) M := by
  have e := h.speed (into hx) r
  refine stream_of _ (cre (r.pull S.film.u x)) (cre (r.pull S.film.v x))
    ((norm_cre_le _).trans (e.1.trans (by trop [])))
    ((norm_cre_le _).trans (e.2.trans (by trop []))) ?_
  rw [TrigonometricField.ofReal_cre_apply (r.real h.real.u),
    TrigonometricField.ofReal_cre_apply (r.real h.real.v)]
  simpa only [Page.D, h.w0, zero_mul, add_zero, r.add,
    r.mul, r.dx, r.da, r.dt, TrigonometricField.add_apply,
    TrigonometricField.mul_apply] using! r.bill k

omit [PagesTheory] in
private theorem carry (hx : x ∈ s.zone Belt) {f : s.Bulk} {A M}
    (rough : ∀ y (hy : y ∈ s.zone Belt), Bill (peg hy) f M)
    (early : ∀ y (hy : y ∈ s.zone Belt), tide x ≤ tide y → y ∈ s.overlap → Bill (peg hy) f A)
    (along : ∀ y (hy : y ∈ s.zone Belt), tide x ≤ tide y →
      Bill (peg hy) (P#.D S.film f) (A / tide y)) :
    Bill (peg hx) f A := by
  refine sharpen_lanes hx broad_belt (fun y hy _ => rough y hy) (fun y hy e r => ?_)
  refine Flowing.bound ⟨hy.1, fun z k hz => ?_, fun z k => ?_⟩
  · have t := (crossing s).back k hy
    exact r.bill (p := peg t) (early z t (e ▸ k.tide_le hy.1) hz)
  · have t := (crossing s).back k hy
    exact h.stream t r (along z t (e ▸ k.tide_le hy.1))

omit [Params] [FarApart] [EmissionCurve.Props] [PagesTheory] in
private theorem material (hx : x ∈ s.zone Belt) {f g : s.Bulk} {A}
    (e : P#.Layer (s.zone Belt) (G#.along P# f) (g - G#.conv P# S f))
    (b : Bill (peg hx) g A) : Bill (peg hx) (P#.D S.film f) A := by
  rw [Reel.D_eq (g := reel s) h.w0]
  exact b.viaL (near hx) ((e.add .refl).right (sub_add_cancel ..))

/-! ## Momentum -/

private theorem pressure (hx : x ∈ s.zone Belt) :
    Bill (peg hx) (P#.dxL S.film.p) (Mild.sharp (peg hx)) ∧
    Bill (peg hx) (P#.daL S.film.p) (Mild.sharp (peg hx) * (peg hx).rad) := by
  have eq := (h.primitive.1.mono into).trans
    ((h.voyage.anchor.pressure.lift (crossing s).patch.sub).add .refl)
  have hf := (h.source (into hx)).mount.mono (show _ ≤ scalePowerNorm (-1.5) by trop [])
  have wa := h.air hx .inner
  have vac := h.voyage.vacuum .inner
  have low := h.low.rim .inner
  have j := h.wall hx .inner
  exact ⟨(wa.full_px low j (near hx) vac hf).viaL (near hx) (eq.dx (crossing s).patch),
    (wa.full_pa low j (near hx) vac hf).viaL (near hx) (eq.da (crossing s).patch)⟩

private theorem kick (hx : x ∈ s.zone Belt) :
    Bill (peg hx) (P#.D S.film (read S).w) (Mild.sharp (peg hx)) := by
  have e := h.voyage.oar.w
  rw [oar, Reel.drive_w h.w0 level] at e
  exact h.material hx e ((h.mild (into hx)).kick (h.displacement hx) (h.pressure hx).1)

private theorem turn (hx : x ∈ s.zone Belt) :
    Bill (peg hx) (P#.D S.film (read S).ell) (Mild.sharp (peg hx)) := by
  have e := h.voyage.oar.ell
  rw [oar, Reel.drive_ell h.w0 level] at e
  exact (h.material hx e ((h.mild (into hx)).turn (h.displacement hx) (h.pressure hx).2)).mono
    (by rw [peg_ring hx, mul_one])

private abbrev price (p : Pin s) := cost (-0.4) / p.time

omit h [Layout] [LayoutBounds] [PagesTheory] in
private theorem tide_back (hx : x ∈ s.zone Belt) {y} (hy : y ∈ s.zone Belt)
    (e : tide x ≤ tide y) :
    price (peg hy) ≤ price (peg hx) ∧ Mild.sharp (peg hy) ≤ price (peg hx) / tide y := by
  change (peg hx).time ≤ (peg hy).time at e
  rw [← peg_time hy]
  constructor <;> trop [(peg hx).facts, e]

private theorem axial (hx : x ∈ s.zone Belt) :
    Bill (peg hx) (read S).w (price (peg hx)) :=
  h.carry hx (M := cost 0.003)
    (fun _ hy => (h.w (into hy)).mono (by trop [(peg (into hy)).facts]))
    (fun _ hy e k => (h.early hy k).w.mono ((one_mul _).trans_le (tide_back hx hy e).1))
    (fun _ hy e => (h.kick hy).mono (tide_back hx hy e).2)

private theorem ell (hx : x ∈ s.zone Belt) :
    Bill (peg hx) (read S).ell (price (peg hx)) := by
  refine h.carry hx (M := cost 0.003) ?_ ?_ (fun _ hy e => (h.turn hy).mono (tide_back hx hy e).2)
  · intro y hy
    exact (((peg hy).r.lift.pow 2).mul ((h.mild (into hy)).v)).mono
      (by trop [(peg hy).facts, peg_ring hy])
  · intro y hy e k
    exact (h.early hy k).ell.mono
      (by rw [peg_ring hy, mul_one, one_mul]; exact (tide_back hx hy e).1)

private theorem angular (hx : x ∈ s.zone Belt) :
    Bill (peg hx) S.film.v (price (peg hx)) := by
  have e := Reel.R_mul (g := reel s) level
  rw [mul_comm] at e
  rw [← one_mul S.film.v, ← one_pow 2, ← e, mul_pow, mul_assoc]
  exact (((peg hx).ri.lift.pow 2).mul (h.ell hx)).mono
    (by rw [peg_ring hx, inv_one, one_pow, one_mul])

/-! ## Thread -/

omit [PagesTheory] in
private theorem tangent (hx : x ∈ s.zone Belt) {f}
    (b : Bill (peg hx) f (price (peg hx))) :
    Bill (peg hx) (S.thread.wx * P#.dxL f + S.thread.wa * P#.daL f) (cost (-0.2) / tide x) := by
  rw [← peg_time hx]
  exact (((h.wx (into hx)).mul b.dxL).add ((h.wa (into hx)).mul b.daL)).mono
    (by trop [(peg hx).facts])

private theorem X (hx : x ∈ s.zone Belt) :
    Bill (peg hx) (read S).X (cost (-0.2)) := by
  refine h.carry hx (fun _ hy => h.wx (into hy))
    (fun _ hy _ k => (h.early hy k).X.mono (one_mul _).le) ?_
  have e := h.voyage.oar.X
  rw [oar, Reel.drive_X h.w0 level h.wq] at e
  exact fun _ hy _ => h.material hy e (h.tangent hy (h.axial hy))

private theorem A (hx : x ∈ s.zone Belt) :
    Bill (peg hx) (read S).A (cost (-0.2)) := by
  refine h.carry hx (fun _ hy => (h.wa (into hy)).sub Bill.one)
    (fun _ hy _ k => (h.early hy k).A.mono (one_mul _).le) ?_
  have e := h.voyage.oar.A
  rw [oar, Reel.drive_A h.w0 h.wq] at e
  exact fun _ hy _ => h.material hy e (h.tangent hy (h.angular hy))

theorem fits (hx : x ∈ s.zone Belt) : Fits (peg hx) (read S) 1 where
  H := (h.water_level hx).mono (one_mul _).symm.le
  w := (h.axial hx).mono (one_mul _).symm.le
  ell := (h.ell hx).mono (by rw [peg_ring hx, mul_one, one_mul])
  m := (h.mass (into hx)).mono (by trop [])
  X := (h.X hx).mono (one_mul _).symm.le
  A := (h.A hx).mono (one_mul _).symm.le

theorem tight (hx : x ∈ s.zone Belt) : Tight (peg hx) S :=
  ⟨h.displacement hx, h.X hx, h.A hx, h.wq⟩

omit h [Params] [FarApart] [EmissionCurve]
  [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem upright {t z : 𝓒} (e : t * z ^ 2 = 1) (small : ‖t - 1‖ < 1) (pos : 0 < cre z) :
    ‖z - 1‖ < 1 := by
  have big : 1 ≤ ‖t‖ := by trop [small]
  rw [norm_sub_rev] at small
  have plus : 1 ≤ ‖z + 1‖ := by
    refine le_trans ?_ (norm_cre_le _)
    rw [map_add, cre_one]
    exact norm_one.symm.trans_le (norm_mono zero_le_one (le_add_of_nonneg_left pos.le))
  have w : t * ((z + 1) * (z - 1)) = 1 - t := by rw [← sq_sub_sq, one_pow, mul_sub, e, mul_one]
  rw [← w, norm_mul, norm_mul] at small
  trop [small, big, plus]

omit h [Params] [FarApart] [EmissionCurve]
  [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem upright_map {X : Type} [CommRing X] {t r k : X} (f : X →+* 𝓒)
    (e : f (t * (r * k) ^ 2) = f 1) (a : ‖f (t - 1)‖ < 1) (b : 0 < cre (f r * f k)) :
    ‖f (r * k - 1)‖ < 1 := by
  simp only [map_mul, map_pow, map_sub, map_one] at *
  exact upright e a b

private theorem tangent_sq :
    P#.Layer (s.zone Belt) (G#.tilt P# S * (G#.R P# * S.thread.k) ^ 2) 1 := by
  rw [Reel.tilt, mul_pow, mul_mul_mul_comm, ← mul_pow, mul_comm _ (G#.R P#), Reel.R_mul level,
    one_pow, one_mul]
  exact h.belts.ready.norm

theorem branch : G#.Branch P# (s.zone Belt) S where
  base := h.rim_small
  layer := h.bulk_small
  k x hx b i y hy q hq :=
    upright_map _ (h.tangent_sq x hx b i y hy q hq)
      (((h.tight hx).tilt.lane b i hy hq).norm.trans_lt (by trop []))
      ((radial_pos hx.1 _ _ hy hq).mpr (h.positive x (into hx) b i y hy q hq))

/-! ## Identification by local uniqueness -/

private theorem actual {z} (pool : Pool s z) (hz : z ⊆ s.zone Belt) : Actual c z S where
  pool := pool
  near _ k := ⟨(hz k).1, deck_ends (hz k).2.2⟩
  sails := h.voyage.mono pool.patch hz
  branch := h.branch.mono hz
  init := h.seedStory.mono fun _ k => ⟨into (hz k.1), k.2⟩

private theorem spotlight {r} (hr : Belt r) : s.Seq (s.zone (Spot r)) S (sol c s) := by
  have j := h.actual (pool_zone s (broad_spot r)) (fun _ k => ⟨k.1, k.2.1⟩)
  obtain ⟨f, b⟩ := spot_clasp s hr
  refine (j.agree h.cue ?_ (b.on (read S))).symm
  rintro ⟨x, hx, _⟩ rfl
  exact b.fits zero_le_one (fun k => h.fits k)

theorem belt : s.Seq (s.zone Belt) S (sol c s) := by
  have e {x} (hx : x ∈ s.zone Belt) := h.spotlight hx.2
  have k {x} (hx : x ∈ s.zone Belt) : x ∈ s.zone (Spot x.1.2) :=
    ⟨hx.1, hx.2, by rw [sub_self]; trop []⟩
  exact Page.StoryEq.of_all
    (fun i _ hx => (e hx).cell i _ (k hx))
    (fun i _ hx => (e hx).base i _ (k hx))

end Boarding

/-!
## Jump variation through one graph

On the belt we might have a discrepancy between the vacuum data
from the cylinder and global proposals—but they face the *same*
film. To study changes in jump prescriptions, here's what happens
at one of the two rims. Small graph displacement (also small rate
of change) lets us improve the fluxes and the time integral of `b`
relative to the discrepancy. Extract an exact time derivative to
make the latter local, avoiding the need for slow temporal rates on
the discrepancy itself.
-/

variable {H : ℝ}

abbrev gain := cost (-0.48)

abbrev hook (hx : x ∈ s.zone Belt) : Pin s := ⟨x, hx.1, .sharp⟩

/-- Comparison on a graph. -/
structure Turn (hx : x ∈ s.zone Belt) (u : s.Ground) (z z' : Haze s) (H : ℝ) : Prop where
  low : ‖u‖ < Column.reach
  height : Bill (hook hx) u sinks
  wind : Wind (quick hx) (z - z') H
  lhs : Breeze (quick hx) z
  rhs : Breeze (quick hx) z'

namespace Turn

variable {hx : x ∈ s.zone Belt} {u : s.Ground} {z z' : Haze s}
variable (h : Turn hx u z z' H)
include h

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem nn : 0 ≤ H := h.wind.nonneg

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem fast : Bill (quick hx) u sinks := h.height.jet.mono_set (hook hx).cap

omit [Layout] [LayoutBounds] [PagesTheory] in
private theorem dt : Bill (quick hx) (P#.dt u) (gain / tide x) :=
  (h.height.dt.jet.mono_set (hook hx).cap).mono (by
    rw [show tide x = (hook hx).time from rfl]; trop [(hook hx).facts])

omit [Layout] [LayoutBounds] [PagesTheory] in
theorem adjust :
    Bill (quick hx) (J#.twist W# u (z.v - z'.v)) (gain * H) :=
  (h.wind.normal.prim h.low h.fast sinks_reach.le).mono (by trop [h.nn])

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem square {f g : Cloud s}
    (hf : Bill (quick hx) f (cost (-1.7)))
    (hg : Bill (quick hx) g (cost (-1.7))) (k : Bill (quick hx) (f - g) H) :
    Bill (quick hx) (J#.eval u f ^ 2 - J#.eval u g ^ 2) (cost (-1.7) * H) := by
  rw [sq_sub_sq, ← map_sub, ← map_add]
  have m := h.fast.mono sinks_reach.le
  exact ((hf.add' hg).eval h.low m).mul (k.eval h.low m)

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem kinetic :
    Bill (quick hx) (J#.energy u z.v - J#.energy u z'.v) (cost (-1.7) * H) := by
  unfold Column.energy Trip.square
  rw [add_sub_add_comm, add_sub_add_comm]
  exact ((h.square h.lhs.r h.rhs.r h.wind.r).add' (h.square h.lhs.z h.rhs.z h.wind.z)).add'
    (h.square h.lhs.a h.rhs.a h.wind.a)

omit [Layout] [LayoutBounds] in
theorem energy_change : Bill (quick hx)
    (J#.b W# u z.v - J#.b W# u z'.v + P#.dt (J#.twist W# u (z.v - z'.v))) (gain * H / tide x) := by
  rw [J#.twist_dt W# P# h.low]
  exact ((h.dt.mul (h.wind.normal.eval h.low (h.fast.mono sinks_reach.le))).sub
    (h.kinetic.smul _)).mono (by
      rw [← peg_time hx]; trop [h.nn, (peg hx).facts])

omit [Layout] [LayoutBounds] [PagesTheory] in
theorem fluxK :
    Bill (quick hx) (P#.dx (J#.K W# u z.v - J#.K W# u z'.v)) (gain * H) := by
  rw [Column.K_sub]
  have e : (quick hx).rad = 1 := peg_ring hx
  exact (h.wind.K h.low h.fast sinks_reach.le).dx.mono
    (by trop [h.nn, e, (quick hx).facts])

omit [Layout] [LayoutBounds] [PagesTheory] in
theorem fluxG :
    Bill (quick hx) (P#.da (J#.G W# u z.v - J#.G W# u z'.v)) (gain * H) := by
  rw [Column.G_sub]
  exact (h.wind.G h.low h.fast sinks_reach.le).da.mono (by trop [h.nn])

end Turn

def spin (S : s.Tale) (v w : s.Atmosphere) :=
  J#.twist W# S.outer.h ((fog v .outer).v - (fog w .outer).v) -
    J#.twist W# S.inner.h ((fog v .inner).v - (fog w .inner).v)

abbrev Turning (hx : x ∈ s.zone Belt) (S : s.Tale) (v w : s.Atmosphere) (H : ℝ) :=
  ∀ i, Turn hx (S.rim i).h (fog v i) (fog w i) H

namespace Turning
variable {hx : x ∈ s.zone Belt} {w : s.Atmosphere} (h : Turning hx S v w H)
include h

omit [Layout] [LayoutBounds] [PagesTheory] in
theorem adjust : Bill (quick hx) (spin S v w) (gain * H) :=
  (h .outer).adjust.sub' (h .inner).adjust

omit [LayoutBounds] in
theorem energy_change :
    Bill (quick hx) (jr S v - jr S w + P#.dt (spin S v w)) (gain * H / tide x) := by
  simp only [jr, Reel.jRate, spin, map_sub, sub_sub_sub_cancel_right]
  rw [sub_sub_sub_comm, sub_add_sub_comm]
  exact (h .outer).energy_change.sub' (h .inner).energy_change

omit [LayoutBounds] [PagesTheory] in
theorem flux : Bill (quick hx) (target S v - target S w) (gain * H) := by
  simp only [target, Reel.d, Reel.d0, Reel.d1]
  rw [← mul_assoc, ← mul_assoc, level.ri, one_mul, one_mul,
    add_sub_add_comm, add_sub_add_left_eq_sub,
    ← map_sub P#.da, sub_sub_sub_comm, map_sub P#.da, ← map_sub P#.dx]
  apply Bill.add' ((h .outer).fluxG.sub' (h .inner).fluxG)
  rw [sub_sub_sub_comm, map_sub]
  exact (h .outer).fluxK.sub' (h .inner).fluxK

end Turning

/-!
## The vacuum comparison

We can now prove matching across the Schwarz interface.
In the coupled system, compare the two air proposals—global and
cylinder—relative to their common story on the belt. Suppose their
difference bounded through the neck. On the belt, measurements of
the difference in the two jump prescriptions now gain a small
factor. On Mid as a whole the actual jump discrepancies inherit
the gain because of the switch condition; this is exactly the input
to our quantitative collar estimate. Thus both proposals coincide
through Mid.
-/

open Fen

omit [Layout] [LayoutBounds] [PagesTheory] in
theorem scarf_small (hx : x ∈ s.skin.dom) : ‖scarf s x‖ ≤ 1 := by
  rw [scarf, weaken_apply _ hx]
  exact (s.cjet_switch hx).norm

/-! ## Get bills on both sides -/

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem bill_sky {f g : TrigonometricField s.skin.sky}
    (hx : x ∈ s.zone Belt) {z} (hz : s.zone Belt ⊆ z) (d : Modest z (f - g) H) :
    Bill (quick hx) (s.weakenSky f - s.weakenSky g) H := by
  rw [← map_sub]
  exact flash_sky hx broad_belt fun y hy t ht => by
    rw [weakenSky_apply (x := (y, t)) _ ⟨hy.1, ht⟩]
    exact d _ (hz hy) _ ht

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem wind_dry {a b : s.Sky}
    (hx : x ∈ s.zone Belt) {z} (hz : s.zone Belt ⊆ z) (d : Dry z (a - b) H) :
    Wind (quick hx) (s.weakenAir a - s.weakenAir b) H :=
  ⟨bill_sky hx hz d.r, bill_sky hx hz d.z, bill_sky hx hz d.ang⟩

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
  [Layout] [LayoutBounds] [PagesTheory] in
private theorem modest_zero {z : Set Face} {f g} (e : s.column.Over z f g) :
    Modest z (f - g) 0 :=
  fun _ hx _ ht => norm_le_zero_iff.mpr (sub_eq_zero.mpr (e _ hx _ ht))

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
  [Layout] [LayoutBounds] [PagesTheory] in
private theorem dry_zero {z : Set Face} {a b} (e : s.column.AirEq z a b) :
    Dry z (a - b) 0 :=
  ⟨modest_zero e.φ, modest_zero e.r, modest_zero e.z, modest_zero e.ang⟩

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem wind_add {p : Pin s} {a b} (e : Wind p (a - b) H) (k : Wind p b H) :
    Wind p a H := by
  rw [← sub_add_cancel a b]
  exact ⟨e.r.add' k.r, e.z.add' k.z, e.a.add' k.a⟩

/-- Discrepancies **before** multiplication by the switch. -/
def gap (c : EndCue) (v : s.Atmosphere) := jump c (sol c s) - jp v
def fluxGap (c : EndCue) (v : s.Atmosphere) := target (sol c s) (c.air s) - jf v

def load (c : EndCue) (v : s.Atmosphere) := gap c v + spin (sol c s) (c.air s) v

namespace Boarding
variable (h : Boarding c S v)
include h

theorem house : Home c (sol c s) := home h.cue s

omit [Params] [FarApart] [EmissionCurve.Props] [PagesTheory] in
private theorem left (hx : x ∈ s.zone Belt) (i) : Breeze (quick hx) (fog (c.air s) i) :=
  breeze h.cue (downstream (into hx)) i

private theorem right (hx : x ∈ s.zone Belt) (i) : Breeze (quick hx) (fog v i) := by
  have a : Breeze (quick hx) (fog v .inner) :=
    wind_add ((wind_dry hx inbound (dry_zero h.tied.inner)).mono (by trop [])) (h.left hx _)
  cases i
  · exact a
  · exact wind_add ((wind_dry hx into h.valley.atm).mono (by trop [])) a

private theorem meet : s.Touch (s.zone Belt) (sol c s) v .outer :=
  Column.traces_congr h.belts.patch .refl (h.low.rim _) (h.house.sails.low.rim _) (h.belt.rim _)
    .refl ((h.touch _).mono into)

private theorem jumps :
    P#.Base (s.zone Belt) (P#.dt (jp v)) (jr (sol c s) v) ∧
    P#.Base (s.zone Belt) (jf v) (target (sol c s) v) :=
  (h.belts.congr h.house.sails.low h.belt).outer.mp h.meet

/-! ## Measurement on Belt -/

variable (hn : 0 ≤ H) (d : Dry (s.zone Mid) (c.air s .outer - v .outer) H)
include hn d

theorem turning (hx : x ∈ s.zone Belt) : Turning hx (sol c s) (c.air s) v H := by
  intro i
  refine ⟨h.house.sails.low.rim _, h.house.placed.height rfl _, ?_, h.left hx _, h.right hx _⟩
  cases i
  · exact (wind_dry hx inbound (dry_zero h.tied.inner.symm)).mono hn
  · exact wind_dry hx inbound d

private theorem spin_small (hx : x ∈ s.zone Belt) :
    ‖spin (sol c s) (c.air s) v x‖ ≤ gain * H :=
  (h.turning hn d hx).adjust.jet.norm

private theorem stream_gap (hx : x ∈ s.zone Belt) :
    Stream x (load c v) (gain * H / tide x) := by
  apply stream_dt
  simp only [load, gap, map_add, map_sub, TrigonometricField.add_apply, TrigonometricField.sub_apply,
    base_iff.mp h.house.potential (outbound hx), base_iff.mp h.jumps.1 hx]
  exact (h.turning hn d hx).energy_change.jet.norm

omit hn d in
private theorem early_gap (hx : x ∈ s.zone Belt) (he : x ∈ s.overlap) : gap c v x = 0 := by
  have k := jp_congr (fun _ hj => hj.1.1) h.seedAir
  rw [gap, jump, TrigonometricField.sub_apply, TrigonometricField.add_apply,
    base_iff.mp h.house.emitsJ.zero he, TrigonometricField.zero_apply,
    base_iff.mp k ⟨into hx, he⟩, add_zero, sub_self]

theorem measure (hx : x ∈ s.zone Belt) : ‖gap c v x‖ ≤ gain * H := by
  have r : ‖load c v x‖ ≤ gain * H := by
    refine Flowing.bound ⟨hx.1, ?_, fun _ k => h.stream_gap hn d ((crossing s).back k hx)⟩
    intro y k he
    have hy := (crossing s).back k hx
    rw [load, TrigonometricField.add_apply, h.early_gap hy he, zero_add]
    exact h.spin_small hn d hy
  rw [load, TrigonometricField.add_apply] at r
  trop [r, h.spin_small hn d hx]

theorem measure_flux (hx : x ∈ s.zone Belt) : ‖fluxGap c v x‖ ≤ gain * H := by
  rw [fluxGap, TrigonometricField.sub_apply, base_iff.mp h.jumps.2 hx]
  exact (h.turning hn d hx).flux.jet.norm

omit hn d

/-! ## Reference data -/

omit h [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem patch : P#.Patch (s.zone Mid) := (pool_zone s broad_mid).patch

omit [Params] [FarApart] [EmissionCurve.Props] [PagesTheory] in
private theorem inner : J#.AirEq (s.zone Mid) (fog v .inner) (fog (c.air s) .inner) :=
  weaken_airEq patch.sub h.tied.inner

omit h [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] in
private theorem through (hx : x ∈ s.zone Mid) {o o' : TrigonometricField s.skin} {i i' g}
    (e : P#.Base (s.zone Mid) i' i)
    (j : s.weaken o - i - (s.weaken o' - i') = scarf s * g) :
    o x - o' x = scarf s x * g x := by
  rw [← TrigonometricField.mul_apply, ← j]
  simp only [TrigonometricField.sub_apply, base_iff.mp e hx,
    weaken_apply _ hx.1, sub_sub_sub_cancel_right]

omit [Params] [FarApart] [EmissionCurve.Props] [PagesTheory] in
private theorem pot (hx : x ∈ s.zone Mid) :
    s.pot (c.air s .outer) x - s.pot (v .outer) x = scarf s x * gap c v x := by
  apply through hx (h.inner.φ.tr patch.sub)
  rw [weak_pot, weak_pot]
  exact h.tied.potential

private theorem flux_gap (hx : x ∈ s.zone Mid) :
    s.flux (c.air s .outer) x - s.flux (v .outer) x = scarf s x * fluxGap c v x := by
  apply through hx (h.inner.N patch (Page.WallEq.refl (f := s.weakSurface)))
  rw [weak_flux, weak_flux]
  exact h.tied.flux

theorem same : s.column.AirEq (s.zone Mid) (c.air s .outer) (v .outer) := by
  have core : s.zone Mid ⊆ s.zone Core := fun _ k => ⟨k.1, k.2.core⟩
  refine reference (zone broad_mid core) (clear h.cue patch.sub _) ((h.vacuum _).mono core) ?_
  intro H hn d x hx
  rw [h.pot hx, h.flux_gap hx]
  by_cases he : Ends x.1.2
  · have hz : x ∈ s.zone Belt := ⟨hx.1, hx.2, he⟩
    constructor
    · trop [hn, h.measure hn d hz, scarf_small hx.1]
    · trop [hn, h.measure_flux hn d hz, scarf_small hx.1]
  · rw [scarf_zero hx.1 he, zero_mul, zero_mul]
    constructor <;> trop [hn]

theorem mid : s.Aeq (s.zone Mid) v (c.air s) := by
  intro i
  cases i
  · exact h.tied.inner
  · exact h.same.symm

/-! ## Return to the ends -/

omit h [Layout] [LayoutBounds] [PagesTheory] in
private theorem reach_end {f g j}
    (e : f - g = scarf s * (j - g))
    (z : ∀ x ∈ s.zone Belt, ‖(j - g) x‖ ≤ gain * 0) :
    P#.Base (s.zone Ends) f j := by
  refine base_iff.mpr fun x hx => sub_left_injective (show f x - g x = j x - g x from ?_)
  rw [← TrigonometricField.sub_apply, ← TrigonometricField.sub_apply, e, TrigonometricField.mul_apply]
  by_cases k : Mid x.1.2
  · have r := z x ⟨hx.1, k, hx.2⟩
    rw [mul_zero, norm_le_zero_iff] at r
    rw [r, mul_zero]
  · rw [scarf_one hx.1 k, one_mul]

theorem end_vacuum : s.Touch (s.zone Ends) (sol c s) (c.air s) .outer := by
  have d := dry_zero h.same
  have z := h.house.end_sails
  exact z.outer.mpr
    ⟨((reach_end h.tied.potential (fun _ => h.measure le_rfl d)).dt z.patch).trans
        h.house.potential,
      reach_end h.tied.flux (fun _ => h.measure_flux le_rfl d)⟩

theorem crossed : s.Crossed S v (sol c s) (c.air s) where
  belt := h.belt
  mid := h.mid
  ends
    | .inner => h.house.end_sails.touch
    | .outer => h.end_vacuum

end Boarding

theorem cross (hc : c.Valid) (h : s.Across c.cord c.seed S v)
    (e : s.Coupled (echo c) (c.seed.oldAir s) v (c.air s)) :
    s.Crossed S v (sol c s) (c.air s) := by
  obtain ⟨_, w, q⟩ := dry_up hc.seed h
  have j := Boarding.crossed ⟨w, hc, tied hc e⟩
  exact ⟨(q.mono into).trans j.belt, j.mid, j.ends⟩

end HarmonicTransfer.ThroughLayer.Bow

end

/-!
## End solver steps
-/

public section
namespace HarmonicTransfer.ThroughLayer

open Analysis.AsymptoticField

theorem collarStep : WStep (FarApart EmissionCurve.Props) (: CollarLaw) := by
  filter_upwards
  intros
  exact Bow.Fen.collar

namespace Bow
open scoped FastPack FastEnds
attribute [local instance] endPlay

variable [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]
    [FiberEquations.PagesTheory]

private theorem reply {c : EndCue} (h : c.Valid) : c.Reply (sol c) (echo c) where
  sung := sung h
  bounds s := (home h s).bounds
  init s := (home h s).init.mono fun _ k => ⟨ends_deck s k.1, k.2⟩
  plays s := (home h s).end_sails.laws
  touch s := (home h s).end_sails.touch
  fits := fits h
  cross := cross h

private theorem law : EndPlay.Law where
  rig_sol := rig_sol
  rig_echo := rig_echo
  reply := reply
  valley h _ _ _ k := by
    obtain ⟨_, w, _⟩ := dry_up h k
    exact w.valley

end Bow

theorem endPlayStep [FiberEquations.PagesTheory] :
    WStep (FarApart EmissionCurve.Props LayoutBounds) (Hold.Law EndPlay : EndPlay.Law) := by
  filter_upwards
  intros
  exact ⟨Bow.ice_law, Bow.endPlay, Bow.law⟩

/-! ### Box for end jumps -/

open scoped FastPack FastEnds
open ContinuousLinearMap

section

variable [Scale] [EmissionCurve]

namespace Line

variable {M : ℝ}

mk_iff_of_inductive_prop OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Line.Fits
  OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Line.fits_iff

private theorem test (hm : 0 ≤ M) : IsTest (fun f : Line => f.Fits M) := by
  simp only [fits_iff]
  let proj (s : Segment) : Line →L[𝓡] TrigonometricField s.skin := proj s
  refine .and ⟨?_, isClosed_chord _ _⟩ (.and ?_ ?_)
  · exact ⟨Chord.zero, fun _ _ h k => Chord.add h k, fun _ _ _ h => Chord.smul h _⟩
  · exact .all fun s => .all fun x => .all fun _ => .all fun _ =>
      IsTest.eq (((TrigonometricField.evL x).restrictScalars 𝓡).comp (proj s)) 0
  · exact .all fun s => .all fun x => .all fun hx => (IsTest.jet hx _ hm).map (proj s)

private theorem Fits.norm {f : Line} (h : f.Fits M) (hm : 0 ≤ M) : ‖f‖ ≤ M :=
  (pi_norm_le_iff_of_nonneg hm).mpr fun s => TrigonometricField.norm_le
    (fun x hx => (h.small s x hx).norm)

private theorem Fits.scale {f : Line} (h : f.Fits M) {M'} (a : 𝓡) (ha : ‖a‖ * M ≤ M') :
    Fits (a • f) M' where
  toChord := h.toChord.smul a
  blank s x hx he := by
    change a • f s x = 0
    rw [h.blank s x hx he, smul_zero]
  small s x hx := ((JetBound.const a).smul (h.small s x hx)).mono ha

end Line

namespace EchoEnd

mk_iff_of_inductive_prop
  OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.EchoEnd.Fits
  OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.EchoEnd.fits_iff

private theorem box {M} (hm : 0 ≤ M) : IsBox {e : EchoEnd | e.Fits M} := by
  refine IsTest.box ?_ M fun e he =>
    max_le (he.j.norm hm) (max_le (he.d0.norm hm) (he.d1.norm hm))
  simp only [fits_iff]
  have h := Line.test hm
  exact h.prod (h.prod h)

end EchoEnd
end

theorem endBoxStep : WStep (EmissionCurve) (: EndBoxLaw) := by
  filter_upwards
  intros
  refine ⟨EchoEnd.box (Real.exp_pos _).le, ?_⟩
  exact fun h a ha => ⟨h.j.scale a ha, h.d0.scale a ha, h.d1.scale a ha⟩

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
