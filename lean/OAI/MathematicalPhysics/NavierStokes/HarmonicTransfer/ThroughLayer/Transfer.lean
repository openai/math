module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Gear
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Central
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Widths
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Column.Realize
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The cylinder and rail stories

* Coordinate changes (`Gear`) for reading the cylinder on the rail
  or vice versa. Globally defined; exact on the neck: Core on the
  rail, the corresponding drum on the cylinder, related by
  `(t,x,a) ↦ (t,EmissionCurve.z x + U*t,a)`.
* In particular the up-map sends the time direction to the
  boosted time direction; the inverse needs a choice of sheet.
  Meridian derivative is `jac`; no rescaling of lengths or time.
* For the vacuum matching, the cylinder's Cauchy data at radius 1
  determine the potential in the collar. We use this to identify
  traces at corresponding interface heights.
* Thus we transfer not just layer equations but also matching to
  the vacua. `SetUp.forward` takes us from cylinder to rail on Core;
  `enter_plays` and `enter_touch` transfer the other way (for the
  opening part of the drum).

## Rail and cylinder coordinates

We only need direct equations on core and on drum, but jet composition
works globally.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer
open Analysis.AsymptoticField Set
open scoped FastPack FastEnds

variable [Scale] {s : Segment} {x : Face}

namespace Neck

section
open Schwarz

variable [EmissionCurve]

/-- Cylinder to rail coordinates, with an anchor choosing the lift. -/
def dn (anchor : 𝓡) (x : Face) : Face :=
  ((x.1.1, point x + (anchor - bar anchor)), x.2)

variable (a : 𝓡)

theorem up_mem (hx : x ∈ s.flimsy.dom) : up x ∈ s.flimsy.dom := s.flimsy_mem.mpr hx.1.1

theorem dn_mem (hx : x ∈ s.flimsy.dom) : dn a x ∈ s.flimsy.dom := s.flimsy_mem.mpr hx.1.1

private theorem dn_bar (x : Face) : bar (dn a x).1.2 = bar (point x) := by
  change cbar _ (_ + (a - _)) = _
  rw [← add_sub_assoc, ← sub_add_eq_add_sub, ← cbar_add_cbar, sub_add_cancel]

theorem regular_dn [Params] [EmissionCurve.Props] : Regular (dn a) :=
  (RegularOn.id.fst.fst.prod (regular_point.add (.const _))).prod RegularOn.id.snd

section
variable [Params] [EmissionCurve.Props]

theorem up_drum (hx : x ∈ s.zone Core) : up x ∈ Gauge.over s drum :=
  ⟨up_mem hx.1, boost_le hx.1.1.1 hx.2 (by tfast) hx.2⟩

theorem dn_core (hx : x ∈ Gauge.over s drum) : dn a x ∈ s.zone Core := by
  refine ⟨dn_mem _ hx.1, ?_⟩
  rw [Core, dn_bar]
  exact locate_core hx.1.1.1 hx.2

theorem dn_up (hx : Core x.1.2) : dn x.1.2 (up x) = x := by
  simp only [dn, point, locate_boost hx, add_sub_cancel]

theorem up_dn (hx : x ∈ Gauge.over s drum) : up (dn a x) = x := by
  have e : EmissionCurve.z (dn a x).1.2 = EmissionCurve.z (point x) := by
    rw [← EmissionCurve.z_bar, dn_bar, EmissionCurve.z_bar]
  change ((x.1.1, EmissionCurve.z (dn a x).1.2 + U * x.1.1), x.2) = x
  rw [e]
  exact Prod.ext (Prod.ext rfl (boost_locate hx.1.1.1 hx.2)) rfl

end

variable {t z θ : ℝ}

theorem dn_box [Params] [EmissionCurve.Props] (d : Shape t z θ) (x) :
    PositiveOrderJetBound (box t z θ) (dn a) x (box t z θ) :=
  have i := d.id x
  (i.fst.fst.prod ((point_jet d x).add_const _)).prod i.snd

omit [EmissionCurve] in
private theorem fine : Shape (‖physK‖⁻¹) (‖physK‖⁻¹) (‖physK‖⁻¹) := by
  constructor <;> tfast

omit [EmissionCurve] in
private theorem flimsy : s.flimsy.cap = box (‖physK‖⁻¹) (‖physK‖⁻¹) (‖physK‖⁻¹) :=
  Set.ext fun _ => s.flimsy_cap.trans and_assoc.symm

theorem dn_maps [Params] [EmissionCurve.Props] (s : Segment) : s.flimsy.Maps s.flimsy (dn a) :=
  .of_cjetMap (fun _ => dn_mem a) ((regular_dn a).mono (subset_univ _))
    fun x _ => by rw [flimsy]; exact dn_box a fine x

variable [Params] [EmissionCurve.Props] [FarApart]

theorem up_maps (s : Segment) : s.flimsy.Maps s.flimsy up :=
  .of_cjetMap (fun _ => up_mem) (regular_up.mono (subset_univ _))
    fun x _ => by rw [flimsy]; exact up_box fine x

theorem up_skin (s : Segment) (x) : PositiveOrderJetBound s.skin.cap up x s.skin.cap :=
  up_box yaw_shape x

end

/-! ## Cylinder coordinate change for the layer -/

open GaugeCoeffs Filter
open scoped Topology

def raised (s : Segment) (f : 𝓡 → 𝓡) : s.Ground :=
  TrigonometricField.build s.flimsy fun x => f x.1.2

structure Straight (s : Segment) (f : 𝓡 → 𝓡) : Prop where
  app {x : Face} : x ∈ s.flimsy.dom → raised s f x = f x.1.2
  pd {v : Face} : v.1.2 = 0 → TrigonometricField.pd v (raised s f) = 0

theorem straight {f} (r : Regular f) {M} (j : ∀ y, JetBound (steps EmissionCurve.neck) f y M) :
    Straight s f := by
  have e {x} (hx : x ∈ s.flimsy.dom) : raised s f x = f x.1.2 :=
    TrigonometricField.build_apply (a := s.flimsy)
      ⟨(r.after RegularOn.id.fst.snd).ofReal, M, fun x _ =>
      ((j _).comp_linear Frame.z fun _ h =>
        h.1.2.width.trans (by tfast)).ofReal⟩ hx
  refine ⟨e, fun {v} hv => TrigonometricField.ext fun x hx => ?_⟩
  have d := (j x.1.2).ofReal.reg
  have i := (HasRegularDerivAlongAt.id (x := x) (v := v)).fst.snd
  have h : raised s f =ᶠ[𝓝 x] fun y => (f y.1.2 : 𝓒) :=
    eventually_of_mem (s.flimsy.isOpen.mem_nhds hx) fun _ => e
  rw [TrigonometricField.pd_germ hx h]
  exact (((i.of_eq hv).after _ d).eqn).trans (dirDerivWithin_zero_dir ..)

variable [EmissionCurve]

/-- How to convert fields from cylinder to rail, at rail meridian parameter `x`. -/
def cash (x : 𝓡) : GaugeCoeffs 𝓒 :=
  ⟨jac x, ((jac x)⁻¹ : 𝓡), shift x⟩

variable [Params] [EmissionCurve.Props] [FarApart]

omit [FarApart] in
theorem cash_jk (x) : (cash x).j * (cash x).k = 1 := by
  unfold cash
  dsimp only
  rw [← map_mul, mul_inv_cancel₀ (jac_ne x), map_one]

theorem straight_jac : Straight s jac := straight regular_jac jac_jet

theorem straight_recip : Straight s (fun x => (jac x)⁻¹) := straight regular_recip recip_jet

theorem straight_shift : Straight s shift := straight regular_shift shift_jet

/-- Viewing cylinder data on the rail. -/
def out (s : Segment) : Gear s where
  map := up
  maps := up_maps _
  c := ⟨raised s jac, raised s (fun x => (jac x)⁻¹), raised s shift⟩
  inv := TrigonometricField.ext fun x hx => by
    simp only [TrigonometricField.mul_apply, straight_jac.app hx, straight_recip.app hx]
    exact cash_jk _

theorem out_value (hx : x ∈ s.flimsy.dom) : (out s).value x = cash x.1.2 :=
  congr (congrArg₂ GaugeCoeffs.mk (straight_jac.app hx) (straight_recip.app hx))
    (straight_shift.app hx)

/-- Taking rail data into cylinder coordinates, with anchor `a` for the lift. -/
def into (s : Segment) (a : 𝓡) : Gear s where
  map := dn a
  maps := dn_maps a _
  c := (out s).c.flip.via (TrigonometricField.pull (dn_maps a s))
  inv := TrigonometricField.ext fun x hx => by
    simp only [GaugeCoeffs.flip, via, TrigonometricField.mul_apply,
      TrigonometricField.pull_apply _ _ hx]
    exact (mul_comm ..).trans (congrArg (TrigonometricField.ev _) (out s).inv)

theorem into_value (a) (hx : x ∈ s.flimsy.dom) :
    (into s a).value x = (cash (dn a x).1.2).flip := by
  rw [← out_value (dn_mem a hx)]
  exact congr (congrArg₂ GaugeCoeffs.mk
    (TrigonometricField.pull_apply (dn_maps a s) _ hx)
      (TrigonometricField.pull_apply (dn_maps a s) _ hx))
    (TrigonometricField.pull_apply (dn_maps a s) (-(out s).c.offset) hx)

omit [FarApart] in
private theorem slope (hx : Core x.1.2) (v) :
    dirDerivWithin univ v up x = ((v.1.1, v.1.2 * jac x.1.2 + U * v.1.1), v.2) := by
  have e : dirDerivWithin univ v.1.2 EmissionCurve.z x.1.2 = v.1.2 * jac x.1.2 := by
    rw [jac_eq_dirDerivWithin hx, ← smul_eq_mul, ← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]
  rw [(cdat_up ..).eqn, e]

theorem leave (s) : (out s).Adapts Gauge.et Face.et (s.zone Core) where
  open_zone := s.open_core
  valid := fun _ h => h.1
  firm_t x _ := congrArg (TrigonometricField.ev x) (straight_jac.pd rfl)
  firm_a x _ := congrArg (TrigonometricField.ev x) (straight_jac.pd rfl)
  firm_offset x _ := congrArg (TrigonometricField.ev x) (straight_shift.pd rfl)
  t x h := (slope h.2 _).trans (by simp [Gauge.et])
  x x h := ⟨_, straight_recip.app h.1, (slope h.2 _).trans
    (by simp [Face.ex, jac_ne])⟩
  a x h := (slope h.2 _).trans (by simp [Face.ea])

variable (a : 𝓡)

omit [FarApart] in
private theorem slope_inj (hx : Core x.1.2) {v w}
    (e : dirDerivWithin univ v up x = dirDerivWithin univ w up x) : v = w := by
  rw [slope hx, slope hx, Prod.mk.injEq, Prod.mk.injEq] at e
  refine Prod.ext (Prod.ext e.1.1 ?_) e.2
  exact mul_right_cancel₀ (jac_ne x.1.2)
    (add_right_cancel ((congrArg (fun z => _ + U * z) e.1.1.symm).trans e.1.2))

theorem enter {z : Set Face} (o : IsOpen z) (h : z ⊆ Gauge.over s drum) :
    (into s a).Adapts Face.et Gauge.et z := by
  have back {x} (hx : x ∈ z) {v w} (e : dirDerivWithin univ v up (dn a x) = w) :
      dirDerivWithin univ w (dn a) x = v := by
    apply slope_inj (dn_core a (h hx)).2
    have d : (fun y => up (dn a y)) =ᶠ[𝓝 x] (fun y => y) :=
      eventually_of_mem (o.mem_nhds hx) fun y hy => up_dn a (h hy)
    have k := ((dn_maps a s).cjetMap (h hx).1).reg
    have l := ((up_maps s).cjetMap (dn_mem a (h hx).1)).reg
    rw [e, ← l.cdr.dirDerivWithin_after k.cdr, dirDerivWithin_congr_near d, dirDerivWithin_id_univ]
  have t {x} (hx : x ∈ z) := back hx ((leave s).t _ (dn_core a (h hx)))
  have b {x} (hx : x ∈ z) := back hx ((leave s).a _ (dn_core a (h hx)))
  have firm {x} (hx : x ∈ z) {w v} (e : dirDerivWithin univ w (dn a) x = v)
      {f} (p : TrigonometricField.pd v f = (0 : s.Ground)) :
        TrigonometricField.pd w (TrigonometricField.pull (dn_maps a s) f) x = 0 := by
    rw [TrigonometricField.pd_pull_apply _ _ _ (h hx).1, e, p]
    rfl
  exact {
    open_zone := o
    valid := fun _ hx => (h hx).1
    firm_t x hx := firm hx (t hx) (straight_recip.pd rfl)
    firm_a x hx := firm hx (b hx) (straight_recip.pd rfl)
    firm_offset x hx := firm hx (b hx) (f := -raised s shift)
      (by rw [map_neg, straight_shift.pd rfl, neg_zero])
    t _ hx := t hx
    a _ hx := b hx
    x _ hx := by
      refine ⟨_, congrArg k (into_value a (h hx).1), back hx ?_⟩
      rw [slope (dn_core a (h hx)).2]
      simp [Face.ex] }

end Neck

/-!
## Ring to graph

To read the physical vacuum at a layer interface, we can use the cylinder
computation of the traces there, provided the Cauchy data agree on the ring.
-/

namespace Snap

open FiberEquations Gauge Schwarz Neck

section

def skim (h : s.Ground) (a : s.Sky) :=
  (s.weakenAir a).via (s.weakColumn.eval h)

theorem skim_apply {h : s.Ground} (hh : ‖h‖ < Column.reach) (hx : x ∈ s.flimsy.dom)
    {z : 𝓡} (hz : ‖z‖ < Column.reach) (he : h x = z) (a : s.Sky) :
    (skim h a).via (TrigonometricField.ev x) = a.via (TrigonometricField.ev (x, z)) := by
  have m : (x, z) ∈ s.flimsy.sky.dom := ⟨hx, hz⟩
  have d (f) : s.weakColumn.eval h (s.weakenSky f) x = f (x, z) :=
    (Column.fld_eval_apply _ _ _ hh hx he _).trans (TrigonometricField.restrict_apply _ _ _ m)
  exact Prod.ext (d _) (Prod.ext (d _) (Prod.ext (d _) (d _)))

theorem play_eval (p) (hx : x ∈ s.flimsy.dom) :
    play s p x = Packet.eval x.1 x.2 p :=
  (play_apply s p hx).trans (s.tile.deckS.play_eval _ ⟨hx, trivial⟩ rfl)

variable [EmissionCurve] [Vacuum] {f : Snap s} {w u a}

abbrev lip (f : Snap s) := rim s f.c f.a f.q

abbrev sweep (f : Snap s) := onto s f.c f.a f.q

variable [CollarLaw] [Inflator] [InflateAPI]

theorem SetUp.hollow (h : f.SetUp w u a) (e) :
    s.column.AirEq (zone s u) (a e) (inflate s (f.q e)) := by
  have i : zone s u ⊆ s.zone Core := fun _ p => p.1
  refine CollarLaw.ring _ i ?_ (h.clear e) ((inflate_vac s (f.q e)).mono i) ?_
  · intro x px b c pb _
    have near : Core (x.1.2 + b) :=
      broad_core (by rw [add_sub_cancel_left]; exact pb.trans (by tfast)) px.1.2
    have time : (x + ((0, b), c)).1.1 = x.1.1 := add_zero x.1.1
    exact ⟨⟨s.skin_mem.mpr (time.symm ▸ px.1.1.1.1), near⟩, time.symm ▸ px.2⟩
  · intro x px
    have d := h.ring e x px
    obtain ⟨d₁, d₂⟩ := inflate_ring s (f.q e) _ px.1.1.1.1 _ px.1.2 x.2
    exact ⟨d.φ.trans d₁.symm, d.r.trans d₂.symm⟩

variable [Mechanics]

theorem SetUp.traces (h : f.SetUp w u a) (e) (hx : x ∈ zone s u) {b : s.Ground}
    (small : ‖b‖ < Column.reach) (real : star b = b)
    (height : (f.lip e).h (up x) = b x + (EmissionCurve.r x.1.2 - 1)) :
    (skim b (a e)).via (TrigonometricField.ev x) =
      (f.sweep e).via (TrigonometricField.ev (up x)) := by
  let z := cre (b x)
  have hz : ‖z‖ < Column.reach :=
    ((norm_cre_le _).trans (b.norm_apply_le x)).trans_lt small
  have eb : b x = z := (TrigonometricField.ofReal_cre_apply real x).symm

  let r := Gauge.rad s f.c f.a e
  let y := f.c.wall.y f.a e
  let p := Packet.eval (b := s.slab) (up x).1 x.2
  have hx' := up_mem hx.1.1
  have er : p r = ((EmissionCurve.r x.1.2 + z : 𝓡) : 𝓒) := by
    have eq : p (r - 1) = _ := (play_eval (r - 1) hx').symm.trans height
    rw [map_sub, map_one, eb, ← add_sub_assoc, add_comm (z : 𝓒)] at eq
    rw [map_add]
    simpa only [sub_left_inj] using eq
  have ey : p y = ((EmissionCurve.r x.1.2 + z : 𝓡) : 𝓒) ^ 2 / 2 := by
    have d : r ^ 2 = 2 * y := Mechanics.rad_sq h.valid e
    rw [← er, ← map_pow, d, map_mul, map_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
  have hy : ‖y - ExteriorPotential.half‖ ≤ Column.reach :=
    le_trans (h.valid.wall e) (Real.exp_le_exp.mpr (by norm_num))

  have d := h.hollow e
  calc
    _ = (a e).via (TrigonometricField.ev (x, z)) := skim_apply small hx.1.1 hz eb _
    _ = (inflate s (f.q e)).via (TrigonometricField.ev (x, z)) :=
      Prod.ext (d.φ x hx z hz)
        (Prod.ext (d.r x hx z hz) (Prod.ext (d.z x hx z hz) (d.ang x hx z hz)))
    _ = ((f.q e).atY y r).via p :=
      inflate_graph (f.q e) hy hx.1.1.1.1 hx.1.2 hz _ ey er
    _ = _ := by
      have k (g) : p g = play s g (up x) := (play_eval g hx').symm
      exact Prod.ext (k _) (Prod.ext (k _) (Prod.ext (k _) (k _)))

end

/-! ## Snapshots, both ways -/

variable {w : Cord}

theorem open_drum : IsOpen drum := by
  have : IsOpen (Metric.closedBall (0 : 𝓡) (scalePowerNorm 0.105)) :=
    IsUltrametricDist.isOpen_closedBall _ (Real.exp_pos _).ne'
  simpa [Metric.closedBall, drum] using this.preimage (continuous_snd (X := 𝓡))

theorem open_opening : IsOpen opening :=
  open_drum.inter (Keep.openSet.preimage continuous_fst)

private theorem near (hx : x ∈ over s drum) : ‖x.1.2‖ ≤ scalePowerNorm 0.2 :=
  le_trans (b := scalePowerNorm 0.105) hx.2 (by tfast)

variable {f : Snap s}

theorem Wired.weight (h : f.Wired w) (b i) {x} (hx : x ∈ s.flimsy.qSlab.dom) :
    Gauge.weight s f.c b i x = w b i x.2 :=
  (trim_apply _ _ _ _ hx).trans (h b i _ ((plainQ_maps s).mapsTo hx))

theorem to_drum (h : x ∈ over s opening) : x ∈ over s drum := ⟨h.1, h.2.1⟩

variable [EmissionCurve]

private theorem ambient [Vacuum] {u a}
    (h : f.SetUp w u a) (hu : IsOpen u) {r} (o : IsOpen r) (hr : r ⊆ drum)
    (e : MapsTo Prod.fst r u) : Background s f.c f.a f.q u r where
  valid := h.valid
  layer := h.layer
  moments := h.moments
  Y := h.Y
  complete := h.complete
  openTimes := hu
  patch := s.flimsy.isOpen.inter (o.preimage continuous_fst)
  times_mem hx := e hx.2
  near hx := near ⟨hx.1, hr hx.2⟩

variable [Params] [EmissionCurve.Props] [FarApart]

omit [FarApart] in
theorem cash_offset (h : Core x.1.2) : (cash x.1.2).offset = EmissionCurve.r x.1.2 - 1 := by
  simp only [cash, shift_eq h, map_sub, map_one]

variable [Vacuum]

/-- Viewing the cylinder story on the rail. -/
def reel (f : Snap s) := (out s).turn f.cyl

theorem reel_base (f : Snap s) (n) (h : x ∈ s.flimsy.dom) :
    f.reel.base n x = (cash x.1.2).act (GaugeCoeffs.baseKind n) (f.cyl.base n (up x)) :=
  ((out s).turn_base _ _ h).trans (by rw [out_value h]; rfl)

abbrev upLane (x : Lane) : Lane := ((up x.1.1, x.1.2), x.2)

theorem reel_cell (f : Snap s) (n b i) {x} (h : x ∈ s.flimsy.qSlab.dom) :
    f.reel.cell n b i x =
      (cash x.1.1.1.2).act (GaugeCoeffs.cellKind n) (f.cyl.cell n b i (upLane x)) :=
  ((out s).turn_cell _ _ _ _ h).trans (by rw [out_value h.1.1]; rfl)

theorem reel_lip (f : Snap s) (e) (h : x ∈ s.zone Core) :
    (f.lip e).h (up x) = (f.reel.rim e).h x + (EmissionCurve.r x.1.2 - 1) := by
  rw [← cash_offset h.2, lip, ← story_rim]
  exact (eq_sub_iff_add_eq.mp (f.reel_base (.h e) h.1)).symm

variable [Mechanics]

/-- Same wall in either coordinates. -/
private structure View (s : Segment) (x y : Face) : Prop where
  R : s.weakSurface.R x = 1 + (cash x.1.2).offset
  Z : s.weakSurface.Z x = (surface s).Z y
  nr : s.weakSurface.nr x = 1
  nz : s.weakSurface.nz x = 0

private theorem view (h : x ∈ s.zone Core) : View s x (up x) where
  R := by
    rw [cash_offset h.2, add_sub_cancel]
    exact (EmissionCurve.stamp_R _).apply h.1
  Z := by
    rw [Mechanics.surface_Z _ (up_mem h.1) (near (up_drum h))]
    change _ = ((EmissionCurve.z x.1.2 + _ - _ : 𝓡) : 𝓒)
    rw [add_sub_cancel_right]
    exact (EmissionCurve.stamp_Z _).apply h.1
  nr := ((EmissionCurve.stamp_nr s.flimsy).apply h.1).trans
    (show (EmissionCurve.nr x.1.2 : 𝓒) = 1 by rw [h.2.nr, map_one])
  nz := ((EmissionCurve.stamp_nz s.flimsy).apply h.1).trans
    (show (EmissionCurve.nz x.1.2 : 𝓒) = 0 by rw [h.2.nz, map_zero])

private theorem outerWall (s) :
    ((out s).pull Gauge.et Face.et (s.zone Core)).WallRel (surface s)
      ((out s).units.wall s.weakSurface) := by
  simp only [UnitsOf.wall, Gear.units, one_smul]
  refine ⟨?_, ?_, fun _ h => (view h).nr.symm, fun _ h => (view h).nz.symm⟩
  · intro x h
    change 1 = s.weakSurface.R x - ((out s).value x).offset * s.weakSurface.nr x
    rw [(view h).nr, mul_one, (view h).R, out_value h.1, add_sub_cancel_right]
  · intro x h
    change (surface s).Z (up x) = s.weakSurface.Z x - _ * s.weakSurface.nz x
    rw [(view h).nz, mul_zero, sub_zero, (view h).Z]

private theorem innerWall (s r) :
    ((into s r).pull Face.et Gauge.et (over s opening)).WallRel s.weakSurface
      ((into s r).units.wall (surface s)) := by
  have v {x} (h : x ∈ over s opening) := view (dn_core r (to_drum h))
  simp only [UnitsOf.wall, Gear.units, one_smul]
  refine ⟨?_, ?_, fun _ h => (v h).nr, fun _ h => (v h).nz⟩
  · intro x h
    change s.weakSurface.R (dn r x) = 1 - ((into s r).value x).offset * 1
    rw [mul_one, into_value r h.1, (v h).R]
    exact (sub_neg_eq_add ..).symm
  · intro x h
    change s.weakSurface.Z (dn r x) = (surface s).Z x - _ * 0
    rw [mul_zero, sub_zero, (v h).Z, up_dn r (to_drum h)]

section
variable [PagesTheory] [CollarLaw] [Inflator] [InflateAPI]

theorem SetUp.forward {a} (h : f.SetUp w univ a) (l : f.live drum)
    (real : s.RealStory f.reel) (low : s.Low f.reel) :
    s.Plays (s.zone Core) w f.reel ∧ ∀ e, s.Touch (s.zone Core) f.reel a e := by
  have sol := Mechanics.forward
    (ambient h isOpen_univ open_drum Subset.rfl (fun _ _ => trivial)) l
  have m : MapsTo (out s).map (s.zone Core) (over s drum) := fun _ => up_drum
  constructor
  · refine (leave s).laws m (outerWall s) ?_ sol.laws
    intro x hx b i y hy q hq
    exact (h.wired.weight b i (show ((up x, y), q) ∈ _ from ⟨⟨up_mem hx.1, hy⟩, hq⟩)).trans
      (s.weight_apply w b i (show ((x, y), q) ∈ _ from ⟨⟨hx.1, hy⟩, hq⟩)).symm
  · intro e
    have d (x) (hx : x ∈ s.zone Core) :=
      (h.traces e ⟨hx, trivial⟩ (low.rim e) (real.rimH e) (f.reel_lip e hx)).symm
    exact (leave s).meets m (outerWall s) d (sol.meets e)

end

section

variable {a} (h : f.SetUp w inning a) (r : 𝓡) (t : s.Tale)

omit [Params] [EmissionCurve.Props] [FarApart] [Mechanics] in
include h in
theorem SetUp.arrival : Background s f.c f.a f.q inning opening :=
  ambient h Keep.openSet open_opening (fun _ hx => hx.1) (fun _ hx => hx.2)

omit [FarApart] [Vacuum] [Mechanics] in
theorem dn_zone (hx : x ∈ over s opening) : dn r x ∈ zone s inning :=
  ⟨dn_core r (to_drum hx), hx.2.2⟩

omit [Vacuum] [Mechanics] in
theorem dn_keep : MapsTo (into s r).map (over s opening) s.keep :=
  fun _ hx => ⟨(dn_zone r hx).1.1, (dn_zone r hx).2⟩

omit [Vacuum] [Mechanics] in
theorem into_lip (hx : x ∈ over s opening) (e) :
    (((into s r).turn t).rim e).h x =
      (t.rim e).h (dn r x) + (EmissionCurve.r (dn r x).1.2 - 1) := by
  refine ((into s r).turn_base t (.h e) hx.1).trans ?_
  rw [into_value r hx.1, ← cash_offset (dn_zone r hx).1.2]
  exact sub_neg_eq_add ..

variable [PagesTheory]
include h

theorem SetUp.enter_plays (p : s.Plays s.keep w t) :
    Plays s f.c opening ((into s r).turn t) := by
  refine (enter r h.arrival.patch (fun _ => to_drum)).laws (dn_keep r) (innerWall s r) ?_ p
  intro x hx b i y hy q hq
  exact (s.weight_apply w b i
    (show ((dn r x, y), q) ∈ _ from ⟨⟨dn_mem r hx.1, hy⟩, hq⟩)).trans
    (h.wired.weight b i (show ((x, y), q) ∈ _ from ⟨⟨hx.1, hy⟩, hq⟩)).symm

variable [CollarLaw] [Inflator] [InflateAPI]

theorem SetUp.enter_touch (low : s.Low t) (real : ∀ e, star (t.rim e).h = (t.rim e).h)
    (p : ∀ e, s.Touch s.keep t a e)
    (n : ∀ e, (page s).Base (over s opening)
      (((into s r).turn t).rim e).h (f.lip e).h) :
    Touch s f.c f.a f.q opening ((into s r).turn t) := by
  intro e
  have d (x) (hx : x ∈ over s opening) :
      (skim (t.rim e).h (a e)).via (TrigonometricField.ev (dn r x)) =
        (f.sweep e).via (TrigonometricField.ev x) := by
    refine (h.traces e (dn_zone r hx) (low.rim e) (real e) ?_).trans ?_
    · rw [up_dn r (to_drum hx)]
      exact (n e x hx).symm.trans (into_lip r t hx e)
    · rw [up_dn r (to_drum hx)]
  exact (enter r h.arrival.patch (fun _ => to_drum)).meets
    (dn_keep r) (innerWall s r) d (p e)

end
end Snap
end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
