module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Shutter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Torque
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Multiple exposure through a cap window

For a line of inputs, control width of forward geometry
and deformation at any pane; then transfer the halo
and depth reading. This is mostly geometry (joint regularity
at the ambient width, and much better-conditioned tangent
by the estimates on the flight). It does take one lifting
hypothesis on the material of the pane, needed for `UniformZ`.

We also treat the reproducibility of a corner over time
and longitude, and the reading of a corner using the static
pane.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open DSL Ultra ZoomCalc Geod T.Glide
open ZoomCalc.Cart (size)
open scoped Matrix Short

variable [Zoom] [Request] [Design] [Block]

/-- Family with only spectator varying. -/
structure Plate (_p : Park) (_i : Seat) where
  g : K → Background K
  t : K
  tau : K

section
variable {p : Park} {i : Seat}
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory]
open ZoomCalc.Cart

/-- Propagate small change in riding parameters. -/
theorem Ride.Alike.drift {r r' : Ride p i} {u} (s : r.Alike r' 0 u) {a} (ha : p.Box a) :
    size (r.f.pos a - r'.f.pos a) ≤ p.ε 609 * u := by
  simpa [Ride.span, size_zero, s.nonneg] using (s.span_estimate ha ha).secant

end

namespace Plate
variable {p : Park} {i : Seat} (P : Plate p i)

@[expose] def ride (v : K) : Ride p i := ⟨P.t, P.g v⟩
@[expose] def pane (v : K) := (P.ride v).pane P.tau

/-- For elementary widths of all but the paint. -/
private def easel : Easel := ⟨p.m,i,P.t,P.tau,0,0,0⟩

/-- Inputs for the width analysis.

* `w` pays for the shooting data. Either the metric family is
constant, or we have joint width, and in either case
we ask for liftability in the form of copies on the real side.
* `e` is a typically much lower fee, for precision. -/
structure Ready (w e : ℝ) : Prop where
  coast : p.Coastline
  safe (v) : (P.ride v).Safe w
  joint : (∀ v, P.g v = P.g 0) ∨
    ∀ v, ∀ {a}, p.Box a → Guide.Joint w (fun u => (P.pane u).guide) v a
  copies : ∃ (s : Hy ℝ) (Q : Hy (ℝ → Pane ℝ)), ∀ {v} {V : Hy ℝ},
    Reads v V → Pane.Copy w s (P.pane v) (Q V)
  precision : Price (-e/4) (p.M 602)
  valid : 0 ≤ e ∧ e ≤ w
  tau_pos : 0 < P.tau
  tau_high : High (1e18*w) P.tau
  tau_small : p.M 603 ≤ P.tau⁻¹

/-- Uniform sensitivity hypothesis. -/
@[expose] def Stable :=
  ∀ v w, (P.ride v).Alike (P.ride w) 0 (p.ε 643 * |v-w|)

namespace Ready
variable {P} {w e : ℝ} (h : P.Ready w e)
include h

theorem nonneg : 0 ≤ w := h.valid.1.trans h.valid.2

private theorem tools : P.easel.Ready w := ⟨(h.safe 0).start le_rfl⟩

section
variable [ArcTheory] [ShootAPI]

/-- Z joint widths target the whole box. -/
theorem shade_Z {v a} (ha : p.Box a) :
    Shade (3 * Geod.fee w) (v, a) (fun z => (P.pane z.1).guide.Z z.2) := by
  let x₀ := (P.pane v).guide.Z a
  obtain ⟨_, b⟩ := (h.safe v).ready ha le_rfl
  suffices f : FairZ (Geod.fee w) (v, a)
      (fun z => (P.pane z.1).guide.Z z.2 - x₀) by
    exact (((Shade.of_fair f).mono (by price [f.nonneg])).add
      (.const (by price [f.nonneg]) x₀)).congr (fun _ _ => sub_add_cancel _ x₀)
  rcases h.joint with c | j
  · have g := (Shade.id (v,a)).snd.then_fair b.ride_fair.fst.fst
    have q (u) : P.pane u = P.pane v := by unfold Plate.pane ride; rw [(c u).trans (c v).symm]
    exact (g.mono (by price [])).congr fun y _ => by beta_reduce; rw [q y.1]; rfl
  · exact (b.ride_joint (d := fun u => (P.pane u).guide) (j _ ha)).fst.fst

variable [ElemTheory]

theorem shade_pos (x : K × Coord K) :
    Shade (1e11*w) x (fun z => (P.pane z.1).pos z.2) :=
  have t := h.tools.fit (fun z => P.g z.1) (Shade.id x).snd
  ((h.shade_Z ((P.ride x.1).fit_box P.tau x.2)).comp
    (f := fun z : K × Coord K => (z.1, (P.pane z.1).fit z.2))
    (((Shade.id x).fst.mono h.nonneg).pair t)).mono (by unfold Geod.fee; price [h.nonneg])

theorem pose : UniformZ (1e11*w) (fun z : K × Coord K => (P.pane z.1).pos z.2) :=
  let ⟨_,Q,c⟩ := h.copies
  ⟨⟨fun z => (Q z.1).pos z.2,
    fun x _ _ hx => (c hx.fst).pos ((h.safe x.1).fitted _) trivial hx.snd⟩,
    fun x => (h.shade_pos x).hol⟩

omit [ShootAPI] in
theorem tag (j) : UniformZ w (fun z : K × Coord K => (P.pane z.1).tag j z.2) :=
  let ⟨_,Q,c⟩ := h.copies
  ⟨⟨fun z => (Q z.1).tag j z.2, fun _ _ _ hx => (c hx.fst).tag j trivial hx.snd⟩,
    fun x => (h.tools.tag (fun z => P.g z.1) (Shade.id x).snd j).hol⟩

omit [ShootAPI] in
private theorem readout : UniformZ w (fun z : K × Coord K => (P.pane z.1).readout z.2) :=
  let ⟨_,Q,c⟩ := h.copies
  ⟨⟨fun z => (Q z.1).readout z.2, fun _ _ _ hx => (c hx.fst).readout trivial hx.snd⟩,
    fun x => h.tools.readout (fun z => P.g z.1) (Shade.id x).snd⟩

omit [ShootAPI] in
private theorem halo_rect :
    UniformZ w (fun z : K × Coord K => (P.pane z.1).rect 2 3 2 3 z.2) :=
  let ⟨_,Q,c⟩ := h.copies
  ⟨⟨fun z => (Q z.1).rect 2 3 2 3 z.2,
    fun _ _ _ hx => (c hx.fst).rect (.ofNat _) (.ofNat _) (.ofNat _) (.ofNat _)
      (by norm_num) (by norm_num) trivial hx.snd⟩,
    fun x => (h.tools.rect (fun z => P.g z.1) (Shade.id x).snd
      (by norm_num; zprice []) (by norm_num; zprice [])).hol⟩

end

open ZoomCalc.BigZ ZoomCalc.Cart
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

/-- Determinant conditioning of the shot throughout. -/
theorem det {v a} (ha : p.Box a) :
    Low e ((P.pane v).guide.jac a).det :=
  (h.safe v).jac_guide_low ha (price_size.mp (h.precision.of_le
    (size_nonneg _) (h.coast.sea _ ((h.safe v).sea_at ha)).inv))

theorem lip (j : Stable P) {x y : K × Coord K}
    (hx : p.Box x.2) (hy : p.Box y.2) :
    size ((P.pane x.1).guide.Z x.2 - (P.pane y.1).guide.Z y.2) ≤
      (8*p.M 602) * size (x-y) := by
  have a := h.safe x.1
  have b := h.safe y.1
  change size ((P.ride _).f.Z x.2 - (P.ride _).f.Z y.2) ≤ _
  rw [← a.point hx, ← b.point hy]
  refine (h.coast.lip _ (a.sea_at hx) (b.sea_at hy)).trans ?_
  rw [mul_comm 8, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by ks p [])
  refine (size_sub_le_size_sub_add_size_sub _ ((P.ride x.1).f.pos y.2) _).trans ?_
  have ac : size ((P.ride x.1).f.pos x.2 - (P.ride x.1).f.pos y.2) ≤ 6*size (x.2-y.2) := by
    have t := (size_le_size_sub_add _ _).trans
      (add_le_add (a.affine hx hy) (size_add_le ..))
    rw [Launch.pack_size] at t
    refine t.trans ?_
    rw [size_prod, Prod.fst_sub, Prod.snd_sub]
    kv p [(a.pilot.target i).speed]
  rw [size_prod, Prod.fst_sub, Prod.snd_sub]
  kv p [ac, (j x.1 y.1).drift hy]

variable [ShootAPI]

/-- Sharp first variation in every variable. -/
theorem rate (j : Stable P) {x : K × Coord K} (hx : p.Box x.2) {u} (hu : Price 0 u) :
    Price (-e) (difZ (fun z : K × Coord K => (P.pane z.1).guide.Z z.2) x u) := by
  have hol := (h.shade_Z (v := x.1) hx).hol.atZ (.disc ..)
  have cheap : Price (-e) ((8*p.M 602) * size u) := by
    zprice [h.valid.1, h.precision, price_size.mpr hu]
  apply price_size.mp
  apply cheap.of_le (size_nonneg _)
  apply Bounds.tangent_size (hol.hasDifZ u)
  filter_upwards [(limZ_line x u).snd.tendsto.eventually hx.near] with t ht
  exact (h.lip j ht hx).trans (by rw [add_sub_cancel_left, size_smul, mul_left_comm])

end Ready

/-! ## Tilted spectators

The hammock interface uses a vector of spectators.
Here it's simply an isomorphism of one-dimensional spaces.
-/

private abbrev V := Unit → K

private def windows (v : V) := (P.pane (v ())).win

section
variable {A R : Type} [AddCommGroup A] [Prices A] [Arcs A] [Reps A R]
  {B S : Type} [Arcs B] [Reps B S]
  {w : ℝ}
omit [Request] [Design] [Block]

private theorem vector {f : K × A → B} (h : UniformZ w f) {e} (he : w ≤ e) :
    UniformZ e (fun z : V × A => f (z.1 (), z.2)) :=
  ⟨h.lifts.comp ((LiftsOn.id.fst.apply ()).pair LiftsOn.id.snd) (Set.mapsTo_univ ..),
    fun x => (h.hol (x.1 (), x.2)).comp ((Hol.id.fst.apply ()).pair Hol.id.snd) (fun _ hy =>
      let k := mem_disc.mp (disc_anti he hy)
      (k.fst.apply ()).pair k.snd)⟩

private theorem scalar {f : V × A → B} (h : UniformZ w f) :
    UniformZ w (fun z : K × A => f (fun _ => z.1, z.2)) :=
  ⟨h.lifts.comp ((LiftsOn.pi (fun _ => LiftsOn.id.fst)).pair LiftsOn.id.snd) (Set.mapsTo_univ ..),
    fun x => (h.hol (fun _ => x.1, x.2)).comp
      ((hol_pi_iff.mpr (fun _ => Hol.id.fst)).pair Hol.id.snd)
      (fun _ hy =>
        let k := mem_disc.mp hy
        (high_pi_iff.mpr (fun _ => k.fst)).pair k.snd)⟩

end

namespace Ready
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory]
  [ElemTheory] [ShootAPI]
variable {P} {w e : ℝ} (h : P.Ready w e)
include h
open Hammock

private theorem clear {v a} (ha : p.Pad a) : Window.Clear (1e13*w) P.windows v a where
  jac := by
    have e : (P.windows v).jac a = (P.pane (v ())).guide.jac a := by
      rw [Ride.guide_jac]
      ext i j
      exact congrFun (difZ_congr ((P.ride _).pos_near _ ha) (Wing.unit j)) i
    rw [e]
    exact (h.det ha.box).mono (by price [h.valid.2, h.nonneg])
  rate hu :=
    have k : Shade (1e11*w) (v,a) (fun z => (P.windows z.1).pos z.2) :=
      ((h.shade_pos (v (),a)).comp (f := fun z : V × Coord K => (z.1 (), z.2))
        (((Shade.id (v,a)).fst.apply ()).pair (Shade.id (v,a)).snd)).mono (q := 1e11*w) (by simp)
    (k.rate hu).mono (by price [h.nonneg])

variable [MatchAPI]

private theorem quality : Window.Quality (1e13*w) P.windows where
  nonneg := by price [h.nonneg]
  pos := vector h.pose (by price [h.nonneg])
  tag j := vector (h.tag j) (by price [h.nonneg])
  origin := LiftsOn.const 0
  tau := LiftsOn.const P.tau
  tau_pos _ := h.tau_pos
  tau_high _ := h.tau_high.mono (by price [h.nonneg])
  dye _ _ _ := Ride.tag_tint ..
  unique _ _ _ _ ha hb eq := (h.safe _).unique_tag h.coast ha hb eq
  clear t := h.clear (Ride.tagged_pad t)
  growth {v a} t := by
    let R := (P.windows v).pos a
    change _ ≤ (1 + size (R - 0) + P.tau⁻¹)^2
    rw [sub_zero]
    refine ((h.safe _).growth h.coast t h.tau_small).trans ?_
    change (1 + |R 0| + P.tau⁻¹)^2 ≤ _
    have := h.tau_pos
    gcongr
    exact BigZ.abs_apply_le_size ..

variable [Hammock.Theory]

theorem ok (v) : (P.pane v).OK :=
  (Hammock.valid.window h.quality).snap (fun _ => v)

private theorem push {L : K → Paint K} (u : UniformZ w (Function.uncurry L)) :
    UniformZ (1e17*w) (fun z : K × K4 => hammock.push (P.pane z.1).win (L z.1) z.2) := by
  have c : CoatWidth (1e13*w) (1e17*w) (fun v : V => L (v ())) :=
    ⟨by price [], vector u (by price [h.nonneg])⟩
  exact scalar ((Hammock.valid.window h.quality).push c)

theorem halo : UniformZ (1e17*w) (fun z : K × K4 => (P.pane z.1).halo z.2) :=
  h.push (L := fun v => (P.pane v).rect 2 3 2 3) h.halo_rect

theorem spool : UniformZ (1e17*w) (fun z : K × K4 => (P.pane z.1).spool z.2) :=
  have t := h.push (L := fun v => (P.pane v).readout) h.readout
  ⟨((LiftsOn.const _).mul t.lifts).sub (.const _),
    fun x => ((Hol.const _).mul (t.hol x)).sub (.const _)⟩

end Ready
end Plate

/-! ## Keeping the corner static

A cap height is chosen by aiming at a corner in the static
picture. But it works for every spectator, year, northern
or southern slot, and at arbitrary time and longitude.
-/

section
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory]
variable {p : Park} {i j : Seat}
open ZoomCalc.Cart ZoomCalc.BigZ

namespace Ride
variable {r : Ride p i} {r' : Ride p j}

namespace Alike

/-- Sensitivity of a reading to change of input. -/
theorem level {S e} (h : r.Alike r' S e) {x y} (hx : p.Patch i x) (hy : p.Patch j y)
    (eq : x = y + S) :
    |r.level x - r'.level y| ≤ p.M 612 * e := by
  have a := h.left.spot hx
  have b := h.right.spot hy
  have d := size_vector_le_iff.mp (h.span_estimate a.box b.box).depth 2
  simp only [span, Pi.sub_apply, Pi.add_apply, Park.start_depth, h.radial, add_zero,
    a.pos, b.pos] at d
  subst x
  rw [sub_self, size_zero, zero_add] at d
  unfold Ride.level Park.M₀
  rw [← sub_div, abs_div, abs_of_pos (pow_pos p.L_pos _),
    div_le_iff₀ (pow_pos p.L_pos _)]
  exact d.trans (by ks p [h.nonneg])

end Alike

namespace Sails
variable {south : Bool} {r' : Ride p {i with south}} (s : r.Sails) (s' : r'.Sails)
include s s'

omit [ArcTheory] [IntegrationTheory] in
/-- Uniform across all inputs including longitude; additive errors do not
grow with shifts in time or longitude. -/
theorem compatible {S : K4} (rad : S 2 = 0) (lat : S 3 = 0) :
    r.Alike r' S (p.ε 642) where
  radial := rad
  lat := lat
  y := rfl
  aim :=
    let b : Ride p i := ⟨r'.t, r'.g⟩
    have t : b.SetUp := ⟨s.setup.mild, s'.increment⟩
    (s.setup.diff t).trans (by ks p [s.increment, t.increment])
  jet {x} hx := by
    have h : p.Sea (x + S) := by simpa [Park.Sea, rad] using hx
    have g := s.match_pilot h
    rw [s.pilot.slide h (y := x) (by simp [rad]) (by simp [lat])] at g
    exact (g.trans (s'.match_pilot hx).symm).mono (by ks p [])
  left := s
  right := s'

theorem same {x y} (hx : p.Patch i x) (hy : p.Patch {i with south} y)
    (rad : x 2 = y 2) (lat : x 3 = y 3) :
    |r.level x - r'.level y| ≤ p.ε 641 := by
  have a := s.compatible s' (S := x-y) (by simp [rad]) (by simp [lat])
  exact (a.level hx hy (add_sub_cancel y x).symm).trans (by ks p [])

omit s'
/-- Comparing even remote readings (long directions). -/
theorem remote {x y} (hx : p.Patch i x) (hy : p.Patch i y) :
    |(r.level x - r.level y) - (p.model i x - p.model i y)| ≤
      p.ε 600 * (|p.v x - p.v y| + |p.z i x - p.z i y|) + p.ε 640 := by
  let w : K4 := ![x 0,x 1,y 2,y 3]
  have hw : p.Patch i w := ⟨hy.depth, hy.lat⟩
  have hw' : p.Patch {i with south := i.south} y := hy
  have a : |r.level w - r.level y| ≤ p.ε 641 := s.same s hw hw' rfl rfl
  rw [← sub_add_sub_cancel (r.level x) (r.level w), add_sub_right_comm]
  refine (abs_add_le ..).trans ((add_le_add (s.level_sec hx hw) a).trans ?_)
  have u : size (x-w) ≤ 1 := by
    apply size_vector_le_iff.mpr
    have d : |(x 2-y 2)/p.L^2| ≤ 20 := by
      rw [sub_div]
      exact (abs_sub ..).trans ((add_le_add hx.depth.le hy.depth.le).trans (by norm_num))
    have l : |(x 3-y 3)/p.L| ≤ 10 := by
      rw [← sub_sub_sub_cancel_right _ _ (p.y i), sub_div]
      exact (abs_sub ..).trans ((add_le_add hx.lat.le hy.lat.le).trans (by norm_num))
    intro j; fin_cases j <;> simp [w] <;> ks p [d,l]
  rw [add_assoc]; exact add_le_add le_rfl (by kv p [u])

end Sails
end Ride
end

/-- Adjacent slot to the corner. -/
@[expose] def edge (b : Bool) : Band := if b then .right else .left

/-- The corner is aimed at z≈±0.25. -/
@[expose] def notch (b : Bool) : K := if b then 0.25 else -0.25

namespace Ground
variable (p : Ground)

/-- Corner positions through both mouths. -/
@[expose] def target (g : Gate) (b : Bool) := (p.park.m.corner pen g b).u
@[expose] def tip (g : Gate) (b : Bool) := p.park.m.tip pen g b

structure Targets (w : ℝ) : Prop where
  coast : p.park.Coastline
  idle (i) : (p.idle i).Safe w

namespace Targets
open scoped KSolve

variable {p}

/-! ### Working with targets -/

theorem depth (p : Ground) (b : Bool) :
    p.park.M₀ (p.park.m.cornerCoord b) = 1 :=
  div_self (pow_pos p.park.L_pos _).ne'

theorem time (p : Ground) (b : Bool) :
    p.park.σ (p.park.m.cornerCoord b) = notch b := by
  unfold Park.σ
  simp only [notch, Stone.cornerCoord, Park.m_L]
  split <;> ksolve [p.park.L_pos]

theorem box (p : Ground) (b : Bool) : p.park.Box (p.park.m.cornerCoord b) :=
  Park.strip_box
    ⟨by rw [depth]; norm_num, by rw [time, notch]; split <;> norm_num⟩

theorem tip_v (p : Ground) (g b) : p.park.v (p.target g b) = (p.tip g b).1 := rfl

theorem tip_z (p : Ground) (i : Seat) (b) :
    p.park.z i (p.target i.gate b) = (p.tip i.gate b).2 - i.band.bar :=
  eq_sub_of_add_eq (Park.z_eq (i := i) false _).symm

variable {w} (t : p.Targets w)
include t

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

theorem depth_tip (g b) : |(p.tip g b).1 - 0.96875| ≤ 0.001 := by
  let i := Stone.mid g
  have h := (t.idle i).deep (box p b)
  rw [depth, time, show (p.idle i).f.pos (p.park.m.cornerCoord b) = p.target g b from rfl,
    tip_v, notch] at h
  split at h <;> ks p.park [h, (t.idle i).pilot.accel i]

theorem z_tip (g b) : |(p.tip g b).2 - notch b| ≤ 0.003 := by
  let i := Stone.mid g
  have h := (t.idle i).lat (box p b)
  rw [time, show (p.idle i).f.pos (p.park.m.cornerCoord b) = p.target i.gate b from rfl, tip_z,
    show (i.band.bar : K) = 0 from rfl, sub_zero] at h
  change |(p.tip i.gate b).2 - notch b| ≤ _
  have r : |notch b| ≤ 0.25 := by rw [notch]; split <;> norm_num
  ks p.park [h,r,(t.idle i).pilot.vy i]

theorem lat (i : Seat) (b) : |p.park.z i (p.target i.gate b)| ≤ 1 := by
  rw [tip_z]
  have h := t.z_tip i.gate b
  rw [notch] at h
  split at h <;> ksolve [h,Park.bar_bound i.band]

theorem patch (i : Seat) (b) : p.park.Patch i (p.target i.gate b) :=
  ⟨by rw [tip_v]; ksolve [t.depth_tip i.gate b], lt_of_le_of_lt (t.lat i b) (by norm_num)⟩

/-- The prescribed heights are very nearly one. -/
private theorem height_edge (g : Gate) (b) :
    |(p.idle ⟨g,false,edge b⟩).level (p.target g b) - 1| ≤ 0.002 := by
  let i : Seat := ⟨g,false,edge b⟩
  have h := (t.idle i).level_model (t.patch i b)
  rw [Park.model, tip_v, tip_z,
    show (i.band.bar : K) = 2*notch b by cases b <;> norm_num [i,edge,Band.bar,notch]] at h
  have x : |(p.tip i.gate b).2 - 2*notch b| ∈ Set.Icc (0.247 : K) 0.253 := by
    have k := t.z_tip i.gate b
    rw [notch] at k ⊢
    split <;> rename_i e
    · rw [ite_eq_left e] at k
      constructor <;> ksolve [k]
    · rw [ite_eq_right e] at k
      constructor <;> ksolve [k]
  change |(p.idle i).level (p.target i.gate b) - 1| ≤ _
  ks p.park [h,x.1,x.2,t.depth_tip i.gate b,(t.idle i).pilot.bend i]

theorem height (i : Seat) : |p.height i - 1| ≤ 0.002 := by
  rcases i with ⟨g,s,_|_|_⟩
  · exact t.height_edge g false
  · norm_num [Ground.height]
  · exact t.height_edge g true

theorem locked (i : Seat) (b) (h : i.band = .mid ∨ i.band = edge b) :
    (p.idle {i with south := false}).level (p.target i.gate b) = p.height i := by
  rcases i with ⟨g,s,f⟩
  change f = _ ∨ f = _ at h
  rcases h with rfl | rfl
  · exact ((t.idle (Stone.mid g)).level_of_at ⟨box p b, rfl⟩).trans (depth p b)
  · cases b <;> rfl

theorem locked_ride (i : Seat) (b) (h : i.band = .mid ∨ i.band = edge b)
    {r : Ride p.park i} (s : r.Sails) :
    |r.level (p.target i.gate b) - p.height i| ≤ p.park.ε 641 := by
  rw [← t.locked i b h]
  exact s.same (t.idle _).toSails (t.patch i _) (t.patch _ _) rfl rfl

/-! ### Using this height in the pane prescription -/

omit [ArcTheory] [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory] in
theorem corners (c : p.park.m.Charts w) (x) : p.park.m.Corners w x where
  toCharts := c
  corner g b := (t.idle (Stone.mid g)).sound x (box p b)
  branch g b := by
    let a := p.park.m.cornerCoord b
    let i := Stone.mid g
    have u := t.idle i
    have e : p.park.m.embed pen i a.1 = p.park.start i a.1 :=
      (u.launch (box p b).label).toSeated.begin
    dsimp only
    rw [e]
    exact u.branch (box p b)
  band_corner g b := (t.coast.sea false ((t.idle (Stone.mid g)).sea_at (box p b))).band

theorem pane_height [MatchAPI] {x} (h : p.park.m.Heights w x) (i) :
    p.park.m.height paint x i = p.height i := by
  have a (g b) :=
    let j : Seat := ⟨g, false, edge b⟩
    (t.idle j).spool_patch t.coast (h.ok j) (t.patch j b) ((t.lat j b).trans (by norm_num))
  rcases i with ⟨g,s,_|_|_⟩
  · exact a g false
  · rfl
  · exact a g true

end Targets
end Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
