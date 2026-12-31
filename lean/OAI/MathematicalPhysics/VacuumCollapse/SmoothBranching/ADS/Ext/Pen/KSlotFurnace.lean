module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveReindex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Copper.Backend.KSlotRock

/-!
# Operations and assembly for copper

This finishes `CopperTheory`. The main remaining operations for
copper waveforms are physical derivatives and ringing.

We prove closure under differentiation at fixed clocks. In dormant
waves, use cloud differentiation and aperture coefficients.
On differentiating the rock:

* Slots freeze locally on the aperture; in particular the twist
  contributes nothing.
* Neither do weights change; the differentiated phase is again
  a multiplier, and so we retain the class.

Here we also calculate that our derivatives are calibrated to
the physical coordinate directions, and give the expected optical
speed.

Next we prove ringing, by reducing to ringing dormant waves,
which we can do even with chirps: this uses the chirp algebra
stream.

Lastly gilding, mask operations, feedback into thermal grammar,
and assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We work in one context throughout.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
namespace Copper.Backend
open DSL ZoomCalc ChirpPair Context

variable [Zoom] [Context]

/-! ## Kinematics -/

abbrev Patch := K × Coord K
def proj (y : Spot) : Patch := (y.z, y.a)

theorem dif_proj (y v) : HasDifZ proj y v (proj v) :=
  HasDifZ.id.fst.pair HasDifZ.id.snd.fst

namespace Bearing
variable (a : Case) (e : Bool) (y : Spot)
local notation "S" => r.snap a
local notation "W" => Snap.wing S e

theorem smooth : (W).Smooth o.gear := ((rich a).pen e).smooth

abbrev pos (z : Patch) := (W).hit z.1 z.2
abbrev optical (z : Patch) := (W).u z.1 z.2.1

theorem pos_hol (z) : HolAt (pos a e) z :=
  (smooth a e).hit.holAt z

theorem optical_hol (z) : HolAt (optical a e) z :=
  ((smooth a e).u.holAt _).comp (HolAt.id.fst.pair HolAt.id.snd.fst)

theorem hit (v) : difZ ((S).hit e) y v =
    difZ (pos a e) (proj y) (proj v) :=
  ((dif_proj y v).comp (pos_hol a e _)).difZ

theorem tile (v) : difZ ((S).clkT e) y v =
    Wing.sign e * (v.z - difZ (W).theta y.l v.l) :=
  ((HasDifZ.id.fst.sub (HasDifZ.id.snd.fst.fst.comp
    ((smooth a e).theta.holAt _))).const_smul _).difZ

theorem optical_tangent (i) :
    HasDifZ (fun z => optical a e (proj z)) y (tangent S e y i) ((W).opt y.z y.a i) :=
  (dif_proj y _).comp (optical_hol a e _)

theorem hit_tangent (i j) :
    difZ ((S).hit e) y (tangent S e y i) j = (W).jac y.z y.a j i := by
  rw [hit]; rfl

theorem tile_tangent (i) : difZ ((S).clkT e) y (tangent S e y i) = 0 := by
  rw [tile, show (tangent S e y i).z = difZ (W).theta y.l (tangent S e y i).l from rfl,
    sub_self, mul_zero]

theorem mask_tangent (i) : difZ ((S).clkM e) y (tangent S e y i) = 0 := by
  have h : HasDifZ (fun z : Spot => (W).mask (S).mill.ratio z.z z.l)
      y (tangent S e y i) (tangent S e y i).t :=
    ((optical_tangent a e y i).const_smul _).add
      ((HasDifZ.id (x := y) (v := tangent S e y i)).snd.fst.fst.comp
        ((smooth a e).fine.holAt _))
  exact (HasDifZ.id.snd.snd.sub h).difZ.trans (sub_self _)

theorem motion_sum {X' : Type} [AddCommGroup X'] [Module K X'] [Prices X']
    [Arcs X'] [Cart X'] {g : Spot → X'} (hg : HolAt g y) (i) :
    difZ g y (motion S e y i) = ∑ j, ((W).jac y.z y.a)⁻¹ j i • difZ g y (tangent S e y j) := by
  simp only [motion, hg.difZ_dir_sum, hg.difZ_dir_smul]

theorem directions {v} (hv : difZ ((S).clkT e) y v = 0) :
    ∃ c : K4, proj v = ∑ i, c i • (W).direction y.a i := by
  rw [tile] at hv
  have sign : (Wing.sign e : K) ≠ 0 := by cases e <;> simp [Wing.sign]
  have hv' := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left sign)
  let c : K4 := Fin.snoc v.l v.r
  have ha : v.a = ∑ i, c i • Wing.unit i := by
    ext <;> simp [Wing.unit, c, Spot.l, Spot.r, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_apply]
    rw [show (3 : Fin 4) = Fin.last 3 by rfl, Fin.snoc_last]
  refine ⟨c,Prod.ext ?_ ?_⟩
  · have h := (smooth a e).theta.holAt y.l
    change v.z = _
    rw [hv', show v.l = v.a.1 from rfl, ha]
    simp only [Prod.fst_sum, Prod.smul_fst, h.difZ_dir_sum, h.difZ_dir_smul]
    rfl
  · rw [Prod.snd_sum]; exact ha

theorem borne (hy : (S).face e y) : Borne S e y := by
  have face := (spot a).face hy
  have pose := face.posed
  have hol := (spot a).hol (q := y) face.lit
  constructor
  · intro i
    rw [motion_sum a e y (g := (S).hit e) ⟨_,hol.hit⟩]
    funext k
    have h := Matrix.mul_nonsing_inv _ pose.jac_low.ne_zero.isUnit
    have c := congrArg (fun m => m k i) h
    simp only [Matrix.mul_apply, Matrix.one_apply] at c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hit_tangent, Pi.single_apply]
    rw [← c]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  · intro i
    rw [motion_sum a e y (g := (S).clkT e) ⟨_,hol.clkT⟩]
    simp [tile_tangent]
  · intro i
    rw [motion_sum a e y (g := (S).clkM e) ⟨_,hol.clkM⟩]
    simp [mask_tangent]
  · intro V v hv hV
    let j := (W).jac y.z y.a
    let d := (W).adapt y.z y.a
    let f := (W).frame 0 y.z y.a
    let g := (S).nom ((S).hit e y)
    obtain ⟨c,hc⟩ := directions a e y hv
    let b := d.mulVec c
    have fd : f * d = j := by
      have hd : IsUnit d.det := pose.det_adapt.symm ▸ pose.opt_low.ne_zero.isUnit
      dsimp only [f, Wing.frame, j, d]
      rw [clipMat_zero_floor, mul_assoc, Matrix.nonsing_inv_mul _ hd, mul_one]
    have ht : V ((S).hit e y) = f.mulVec b := by
      have h := pos_hol a e (proj y)
      rw [← hV, hit, hc, h.difZ_dir_sum]
      dsimp only [b]
      rw [Matrix.mulVec_mulVec, fd]
      funext i
      simp only [h.difZ_dir_smul, Finset.sum_apply, Pi.smul_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    have speed : (W).speed V (S).nom y.z y.a = b 0 := by
      change -dotProduct _ (g.mulVec (V ((S).hit e y))) = _
      simp only [ht, ← pose.frame_last]
      change -(f.transpose.mulVec (g.mulVec (f.mulVec b))) 3 = _
      rw [Matrix.mulVec_mulVec _ f.transpose, Matrix.mulVec_mulVec]
      change -∑ i, (W).metric (S).nom 0 y.z y.a 3 i * b i = _
      simp [pose.rosen]
    have h := optical_hol a e (proj y)
    rw [speed]
    refine ((dif_proj y v).comp h).difZ.trans ?_
    rw [hc, h.difZ_dir_sum]
    change _ = ∑ i, (W).adapt y.z y.a 0 i * c i
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.difZ_dir_smul, Wing.adapt, Matrix.of_apply, ite_eq_left rfl]
    exact mul_comm ..

end Bearing

/-! ## Derivatives on waves -/

variable {p : Port} {d : Deg} {m : ℤ} {f g : Prof} {I : Addr} {x : Point}

def Point.put (x : Point) (y : Spot) := Point.of x.c x.θ y

abbrev Point.view (x : Point) (f : Prof) : Spot → KC := fun y => (x.put y).see f

def along (V : Point → Spot) (f : Prof) : Prof :=
  printAt fun x => difZ (x.view f) x.sp (V x)

theorem on_wide {y} (hy : y ∈ disc (fee 100000) x.sp) :
    x ∈ aperture I ↔ x.put y ∈ aperture I := by
  cases I
  · exact (spot x.c).live_wide hy _ _
  · exact (spot x.c).face_wide (disc_anti (by penfee [badged.b]) hy) _

theorem Lives.along_ap (h : Lives (aperture I) f) (V) : Lives (aperture I) (along V f) := by
  intro x hx
  by_contra hn
  refine hx ((difZ_congr (f := x.view f) (x := x.sp) (g := fun _ => 0) ?_
    (V x)).trans (difZ_const ..))
  filter_upwards [disc_mem_nhdsZ (fee 100000)] with y hy
  by_contra hv
  exact hn ((on_wide hy).mpr (h (x.put y) hv))

namespace Port

theorem Wave.add (h : p.Wave d m f) (k : p.Wave d m g) : p.Wave d m (f+g) :=
  (p.wave_stable d m).add h k

theorem Wave.slope_hol (h : p.Wave d m f) (hd : d ∈ B.D) (b y) :
    HolAt (p.toSlope f b) y := by
  obtain ⟨_,hy⟩ := exists_price y
  exact ⟨_, (p.works.common b _).choose_spec hd h y hy⟩

def readBend (p : Port) (x : Point) (y : Spot) : Double := p.bend x.1 (x.put y).2

theorem view_eq (p : Port) (x : Point) (f : Prof) :
    x.view f = fun y => p.toSlope f x.1 (p.readBend x y) :=
  funext fun _ => (p.slope_bend f x.1 _).symm

theorem Wave.holAt (h : p.Wave d m f) (hd : d ∈ B.D) (x : Point) :
    HolAt (x.view f) x.sp := by
  have hb : HolAt (p.readBend x) x.sp :=
    ((p.bend_uniform x.1).holAt _).comp ((HolAt.const _).pair ((HolAt.const _).pair .id))
  rw [p.view_eq]
  exact (h.slope_hol hd _ _).comp hb

def db (v : Spot) : Double := (((0,0,v.z,v.l),0), v.t)
def dy : Double := ((0,1),0)
def speedY (p : Port) (v : Spot) (x : Point) := difZ (p.wing x.c).warp.slope x.a v.a

theorem read_dif (p : Port) (v x) :
    HasDifZ (p.readBend x) x.sp v (db v + p.speedY v x • dy) := by
  have h := HasDifZ.id (x := x.sp) (v := v)
  have slope : HasDifZ (fun y : Spot => (p.wing x.c).warp.slope y.a)
      x.sp v (p.speedY v x) :=
    h.snd.fst.comp ((p.wing_rich x.c).smooth.warp_slope.holAt _)
  simp [db, dy]
  exact (((HasDifZ.const _).pair ((HasDifZ.const _).pair
    (h.fst.pair h.snd.fst.fst))).pair slope).pair h.snd.snd

def chain (p : Port) (f : Prof) (v : Double) : Prof :=
  p.toAffine fun b y => difZ (p.toSlope f b) y v

theorem smul_cast (a : K) (b : KC) : a • b = b * (a : KC) := by
  rw [mul_comm]; exact Algebra.smul_def ..

theorem Wave.along_const (h : p.Wave d m f) (hd : d ∈ B.D) (v : Spot) :
    p.Wave d m (along (fun _ => v) f) := by
  have a : p.Wave d m (p.chain f (db v)) := wave_affine (p.works.dif hd h ⟨rfl, rfl⟩)
  have b : p.Wave d m (p.chain f dy) := wave_affine (p.works.dif hd h ⟨rfl, rfl⟩)
  have c : p.Wave 0 0 (printAt (fun x => p.speedY v x)) :=
    (p.ret_slope_dif v.a).wave zeroD
  refine (a.add (b.mul_zero c hd)).congr fun x => ?_
  change _ = difZ (x.view f) x.sp v
  have s := h.slope_hol hd x.1 (p.readBend x x.sp)
  rw [p.view_eq, ((p.read_dif v x).comp s).difZ, s.difZ_dir_add, s.difZ_dir_smul, smul_cast]
  rfl

abbrev tangentAt (p : Port) (i : Fin 4) (x : Point) := tangent x.snap p.e x.sp i

theorem glows_z (p : Port) (i) : p.Glows p.face (fun x => (p.tangentAt i x).z) :=
  (p.ret_theta _).fires

theorem glows_t (p : Port) (i) : p.Glows p.face (fun x => (p.tangentAt i x).t) := by
  have h : p.Glows p.face (fun x => difZ (p.wing x.c).fine x.l (Wing.unit i).1) :=
    (p.ret_fine _).fires
  refine (((Glows.const o.mill.ratio).mul (p.opt_crops i).glows).add h).congr fun x _ => ?_
  rw [← mill x]; rfl

theorem Wave.tangent (h : p.Wave d m f) (hd : d ∈ B.D) (l : Lives p.face f) (i) :
    p.Wave d m (along (p.tangentAt i) f) := by
  let dz : Spot := (1, 0, 0)
  let da : Spot := (0, Wing.unit i, 0)
  let dt : Spot := (0, 0, 1)
  have w (V) : Lives p.face (along V f) := Lives.along_ap (I := .mask p.e) l V
  have z := (p.glows_z i).fires.run (h.along_const hd dz) (w _) hd
  have a := h.along_const hd da
  have t := (p.glows_t i).fires.run (h.along_const hd dt) (w _) hd
  refine ((z.add a).add t).congr fun x => ?_
  let v := p.tangentAt i x
  have e : v = v.z • dz + da + v.t • dt := by
    simp [dz, da, dt]
    rfl
  change _ = difZ _ _ v
  have s := h.holAt hd x
  rw [e, s.difZ_dir_add, s.difZ_dir_add, s.difZ_dir_smul, s.difZ_dir_smul, smul_cast, smul_cast]
  rfl

/-- A tangent derivative of a multiplier is still a multiplier
(commute derivative and multiplication). -/
theorem Glows.tangent {F : Point → K} (h : p.Glows p.face F)
    (s : ∀ x : Point, HolAt (fun y => F (x.put y)) x.sp) (i) :
    p.Glows p.face (fun x => difZ (fun y => F (x.put y)) x.sp (p.tangentAt i x)) := by
  constructor
  intro d m f k l hd
  rw [add_zero] at hd
  rw [add_zero, add_zero]
  have h₁ := (h.fires.run k l hd).tangent hd (l.mul _) i
  have h₂ := h.fires.run (k.tangent hd l i)
    (Lives.along_ap (I := .mask p.e) l _) hd
  refine Wave.congr ((p.wave_stable d m).sub h₁ h₂) fun x => ?_
  let v := p.tangentAt i x
  have a := (k.holAt hd x).hasDifZ v
  have b := ((s x).hasDifZ v).linear (Algebra.linearMap K KC)
  exact sub_eq_iff_eq_add'.mpr (a.mul b).difZ

/-! ## Rock derivative

Work on tangents. To use freezing, varying the spot, we reset the
strip offset to hold the tile clock exactly fixed. This doesn't
affect the tangential derivative.
-/

variable (p) (l : Lane) (i : Fin 4)

def reset (x : Point) (y : Spot) : Spot :=
  ((p.wing x.c).theta y.l + (x.z - (p.wing x.c).theta x.l), y.a, y.t)

theorem reset_self (x) : p.reset x x.sp = x.sp :=
  Prod.ext (add_sub_cancel ..) rfl

theorem reset_dif (x) :
    HasDifZ (p.reset x) x.sp (p.tangentAt i x) (p.tangentAt i x) :=
  have dy := HasDifZ.id (x := x.sp) (v := p.tangentAt i x)
  (((dy.snd.fst.fst.comp ((p.wing_rich _).smooth.theta.holAt _)).add
    (HasDifZ.const _)).congr_value (add_zero _)).pair dy.snd

theorem reset_comp {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {F : Spot → A} {x : Point} (h : HolAt F x.sp) :
    HasDifZ (fun y => F (p.reset x y)) x.sp (p.tangentAt i x)
      (difZ F x.sp (p.tangentAt i x)) := by
  have k : HolAt F (p.reset x x.sp) := by rwa [reset_self]
  have d := (p.reset_dif i x).comp k
  rwa [reset_self] at d

/-- Constant data along the reset. -/
structure Ice (x : Point) (z : Spot) : Prop where
  l0 : (x.snap.badge p.e l z).l0 = (x.snap.badge p.e l x.sp).l0
  z0 : (x.snap.badge p.e l z).z0 = (x.snap.badge p.e l x.sp).z0
  weights : x.snap.weights p.e l z = x.snap.weights p.e l x.sp
  charm (h) : charm p.e l h (x.put z) = charm p.e l h x

theorem ice (hx : x ∈ p.live l) : ∀ᶠ y in nhdsZ x.sp, p.Ice l x (p.reset x y) := by
  filter_upwards [disc_mem_nhdsZ (fee 100000)] with y hy
  let z := p.reset x y
  have ht : x.snap.clkT p.e z = x.snap.clkT p.e x.sp :=
    congrArg (Wing.sign p.e * ·) (add_sub_cancel_left ..)
  have h : x.snap.SpotFreeze p.e l x.sp z := (spot x.c).freeze (Face.lit hx.1) hx.2
    (near hy).snd.fst.fst (near hy).snd.snd
  have z0 := h.z0
  rw [ht, sub_self, mul_zero, sub_eq_zero] at z0
  refine ⟨h.l0, z0, h.weights, fun k => ?_⟩
  change (x.snap.record p.e l z).twist (fog x) _ _ _ = _
  by_cases hs : staff.solo l = true
  · simp only [charm, Glyph.twist, hs, ↓reduceIte]
  · have e : x.snap.record p.e l z = x.snap.record p.e l x.sp := by
      simp only [Snap.record, Snap.sample, ite_eq_right hs, z0, h.l0, h.v0, h.psi]
    rw [e]

abbrev quadratic (M : Mat K) (a : Case) (z : Spot) :=
  contract ((p.wing a).w z.z z.a) M

theorem quadratic_hol (M a z) : HolAt (p.quadratic M a) z :=
  have hw : HolAt (fun y : Spot => (p.wing a).w y.z y.a) z :=
    ((p.wing_rich a).smooth.w.holAt _).comp (HolAt.id.fst.pair HolAt.id.snd.fst)
  HolAt.sum fun j _ => HolAt.sum fun k _ => ((hw.apply j).apply k).mul (.const _)

def dTravel (v : Fin 2 → K) (x : Point) : K :=
  (o.mill.α ^ 2)⁻¹ * (p.wing x.c).opt x.z x.a i +
  o.mill.α⁻¹ * dotProduct v (fun j => (Wing.unit i).1 j.succ) +
  difZ (p.quadratic (Matrix.of fun j k => v j * v k) x.c) x.sp (p.tangentAt i x)

theorem glows_dTravel (v) : p.Glows p.face (p.dTravel i v) := by
  have h (M) : p.Glows p.face (fun x => p.quadratic M x.c x.sp) :=
    Glows.contract (f := fun x => (p.wing x.c).w x.z x.a) (g := fun _ => M)
      (fun j k => (p.w_crops j k).glows) (fun _ _ => .const _)
  exact (((Glows.const _).mul (p.opt_crops i).glows).add (.const _)).add
    ((h (Matrix.of fun j k => v j * v k)).tangent (fun x => p.quadratic_hol _ x.c _) i)

theorem d_travel (hx : x ∈ p.live l) (v) :
    HasDifZ (fun y => x.snap.travel p.e l v (p.reset x y))
      x.sp (p.tangentAt i x) (p.dTravel i v x) := by
  let u := fun y => (p.wing x.c).u (p.reset x y).z (p.reset x y).l
  have du : HasDifZ u x.sp (p.tangentAt i x) ((p.wing x.c).opt x.z x.a i) := by
    have h : HolAt (fun z => Bearing.optical x.c p.e (proj z)) x.sp :=
      (Bearing.optical_hol ..).comp (HolAt.id.fst.pair HolAt.id.snd.fst)
    exact (p.reset_comp i h).congr_value (Bearing.optical_tangent x.c p.e x.sp i).difZ
  let b := x.snap.badge p.e l x.sp
  have d₁ := (du.sub (.const ((p.wing x.c).u b.z0 b.l0))).congr_value (sub_zero _)
  have d₂ : HasDifZ (fun y => dotProduct v (fun j => (p.reset x y).l j.succ - b.l0 j.succ))
      x.sp (p.tangentAt i x) (dotProduct v (fun j => (Wing.unit i).1 j.succ)) := by
    have dr := (p.reset_dif i x).snd.fst.fst
    unfold dotProduct
    exact HasDifZ.sum fun j _ =>
      (((dr.apply j.succ).sub (.const _)).congr_value (sub_zero _)).const_smul _
  have d₃ := p.reset_comp i (x := x)
    (p.quadratic_hol (Matrix.of fun j k => v j * v k) x.c x.sp)
  refine (((d₁.const_smul (o.mill.α ^ 2)⁻¹).add (d₂.const_smul o.mill.α⁻¹)).add d₃).congr ?_
  filter_upwards [p.ice l hx] with y hy
  dsimp only [Snap.travel]
  rw [hy.z0, hy.l0, mill, div_eq_inv_mul, div_eq_inv_mul]
  rfl

def dPhase (c : Voice) (x : Point) : K :=
  ∑ j, (c j : K) * (o.mill.n * x.snap.weights p.e l x.sp j *
    p.dTravel i ((o.mill.paint l).t j) x)

theorem glows_dPhase (c) : p.Glows (p.live l) (p.dPhase l i c) := by
  unfold dPhase
  exact Glows.sum fun j _ => (Glows.const _).mul
    (((Glows.const _).mul ((p.glows_weights l j).mono live_pool)).mul
      ((p.glows_dTravel i _).mono (p.live_face l)))

theorem d_phase (hx : x ∈ p.live l) (c) :
    HasDifZ (fun y => x.snap.phase p.e l c (p.reset x y))
      x.sp (p.tangentAt i x) (p.dPhase l i c x) := by
  unfold Snap.phase dPhase
  refine HasDifZ.sum fun j _ => ?_
  refine (((p.d_travel l i hx ((o.mill.paint l).t j)).const_smul
    (o.mill.n * x.snap.weights p.e l x.sp j)).const_smul (c j)).congr ?_
  filter_upwards [p.ice l hx] with y hy
  rw [Snap.phases, hy.weights, mill]
  rfl

def booster : Addr → Point → KC
  | .hard _ j h => fun x => KC.I * (p.dPhase j i (voice j h) x : K)
  | .mask _ => fun _ => 0

theorem fires_booster (he : I.wing = p.e) : p.Fires 0 0 (aperture I) (p.booster i I) := by
  cases I with
  | mask => exact .zero
  | hard e j h =>
    change e = p.e at he; subst e
    exact (Fires.const _).pre (p.glows_dPhase j i _).fires

theorem d_rock_reset (he : I.wing = p.e) (hx : x ∈ aperture I) :
    HasDifZ (fun y => rock I (x.put (p.reset x y))) x.sp (p.tangentAt i x)
      (p.booster i I x * rock I x) := by
  cases I with
  | mask => rw [booster, zero_mul]; exact .const 1
  | hard e j h =>
    change e = p.e at he; subst e
    have dc := (p.d_phase j i hx (voice j h)).phase
    refine ((dc.mul (.const (charm p.e j h x))).congr_value ?_).congr ?_
    · simp only [mul_zero, add_zero, reset_self, booster, rock, Snap.copy]
      ac_rfl
    · filter_upwards [p.ice j hx] with y hy
      simp only [rock, hy.charm]
      rfl

/-! ## The derivative on copper -/

variable {p}

theorem Coppery.holAt (h : p.Coppery d I f) (he : I.wing = p.e) (hd : d ∈ B.D) (x : Point) :
    HolAt (x.view f) x.sp :=
  ((h.uniform he hd x.1).holAt _).comp ((HolAt.const _).pair ((HolAt.const _).pair .id))

theorem Coppery.d_tangent (h : p.Coppery d I f) (he : I.wing = p.e) (hd : d ∈ B.D)
    (hx : x ∈ aperture I) :
    let t := p.tangentAt i
    let g := envelope I f
    x.see (along t f) =
      (x.see (along t g) + x.see g * p.booster i I x) * rock I x := by
  intro t g
  have df := p.reset_comp i (h.holAt he hd x)
  have dg := p.reset_comp i (h.wave.holAt hd x)
  have dr := p.d_rock_reset i he hx
  have dfg := (dg.mul dr).congr (g := fun y => x.view f (p.reset x y))
    (Filter.Eventually.of_forall fun _ => recover I f _)
  refine (df.difZ.symm.trans dfg.difZ).trans ?_
  rw [reset_self, add_mul, mul_assoc _ (p.booster i I x)]
  rfl

theorem Coppery.tangent (h : p.Coppery d I f) (he : I.wing = p.e) (hd : d ∈ B.D) :
    p.Coppery d I (along (p.tangentAt i) f) := by
  let t := p.tangentAt i
  have l := h.lives.along_ap t
  have s := h.lives.envelope I
  have a := h.wave.tangent hd (s.mono (ap_face he)) i
  have b := (p.fires_booster i he).run h.wave s hd
  refine ⟨l, (a.add b).congr fun x => ?_⟩
  rw [see_envelope, eq_div_iff (rock_ne _ _)]
  by_cases hx : x ∈ aperture I
  · exact (h.d_tangent i he hd hx).symm
  · have z {g : Prof} (l : Lives (aperture I) g) : x.see g = 0 :=
      not_ne_iff.mp fun ne => hx (l x ne)
    change (x.see (along t (envelope I f)) + x.see (envelope I f) * _) * _ = x.see (along t f)
    rw [z (s.along_ap t), z s, z l, zero_mul, add_zero, zero_mul]

theorem Coppery.dx (h : p.Coppery d I f) (he : I.wing = p.e) (hd : d ∈ B.D) :
    p.Coppery d I (dx r I.wing i f) := by
  let a j := printAt (fun x => ((p.wing x.c).jac x.z x.a)⁻¹ j i)
  have h' (j) : p.Coppery d I (a j * along (p.tangentAt j) f) :=
    (h.tangent j he hd).by_coeff ((p.jac_inv_crops j i).glows.fires.mono (ap_face he)) hd
  have e : Copper.dx r I.wing i f = ∑ j, a j * along (p.tangentAt j) f := by
    rw [he]
    refine via_point fun x => ?_
    change difZ (x.view f) x.sp (motion (r.snap x.c) p.e x.sp i) = _
    rw [Bearing.motion_sum _ _ _ (h.holAt he hd x)]
    rw [Point.see, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => Algebra.smul_def ..
  rw [e]
  exact (stable he d).sum fun j _ => h' j

end Port

/-! ## The ruling stream

Toll at a vertex: the rock agrees with the canonical representative
up to twist, and the twist does not change on the exact ruling.
This reduces us to ringing the dormant wave. We can run that in
slope coordinates, as two one-sided integrals: when moving to
children we have the corresponding guard.
-/

def Point.slide (x : Point) (t : K) := x.put (x.sp.slide t)

def Point.line (x : Point) (f : Prof) (t : K) := (x.slide t).see f

theorem lifts_line (h : Hull.Good f) (x : Point) : Lifts (x.line f) :=
  ((LiftsOn.const _).pair ((LiftsOn.const _).pair ((LiftsOn.const _).pair
    (((LiftsOn.const _).pair LiftsOn.id).pair (.const _))))).post (h x.1)

theorem twist_slide (I : Addr) (x : Point) (t) : twist I (x.slide t) = twist I x := by
  cases I with
  | mask => rfl
  | hard e l k =>
    by_cases hs : staff.solo l = true
    · simp only [twist, charm, Glyph.twist, hs, ↓reduceIte]; rfl
    · have a : signet e l (x.slide t) = signet e l x := by
        simp only [signet, Snap.record, Snap.sample, ite_eq_right hs]
        rfl
      simp only [twist, charm, a]; rfl

namespace Port
variable (p) (i : Axis.Use)

abbrev fringe (x : Point) : KC := (p.wing x.c).fringe x.a

theorem fringe_lit (hf : p.fringe x ≠ 0) : p.Lit x := by
  have hx := Wing.canvas_of_fringe ((KC.ofK_eq_zero _).not.mp hf)
  unfold Lit Wing.Lit
  rw [(p.wing_rich _).aperture.light (lt_trans (by norm_num) hx)]
  exact Stave.bright_one

variable {p}

theorem slide_face {t} (ht : p.Face (x.slide t)) (hf : p.fringe x ≠ 0) : p.Face x :=
  Stave.Open.fringe ht.1 ((KC.ofK_eq_zero _).not.mp hf)

theorem slide_aperture (he : I.wing = p.e) {t} (ht : x.slide t ∈ aperture I)
    (hf : p.fringe x ≠ 0) : x ∈ aperture I := by
  have h := slide_face (ap_face he ht) hf
  cases I with
  | mask e => change e = _ at he; subst e; exact h
  | hard e => change e = _ at he; subst e; exact ⟨h,ht.2⟩

theorem Face.channel (hx : p.Face x) : (p.wing x.c).Channel x.l :=
  (p.wing_rich _).channel (Stave.Open.shine_pos hx.1)

variable (p)

def ring (f : Prof) (x : Point) : KC :=
  (p.wing x.c).ring x.l i (x.line f) x.a.2

def bell (f : Prof) : Prof :=
  printAt fun x => p.fringe x * p.ring i f x

theorem bell_lives (he : I.wing = p.e) (h : Lives (aperture I) f) :
    Lives (aperture I) (p.bell i f) := by
  intro x hx
  have hf := left_ne_zero_of_mul hx
  by_contra hn
  have z : x.line f = 0 :=
    funext fun t => not_ne_iff.mp fun e => hn (slide_aperture he (h (x.slide t) e) hf)
  refine right_ne_zero_of_mul hx ?_
  rw [ring, z, ((p.wing _).ring_linear ..).map_zero]; rfl

theorem toll_bell (he : I.wing = p.e) (hv : ¬I.Virtual) (hl : License r d I)
    (hd : d ∈ B.D) (f) (x : Point) :
    x.see (toll r I i f) = rock I x * x.see (p.bell i (envelope I f)) := by
  have e (z : Point) : z.see (strip r I f) = twist I z * z.see (envelope I f) := by
    refine (div_eq_iff (rep_ne _ _ _ _)).mpr ?_
    change z.see f = _
    conv => lhs; rw [← recover I f z, rock_of_vertex hv hl hd]
    change _ = _ * canon I z
    ac_rfl
  have line : x.line (strip r I f) = twist I x • x.line (envelope I f) :=
    funext fun t => (twist_slide I x t ▸ e (x.slide t))
  change canon I x * (_ * (x.snap.wing I.wing).ring _ _ (x.line (strip r I f)) _) = _
  rw [line, (Wing.ring_linear ..).map_smul, Pi.smul_apply, smul_eq_mul,
      rock_of_vertex hv hl hd, he]
  change canon I x * (p.fringe x * (twist I x * p.ring i (envelope I f) x)) =
    _ * (p.fringe x * p.ring i (envelope I f) x)
  ac_rfl

/-! ### Edge integrands -/

def lever (s : Side) (x : Point) : K :=
  match s with
  | .plus => (p.wing x.c).aboveFactor x.l i x.a.2
  | .minus => (p.wing x.c).belowFactor x.l i x.a.2

def weight (s : Side) (x : Point) : K :=
  (p.wing x.c).warp.stretch ((p.wing x.c).warp.bend x.a) * p.lever i s x

def arm (s : Side) (f : Prof) : Prof :=
  f * printAt (fun x => p.weight i s x)

theorem weight_glows (s) : p.Glows p.face (p.weight i s) := by
  have ht : p.Glows p.face (fun x => (p.wing x.c).tick x.l x.a.2) := p.ret_tick.fires
  have hl : p.Glows p.face (fun x => (p.wing x.c).latch x.l x.a.2) := p.ret_hinge.fires
  refine Glows.mul p.ret_stretch.fires ?_
  cases i with
  | C => cases s <;> exact ht
  | T =>
    cases s with
    | plus => exact hl.sub (.const _)
    | minus => exact hl

variable {p}

theorem Wave.arm (h : p.Wave d m f) (l : Lives p.face f) (hd : d ∈ B.D) (s) :
    p.Wave d m (p.arm i s f) :=
  (p.weight_glows i s).fires.run h l hd

variable [Axis.RingTheory]

theorem lever_guard (hx : p.Face x) {s} (hne : p.lever i s x ≠ 0) :
    (p.wing x.c).warp.limit s ((p.wing x.c).warp.bend x.a) = 1 := by
  have a := (p.wing_rich x.c).aperture
  have hs := Stave.Open.shine_pos hx.1
  cases s with
  | plus =>
    apply a.guard_plus hx.lit hs
    cases i with
    | C => exact (hx.channel.tick_mem hne).2.ne
    | T => exact sub_ne_zero.mp hne
  | minus =>
    apply a.guard_minus hx.lit hs
    cases i with
    | C => exact (hx.channel.tick_mem hne).1.ne'
    | T => exact hne

theorem arm_guard (l : Lives p.face f) {s} (hne : x.see (p.arm i s f) ≠ 0) :
    |(p.single x).2| ≤ 1 ∧ p.pal.fence s 0 x.1 (p.single x) = 1 := by
  obtain ⟨h,lw⟩ := mul_ne_zero_iff.mp hne
  have hx : p.Face x := l x h
  have v : p.lever i s x ≠ 0 :=
    right_ne_zero_of_mul ((KC.ofK_eq_zero _).not.mp lw)
  refine ⟨p.slope_abs hx.lit, ?_⟩
  let w := p.wing x.c
  change flare 0 (w.chart.light (w.warp.unbend (w.warp.bend x.a))) *
    flare 0 (w.warp.limit s (w.warp.bend x.a)) = 1
  dsimp only [w]
  rw [(p.wing_rich _).warp.unbend_bend, hx.flare, lever_guard i hx v,
      ChartTheory.flare_one (by norm_num), one_mul]

theorem via_double (p : Port) {P : β → Double → Prop} (h : ∀ x : Point, P x.1 (p.bend x.1 x.2))
    (b z) : P b z := by
  rw [← p.bend_unbend b z]
  exact h (b, p.unbend b z)

def fringeY (p : Port) := p.unpack (fun c _ _ a => (p.wing c).fringe a)

theorem fringe_here (p : Port) (x : Point) :
    p.fringeY x.1 (p.single x) = p.fringe x :=
  p.unpack_locate _ x.c x.θ x.z x.a

def run (p : Port) (i : Axis.Use) (s : Side) (f : Prof) :=
  p.toAffine (Cloud.stream s 1 (p.toSlope (p.arm i s f)))

theorem Wave.run (h : p.Wave d m f) (l : Lives p.face f) (hd : d ∈ B.D) (s) :
    p.Wave d m (printAt p.fringe * p.run i s f) := by
  have hf : ∀ b (z : Double), p.fringeY b z.1 ≠ 0 → |z.1.2| ≤ 1 := by
    refine via_double p fun x hx => ?_
    change p.fringeY _ (p.single x) ≠ 0 at hx
    rw [fringe_here] at hx
    exact p.slope_abs (p.fringe_lit hx)
  have w := wave_affine (p.works.stream (s := s) hd (h.arm i l hd s)
    ⟨0,rfl⟩ p.ret_fringe zero_lt_one Price.one (via_double p fun x hx => by
      rw [slope_bend] at hx
      exact arm_guard i l hx) (fun b z => hf b (z,0)))
  exact w.congr fun x => congrArg (· * x.see (p.run i s f)) (p.fringe_here x)

/-! ### The run in slope coordinates -/

def aim (p : Port) (i : Axis.Use) (s : Side) (f : Prof) (x : Point) (y : K) : KC :=
  p.toSlope (p.arm i s f) x.1 (((p.single x).1,y),x.t)

theorem Wave.aim_lifts (h : p.Wave d m f) (l : Lives p.face f) (hd : d ∈ B.D) (s x) :
    Lifts (p.aim i s f x) :=
  (((LiftsOn.const _).pair LiftsOn.id).pair (.const _)).post
    ((p.unbend_lifts x.1).post ((h.arm i l hd s).good x.1))

def handle (w : Wing K) (l : Launch K) (i : Axis.Use) : Side → K → K
  | .plus => w.aboveFactor l i
  | .minus => w.belowFactor l i

theorem aim_eq (p : Port) (s f x) :
    p.aim i s f x = (p.wing x.c).bySlope x.l (handle (p.wing x.c) x.l i s) (x.line f) := by
  funext y
  let w := p.wing x.c
  let t := w.warp.aff (x.l,y)
  have lever : p.lever i s (x.slide t) = handle w x.l i s t := by cases s <;> rfl
  have stretch : difZ (fun u => w.warp.aff (x.l,u)) y 1 =
      w.warp.stretch (x.l,y) :=
    (((HasDifZ.const x.l).pair (HasDifZ.id (x := y) (v := 1))).comp
      ((p.wing_rich x.c).smooth.warp_aff.holAt _)).difZ
  change x.line f t * ((w.warp.stretch (w.warp.bend (w.warp.unbend (x.l,y))) *
    p.lever i s (x.slide t) : K) : KC) =
    (difZ (fun u => w.warp.aff (x.l,u)) y 1 * handle w x.l i s t) • x.line f t
  have e : w.warp.bend (w.warp.unbend (x.l,y)) = (x.l,y) :=
    (p.wing_rich x.c).warp.bend_unbend _
  rw [e, lever, stretch, smul_cast]

theorem left_interval {g : K → KC} (hg : Lifts g) (y : K) :
    (∫ᶻ t in 0..3, g (y + -1 * t)) = ∫ᶻ t in (y-3)..y, g t := by
  have l : Lifts (fun t => g (t+y)) := (LiftsOn.id.add (.const _)).post hg
  have h := boxZ_scale (a := 0) (b := 3) (c := -1) (l.restrict _)
  have n : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  rw [n, pow_one, neg_one_smul, smul_zero, neg_one_smul,
    boxZ_translate (hg.restrict _), zero_add, neg_add_eq_sub,
    boxZ_symm_k (hg.restrict _), neg_inj] at h
  simp only [add_comm y (-1 * _)]
  exact h

theorem right_interval {g : K → KC} (hg : Lifts g) (y : K) :
    (∫ᶻ t in 0..3, g (y + 1 * t)) = ∫ᶻ t in y..(y+3), g t := by
  simp only [one_mul]
  simp_rw [add_comm y]
  rw [boxZ_translate (hg.restrict _), zero_add]

theorem see_run (s f) (x : Point) :
    x.see (p.run i s f) =
    ∫ᶻ t in 0..3, p.aim i s f x ((p.single x).2 + s.sign * t) := by
  simp only [Point.see, run, toAffine, Cloud.stream, mul_one]; rfl

theorem Wave.see_bent (h : p.Wave d m f) (l : Lives p.face f) (hd : d ∈ B.D) (x : Point) :
    x.see (p.run i .minus f) + x.see (p.run i .plus f) =
      (p.wing x.c).bentRing x.l i (x.line f) (p.single x).2 := by
  simp only [see_run, Side.sign]
  rw [left_interval (h.aim_lifts i l hd ..), right_interval (h.aim_lifts i l hd ..)]
  simp only [aim_eq]; rfl

theorem Wave.bell (h : p.Wave d m f) (l : Lives p.face f) (hd : d ∈ B.D) :
    p.Wave d m (p.bell i f) := by
  refine ((h.run i l hd .minus).add (h.run i l hd .plus)).congr fun x => ?_
  change p.fringe x * x.see (p.run i .minus f) + p.fringe x * x.see (p.run i .plus f) =
    p.fringe x * p.ring i f x
  rw [← mul_add, h.see_bent i l hd, ring]
  by_cases hf : p.fringe x = 0
  · rw [hf, zero_mul, zero_mul]
  congr 1
  by_cases hx : p.Face x
  · exact (hx.channel.ring_bent ((p.wing_rich _).bent x.l)
      ((p.wing_rich _).aperture.slope hx.lit)
      (lifts_line h.good x) (fun _ _ => rfl) _).symm
  · have z : x.line f = 0 :=
      funext fun t => not_ne_iff.mp fun e => hx (slide_face (l (x.slide t) e) hf)
    rw [z, (Wing.ring_linear ..).map_zero]
    simp [Wing.bentRing, Wing.bySlope]

theorem Coppery.toll (h : p.Coppery d I f) (he : I.wing = p.e) (hv : ¬I.Virtual)
    (hl : License r d I) (hd : d ∈ B.D) :
    p.Coppery d I (toll r I i f) := by
  have e := p.toll_bell i he hv hl hd f
  have s := h.lives.envelope I
  constructor
  · intro x hx
    rw [e] at hx
    exact p.bell_lives i he s x (right_ne_zero_of_mul hx)
  · refine (h.wave.bell i (s.mono (ap_face he)) hd).congr fun x => ?_
    rw [see_envelope, eq_div_iff (rock_ne _ _), e, mul_comm]

end Port

open Port

/-! ## Furnishing the gilt

For each address, simultaneously for all ports on this wing.
Allow multipliers available also in conjugate, seam-compatible
in offset.
-/

structure Load (I : Addr) where
  q : Tk
  active : q.Active (r.seat.wing I.wing)

abbrev Load.port (u : Load I) : Port := ⟨I.wing, u.q, u.active⟩

theorem Load.ap_face (u : Load I) : aperture I ⊆ u.port.face :=
  Backend.ap_face rfl

abbrev Sample := Case × Spot
def Point.sample (x : Point) : Sample := (x.c,x.sp)

structure Shine (I : Addr) (g : Sample → KC) : Prop where
  fires (u : Load I) : u.port.Fires 0 0 (aperture I) (fun x => g x.sample)
  mirror (u : Load I) : u.port.Fires 0 0 (aperture I) (fun x => star (g x.sample))
  seam {z z' : K} {c a t} : Seam z z' → On r I c (z,a,t) → On r I c (z',a,t) →
    g (c,z,a,t) = g (c,z',a,t)

namespace Shine
variable {g k : Sample → KC} (h : Shine I g)
include h

theorem agree (e : ∀ x : Sample, On r I x.1 x.2 → g x = k x) : Shine I k where
  fires u := (h.fires u).congr fun _ hx => e _ hx
  mirror u := (h.mirror u).congr fun _ hx => congrArg _ (e _ hx)
  seam s a b := (e _ a).symm.trans ((h.seam s a b).trans (e _ b))

theorem add (l : Shine I k) : Shine I (fun x => g x + k x) where
  fires u := (h.fires u).add (l.fires u)
  mirror u := by simp only [star_add]; exact (h.mirror u).add (l.mirror u)
  seam s a b := congrArg₂ _ (h.seam s a b) (l.seam s a b)

theorem mul (l : Shine I k) : Shine I (fun x => g x * k x) where
  fires u := (h.fires u).pre (l.fires u)
  mirror u := by simp only [star_mul]; exact (l.mirror u).pre (h.mirror u)
  seam s a b := congrArg₂ _ (h.seam s a b) (l.seam s a b)

theorem conj : Shine I (fun x => star (g x)) where
  fires := h.mirror
  mirror u := by simp only [star_star]; exact h.fires u
  seam s a b := congrArg _ (h.seam s a b)

theorem neumann {v : ℝ} (hv : 0 < v)
    (hp : ∀ x : Sample, On r I x.1 x.2 → Price v (1 - g x)) : Shine I (fun x => (g x)⁻¹) where
  fires u := (h.fires u).neumann hv fun _ hx => hp _ hx
  mirror u := by
    simp only [star_inv₀]
    refine (h.mirror u).neumann hv fun x hx => ?_
    rw [← star_one KC, ← star_sub]
    exact (hp x.sample hx).conj
  seam s a b := congrArg _ (h.seam s a b)

end Shine

def basis (I : Addr) : Filigree Sample where
  Gold := Shine I
  const _ := ⟨fun _ => Fires.const _, fun _ => Fires.const _, fun _ _ _ => rfl⟩
  add := Shine.add
  mul := Shine.mul

theorem ore {g : Sample → K}
    (h : ∀ u : Load I, u.port.Glows (aperture I) (fun x => g x.sample))
    (s : ∀ c a t {z z'}, Seam z z' → g (c,z,a,t) = g (c,z',a,t)) :
    (basis I).Ore g := by
  refine ⟨fun u => (h u).fires, fun u => ?_, fun b _ _ => congrArg _ (s _ _ _ b)⟩
  simp only [KC.star_def, KC.conj_ofK]
  exact (h u).fires

theorem ore_air (g : Case → K4 → K)
    (h : o.air (fun b x => g (b,x.1) x.2)) :
    (basis I).Ore (fun x => g x.1 ((r.snap x.1).hit I.wing x.2)) :=
  ore (fun u => (u.port.glows_air (g := fun b x => g (b,x.1) x.2) h).mono u.ap_face)
    fun c a _ _ _ b => congrArg (g c) (b.hit c I.wing a)

def gilt (I : Addr) : Gilt r.snap I.wing I.lane where
  toFiligree := basis I
  agree := Shine.agree
  conj := Shine.conj
  neumann h hv := Shine.neumann h hv
  fringe := ore (fun u => u.port.ret_fringe.fires) (by intros; rfl)
  mix {l} j k e := by
    refine ore (fun u => (u.port.glows_mix l j k).mono ?_) (by intros; rfl)
    intro x hx
    change x.snap.GiltFace I.wing I.lane x.sp at hx
    rw [e] at hx
    exact live_pool hx
  nom j k := ore_air (fun c x => nom c x j k) (com.stocked.nominal j k)
  nom_inv j k := ore_air (fun c x => (nom c x)⁻¹ j k) (com.stocked.nominal_inv j k)
  vol := ore_air (fun c x => Stave.volume (nom c x)) com.stocked.vol
  vol_inv := ore_air (fun c x => (Stave.volume (nom c x))⁻¹) com.stocked.vol_inv
  w j k := ore (fun u => (u.port.w_crops j k).glows.mono u.ap_face)
    fun c a _ _ _ h => congrArg (fun f : Coord K → Mat K => f a j k) (h.w c I.wing)
  pol j k := ore (fun u => (u.port.pol_crops j k).glows.mono u.ap_face)
    fun c a _ _ _ h => congrArg (fun f : Coord K → Mat K => f a j k) (h.pol c I.wing)
  opt j := ore (fun u => (u.port.opt_crops j).glows.mono u.ap_face)
    fun c a _ _ _ h => congrFun (h.opt c _ a) j
  opt_inv := ore (fun u => u.port.opt_inv_crops.glows.mono u.ap_face)
    fun c a _ _ _ h => congrArg Inv.inv (congrFun (h.opt c _ a) 0)
  jac j k := ore (fun u => (u.port.jac_crops j k).glows.mono u.ap_face)
    fun c a _ _ _ h => congrArg (fun m : Wing.M4 => m j k) (h.jac c I.wing a)
  jac_inv j k := ore (fun u => (u.port.jac_inv_crops j k).glows.mono u.ap_face)
    fun c a _ _ _ h => congrArg (fun m : Wing.M4 => m⁻¹ j k) (h.jac c I.wing a)
  frame j k := ore (fun u => (u.port.frame_crops j k).glows.mono u.ap_face)
    fun c a _ _ _ h => congrArg (fun m : Wing.M4 => m j k) (h.frame c I.wing a)
  frame_inv j k := ore (fun u => (u.port.frame_inv_crops j k).glows.mono u.ap_face)
    fun c a _ _ _ h => congrArg (fun m : Wing.M4 => m⁻¹ j k) (h.frame c I.wing a)
  screen j k := ore (fun u => (u.port.screen_crops j k).glows.mono u.ap_face)
    fun c a _ _ _ h => congrArg (fun m : Mat K => m j k) (h.screen c I.wing a (nom c))
  screen_inv j k := ore (fun u => (u.port.screen_inv_crops j k).glows.mono u.ap_face)
    fun c a _ _ _ h => congrArg (fun m : Mat K => m⁻¹ j k) (h.screen c I.wing a (nom c))
  area := ore (fun u => u.port.area_crops.glows.mono u.ap_face)
    fun c a _ _ _ h => h.area c _ a _
  area_inv := ore (fun u => u.port.area_inv_crops.glows.mono u.ap_face)
    fun c a _ _ _ h => congrArg Inv.inv (h.area c _ a _)
  quad t := ore (fun u => (u.port.quad_inv_crops t).glows.mono u.ap_face)
    fun c a _ _ _ h => congrArg (fun m : Mat K => (t ⬝ᵥ m⁻¹.mulVec t)⁻¹) (h.screen c _ a _)

theorem plain (I) : Plain r o I (gilt I) := by
  intro ht g hg c
  rintro ⟨z,a,t⟩ ⟨z',a',t'⟩ h h' ha ht'
  change a = a' at ha
  change t = t' at ht'
  subst a' t'
  exact Shine.seam hg (.inr ht) h h'

/-! ## Mask operations -/

theorem off_timer (h : Lives p.face f) (x : Point) (hx : x ∉ p.face) (t) :
    f.timer x.c x.θ x.sp t = 0 :=
  not_ne_iff.mp fun ne => hx (h (x.put (x.z,x.a,t)) ne)

theorem tick_eq (f : Prof) : tick f = along (fun _ => (0,0,1)) f := by
  refine via_point fun x => difZ_congr_line (f := f.timer x.c x.θ x.sp) (g := x.view f) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  change x.view f (x.z,x.a,x.t+t • 1) = _
  simp [Point.z, Point.a, Point.t, Spot.z, Spot.a, Spot.t]
  congr 1
  exact Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)

theorem ret_of_wave {Y : Panel} (hd : d ∈ B.D) (h : p.Wave d 0 Y.expand) :
    p.Ret d Y := by
  have e : Cloud.mean (p.toSlope Y.expand) = p.unpack Y :=
    funext fun b => funext fun z => unitZ_const (A := K) (p.unpack Y b z)
  rw [Ret, ← e]
  exact p.works.mean hd h

theorem Port.mask (p : Port) (hd : d ∈ B.D) :
    Mask r o B J scene p.q d p.e (p.Coppery d (.mask p.e)) where
  tick h := by
    obtain ⟨l,w⟩ := p.mask_iff.mp h
    rw [tick_eq, p.mask_iff]
    exact ⟨Lives.along_ap (I := .mask p.e) l _, w.along_const hd _⟩
  conv {f χ} h u s t := by
    obtain ⟨l,w⟩ := p.mask_iff.mp h
    have wf := p.works.pan t hd w u s
    refine p.mask_iff.mpr ⟨?_, wf⟩
    intro x hx
    by_contra n
    apply hx
    change (∫ᶻ v, χ v * f.timer x.c x.θ x.sp _) = 0
    simp only [off_timer l x n, mul_zero, integralZ_zero]
  mean {f} h := by
    obtain ⟨l,w⟩ := p.mask_iff.mp h
    have wf := p.works.atW hd (p.works.mean hd w)
    refine p.mask_iff.mpr ⟨?_, wf⟩
    intro x hx
    by_contra n
    apply hx
    change integralZ unitZ (f.timer x.c x.θ x.sp) = 0
    rw [funext (off_timer l x n), integralZ_zero]
  pan {f} h := by
    obtain ⟨l,w⟩ := p.mask_iff.mp h
    have wf := p.works.circle hd w
    refine p.mask_iff.mpr ⟨?_, wf⟩
    intro x hx
    by_contra n
    apply hx
    change circlePrimitive (f.timer x.c x.θ x.sp) _ = 0
    simp only [circlePrimitive, off_timer l x n, mul_zero, integralZ_zero]
  thermal {Y} g w s h := by
    have ret : p.Ret d (p.tilt Y) := ret_of_wave hd (p.mask_iff.mp h).2
    exact (input.tilt p.q hd).ascend (r := fee 300) (H := o.band) p.offset_le
      (sub_add_cancel ..).le (by penfee [badged.pitch]) g w s ret

variable [Axis.RingTheory]

/-! ## Station and assembly -/

theorem Load.station (u : Load I) (hd : d ∈ B.D) (hl : License r d I) :
    Station r o B J u.q d I (u.port.Coppery d I) (gilt I) where
  stable := Coppery.stable rfl _
  lit h c θ x := h.lives (Point.of c θ x)
  uniform h := h.uniform rfl hd
  strip_uniform h := h.strip_uniform rfl hd
  dx h i := h.dx i rfl hd
  toll h hv i := h.toll i rfl hv hl hd
  test h hp hu hs n m :=
    h.by_coeff ((fires_test (p := u.port) hp hu hs n m).mono u.ap_face) hd
  coat h hg := h.by_coeff (Shine.fires hg u) hd
  echo {_ c c' x y} h dry veil hx hy ez et hit center knit copy ag θ := by
    have m : u.port.Match d (Point.of c θ x) (Point.of c' θ y) :=
      ⟨dry,veil,hx.face,hy.face,rfl,ez,et,hit,center,knit,ag⟩
    exact h.echo m hd copy

def rack : Rack r B where
  wave q d I f := ∀ p : Port, I.wing = p.e → q = p.q → p.Coppery d I f
  gilt := gilt

theorem Load.wave (u : Load I) (d) : rack.wave u.q d I = u.port.Coppery d I := by
  funext f
  refine propext ⟨fun h => h u.port rfl rfl, fun h p he hq => ?_⟩
  rcases p with ⟨e,q,hp⟩
  change I.wing = e at he
  change u.q = q at hq
  subst e q
  exact h

theorem furnace : Furnace r o B J scene rack where
  borne := Bearing.borne _ _ _
  plain := plain
  station {q d I} g := by
    let u : Load I := ⟨q,g.active⟩
    rw [show rack.wave q d I = _ from u.wave d]
    exact u.station g.degree g.license
  mask {q d e} g := by
    let u : Load (.mask e) := ⟨q,g.active⟩
    rw [show rack.wave q d (.mask e) = _ from u.wave d]
    exact u.port.mask g.degree
  mono {q q' d I _} g _ le h p he hq :=
    let u : Load I := ⟨q,g.active⟩
    (h u.port rfl rfl).mono g.degree he (le.trans hq.le)
  mul g l hd m a b p he hq := by
    have e := m.wing.symm.trans he
    exact (a p e hq).mul (b p (m.wing_right.trans e) hq) hd e g.license l.license m
  mul_thermal _ hd hq hy h p he hp := by
    rw [he]
    exact (h p he hp).by_fires
      ((p.fires_backdrop (hq.trans_le hp.le) (down.mem hd le_self_add) hy).mono (ap_face he)) hd
  seed {n j _ d _} g hj e hp p he _ := by
    subst d
    exact p.coppery_seed n j _ he hp hj g.degree

end Copper.Backend
end

open ZoomCalc DSL ChirpPair

theorem makeCopperTheory
    [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [GenericTheory] [IntegrationTheory] [HullTheory] [Hull.SepTheory]
    [Stave.Theory] [Stave.ShadeTheory] [Axis.RingTheory] [SpotTheory]
    [ChartTheory] [RetTheory] [PairTheory] [CloudTheory] :
    CopperTheory where
  furnace := by
    intro _ t σ β ρ _ s r o B J S h
    obtain rfl := h.scene
    let : Copper.Backend.Context := { t, σ, β, ρ, staff := s, r, o, B, J, input := h }
    exact ⟨_,Copper.Backend.furnace⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pen.makeCopperTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
