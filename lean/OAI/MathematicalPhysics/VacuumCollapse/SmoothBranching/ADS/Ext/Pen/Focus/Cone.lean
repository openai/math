module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Focus.Speed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.PoseChart.OFocusBoost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI

/-!
# Large cone, and the Focus theorem

Build an auxiliary optical chamber (studio) for a very large cone.
Recall that we analyze this locally about a given pose and nevertheless
have to estimate Hamiltonian derivatives. The `Stage` analysis lets us
pay for appropriate paths even though the velocities can be quite large.
This file contains the cone geometry, including the overlap and placing
knots in the cone for very large angles.

Then we conclude `Pen.FocusTheory`; see `O.Focus.Core`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Focus

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-!
## Local stage for the large angular aperture

See `O.Focus.Core` for the auxiliary studio theorem. Here we set up
coordinates from one pose, then use a boost to normalize velocity
and momentum for a large cone. For optical estimates we keep the
Hamilton equations but instead of the raw momentum we can move
the normalized one (see `path`).
-/

section

open ZoomCalc DSL Lucid
open Avg (Port)
open Raw (PriceOn)
open OpticK (Phase)

variable [Zoom]
variable {s : Staff} {k : Key} {kind : Which}

open Wing Stave PoseChart Matrix Filter

/-- Setting for the large angular construction. `origin` is the spacetime
point of interest, but we'll work over a disc. We keep an ordinary
port for comparison. -/
structure Stage (k : Key) (p : Snap s K) (ct : K) where
  origin : K4
  e : Bool
  j : Branch
  r : Gear
  Ω : Port
  δ : ℝ
  pos : 0 < δ
  le : δ ≤ k.w 0
  illum : p.IllumAt k r Ω
  wide : Avg.Wide (k.w 10) Ω
  pad : Bright ((p.stave.wing e).chart.pad origin)
  share : Bright ((p.stave.wing e).chart.share j origin)
  band : ((p.stave.wing e).pick e ct j origin).1 ∈ r.band (1 / 10) (9 / 10)

namespace Stage
open Stave.Glimmer

variable {p : Snap s K} {ct : K} (b : Stage k p ct)

/-! ## Placement over a disc -/

abbrev region := disc (k.w 40000) b.origin
abbrev wing : Wing K := p.stave.wing b.e
def pick := b.wing.pick b.e ct b.j
def F (x) := b.wing.frame 0 (b.pick x).1 (b.pick x).2

theorem rich : b.wing.Rich b.r p.nom := b.illum.rich.pen b.e
theorem entry : b.r.b ≤ k.w 0 := b.illum.aligned.entry

theorem pitch : b.r.pitch = k.w 20000 := b.illum.aligned.pitch
theorem valid : b.r.Valid := b.rich.valid
theorem nonneg : 0 ≤ b.r.b := Glimmer.nonneg b.valid
theorem nominal : Nominal b.r p.nom := b.rich.nominal

include b in
theorem scale : ExactPrice (size k) p.scale := scale_exact b.illum.aligned.fine

include b in
theorem ne : p.scale ≠ 0 := b.scale.low.ne_zero

theorem core : b.region ⊆ disc b.r.b b.origin := disc_anti (by penfee [b.entry])

theorem pickup : b.wing.PickUp b.r b.e ct b.j b.origin :=
  b.rich.pickup b.pad b.share b.e ct

theorem hol_pick : Hol b.pick b.region := fun _ ha hm =>
  (b.pickup.hol ((Arc.const ct).pair ha) (fun _ ht =>
    ⟨mem_disc_self, disc_anti (by penfee [b.entry, b.pitch]) (hm ht)⟩) : _)

variable {x : K4}

theorem box (hx : x ∈ b.region) :
    b.pick x ∈ disc b.r.offset (b.pick b.origin).1 ×ˢ disc (100 * b.r.b) (b.pick b.origin).2 := by
  have h := b.pickup.lip (p := 0) le_rfl mem_disc_self
    (disc_anti (by penfee [b.entry, b.pitch]) hx)
  rw [add_zero, add_zero] at h
  exact ⟨disc_anti b.valid.offset_le h.1, disc_anti (by penfee [b.entry, b.pitch]) h.2⟩

theorem band' (hx : x ∈ b.region) :
    (b.pick x).1 ∈ b.r.band (1 / 20) (19 / 20) :=
  band_disc b.valid b.band
    ⟨1/20, by norm_num, by rw [map_div₀, map_one, map_ofNat]; norm_num⟩
    ⟨1/20, by norm_num, by rw [map_div₀, map_one, map_ofNat]; norm_num⟩ (b.box hx).1

theorem window (hx : x ∈ b.region) :
    (b.pick x).1 ∈ b.r.window :=
  band_mono b.valid (by norm_num) le_rfl (b.band' hx)

theorem positive (hx : x ∈ b.region) :
    (b.pick x).1 ∈ b.r.positive :=
  band_positive b.valid (by norm_num) (by norm_num) (b.band' hx)

section

variable [ArcTheory]

theorem place (hx : x ∈ b.region) :
    b.wing.Places b.e ct x (b.pick x).1 (b.pick x).2 :=
  b.rich.pick
    (move (b.rich.smooth.chart_pad.hol _) b.rich.chart.pad b.pad (b.core hx))
    (Bright.pos (move ((b.rich.smooth.chart_share b.j).hol _)
      (b.rich.chart.share b.j) b.share (b.core hx))) b.e ct

theorem match_pose (hx : x ∈ b.region) {e z a}
    (h : (p.stave.wing e).Places e ct x z a)
    (hz : z ∈ p.flashBand) :
    b.F x = (p.stave.wing e).frame 0 z a := by
  rw [p.flashBand_eq b.illum.rich.tiled b.illum.rich.port] at hz
  have he := b.illum.rich.separate (fun _ => b.illum.mast) (b.place hx) h (b.positive hx)
    (band_positive b.valid (by norm_num) (by norm_num) hz)
  subst e
  obtain ⟨m, hi⟩ := b.rich.mate (b.place hx) h
  exact (b.rich.twins m).frame 0 hi

theorem posed (hx : x ∈ b.region) :
    b.wing.Posed b.r p.nom (b.pick x).1 (b.pick x).2 :=
  b.rich.posed (window_sub b.valid (b.window hx)) (b.place hx).lit

theorem hol_F : Hol b.F b.region :=
  (b.rich.posed_hol (b.window mem_disc_self) (b.place mem_disc_self).lit).frame.comp
    b.hol_pick (fun _ => b.box)

theorem hol_F_inv : Hol (fun x => (b.F x)⁻¹) b.region :=
  (b.rich.posed_hol (b.window mem_disc_self) (b.place mem_disc_self).lit).frame_inv.comp
    b.hol_pick (fun _ => b.box)

theorem here (hx : x ∈ b.region) :
    Tuning.Here b.r.b (p.nom x) (b.F x) ((b.F x)ᵀ * p.nom x * b.F x) := by
  have h := Tuning.of_pose b.nonneg b.nominal (b.posed hx)
  unfold Wing.metric at h
  rw [(b.place hx).hit] at h
  exact h

theorem detF (hx : x ∈ b.region) : IsUnit (b.F x).det :=
  isUnit_iff_ne_zero.mpr (b.here hx).detF.ne_zero

end

/-! ## Returning to coordinates -/

open PoseChart.Mechanics

def roseCoords (x : K4) : Coord K :=
  (b.wing.rise b.e ct (b.pick x).2.1, (b.pick x).2.2)

def unpack : Coord K →ₗ[K] K4 where
  toFun x := ![x.1 0, x.1 1, x.1 2, x.2]
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl

theorem pack_unpack (y) : pack (unpack y) = y :=
  Prod.ext (by funext i; fin_cases i <;> rfl) rfl

section

variable [ArcTheory]

theorem hol_roseCoords : Hol b.roseCoords b.region := by
  have l := b.hol_pick.snd.fst
  have hu : Hol (fun x => b.wing.u (b.pick x).1 (b.pick x).2.1) b.region := by
    refine ((b.rich.smooth.u.hol (b.pick b.origin).1 (b.pick b.origin).2.1).comp
      (b.hol_pick.fst.pair l) (fun _ hx => ⟨(b.box hx).1, ?_⟩) : _)
    exact disc_anti (by linarith only [b.nonneg]) (High.fst (b.box hx).2)
  refine Hol.pair ?_ b.hol_pick.snd.snd
  intro a ha hm i
  simp only [Wing.rise]
  split
  · exact (hu ha hm).congr fun _ ht => by rw [(b.place (hm ht)).leaf]
  · exact l ha hm i

theorem dif_roseCoords (hx : x ∈ b.region) (v : K4) :
    unpack (difZ b.roseCoords x v) = (b.F x)⁻¹ *ᵥ v := by
  obtain ⟨r⟩ := b.rich.rose (e := b.e) (clk := ct) (b.place hx).lit
    (by rw [(b.place hx).leaf]; exact b.window hx)
  have r0 : r.read (b.roseCoords x).1 = (b.pick x).2.1 := r.center
  have left : (fun y => Mechanics.pos r (b.roseCoords y)) =ᶠ[nhdsZ x] fun y => y := by
    have l : HolAt (fun y => (b.pick y).2.1) x := ⟨_, b.hol_pick.snd.fst.center hx⟩
    obtain ⟨q, hq⟩ := l.contAtZ (21 * b.r.pitch)
    refine ⟨max (k.w 40000) q, fun y hy => ?_⟩
    have ry : r.read (b.roseCoords y).1 = (b.pick y).2.1 :=
      r.read_rise (hq (disc_anti (le_max_right ..) hy))
    have pl := b.place (disc_subset hx (disc_anti (le_max_left ..) hy))
    change Mechanics.pos r (b.roseCoords y) = y
    rw [Mechanics.pos, ry, pl.leaf]
    exact pl.hit
  have mem : (b.roseCoords x).1 ∈ disc (20 * b.r.pitch) (b.roseCoords x).1 := mem_disc_self
  have d : b.F x *ᵥ unpack (difZ b.roseCoords x v) = v := by
    have h := difZ_congr left v
    rw [difZ_id, (pos_holAt r mem).difZ_comp ⟨_, b.hol_roseCoords.center hx⟩,
      ← pack_unpack (difZ ..), dif_pos r mem, r0, (b.place hx).leaf] at h
    exact h
  nth_rw 2 [← d]
  rw [mulVec_mulVec, nonsing_inv_mul _ (b.detF hx), one_mulVec]

end

/-! ## Boost, normalized momentum

Coordinates have derivative `J⁻¹`. Instead of the momentum `u` we
largely work with `P = Jᵀ u`. This describes *covector* components
in the boosted Rosen frame. For a fixed P, `raw` returns a momentum
field with that constant coordinate expression; thus a gradient,
with symmetric Jacobian.
-/

def J (x : K4) : M4 := b.F x * boost p.scale⁻¹

def coords (x : K4) : K4 :=
  (boost p.scale⁻¹)⁻¹ *ᵥ unpack (b.roseCoords x)

/-- Metric in boosted frame, renormalized. -/
def G (x : K4) : M4 :=
  p.scale^2 • ((b.J x)ᵀ * p.nom x * b.J x)

def normalized (x u : K4) : K4 := (b.J x)ᵀ *ᵥ u

def raw (P x : K4) : K4 := (b.J x)⁻¹ᵀ *ᵥ P

/-- Normalized velocity. -/
def n (z : Phase 4) : K4 := (b.G z.1)⁻¹ *ᵥ b.normalized z.1 z.2

include b in
theorem weight : Price 0 p.scale⁻¹ :=
  b.scale.inv.price.mono (by unfold size; penfee [])

include b in
theorem detm (x : K4) : IsUnit (p.nom x).det :=
  isUnit_iff_ne_zero.mpr (b.nominal.det_low x).ne_zero

variable [ArcTheory]

theorem detJ (hx : x ∈ b.region) : IsUnit (b.J x).det := by
  rw [J, det_mul, Tuning.det_boost]
  exact (b.detF hx).mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero b.ne)))

theorem hol_coords : Hol b.coords b.region :=
  (Hol.const _).mulVecZ (b.hol_roseCoords.linear unpack)

theorem dif_coords (hx : x ∈ b.region) (v) :
    HasDifZ b.coords x v ((b.J x)⁻¹ *ᵥ v) := by
  rw [J, Matrix.mul_inv_rev, ← mulVec_mulVec, ← b.dif_roseCoords hx]
  have h : HolAt b.roseCoords x := ⟨_, b.hol_roseCoords.center hx⟩
  exact ((h.hasDifZ v).linear unpack).linear (mulVecLin _)

theorem hol_J : Hol b.J b.region :=
  b.hol_F.matMulZ (.const _)

theorem hol_Ji : Hol (fun x => (b.J x)⁻¹) b.region := by
  simp only [J, Matrix.mul_inv_rev]
  exact (Hol.const _).matMulZ b.hol_F_inv

theorem price_J (hx : x ∈ b.region) : Price (-k.w 1) (b.J x) :=
  ((b.posed hx).frame.matMul (Tuning.boost_price b.weight)).mono (by penfee [b.entry])

theorem price_Ji (hx : x ∈ b.region) : Price (-k.w 410000) (b.J x)⁻¹ := by
  rw [J, Matrix.mul_inv_rev]
  exact ((Tuning.boost_inv_price b.scale.inv.low
    (by unfold size; penfee [])).matMul (b.posed hx).frame_inv).mono
      (by unfold size; penfee [b.entry])

theorem G_eq (hx : x ∈ b.region) :
    b.G x = Tuning.tune p.scale⁻¹ ((b.F x)ᵀ * p.nom x * b.F x) := by
  simpa only [G, J, inv_pow, inv_inv] using
    (b.here hx).toRosen.pull_frame rfl (inv_ne_zero b.ne)

theorem price_G (hx : x ∈ b.region) : Price (-k.w 1) (b.G x) := by
  rw [b.G_eq hx]
  exact ((b.here hx).price_tune b.weight).mono (by penfee [b.entry])

theorem price_Gi (hx : x ∈ b.region) : Price (-k.w 1) (b.G x)⁻¹ := by
  rw [b.G_eq hx]
  exact ((b.here hx).inv_tune b.weight).mono (by penfee [b.entry])

theorem detG (hx : x ∈ b.region) : IsUnit (b.G x).det := by
  rw [b.G_eq hx]
  exact isUnit_iff_ne_zero.mpr ((b.here hx).low_tune _).ne_zero

theorem Gi_eq (hx : x ∈ b.region) :
    (b.G x)⁻¹ =
      (p.scale^2)⁻¹ • ((b.J x)⁻¹ * ((p.nom x)⁻¹ * (b.J x)⁻¹ᵀ)) := by
  let := invertibleOfNonzero (pow_ne_zero 2 b.ne)
  rw [G, Matrix.inv_smul, Matrix.mul_inv_rev, Matrix.mul_inv_rev, invOf_eq_inv,
    transpose_nonsing_inv]
  rw [det_mul, det_mul, det_transpose]
  exact ((b.detJ hx).mul (b.detm _)).mul (b.detJ hx)

theorem hol_Gi : Hol (fun x => (b.G x)⁻¹) b.region :=
  let hm := (b.rich.metric_inv_reg.hol b.origin).mono b.core
  ((Hol.const _).smul (b.hol_Ji.matMulZ (hm.matMulZ b.hol_Ji.transposeZ))).congr
    (fun _ hx => (b.Gi_eq hx).symm)

theorem norm_raw (hx : x ∈ b.region) (P) :
    b.normalized x (b.raw P x) = P := by
  rw [normalized, raw, mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ (b.detJ hx),
    transpose_one, one_mulVec]

theorem raw_norm (hx : x ∈ b.region) (u) :
    b.raw (b.normalized x u) x = u := by
  rw [normalized, raw, mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ (b.detJ hx),
    transpose_one, one_mulVec]

variable {z : Phase 4}

theorem G_n (hx : z.1 ∈ b.region) :
    b.G z.1 *ᵥ b.n z = b.normalized z.1 z.2 := by
  rw [n, mulVec_mulVec, mul_nonsing_inv _ (b.detG hx), one_mulVec]

theorem ray_eq (hx : z.1 ∈ b.region) :
    ray p z = p.scale^2 • (b.J z.1 *ᵥ b.n z) := by
  rw [n, b.Gi_eq hx, smul_mulVec, mulVec_smul, smul_inv_smul₀ (pow_ne_zero _ b.ne),
    ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (b.J z.1),
    mul_nonsing_inv _ (b.detJ hx), one_mulVec]
  change _ = _ *ᵥ b.raw _ _
  rw [b.raw_norm hx]
  rfl

theorem ray_F (hx : z.1 ∈ b.region) :
    ray p z = b.F z.1 *ᵥ (fun j => S p.scale j * b.n z j) := by
  rw [b.ray_eq hx, J, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  funext j
  rw [Pi.smul_apply, boost, mulVec_diagonal, smul_eq_mul, ← mul_assoc]
  have := b.ne
  unfold S weights
  split_ifs <;> field_simp

theorem S_n (hx : z.1 ∈ b.region) (j) :
    S p.scale j * b.n z j = ((b.F z.1)⁻¹ *ᵥ ray p z) j := by
  rw [b.ray_F hx, mulVec_mulVec, nonsing_inv_mul _ (b.detF hx), one_mulVec]

theorem n_zero (hx : z.1 ∈ b.region) :
    b.n z 0 = -(z.2 ⬝ᵥ (b.F z.1).col 3) := by
  have h := b.S_n hx 0
  rw [S, ite_eq_left rfl, one_mul, ray,
    coord0 (b.detm z.1).ne_zero (b.detF hx).ne_zero (b.here hx).row,
    dotProduct_neg] at h
  exact h

/-! ## Exactness in position -/

theorem hol_raw (P) : Hol (b.raw P) b.region :=
  b.hol_Ji.transposeZ.mulVecZ (.const P)

theorem gradient (hx : x ∈ b.region) (P v) :
    difZ (fun y => P ⬝ᵥ b.coords y) x v = b.raw P x ⬝ᵥ v := by
  rw [((HasDifZ.const P).dotZ (b.dif_coords hx v)).difZ, zero_dotProduct, zero_add,
    dotProduct_mulVec, ← mulVec_transpose]
  rfl

theorem symmetry (hx : x ∈ b.region) (P v w) :
    difZ (b.raw P) x v ⬝ᵥ w = difZ (b.raw P) x w ⬝ᵥ v := by
  let f (y) := P ⬝ᵥ b.coords y
  have hf : HolAt f x := ⟨_, (Hol.const _).dotZ (b.hol_coords.center hx)⟩
  have hr : HolAt (b.raw P) x := ⟨_, (b.hol_raw P).center hx⟩
  have h (a c) :
      difZ (fun y => difZ f y c) x a = difZ (b.raw P) x a ⬝ᵥ c := by
    have he : (fun y => difZ f y c) =ᶠ[nhdsZ x] (fun y => b.raw P y ⬝ᵥ c) :=
      ⟨_, fun _ hy => b.gradient (disc_subset hx hy) P c⟩
    rw [difZ_congr he, ((hr.hasDifZ _).dotZ (.const _)).difZ, dotProduct_zero, add_zero]
  rw [← h, ← h, hf.difZ_comm]

/-! ## Hamilton field

Working with the nominal symbol means we only need the
real case here.
-/

def quad (p : Snap s K) (z : Phase 4) : K := z.2 ⬝ᵥ ray p z

def wind (p : Snap s K) (z : Phase 4) : Phase 4 :=
  ((2 : K) • ray p z, fun j => -OpticK.dx (quad p) z j)

section

include b

theorem hol_quad (z) : HolAt (quad p) z :=
  have hm : HolAt (fun x => (p.nom x)⁻¹) z.1 := ⟨_, b.rich.metric_inv_reg.hol _⟩
  HolAt.id.snd.dotZ ((hm.comp HolAt.id.fst).mulVecZ HolAt.id.snd)

omit [ArcTheory] in
theorem momentum (z : Phase 4) (u) :
    difZ (quad p) z (0, u) = u ⬝ᵥ (wind p z).1 := by
  have h := HasDifZ.id (x := z.2) (v := u)
  refine (difZ_congr_line ?_).trans
    ((h.dotZ ((HasDifZ.const (p.nom z.1)⁻¹).mulVecZ h)).difZ.trans ?_)
  · exact Eventually.of_forall fun _ => by
      simp only [quad, ray, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
        smul_zero, add_zero]
  · rw [zero_mulVec, zero_add, pair_swap (b.nominal.symm _).inv z.2, ← two_mul,
      wind, dotProduct_smul]
    rfl

theorem complex_wind (z) :
    vReal (Score.Q p.nominal) z = wind p z ∧ vImag (Score.Q p.nominal) z = 0 := by
  have eq : Score.Q p.nominal = fun y => (quad p y : KC) := by
    funext y
    rw [Qdot, quad, KC.c_dotProduct, ray, KC.cvec_mulVec, KC.cmat_inv]
    rfl
  have df (v) : difZ (Score.Q p.nominal) z v = ((difZ (quad p) z v : K) : KC) := by
    rw [eq]
    exact ((((b.hol_quad z).hasDifZ v).linear (Algebra.linearMap K KC)).difZ : _)
  simp only [vReal, vImag, OpticK.dp, OpticK.dx, df, b.momentum, single_dotProduct, one_mul,
    KC.ofK_re, KC.ofK_im, neg_zero]
  exact ⟨rfl, rfl⟩

end

theorem quad_eq (hx : z.1 ∈ b.region) :
    quad p z = p.scale^2 * (b.normalized z.1 z.2 ⬝ᵥ b.n z) := by
  rw [quad, b.ray_eq hx, dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose]
  rfl

def value (P : K4) (d : K) (x : K4) := d * quad p (x, b.raw P x)

theorem value_eq (P d) (hx : x ∈ b.region) :
    b.value P d x = d * p.scale^2 * (P ⬝ᵥ ((b.G x)⁻¹ *ᵥ P)) := by
  rw [value, b.quad_eq (z := (_, _)) hx, n, b.norm_raw hx, ← mul_assoc]

theorem hol_value (P d) : Hol (b.value P d) b.region :=
  ((Hol.const _).mul ((Hol.const P).dotZ (b.hol_Gi.mulVecZ (.const P)))).congr
    (fun _ hx => (b.value_eq P d hx).symm)

theorem price_value {P : K4} (hP : Price (-k.w 20000) P)
    {d : K} (hd : Price (k.w 150000) (d * p.scale^2)) :
    PriceOn b.region (k.w 149000) (b.value P d) := by
  intro x hx
  rw [b.value_eq P d hx]
  exact (hd.mul (hP.dotZ ((b.price_Gi hx).mulVec hP))).mono (by penfee [])

theorem correction (hx : z.1 ∈ b.region) {P : K4} (h : b.raw P z.1 = z.2)
    (d : K) (j) :
    (d • (wind p z).2 - difZ (b.raw P) z.1 (d • (wind p z).1)) j =
      -difZ (b.value P d) z.1 (Pi.single j 1) := by
  let v : K4 := Pi.single j (1 : K)
  have hr : HolAt (b.raw P) z.1 := ⟨_, (b.hol_raw P).center hx⟩
  let dr := difZ (b.raw P) z.1 v
  have dq : HasDifZ (fun x => quad p (x, b.raw P x)) z.1 v
      (difZ (quad p) z (v, dr)) := by
    have hh := (b.hol_quad _).hasDifZ_comp (HasDifZ.id.pair (hr.hasDifZ v))
    rw [h] at hh
    exact hh
  have grad : difZ (quad p) z (v, dr) =
      -(wind p z).2 j + difZ (b.raw P) z.1 (wind p z).1 j := by
    rw [show (v, dr) = (v, 0) + (0, dr) from by simp,
      (b.hol_quad z).difZ_dir_add, b.momentum]
    unfold dr
    rw [b.symmetry hx, dotProduct_single, mul_one]
    simp only [wind, neg_neg]
    rfl
  rw [grad] at dq
  unfold value
  rw [((HasDifZ.const d).mul dq).difZ, hr.difZ_dir_smul, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Given a spatial path paid for by a window (or any path with
the right velocity), supply the momentum path. Here `d` is the
multiplier size after paying a wage. Velocity is `d` times the
Hamilton field. -/
theorem path (hx : z.1 ∈ b.region)
    (hp : Price (-k.w 20000) (b.normalized z.1 z.2))
    {d : K} (hd : Price (k.w 150000) (d * p.scale^2))
    {x : K → K4} (ha : Arc x) (hm : Set.MapsTo x delta b.region)
    (h0 : x 0 = z.1) (hv : difZ x 0 1 = d • (wind p z).1) :
    ∃ u, Arc u ∧ u 0 = z.2 ∧ difZ u 0 1 = d • (wind p z).2 ∧
      ∀ t ∈ delta, Price (k.w 140000) (b.normalized (x t) (u t) - b.normalized z.1 z.2) := by
  let P := b.normalized z.1 z.2
  let a := d • (wind p z).2 - difZ (b.raw P) z.1 (d • (wind p z).1)
  have pa : Price (k.w 145000) a := by
    intro j
    unfold a P
    rw [b.correction hx (b.raw_norm hx _) d j]
    exact ((b.hol_value P d).price_difZ_disc
      (b.price_value hp hd) hx (single_price j)).neg.mono (by penfee [])
  have hr : HolAt (b.raw P) (x 0) := ⟨_, (b.hol_raw P).center (hm High.zero)⟩
  refine ⟨fun t => b.raw P (x t) + t • a,
    (b.hol_raw P ha hm).add (Arc.id.smul (.const a)), ?_, ?_, ?_⟩
  · simpa only [h0, zero_smul, add_zero] using b.raw_norm hx z.2
  · have h := hr.hasDifZ_comp ((at_zero ha).hasDifZ 1)
    rw [h0, hv] at h
    rw [(h.add (HasDifZ.id.smul (.const a))).difZ]
    simp [a]
  · intro t ht
    change Price _ (b.normalized _ _ - P)
    nth_rw 2 [← b.norm_raw (hm ht) P]
    unfold normalized
    rw [mulVec_add, add_sub_cancel_left]
    exact ((b.price_J (hm ht)).transposeZ.mulVec ((show High 0 t from ht).price.smul pa)).mono
      (by penfee [])

end Stage
end

/-! ## The cone chamber -/

section

open ZoomCalc DSL Lucid
open Avg (Port)
open Raw (PriceOn)
open OpticK (Phase)

variable [Zoom]
variable {s : Staff} {k : Key} {kind : Which}

open Wing Stave Matrix
namespace Stage

variable {p : Snap s K} {ct : K} (b : Stage k p ct)

/-- Position neighborhood. -/
abbrev area := disc (k.w 50000) b.origin

/-- Chamber with fixed height stratum, i.e. valuation of the ruling
component of momentum. As well as some coarse bounds we have a
_precise_ one for the transverse velocity; this is normalized for
the angular gain and `δ` can be as small as desired. -/
structure Cloud (h : ℝ) (z : Phase 4) : Prop where
  base : z.1 ∈ b.area
  left : -k.w 10000 ≤ h
  right : h ≤ k.w 10000
  exact : ExactPrice h (b.n z 0)
  price : Price (-k.w 11000) (b.n z)
  transverse (j) : j ≠ 0 → j ≠ 3 → Price (b.δ + h) (b.n z j)

theorem sub : b.area ⊆ b.region := disc_anti (by penfee [])

theorem mv_diff (A B : M4) (x y : K4) :
    A *ᵥ x - B *ᵥ y = A *ᵥ (x-y) + (A-B) *ᵥ y := by
  rw [mulVec_sub, sub_mulVec, sub_add_sub_cancel]

variable {h : ℝ} {z y : Phase 4}

namespace Cloud

variable {b} (m : b.Cloud h z)
include m

theorem here : z.1 ∈ b.region := b.sub m.base

variable [ArcTheory]

theorem norm : Price (-k.w 20000) (b.normalized z.1 z.2) := by
  rw [← b.G_n m.here]
  exact ((b.price_G m.here).mulVec m.price).mono (by penfee [])

theorem raw : Price (-k.w 450000) z.2 := by
  rw [← b.raw_norm m.here z.2]
  exact ((b.price_Ji m.here).transposeZ.mulVec m.norm).mono (by penfee [])

theorem move (hx : Price (k.w 55000) (y.1 - z.1))
    (hp : Price (k.w 55000) (b.normalized y.1 y.2 - b.normalized z.1 z.2)) :
    b.Cloud h y := by
  have base := disc_subset m.base (hx.high (by penfee []))
  have hy := b.sub base
  have close := b.hol_Gi.price_sub_disc (fun _ => b.price_Gi) hy m.here hx
  have d : Price (k.w 51000) (b.n y - b.n z) := by
    unfold n
    rw [mv_diff]
    exact (((b.price_Gi hy).mulVec hp).mono (by penfee [])).add
      ((close.mulVec m.norm).mono (by penfee []))
  refine ⟨base, m.left, m.right, ?_, ?_, ?_⟩
  · rw [← add_sub_cancel (b.n z 0) (b.n y 0)]
    exact m.exact.add ((d 0).high (by penfee [m.right]))
  · rw [← add_sub_cancel (b.n z) (b.n y)]
    exact m.price.add (d.mono (by penfee []))
  · intro j h0 h3
    rw [← add_sub_cancel (b.n z j) (b.n y j)]
    exact (m.transverse j h0 h3).add ((d j).mono (by penfee [b.le, m.right]))

theorem raw_move {w t : ℝ} (hz : Price t z.2)
    (hw : k.w 56000 ≤ w) (ht : k.w 56000 ≤ w + t)
    (hy : y ∈ disc w z) : b.Cloud h y := by
  have d := (mem_disc.mp hy).price
  have base : y.1 ∈ b.region := disc_subset m.here (d.1.high (by penfee [hw]))
  refine m.move (d.1.mono (by penfee [hw])) ?_
  rw [normalized, normalized, mv_diff, ← transpose_sub]
  have close := b.hol_J.price_sub_disc (fun _ => b.price_J) base m.here d.1
  exact (((b.price_J base).transposeZ.mulVec d.2).mono (by penfee [hw])).add
    ((close.transposeZ.mulVec hz).mono (by penfee [ht]))

theorem disc (hy : y ∈ disc (k.w 500000) z) : b.Cloud h y :=
  m.raw_move m.raw (by penfee []) (by penfee []) hy

end Cloud

/-! ### Height and strata -/

def clip (w : ℝ) (x : K4) : K4 := radialCutZ w x • x

theorem price_clip (w x) : Price w (clip w x) := by
  unfold clip
  by_cases h : radialCutZ w x = 0
  · rw [h, zero_smul]; exact .zero
  exact ((price_radialCutZ w x).smul (radialCutZ_support h)).mono (by simp)

theorem clip_high {w x} (hx : High w x) : clip w x = x := by
  rw [clip, radialCutZ_one hx, one_smul]

theorem clip_lifts (w) : Lifts (clip w) :=
  (lifts_radialCutZ w).smul .id

theorem clip_hol [ArcTheory] [ElemTheory] (w x) : Hol (clip w) (disc w x) :=
  (hol_radialCutZ w x).smul .id

def clamp (x : K4) := b.origin + clip (k.w 50000) (x - b.origin)

theorem clamp_here (x) : b.clamp x ∈ b.region := by
  rw [region, mem_disc, clamp, add_sub_cancel_left]
  exact (price_clip (k.w 50000) _).high (by penfee [])

/-- Globalized height, using smooth cutoffs to stay on the local
coordinate chart and within a bounded momentum range. -/
def studio : Studio where
  Ω := {z | ∃ h, b.Cloud h z}
  height z := -(clip (-k.w 460000) z.2 ⬝ᵥ (b.F (b.clamp z.1)).col 3)

variable [ArcTheory]

theorem height (hz : z ∈ b.studio.Ω) :
    b.studio.height z = b.n z 0 := by
  obtain ⟨h, m⟩ := hz
  rw [b.n_zero m.here]
  simp only [studio, clip_high (w := -k.w 460000) (m.raw.high (by penfee [])), clamp,
    clip_high (mem_disc.mp m.base), add_sub_cancel]

theorem height_bound (z) : Price (-k.w 470000) (b.studio.height z) :=
  have p := b.here (b.clamp_here z.1)
  ((price_clip _ z.2).dotZ (p.pF.transposeZ 3)).neg.mono (by penfee [b.entry])

theorem height_uniform [ElemTheory] : UniformZ (k.w 50000) b.studio.height := by
  have col : Hol (fun x => (b.F x).col 3) b.region :=
    fun _ ha hm => (b.hol_F.transposeZ ha hm 3 : _)
  have l : Lifts (fun z : Phase 4 => b.clamp z.1) :=
    (LiftsOn.const _).add ((LiftsOn.id.fst.sub (.const _)).post (clip_lifts _))
  have dot : Hol (fun p : Phase 4 => -(p.1 ⬝ᵥ p.2)) Set.univ :=
    (Hol.id.fst.dotZ Hol.id.snd).neg
  refine ⟨((LiftsOn.id.snd.post (clip_lifts (-k.w 460000))).pair
    (col.lifts_disc.comp l (fun _ _ => b.clamp_here _))).post dot.lifts_univ, ?_⟩
  intro z
  have hc : Hol (fun y => b.clamp y.1) (disc (k.w 50000) z) := by
    refine (Hol.const _).add ((clip_hol _ (z.1 - b.origin)).comp
      (Hol.id.fst.sub (.const _)) ?_)
    intro y hy
    rw [mem_disc, sub_sub_sub_cancel_right]
    exact High.fst hy
  have hp : Hol (fun y => clip (-k.w 460000) y.2) (disc (k.w 50000) z) :=
    (clip_hol (-k.w 460000) z.2).comp Hol.id.snd
      (fun _ hy => (mem_disc.mp hy).snd.mono (by penfee []))
  exact (hp.dotZ (col.comp hc (fun _ _ => b.clamp_here _))).neg

theorem height_hol : Hol b.studio.height b.studio.Ω := by
  have col : Hol (fun x => (b.F x).col 3) b.region :=
    fun _ ha hm => (b.hol_F.transposeZ ha hm 3 : _)
  have map : Set.MapsTo Prod.fst b.studio.Ω b.region :=
    fun _ hz => hz.choose_spec.here
  exact (Hol.id.snd.dotZ (col.comp Hol.id.fst map)).neg.congr fun _ hz =>
    ((b.height hz).trans (b.n_zero (map hz))).symm

theorem Cloud.mem {b : Stage k p ct} (m : b.Cloud h z) : z ∈ b.studio.stratum h :=
  have hz : z ∈ b.studio.Ω := ⟨_, m⟩
  ⟨hz, (b.height hz).symm ▸ m.exact⟩

theorem of_mem (hz : z ∈ b.studio.stratum h) : b.Cloud h z := by
  obtain ⟨h', m⟩ := hz.1
  have he := le_antisymm (m.mem.2.price.le hz.2.low) (hz.2.price.le m.mem.2.low)
  exact he ▸ m

theorem studio_wide : Avg.Wide (k.w 500000) b.studio.Ω := by
  rintro z ⟨h, m⟩ y hy
  exact (m.disc hy).mem.1

theorem through (m : b.Cloud h z) (I : OH) :
    (b.studio.iris I).through z ⊆ b.studio.stratum h := by
  rintro _ ⟨h', hz, hy⟩
  have he := le_antisymm (hz.2.price.le m.mem.2.low) (m.mem.2.price.le hz.2.low)
  exact he ▸ hy

/-! ### Probe costs -/

variable {I : OH}

theorem vector (m : b.Cloud h z) {t : K} (ht : Price 0 t) :
    ∃ n, VectorFare k p.scale (b.F z.1)
      (b.studio.Ω ∩ (b.studio.iris I).through z) z (t • wind p z) t
      (b.n z 0)⁻¹ b.δ n := by
  refine ⟨t • b.n z, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wind, b.ray_F m.here, Prod.smul_fst, ← mulVec_smul, ← mulVec_smul]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · exact fun j => (m.exact.inv.price.mul (ht.mul (m.price j))).mono (by penfee [m.right])
  · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ m.exact.low.ne_zero,
      mul_one, sub_self]
    exact .zero
  · exact fun _ h0 h3 => (m.exact.inv.price.mul
      (ht.mul (m.transverse _ h0 h3))).mono (by linarith only)
  · intro d hd x ha h0 hv maps
    have limit : Price (k.w 150000) (d * t * p.scale^2) := by
      rw [mul_right_comm]
      exact (hd.mul ht).mono (by simp)
    obtain ⟨u, hu, u0, uv, travel⟩ := b.path m.here m.norm limit ha
      (fun _ hq => disc_subset m.here (disc_anti (by penfee []) (maps hq)))
      h0 (by rw [hv, mul_smul]; rfl)
    refine ⟨u, hu, u0, by rw [uv, mul_smul]; rfl, ?_⟩
    intro q hq
    have y : b.Cloud h (x q, u q) :=
      m.move ((mem_disc.mp (maps hq)).price.mono (by penfee []))
        ((travel q hq).mono (by penfee []))
    exact ⟨y.mem.1, _, m.mem, y.mem⟩

theorem sharp {i : Type} [Finite i] {f : Focus i} {w : ℝ}
    (hw : k.w 900000 ≤ w)
    (inv : ∀ z ∈ b.studio.Ω, I z = ((b.studio.height z)⁻¹ : K))
    (hm : kind ≠ .tile) (ha : f.Align k p kind ct) :
    f.Sharp p kind (b.studio.iris I) b.studio.Ω (Score.Q p.nominal) w b.δ := by
  refine sharp_of_charge b.pos (by penfee [hw]) ha
    (fun _ hz => (disc_anti (by penfee [hw])).trans (b.studio_wide _ hz))
    (fun x => (b.nominal.price x).mono (by penfee [hw, b.entry]))
    (fun _ _ => Price.one) (fun _ _ => .const _) ?_
  intro z hz u W y flash
  obtain ⟨h, m⟩ := hz
  obtain ⟨e, _, _, _, hf⟩ := flash.hm hm
  have frame := b.match_pose m.here hf.place hf.band
  refine hf.charge flash b.illum.aligned.fine b.le ?_
    (m.exact.inv.price.mono (by penfee [m.right])) (fun _ => ?_) (fun _ => ?_)
  · rw [← b.height m.mem.1]
    exact inv z m.mem.1
  · rw [← frame, (b.complex_wind z).1, ← one_smul K (wind p z)]
    exact b.vector m .one
  · rw [← frame, (b.complex_wind z).2, ← zero_smul K (wind p z)]
    exact b.vector m .zero

theorem ready [ElemTheory] [ClockTheory] [ScopeTheory] [LucidTheory] :
    b.studio.Valid k p ct b.δ where
  wide := b.studio_wide
  momentum := by rintro z ⟨_, m⟩; exact m.raw
  bounded := ⟨_, b.height_bound⟩
  uniform := ⟨_, b.height_uniform⟩
  price := by
    rintro z ⟨_, m⟩
    exact m.mem.2.price.mono m.left
  low := by
    rintro z ⟨_, m⟩
    exact m.mem.2.low.mono m.right
  hol := b.height_hol
  wide_stratum _ _ hz _ hy := ((b.of_mem hz).disc hy).mem
  scale := by
    intro x u c h hc
    have base := h.choose_spec.here
    rw [b.height h, b.height hc, b.n_zero base, b.n_zero hc.choose_spec.here,
      smul_dotProduct, smul_eq_mul, mul_neg]
  axis := by
    intro t σ β ρ _ _ D G a A I w kind f hw hs fl hol fare inv hm tint aligned
    refine axis_of_sharp hs fl fl.one (fun _ => fare) ?_ tint (fun _ _ => ⟨_, aligned _ _⟩)
      (fun _ _ hz => (disc_anti (by penfee [hw])).trans (b.studio_wide _ hz))
      (fun _ _ => b.sharp hw inv hm (aligned _ _))
    rintro c hc _ z ⟨_, m⟩
    exact (hol c hc _ _).mono (b.through m I)

/-! ### Entry from the lamp and knots at the given position -/

def frame (d : K4) : KnotFrame := ⟨b.F b.origin, p.nom b.origin, d⟩

variable {d : K4}

theorem valid_frame [KnotFrame.Theory] (t : (b.frame d).Test b.r.b) :
    (b.frame d).Valid b.r.b :=
  have y := b.here mem_disc_self
  KnotFrame.Theory.valid
    ⟨t, b.nonneg, b.nominal.symm _, y.row, (b.detm _).ne_zero, (b.detF mem_disc_self).ne_zero,
      y.pm, b.nominal.inv_price _, y.pF.mono (by linarith only [b.nonneg]),
      (b.posed mem_disc_self).frame_inv.mono (by linarith only [b.nonneg])⟩

theorem overlap {u : K4} (hu : u ∈ p.lamp k b.Ω b.origin (b.frame d)) :
    let U := disc (k.w 60000) (b.origin, u)
    U ⊆ b.Ω ∧ (∀ v ∈ U, p.glass.χH v = 1) ∧ ∃ h, U ⊆ b.studio.stratum h := by
  let z : Phase 4 := (b.origin, u)
  let sub : disc (k.w 60000) z ⊆ disc (k.w 10) z := disc_anti (by penfee [])
  refine ⟨sub.trans (b.wide _ hu.1), ?_, ?_⟩
  · have germ : p.cut .hard =ᶠ[nhdsZ z] fun _ => 1 := by
      obtain ⟨v, hv⟩ := hu.2.1
      refine ⟨v, fun y hy => ?_⟩
      have : p.glass.χH y = 1 := hv hy
      change (p.glass.χH y : KC) = 1
      rw [this, KC.ofK_one]
    intro v hv
    apply KC.ofK_injective
    rw [KC.ofK_one]
    exact (b.illum.cut _ z hu.1).eqOn_disc_of_eventuallyEq (.const _) germ (sub hv)
  have hx : z.1 ∈ b.region := mem_disc_self
  have pu : Price (-k.w 0) z.2 := b.illum.price _ hu.1
  have pn : Price (-k.w 2) (b.n z) :=
    ((b.price_Gi hx).mulVec ((b.price_J hx).transposeZ.mulVec pu)).mono (by penfee [])
  have low : Low (k.w 10000) (b.n z 0) := by
    rw [b.n_zero hx]; exact hu.2.2
  obtain ⟨h, eh⟩ := exists_exact low.ne_zero
  have right := eh.price.le low
  have m : b.Cloud h z := by
    refine ⟨mem_disc_self, le_trans (by penfee []) ((pn 0).le eh.low), right, eh,
      pn.mono (by penfee []), ?_⟩
    intro j h0 h3
    have hp := (b.posed hx).frame_inv.mulVec ((b.nominal.inv_price z.1).mulVec pu)
    have d := b.S_n hx j
    rw [S, ite_eq_right h0, ite_eq_right h3] at d
    rw [← mul_div_cancel_left₀ (b.n z j) b.ne, d]
    exact ((hp j).div b.scale.low).mono (by unfold size; penfee [b.entry, right, b.le])
  exact ⟨h, fun _ hy => (m.raw_move pu (by penfee []) (by penfee []) hy).mem⟩

theorem knots (v : (b.frame d).Valid b.r.b) (a : KnotFrame.Y) (ha : Price b.δ a) :
    let z := (b.origin, (b.frame d).send (p.scale • a))
    z ∈ b.studio.Ω ∧ b.studio.height z = (b.frame d).rho := by
  intro z
  let f := b.frame d
  let α := p.scale • a
  have hx : z.1 ∈ b.region := mem_disc_self
  have n0 : b.n z 0 = f.rho := (b.n_zero hx).trans (v.amp_send _)
  obtain ⟨h, hh⟩ := exists_exact v.rho_ne
  have left : -k.w 10000 ≤ h := le_trans (by penfee [b.entry]) (v.rho.le hh.low)
  have right : h ≤ k.w 10000 := (hh.price.le v.rho_low).trans (by penfee [b.entry])
  have n3 : Price (-k.w 11000) (b.n z 3) := by
    have pm := v.send (p := -size k) (by unfold size; penfee [])
      ((b.scale.price.smul ha).mono (by linarith only [b.pos]))
    have hp := v.legible.F_inv.mulVec ((b.nominal.inv_price z.1).mulVec pm)
    have d : p.scale^2 * b.n z 3 = _ := b.S_n hx 3
    rw [← mul_div_cancel_left₀ (b.n z 3) (pow_ne_zero 2 b.ne), d]
    exact ((hp 3).div (b.scale.pow _).low).mono (by rw [KnotFrame.fee]; penfee [b.entry])
  have tr (j) (h0 : j ≠ 0) (h3 : j ≠ 3) : Price (b.δ + h) (b.n z j) := by
    obtain ⟨i, rfl⟩ : ∃ i, ys i = j := by
      fin_cases j
      · contradiction
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · contradiction
    have d := b.S_n hx (ys i)
    rw [S, ite_eq_right h0, ite_eq_right h3] at d
    change _ = f.y (f.sharp (f.send α)) i at d
    rw [v.sharp_send, KnotFrame.y_smul, v.y_dir, Pi.smul_apply, Pi.add_apply] at d
    rw [← mul_div_cancel_left₀ (b.n z (ys i)) b.ne, d, smul_eq_mul, mul_div_assoc, add_div,
      show α i = p.scale * a i from rfl, mul_div_cancel_left₀ _ b.ne, add_comm b.δ h]
    refine hh.price.mul (Price.add ?_ (ha i))
    exact (((v.legible.F_inv.mulVec v.minus) (ys i)).div b.scale.low).mono
      (by rw [KnotFrame.fee, size]; penfee [b.entry, b.le])
  have m : b.Cloud h z := by
    refine ⟨mem_disc_self, left, right, n0.symm ▸ hh, ?_, tr⟩
    intro j
    by_cases h0 : j = 0
    · rw [h0, n0]; exact hh.price.mono (by penfee [left])
    by_cases h3 : j = 3
    · rwa [h3]
    exact (tr _ h0 h3).mono (by penfee [left, b.pos])
  exact ⟨m.mem.1, (b.height m.mem.1).trans n0⟩

end Stage

/-! ### The Focus theorem -/

open Stave.Glimmer

omit [Zoom] in
public theorem theory [ArcTheory] [ElemTheory] [ClockTheory]
    [ScopeTheory] [LucidTheory] [Stave.Theory] [KnotFrame.Theory] :
    FocusTheory where
  illum := illum
  axis := axis
  signal h := h.read
  secures i w g s u h := Scope.secures (sharp_ordinary le_rfl (Key.pos _ _) le_rfl i w g s u h)
  studio := by
    intro _ s k r p Ω ct e x z a d δ f i wide place band test pos le
    have pen := i.rich.pen e
    have pad : Bright ((p.stave.wing e).chart.pad x) :=
      place.hit ▸ pen.bright_pad place.lit z
    obtain ⟨j, hj⟩ := exists_share pen.chart pad
    let b : Stage k p ct := ⟨x, e, j, r, Ω, δ, pos, le, i, wide, pad, hj,
      band_int band (pen.mate (pen.pick pad hj.pos e ct) place).2⟩
    have hf : b.frame d = f := by
      have mem : z ∈ p.flashBand := ⟨_, i.rich.tiled, i.rich.port, band⟩
      have eq := b.match_pose mem_disc_self place mem
      unfold Stage.frame f poseFrame
      rw [eq, place.hit]
    rw [← hf] at test ⊢
    have v := b.valid_frame test
    exact ⟨v, b.ne, b.studio, b.ready, b.knots v, fun _ => b.overlap⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pen.Focus.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Focus
