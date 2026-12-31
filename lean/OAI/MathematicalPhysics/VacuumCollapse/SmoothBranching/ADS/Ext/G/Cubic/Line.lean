module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Whistle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Ruling geometry: wall and lens

Finishing the geometry begun in Charts:

* wall crossing, slope laws and quantitative polarization control;
* fringe regularity, including slope formulas;
* verification of the diffraction law;
* assembly of RulingTheory and Atlas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped KArith

open ZoomCalc AxK Set
open scoped Matrix

open scoped FastAdd ZoomCalc.Fast ZoomCalc.Fast.Table

variable [Zoom]

/-! ## Geometry at the wall -/

namespace Sun
variable {d : Day} (s : Sun d)
include s

theorem slack_small : d.booth.slack ^ 10 ≤ 1 :=
  pow_le_one₀ s.ground.ticks.slack_pos.le (s.ground.ticks.slack_le.trans (by norm_num))

theorem rate : d.seed.drum.rate ∈ Icc 0.9 1.1 :=
  ⟨(by norm_num : (0.9:K) ≤ 0.999).trans s.ground.ticks.rate_mem.1,
   s.ground.ticks.rate_mem.2.trans (by norm_num)⟩

theorem spin : |d.seed.drum.spin| ≤ 1 :=
  s.ground.tiny.spin.trans s.slack_small

theorem framed : d.seed.drum.Framed := by
  have h := (by norm_num : (0 : K) < 0.9).trans_le s.rate.1
  refine ⟨h.ne', (Price.ofNat 2).of_le h.le (s.rate.2.trans (by norm_num)),
    (Price.ofNat 2).of_le (inv_pos.mpr h).le ?_,
    Price.one.of_abs_le (s.spin.trans (le_abs_self _))⟩
  rw [inv_le_comm₀ h (by norm_num)]
  exact (by norm_num : (2 : K)⁻¹ ≤ 0.9).trans s.rate.1

variable [Drums.FrameTheory] {x : KV 4}

theorem wallRegular (hx : z x = 0) :
    d.seed.drum.RegularAt x :=
  Drums.FrameTheory.wall hx s.framed.ne

theorem wall [Drums.Theory] (hx : z x = 0) :
    d.g x = d.seed.drum.blank x := by
  have hh : x ∈ Day.hall := by
    change |z x| ≤ _
    rw [hx, abs_zero]
    exact (mon_pos _).le
  rw [s.fabric _ hh, Drum.fabric, (s.cauchy _ hx).1]
  exact Drums.Theory.fabric_zero (s.wallRegular hx)

end Sun

theorem lambda_abs (i) : |lambda i| ∈ Icc 1 3 := by
  have t := K.sqrt_nonneg 2
  have l : 1 ≤ K.sqrt 2 := by
    apply le_of_sq_le_sq _ t
    rw [K.sq_sqrt (by karith)]
    karith
  have u : K.sqrt 2 ≤ 2 := by
    apply le_of_sq_le_sq _ (by karith)
    rw [K.sq_sqrt (by karith)]
    karith
  simp only [lambda]
  split_ifs
  · rw [abs_one]
    exact ⟨le_rfl, by karith⟩
  · rw [abs_of_nonneg t]
    exact ⟨l, by karith [u]⟩
  · rw [abs_neg, abs_of_nonneg (add_nonneg zero_le_one t)]
    constructor <;> karith [t, u]

private theorem oppose {u v : K} (b : Bool)
    (h : |u + legSign b| ≤ 1/2) (k : |v + legSign (!b)| ≤ 1/2) :
    |-(u-v)| ∈ Icc 1 3 := by
  cases b <;> simp only [legSign, Bool.not_false, Bool.not_true, Bool.cond_false, Bool.cond_true,
    abs_le] at h k
  · rw [abs_neg, abs_of_nonneg (by karith [h.1, k.2])]
    exact ⟨by karith [h.1, k.2], by karith [h.2, k.1]⟩
  · rw [abs_of_nonneg (by karith [k.1, h.2])]
    exact ⟨by karith [k.1, h.2], by karith [k.2, h.1]⟩

namespace Ruling.Cell
variable [PorchTheory] [SpoolTheory] [ArcTheory] [ElemTheory]
  [Bell.WindowTheory] [Drums.FrameTheory] [Drums.Theory]
  {d : Day} {r : Ruling d} (w : r.Cell 0)
include w

omit [ArcTheory] [ElemTheory] [Bell.WindowTheory] in
theorem speed_wall :
    dr (r.x 0) ⬝ᵥ r.dq 0 = r.pen.speed d.g r.leg (r.x 0) := by
  have f := (w.s.wallRegular w.z_eq).frame
  rw [Pencil.speed, Pencil.ray, w.s.wall w.z_eq, flip_dot f.symm.inv]
  have e : (d.seed.drum.blank (r.x 0))⁻¹ *ᵥ dr (r.x 0) = dr (r.x 0) :=
    calc
      _ = _ := congrArg (_ *ᵥ ·) f.blank_dr.symm
      _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr f.det),
        Matrix.one_mulVec]
  rw [e, dotProduct_comm]
  rfl

theorem gap_abs : |r.gap| ∈ Icc 1 3 := by
  rw [gap, neg_dotProduct, dotProduct_sub, w.speed_wall]
  have e := w.flip.speed_wall
  conv at e => lhs; rw [← w.wall_eq]
  rw [e]
  exact oppose r.leg w.speed_near w.flip.speed_near

theorem exact_gap : ExactPrice 0 r.gap :=
  ⟨(Price.ofNat 3).of_abs_le (w.gap_abs.2.trans (le_abs_self _)),
   ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact w.gap_abs.1)⟩

theorem scale_abs (i) : |r.scale i| ∈ Icc 1 200 := by
  have p : |K.pi| ∈ Icc 2 4 := by
    obtain ⟨l, u⟩ := piHalf_mem
    rw [abs_of_nonneg (by karith [l])]
    constructor <;> karith [l, u]
  rw [scale, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg (show (0 : K) ≤ 6 by karith),
    abs_of_nonneg (show (0 : K) ≤ 2 by karith)]
  obtain ⟨l, u⟩ := lambda_abs i
  obtain ⟨a, b⟩ := p
  obtain ⟨c, e⟩ := w.gap_abs
  have h := pow_pos (zero_lt_one.trans_le c) 2
  rw [mem_Icc, le_div_iff₀ h, div_le_iff₀ h]
  exact ⟨by karith [a*l, a, l, sq_le_sq₀ (abs_nonneg _) (by karith) |>.mpr e],
         by karith [mul_le_mul b u (abs_nonneg _) (by karith), c*c, c]⟩

omit [Drums.FrameTheory] [Drums.Theory] in
theorem frame_bound : AbsM 200 (yBlock (r.J 0)) := by
  intro i j
  have e := congrFun (w.yframe (Pi.single j 1)) i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    Pi.smul_apply, smul_eq_mul] at e
  rw [e]
  have h : |chi 0| ≤ 2 := by
    rw [abs_of_pos w.chi_pos, chi, sub_zero]
    exact piHalf_mem.2
  exact (bd_mul h (w.swing_bound j i)).trans (by karith)

omit [ArcTheory] [ElemTheory] [Bell.WindowTheory] in
theorem H_polar :
    Polar.H d.seed.drum (r.x 0) (yBlock (r.J 0)) = r.H 0 := by
  rw [Polar.H, H, g, w.s.wall w.z_eq, yy_pull]

theorem crossing :
    Polar.Crossing d.seed.drum (r.x 0) (r.dq 0) (yBlock (r.J 0)) 200 where
  framed := w.s.framed
  wall := w.z_eq
  rate := w.s.rate
  spin := w.s.spin
  freq i := (w.ray.dq i).trans (by push_cast; karith)
  frame := by push_cast; exact w.frame_bound
  vanish := dot_ext fun v => by rw [pull_dot, side_mul, w.q_pull, zero_dotProduct]; rfl
  tangent := dot_ext fun v => by
    rw [pull_dot, side_mul, zero_dotProduct]
    have h := w.z_pull (inY v)
    rw [neg_dotProduct] at h
    exact neg_eq_zero.mp h
  null := by rw [← w.s.wall w.z_eq]; exact w.ray.null
  area := by rw [w.H_polar]; push_cast; karith [w.det_lower]
  speed := by
    rw [← w.s.wall w.z_eq]
    change 1 ≤ _ * |r.pen.speed d.g r.leg (r.x 0)|
    push_cast
    karith [w.speed_abs.1]

end Ruling.Cell

/-- Budget for palette control. -/
def inkCost [PolarTheory] : ℕ :=
  (PolarTheory.strong 200).choose

theorem Ruling.slope_polar {d : Day} (r : Ruling d) (i M) :
    r.slope i M = r.scale i • Polar.screen d.seed.drum (r.x 0) (r.dq 0) (yBlock (r.J 0)) M := by
  rw [slope, Polar.screen, yy_pull]

theorem weaken_polar {V : Type} [Fintype V] {n N : ℕ} {H s}
    (h : Plane.Polar n H (s : V → _)) (k : n ≤ N) :
    Plane.Polar N H s := by
  have e : (n : K) ≤ N := Nat.cast_le.mpr k
  have p := pos_of_mul_pos_right (zero_lt_one.trans_le h.minor) (Nat.cast_nonneg _)
  exact ⟨h.symm, h.trace, fun v => (h.bound v).trans e,
    h.minor.trans (mul_le_mul_of_nonneg_right e p.le)⟩

namespace Ruling.Cell
variable [PorchTheory] [SpoolTheory] [ArcTheory] [ElemTheory]
  [Bell.WindowTheory] [Drums.FrameTheory] [Drums.Theory] [PolarTheory]
  {d : Day} {r : Ruling d} (w : r.Cell 0)
include w

theorem strong :
    Polar.Strong d.seed.drum (r.x 0) (r.dq 0) (yBlock (r.J 0)) 200 inkCost :=
  (PolarTheory.strong 200).choose_spec w.crossing

theorem slope_symm (i M) : (r.slope i M).IsSymm := by
  rw [slope_polar]
  exact (w.strong.symm _).smul _

theorem slope_trace (i M) : ((r.H 0)⁻¹ * r.slope i M).trace = 0 := by
  rw [slope_polar, ← w.H_polar, Matrix.mul_smul, Matrix.trace_smul, w.strong.trace, smul_zero]

theorem palette {N} (k : inkCost ≤ N) (i) :
    Plane.Polar N (r.H 0) (r.wheel i) := by
  obtain ⟨l, u⟩ := w.scale_abs i
  rw [← w.H_polar]
  unfold wheel
  simp only [slope_polar]
  exact weaken_polar (w.strong.polar _ _ (by push_cast; exact u) (by push_cast; karith [l])) k

end Ruling.Cell

/-! ## Wall window -/

theorem price_sdir (x) : Price 0 (sdir x) := by
  rcases (show 0 ≤ srad x from K.sqrt_nonneg _).eq_or_lt with h | h
  · rw [sdir, ← h, inv_zero, zero_smul]; exact .zero
  · exact Axis.entry_price (unit_sdir h).le

theorem price_ell (t : Tilt) : Price 0 t.ell := by
  intro i
  unfold Tilt.ell
  split
  · rename_i b _
    cases b
    · exact .neg .one
    · exact .one
  · exact .zero

theorem price_dot {n} {v w : KV n} (h : Price 0 v) (k : Price 0 w) :
    Price 0 (v ⬝ᵥ w) :=
  Price.sum fun i _ => ((h.apply i).mul (k.apply i)).mono (zero_add _).ge

namespace Ruling.Cell
variable [PorchTheory] [SpoolTheory] {d : Day} {r : Ruling d} (w : r.Cell 0)
include w

theorem q_wall :
    r.q = d.booth.qWall (r.x 0) + r.tilt.amount (d.booth.yWall (r.x 0)) := by
  have hs := w.srad_eq
  rw [chi, sub_zero] at hs
  have e := sub_eq_zero.mp ((w.s.fleet.score r.tilt).wall r.leg (r.x 0) hs)
  calc
    _ = _ := w.q.symm
    _ = _ := congrFun e 0
    _ = _ := (add_assoc _ _ _).symm

theorem q_sub : High 0 (r.q - d.booth.qWall (r.x 0)) := by
  rw [w.q_wall, add_sub_cancel_left, Tilt.amount]
  exact ((Price.mon _).mul (price_dot (price_ell _) (price_sdir _))).high (by norm_num)

theorem window [Bell.WindowTheory] (h : d.booth.Opal r.chord 0.1 r.q) :
    r.window = 1 := by
  have k : High 0 ((r.q - d.booth.qWall (r.x 0)) / d.booth.pitch) := by
    rw [div_eq_mul_inv]
    exact (w.q_sub.mul_price w.s.ground.frugal.pitch).mono (zero_add _).ge
  have l := w.s.windows
  exact l.window_in (l.opal_near (by norm_num) ((l.opal_stable _ _ k).mp h))

end Ruling.Cell

/-! ## Regularity of unwindowed palette -/

namespace Sun
variable {d : Day} (s : Sun d)
include s

theorem angle :
    (Mesh.disc 0 Around).pad.Map (Mesh.disc 0 univ).pad (wallAngle d) := by
  let w := d.booth.yaw / d.booth.lam
  have l : Price 0 w := by
    have a := s.ground.ticks.lam_mem.1
    have h : 0 < d.booth.lam := by karith [a]
    have hi := le_trans (inv_anti₀ (by karith) a) (show (0.999:K)⁻¹ ≤ 2 by norm_num)
    have b := (Price.ofNat 2).of_le (inv_pos.mpr h).le hi
    have c : Price 0 d.booth.yaw := s.ground.frugal.data 9
    unfold w
    rw [div_eq_mul_inv]
    exact (c.mul b).mono (zero_add _).ge
  have e : wallAngle d = fun x => w * x 0 := by
    funext x
    exact mul_div_right_comm ..
  rw [e]
  refine ⟨.mul (.const _) (.apply .id _), fun h => ⟨⟨.mul (.const _) (h.plot.1.apply _), ?_⟩,
    fun _ _ => trivial⟩⟩
  intro t ht
  change High 0 (w * _ - w * _)
  rw [← mul_sub]
  exact (l.mul_high (High.apply (h.plot.2 ht) 0)).mono (zero_add _).ge

theorem test [ElemTheory] (t) :
    Fringe (Mesh.disc 0 Around).pad 0 (fun x => Polar.test (wallAngle d x) t) := by
  have a := fringe_sin.comp s.angle
  have b := fringe_cos.comp s.angle
  have g (i) : Fringe (Mesh.disc 0 Around).pad 0 (fun _ => t.ell i) := .const (price_ell t i)
  have v : Fringe (Mesh.disc 0 Around).pad 0
      (fun x => ksp (rot (wallAngle d x) (ktx 0 t.ell))) := by
    apply Fringe.pi
    intro i
    fin_cases i
    · exact ((b.mul (g 0)).sub (a.mul (g 1))).mono (zero_add _).ge
    · exact ((a.mul (g 0)).add (b.mul (g 1))).mono (zero_add _).ge
    · exact g 2
  exact (v.vecMulVec v).mono (zero_add _).ge

open Ruling

omit s in
theorem wall_sub (d : Day) (p) :
    (Mesh.disc p (wallPatch d)).pad ≤ (Mesh.disc p (patch d)).pad :=
  Mesh.pad_mono (Mesh.disc_mono le_rfl fun _ h => h.1)

variable [SpoolTheory] [PorchTheory] [ArcTheory] [ElemTheory]
  (r : Ruling d) {p : ℝ} (hp : σG/2 ≤ p)
include hp

theorem wallMap :
    (Mesh.disc p (wallPatch d)).pad.Map (Mesh.disc p (ice d)).pad
      (fun v => (r.change v).x 0) := by
  refine ((s.chart_map r hp).comp (.of_le (wall_sub _ _))).congr ?_
  intro v hv
  rw [← hv.2]
  exact (r.x_change _).symm

theorem wallFreq :
    Fringe (Mesh.disc p (wallPatch d)).pad 0 (fun v => (r.change v).dq 0) :=
  (s.texture r hp).dq.comp (s.wallMap r hp)

theorem wallJac :
    Fringe (Mesh.disc p (wallPatch d)).pad 0 (fun v => (r.change v).J 0) := by
  refine ((s.jac r hp).restrict (wall_sub _ _)).congr ?_
  intro v hv
  dsimp only [Ruling.J]
  rw [← hv.2, pt_change]
  rfl

theorem wallAround :
    (Mesh.disc p (wallPatch d)).pad.Map (Mesh.disc 0 Around).pad
      (fun v => (r.change v).x 0) := by
  have hz (v) (hv : v ∈ wallPatch d) : (r.change v).x 0 ∈ Around := by
    obtain ⟨j, q, y, h, c, rfl⟩ := patch_cell s r hv.1
    rw [← hv.2]
    change High 0 (z _)
    rw [x_change]
    change High 0 (z ((r.line j q y).x h))
    rw [c.z_eq, show h = 0 from hv.2]
    exact .zero
  have f := s.wallMap r hp
  refine ⟨f.lift, fun h => ⟨⟨(f.path h).plot.1, ?_⟩, fun _ ht => hz _ (h.maps ht)⟩⟩
  intro t ht
  exact disc_anti (le_trans (by norm_num) hp) ((f.path h).plot.2 ht)

variable [Drums.FrameTheory]

theorem wallGap :
    Fringe (Mesh.disc p (wallPatch d)).pad 0 (fun v => (r.change v).gap) := by
  have k := Drums.FrameTheory.velvet.dr
  have g : Fringe (Mesh.disc 0 Around).pad 0 dr :=
    Fringe.mesh k.lift (fun _ => k.price) (fun _ => k.hol)
  exact ((g.comp (s.wallAround r hp)).neg.dot
    ((s.wallFreq r hp).sub (s.wallFreq r.flip hp))).mono (zero_add _).ge

variable [Bell.WindowTheory] [Drums.Theory]

theorem wallScale (i) :
    Fringe (Mesh.disc p (wallPatch d)).pad 0 (fun v => (r.change v).scale i) := by
  have a := (Price.ofNat 3).of_abs_le ((lambda_abs i).2.trans (le_abs_self _))
  have k := (Price.ofNat 6).neg.mul (((Price.ofNat 2).mul Price.pi_const).mul a)
  refine ((Fringe.const k).div ((s.wallGap r hp).pow 2) ?_).mono (by simp)
  intro v hv
  obtain ⟨j, q, y, h, c, rfl⟩ := patch_cell s r hv.1
  have l := (r.line j q y).change_pt h
  have m := c.at0.exact_gap.low.pow 2
  rw [← l] at m
  exact m

variable [PolarTheory]

theorem paint :
    Fringe (Mesh.disc p (wallPatch d)).pad 0 r.paint := by
  refine .pi (fun i => .pi (fun t => ?_))
  have x := s.wallAround r hp
  have j := s.wallJac r hp
  have a := PolarTheory.fringe s.framed x (s.wallFreq r hp) ((s.test t).comp x)
  have y := ((j.transpose.matMul a).matMul j).submatrix yyIx yyIx
  exact ((s.wallScale r hp i).smul y).mono (by simp)

end Sun

/-! ## Diffraction -/

variable [Bell.Theory] {d : Day}

namespace Sun
variable (s : Sun d)
include s

theorem cushion (r : Ruling d) :
    d.Cushion r.pen r.leg :=
  (Bell.Theory.plump s.toSound).cushion r.tilt _

theorem width (t l) {p e} (hp : σG ≤ p) (he : Price 0 e) :
    (Mesh.disc p (ice d)).pad.Map (Mesh.disc p {x : K | Price 0 x}).pad
      (widthValue d t l e) := by
  have a : Bell.Velvet (ice d) (widthValue d t l e) :=
    (Bell.Theory.crests s.toSound).W_soft t l he
  have b := a.soft.restrict (Mesh.pad_mono (Mesh.disc_mono hp (Subset.refl _)))
  exact ⟨b.lift, fun h => ⟨⟨b.arc h, (a.map hp (h.maps zero_mem_delta)).comp h.plot.2⟩,
    fun _ ht => b.price (h.maps ht)⟩⟩

end Sun

private def evalPair (v : KV 3) : Sq 3 K →ₗ[K] K where
  toFun M := v ⬝ᵥ (M *ᵥ v)
  map_add' _ _ := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' _ _ := by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl

variable [PorchTheory] [SpoolTheory] [ArcTheory] [ElemTheory] [Bell.WindowTheory]

namespace Ruling.Cell
variable {r : Ruling d} {h : K} (c : r.Cell h)
include c

omit [ArcTheory] [ElemTheory] [Bell.WindowTheory] in
theorem lens_hol :
    HolAt (Bell.lens d.g r.pen r.leg) (r.x h) :=
  ⟨_, (c.s.cushion r).lens_soft.hol c.ice⟩

theorem W_hol (e) : HolAt (r.W e) h :=
  (c.lens_hol.comp c.point.holAt_x).linear (evalPair e)

theorem W_der (e) :
    difZ (r.W e) h 1 = r.thread.eta h (r.screenTilt e) * r.D h / chi h ^ 2 := by
  have hx := c.point.hasDif_x.comp c.lens_hol
  rw [c.lens_hol.difZ_dir_smul, (c.s.cushion r).ruling c.ice (by
    rw [c.q]; exact c.ok.close c.s.toSound)] at hx
  refine (hx.linear (evalPair e)).difZ.trans ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  dsimp only [evalPair, LinearMap.coe_mk, AddHom.coe_mk, Plane.Thread.eta, thread]
  rw [c.transverse]
  ring

end Ruling.Cell

namespace Ruling.OK
variable {r : Ruling d} (h : r.OK) (s : Sun d)
include h s

theorem lens {Z} (hZ : Z ∈ Zs d) (e) :
    r.thread.Lens Z (r.screenTilt e) (r.W e) := by
  have sub := Zs.Icc s.toSound hZ
  have c := (h.cell s hZ).at0
  have f := (s.cushion r).lens_soft.soft.comp
    ((s.chart_map r (show σG/2 ≤ σG by norm_num)).comp (h.pt_map _))
  refine ⟨⟨(f.lift.linear (evalPair e)).mono sub, fun _ ht => (h.cell s (sub ht)).W_hol e⟩,
    ?_, fun _ ht => (h.cell s (sub ht)).W_der e⟩
  rw [W, (s.cushion r).lens_wall c.z_eq, Matrix.zero_mulVec, dotProduct_zero]

end Ruling.OK

/-! ## Assembly -/

variable [PolarTheory] [Drums.FrameTheory] [Drums.Theory]

theorem Sun.atlas (s : Sun d) :
    Atlas d (max threadCost inkCost) where
  allowance := le_max_left ..
  palette h := (h.cell s (Zs.zero s.toSound)).palette (le_max_right ..)
  paint r _ hp := s.paint r (le_trans (by norm_num) hp)
  window h := (h.cell s (Zs.zero s.toSound)).window
  width t l := s.width t l

omit [Zoom] in
theorem makeRulingTheory : RulingTheory where
  line h hd :=
    let s : Sun _ := ⟨hd⟩
    let w := h.cell s (Zs.zero hd)
    { point := fun ht => (h.cell s ht).point
      flip := w.wall_eq
      side := w.side
      gap := w.exact_gap
      span := h.span s
      lens := fun ht _ => h.lens s ht
      symm := w.slope_symm
      trace := w.slope_trace }
  cover hd := Sun.cover ⟨hd⟩
  chart hd r := Sun.chart_map ⟨hd⟩ r
  jac hd r := Sun.jac ⟨hd⟩ r

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Cubic.makeRulingTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic
