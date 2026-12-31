module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Ruling
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Ruling chart estimates

Proof of the local geometry statements in `Ruling`, on a day's
whole working domain. The chart label stays fixed on both legs, so
that Jacobians on tangents to the wall can be identified. We use
the Jacobi estimates from `PorchTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc AxK Set
open scoped Matrix

open scoped FastAdd ZoomCalc.Fast ZoomCalc.Fast.Table
variable [Zoom]
theorem dot_ext {n} {u v : KV n} (h : ∀ w, u ⬝ᵥ w = v ⬝ᵥ w) : u = v := by
  ext i
  simpa only [dotProduct_single_one] using h (Pi.single i 1)

theorem pull_dot {m n} (M : KMat m n) (v w) :
    (Mᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (M *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

theorem compareDif {X A : Type} [AddCommGroup X] [Module K X] [Prices X]
    [PriceGroup X] [PriceSMul K X] [PriceFinite X] [AddCommGroup A] [Module K A]
    [Prices A] [PriceGroup A]
    {x v : X} {f g : X → A} {b c}
    (h : HasDifZ f x v b) (k : HasDifZ g x v c)
    {p : ℝ} (e : EqOn f g (disc p x)) :
    b = c :=
  (h.congr (Filter.eventuallyEq_of_mem (disc_mem_nhdsZ _) e)).difZ.symm.trans k.difZ

theorem hol_map {m n} {M : Mesh (KV m)} {N : Mesh (KV n)} {f} {x}
    (h : M.pad.Map N.pad f) (hc : M.Cozy) (hx : x ∈ M.s) :
    Hol f (M.hood x) :=
  fun _ hg k => (h.path (hc.path hx hg k)).plot.1

theorem price_single {m} (i : Fin m) : Price 0 (Pi.single i 1 : KV m) := by
  intro j
  by_cases h : j = i
  · rw [h,Pi.single_eq_same]
    exact .one
  · rw [Pi.single_eq_of_ne h]
    exact .zero

omit [Zoom] in
theorem half_wall : σG/2 ≤ wallFee := by unfold wallFee; rarith

structure Sun (d : Day) : Prop extends d.Sound

namespace Sun
variable {d : Day} (s : Sun d)
include s

abbrev ice (d : Day) := d.booth.Ice d.ret

variable [SpoolTheory]

theorem dom : ice d ⊆ d.booth.Dom d.ret :=
  fun _ hx => ice_disc_dom s.ground.ticks s.ground.frugal (Zs.range s.toSound)
    hx s.ground.mem.2 mem_disc_self

theorem cozy : (Mesh.disc wallFee (ice d)).Cozy :=
  let h := (Zs.belt s.toSound).cozy
  Mesh.cozy_disc fun _ hx => (h.disc hx).trans (h.sub hx)

theorem pos {x} (hx : x ∈ ice d) : 0 < srad x :=
  srad_pos_of_exact ((Zs.belt s.toSound).exact_srad hx)

variable [PorchTheory]

theorem skin {p} (hp : σG/2 ≤ p) :
    Porch.Skin d.booth d.g d.fleet (Mesh.disc p (ice d)) :=
  s.ground.report.disc hp (fun _ _ => ice_same) s.dom

theorem firm {x} (hx : x ∈ ice d) : Porch.Firm x (d.g x) :=
  s.ground.report.metric (s.dom hx)

theorem metric {x} (hx : x ∈ ice d) : HolAt d.g x :=
  (s.skin half_wall).metric.holAt s.cozy hx

variable (r : Ruling d)

omit [SpoolTheory] in
theorem porch : Porch.Chart d.booth r.pen r.leg d.ret :=
  s.ground.report.chart _ _

theorem texture {p} (hp : σG/2 ≤ p) :
    Porch.Texture d.g r.pen r.leg (Mesh.disc p (ice d)) :=
  (s.skin hp).texture _ _

theorem hol_P {x} (hx : x ∈ ice d) : HolAt (r.pen.P r.leg) x :=
  ⟨_,hol_map (s.texture r half_wall).P s.cozy hx⟩

theorem hol_q {x} (hx : x ∈ ice d) : HolAt (r.pen.q r.leg) x :=
  ⟨_,(hol_map (s.texture r half_wall).Q s.cozy hx).apply 0⟩

end Sun

namespace Ruling
variable {d : Day}

structure Cell (r : Ruling d) (h : K) : Prop where
  s : Sun d
  ok : r.OK
  time : h ∈ Zs d

namespace Cell
variable {r : Ruling d} {h : K} (c : r.Cell h)
include c

theorem flip : r.flip.Cell h := ⟨c.s,c.ok.flip,c.time⟩

theorem patch : r.pt h ∈ Ruling.patch d := c.ok.patch c.time

theorem at0 : r.Cell 0 := ⟨c.s,c.ok,Zs.zero c.s.toSound⟩

variable [SpoolTheory]

theorem chi_pos : 0 < chi h := Zs.chi_pos c.s.toSound c.time

theorem host : r.host h ∈ Sun.ice d :=
  c.ok.ice_host c.s.toSound c.time

theorem stage : r.pt h ∈ Axis.stage :=
  c.ok.stage c.s.toSound c.time

theorem sdir_host : sdir (r.host h) = r.n :=
  c.ok.sdir_host c.s.toSound c.time

theorem srad_host : srad (r.host h) = chi h :=
  r.axis.srad_host c.ok.pt_room.good c.chi_pos

variable [PorchTheory]

theorem ice : r.x h ∈ Sun.ice d :=
  (c.s.texture r half_wall).P.maps c.host

theorem srad_eq : srad (r.x h) = chi h :=
  ((c.s.porch r).P_rad _ (c.s.dom c.host)).trans c.srad_host

theorem z_eq : z (r.x h) = h := by rw [z,c.srad_eq,chi,sub_sub_cancel]

theorem Q : r.pen.Q r.leg (r.x h) = r.host h :=
  (c.s.porch r).QP _ (c.s.dom c.host)

theorem q : r.pen.q r.leg (r.x h) = r.q := by rw [Pencil.q,c.Q,host_q]

theorem y : r.pen.y r.leg (r.x h) = r.n := by rw [Pencil.y,c.Q,c.sdir_host]

theorem read_eq : r.read (r.x h) = r.pt h := by
  rw [read,c.Q]; exact r.axis.guest_host c.ok.pt_room.good c.chi_pos

theorem firm : Porch.Firm (r.x h) (d.g (r.x h)) := c.s.firm c.ice

variable [Bell.WindowTheory]

theorem ray : Porch.Ray d.booth d.g r.pen r.leg (r.x h) :=
  c.s.ground.report.ray (c.s.dom c.ice) (by rw [c.q]; exact c.ok.close c.s.toSound)

theorem jacobi : Porch.Jacobi d.g r.pen r.leg PorchTheory.constant (r.host h) :=
  c.s.ground.report.jacobi _ _ (c.s.dom c.host) (c.ok.close c.s.toSound)

omit [PorchTheory] in
theorem near {v} (hv : v ∈ disc wallFee (r.pt h)) : (r.change v).Cell (v 1) :=
  ⟨c.s,c.ok.stable c.s.toSound (disc_anti wallFee_pos.le hv),
    Zs.disc_subset c.s.toSound c.time (High.apply hv 1)⟩

theorem near_eq {v} (hv : v ∈ disc wallFee (r.pt h)) :
    z (r.chart v) = v 1 ∧ r.pen.q r.leg (r.chart v) = v 0 ∧
      r.pen.y r.leg (r.chart v) = r.axis.fill (screen v) := by
  have k := c.near hv
  rw [← x_change]
  exact ⟨k.z_eq,k.q,k.y⟩

end Cell

/-- Locate an event in a specified ruling chart. -/
def atEvent (d : Day) (t : Tilt) (l : Bool) (a : Axis) (j : K) (x : KV 4) : Ruling d :=
  ⟨t,l,a,j,(d.fleet.pen t).q l x,a.pick ((d.fleet.pen t).y l x)⟩

theorem patch_cell (s : Sun d) (r : Ruling d) {v} (hv : v ∈ patch d) :
    ∃ j q y h, (r.line j q y).Cell h ∧ v = (r.line j q y).pt h := by
  obtain ⟨_,_,_,_,hh,hr,e⟩ := patch_view r hv
  exact ⟨_,_,_,_,⟨s,hr,hh⟩,e⟩

end Ruling

open Ruling

namespace Sun
variable {d : Day} (s : Sun d) [PorchTheory] [SpoolTheory]
include s

theorem y_unit {x} (hx : x ∈ ice d) (t l) :
    (d.fleet.pen t).y l x ⬝ᵥ (d.fleet.pen t).y l x = 1 :=
  unit_sdir (s.pos ((s.skin half_wall).texture t l |>.Q.maps hx))

theorem chartAt {x t l j} (hx : x ∈ ice d) (hi : IntK j)
    (w : d.booth.Opal j (3/4) ((d.fleet.pen t).q l x))
    {a : Axis} (ha : 1/3 ≤ a.face ((d.fleet.pen t).y l x)) :
    (atEvent d t l a j x).Cell (z x) ∧ (atEvent d t l a j x).x (z x) = x := by
  let r := atEvent d t l a j x
  have hy := Axis.room_pick (s.y_unit hx t l) ha
  refine ⟨⟨s,⟨hy,hi,w⟩,x,hx,rfl⟩,?_⟩
  have hQ := (s.porch r).Q_rad x (s.dom hx)
  have hv : r.pt (z x) = a.guest (r.pen.Q r.leg x) :=
    congrArg r.pt (congrArg (K.pi/2 - ·) hQ.symm)
  have h := a.host_guest (hQ.symm ▸ s.pos hx)
    (le_trans (by norm_num) ha)
  change r.pen.P r.leg (a.host (r.pt (z x))) = _
  erw [hv,h]
  exact (s.porch r).PQ x (s.dom hx)

theorem cover {x t l j} (hx : x ∈ ice d) (hi : IntK j)
    (w : d.booth.Opal j (3/4) ((d.fleet.pen t).q l x)) :
    ∃ r : Ruling d, r.OK ∧ r.tilt = t ∧ r.leg = l ∧ r.chord = j ∧ r.x (z x) = x := by
  obtain ⟨a,ha⟩ := Axis.exists_face (s.y_unit hx t l)
  obtain ⟨h,e⟩ := s.chartAt hx hi w (le_trans (by norm_num) ha)
  exact ⟨_,h.ok,rfl,rfl,rfl,e⟩

omit [PorchTheory] in
theorem patch_stage : patch d ⊆ Axis.stage :=
  fun _ hv => ⟨hv.1,Zs.price s.toSound hv.2.1⟩

variable (r : Ruling d)
variable [ArcTheory] [ElemTheory] {p : ℝ}

omit [PorchTheory] in
theorem host_map (hp : 0 ≤ p) :
    (Mesh.disc p (patch d)).pad.Map (Mesh.disc p (ice d)).pad r.axis.host := by
  apply r.axis.host_map hp s.patch_stage
  intro v hv
  obtain ⟨_,_,_,_,h,rfl⟩ := patch_cell s r hv
  exact h.host

theorem chart_map (hp : σG/2 ≤ p) :
    (Mesh.disc p (patch d)).pad.Map (Mesh.disc p (ice d)).pad r.chart :=
  (s.texture r hp).P.comp (s.host_map r (by rarith [hp]))

omit [PorchTheory] in
theorem jac_host (hp : 0 ≤ p) :
    Fringe (Mesh.disc p (patch d)).pad 0 (Cal.Jac r.axis.host) := by
  refine Fringe.restrict ?_ (Mesh.pad_mono (Mesh.disc_mono hp s.patch_stage))
  refine .matrix fun i j => ((r.axis.fringe_host_dif (price_single j)).apply i).congr ?_
  exact fun v hv => ((HasDifZ.apply ((show HolAt _ v from
    ⟨_,r.axis.hol_host hv⟩).hasDifZ (Pi.single j 1)) i).difZ).symm

theorem jac (hp : σG/2 ≤ p) :
    Fringe (Mesh.disc p (patch d)).pad 0 (Cal.Jac r.chart) := by
  have hp' : 0 ≤ p := by rarith [hp]
  have hm := s.host_map r hp'
  refine ((((s.texture r hp).dP.comp hm).matMul (s.jac_host r hp')).mono
    (zero_add _).ge).congr ?_
  exact fun v hv => (jac_comp (s.hol_P r (hm.maps hv))
    ⟨_,r.axis.hol_host (s.patch_stage hv)⟩).symm

end Sun

namespace Ruling.Cell

-- Here and in constructions below we pass the common geometry kit.

set_option linter.unusedSectionVars false

variable [PorchTheory] [SpoolTheory] [ArcTheory] [ElemTheory]
  {d : Day} {r : Ruling d} {h : K} (c : r.Cell h)
include c

theorem price : Price 0 (r.J h) := (c.s.jac r half_wall).price c.patch

theorem maps {p} (hp : wallFee ≤ p) :
    MapsTo r.chart (disc p (r.pt h)) (disc p (r.x h)) :=
  ((c.s.porch r).discP _ (half_wall.trans hp)).comp
    (r.axis.host_disc (wallFee_pos.le.trans hp) c.stage)

variable [Bell.WindowTheory]

theorem hol : Hol r.chart (disc wallFee (r.pt h)) :=
  hol_map (c.s.chart_map r half_wall) (cozy_patch c.s.toSound) c.patch

theorem holAt : HolAt r.chart (r.pt h) := ⟨_,c.hol⟩

theorem hasDif (v) : HasDifZ r.chart (r.pt h) v (r.J h *ᵥ v) := by
  rw [J,← dif_jac c.holAt]
  exact c.holAt.hasDifZ _

theorem q_pull (v) : r.dq h ⬝ᵥ (r.J h *ᵥ v) = v 0 := by
  have hc := c.s.hol_q r c.ice
  unfold dq Pencil.dq
  rw [gradient hc]
  exact compareDif (x := r.pt h) (v := v) ((c.hasDif v).comp hc) (.apply .id 0) (fun _ hw => (c.near_eq hw).2.1)

theorem dq_pull : (r.J h)ᵀ *ᵥ r.dq h = Pi.single 0 1 := by
  exact dot_ext fun v => by rw [pull_dot,c.q_pull,single_one_dotProduct]

theorem z_pull (v) : (-dr (r.x h)) ⬝ᵥ (r.J h *ᵥ v) = v 1 := by
  have hd : HasDifZ (fun t => ksp (r.chart t) ⬝ᵥ ksp (r.chart t)) (r.pt h) v
      (2 * (ksp (r.x h) ⬝ᵥ ksp (r.J h *ᵥ v))) := by
    rw [dotProduct, Finset.mul_sum]
    refine .sum fun i _ => ?_
    have f := (c.hasDif v).apply i.succ
    change HasDifZ (fun t => r.chart t i.succ * _) _ _ (2 * (r.chart (r.pt h) i.succ * _))
    exact (f.mul f).congr_value (by rw [mul_comm ((r.J h *ᵥ v) i.succ),two_mul]; rfl)
  refine compareDif (x := r.pt h) (v := v) (f := fun t => z (r.chart t)) ?_ (.apply .id 1)
    (fun _ hv => (c.near_eq hv).1)
  have hr := hd.sqrt ((Silk.sq_radius _).symm ▸ pow_pos (c.s.pos c.ice) 2)
  rw [neg_dotProduct,Silk.dr_dot]
  exact ((HasDifZ.const (K.pi / 2)).sub hr).congr_value (by
    change 0 - _ / (2 * srad (r.x h)) = _; ring)

theorem dz_pull : (r.J h)ᵀ *ᵥ (-dr (r.x h)) = Pi.single 1 1 :=
  dot_ext fun _ => by rw [pull_dot,c.z_pull,single_one_dotProduct]

theorem hasDif_x :
    HasDifZ r.x h 1 (r.J h *ᵥ Pi.single 1 1) := by
  rw [← (c.hasDif _).difZ]
  exact (r.pt_dif h).comp c.holAt

theorem hasDif_host :
    HasDifZ r.host h 1 (-dr (r.host h)) := by
  rw [hasDifZ_pi_iff]
  intro i
  cases i using Fin.cases with
  | zero =>
    change HasDifZ (fun _ => _) _ _ (-0); rw [neg_zero]; exact .const _
  | succ i =>
    change HasDifZ _ _ _ (-(sdir (r.host h) i))
    rw [c.sdir_host]
    simp only [host_eq]
    exact (((HasDifZ.const (K.pi/2)).sub .id).mul (HasDifZ.const (r.n i))).congr_value
      (by simp)

theorem radial : r.J h *ᵥ Pi.single 1 1 = (-r.D h) • r.pen.ray d.g r.leg (r.x h) := by
  have hp := c.s.hol_P r c.host
  refine c.hasDif_x.difZ.symm.trans ((c.hasDif_host.comp hp).difZ.trans ?_)
  rw [hp.difZ_dir_neg,c.jacobi.flow, neg_smul]
  rfl

theorem symm : (r.g h).IsSymm := by
  unfold Matrix.IsSymm g
  rw [Matrix.transpose_mul,Matrix.transpose_mul,c.firm.symm.eq,Matrix.transpose_transpose,
    Matrix.mul_assoc]

theorem row : r.g h 1 = Pi.single 0 (-r.D h) := by
  calc
    _ = r.g h *ᵥ Pi.single 1 1 := by
      rw [Matrix.mulVec_single_one]
      ext; exact c.symm.apply _ _
    _ = (r.J h)ᵀ *ᵥ ((-r.D h) • r.dq h) := by
      rw [g, ← Matrix.mulVec_mulVec,c.radial, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_smul,Pencil.ray, Matrix.mulVec_mulVec (r.pen.dq _ _),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr c.firm.det.ne_zero),
        Matrix.one_mulVec]; rfl
    _ = _ := by
      rw [Matrix.mulVec_smul,c.dq_pull]
      ext i
      by_cases hi : i = 0 <;> simp [hi]

theorem yy_eq : yy (r.g h) = chi h ^ 2 • r.H h :=
  (smul_inv_smul₀ (pow_ne_zero _ c.chi_pos.ne') _).symm

theorem Hsym : (r.H h).IsSymm := (c.symm.submatrix yyIx).smul _

theorem D_ne : r.D h ≠ 0 := inv_ne_zero c.ray.speed.ne_zero

section
variable (w : r.Cell 0)
omit c [ArcTheory] [ElemTheory] [Bell.WindowTheory]
include w

theorem wall_eq : r.x 0 = r.flip.x 0 := by
  have sc := w.s.fleet.score r.tilt
  have hw : srad (r.x 0) = K.pi / 2 := by rw [w.srad_eq,chi,sub_zero]
  have eq : r.pen.Q r.flip.leg (r.x 0) = r.host 0 :=
    (sub_eq_zero.mp (sc.wall _ _ hw)).trans ((sub_eq_zero.mp (sc.wall r.leg _ hw)).symm.trans w.Q)
  exact ((w.s.porch r.flip).PQ _ (w.s.dom w.ice)).symm.trans (congrArg _ eq)

end

omit c in
theorem side (w : r.Cell 0) (v : KV 4) (hv : v 1 = 0) :
    r.J 0 *ᵥ v = r.flip.J 0 *ᵥ v := by
  rw [← (w.flip.hasDif v).difZ]
  refine ((w.hasDif v).congr_line ?_).difZ.symm
  obtain ⟨p,hp⟩ := PriceFinite.exists_price v
  filter_upwards [disc_mem_nhdsZ (wallFee-p)] with t ht
  rw [mem_disc,sub_zero] at ht
  let u := r.pt 0 + t • v
  have hu : u ∈ disc wallFee (r.pt 0) := by
    rw [mem_disc, show u - _ = _ from add_sub_cancel_left ..]
    exact (ht.smul_price hp).mono (sub_add_cancel ..).ge
  have hz : u 1 = 0 := by simp [u,hv,pt_h]
  have e := (w.near hu).at0.wall_eq
  change (r.change u).x 0 = (r.flip.change u).x 0 at e
  rw [show (0 : K) = u 1 from hz.symm, x_change,x_change] at e
  exact e

end Ruling.Cell

/-! ## Screen geometry -/

def inY (v : KV 2) : KV 4 := point 0 0 v

theorem dot_inY (u : KV 4) (v : KV 2) :
    u ⬝ᵥ inY v = screen u ⬝ᵥ v := by
  rw [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [show inY v 0 = 0 from rfl, show inY v (Fin.succ 0) = 0 from rfl,mul_zero,zero_add]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  fin_cases i <;> rfl

theorem yy_mul (M : Sq 4 K) (v : KV 2) :
    yy M *ᵥ v = screen (M *ᵥ inY v) :=
  funext fun i => (dot_inY (M (yyIx i)) v).symm

def yBlock (M : Sq 4 K) : KMat 4 2 :=
  M.submatrix id yyIx

theorem side_mul (M : Sq 4 K) (v : KV 2) :
    yBlock M *ᵥ v = M *ᵥ inY v :=
  funext fun i => (dot_inY (M i) v).symm

theorem yy_pull (M J : Sq 4 K) :
    yy (Jᵀ * M * J) = (yBlock J)ᵀ * M * yBlock J :=
  rfl

namespace Ruling
variable {d : Day} (r : Ruling d)

/-- Jacobi vector, with radius stripped. -/
def swing (v : KV 2) (h : K) : KV 4 :=
  r.pen.angular r.leg (r.host h) (r.axis.tangent r.y v)

namespace Cell
variable [PorchTheory] [SpoolTheory] [ArcTheory] [ElemTheory] [Bell.WindowTheory]
  {r} {h : K} (c : r.Cell h)

include c

theorem yframe (v : KV 2) :
    yBlock (r.J h) *ᵥ v = chi h • r.swing v h := by
  have h := r.axis.host_dif (v := r.pt h) c.stage.1 (inY v)
  rw [show inY v 0 = 0 from rfl, show inY v 1 = 0 from rfl, sub_self, zero_smul, zero_add,
    show screen (inY v) = v from screen_point .., pt_y, pt_h] at h
  have hp := c.s.hol_P r c.host
  have e := (c.hasDif (inY v)).difZ.symm.trans (h.comp hp).difZ
  rw [side_mul,e, swing,Pencil.angular,← hp.difZ_dir_smul]
  congr 1
  ext i
  cases i using Fin.cases <;> simp [ktx]

theorem Hform (u v) :
    u ⬝ᵥ (r.H h *ᵥ v) = r.swing u h ⬝ᵥ (d.g (r.x h) *ᵥ r.swing v h) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 c.chi_pos.ne')
  rw [← smul_eq_mul,← dotProduct_smul,← Matrix.smul_mulVec,← c.yy_eq,g,yy_pull,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_comm, pull_dot, c.yframe, c.yframe, Matrix.mulVec_smul,
    smul_dotProduct,dotProduct_smul,dotProduct_comm]
  simp only [smul_eq_mul]
  ring

theorem lower (u) : 0.1 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (r.H h *ᵥ u) := by
  rw [c.Hform]
  exact (mul_le_mul_of_nonneg_left (r.axis.le_tangent r.y u) (by norm_num)).trans
    (c.jacobi.area _ (by rw [c.sdir_host]; exact r.axis.tangent_dot c.ok.room.good u)).1

theorem diag (i) : 0.1 ≤ r.H h i i := by
  simpa [Matrix.mulVec_single_one] using c.lower (Pi.single i 1)

theorem det_lower : 0.01 ≤ (r.H h).det := by
  have hx := c.diag 0
  have hu := c.lower ![-r.H h 0 1,r.H h 0 0]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at hu
  rw [Matrix.det_fin_two]
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by norm_num) hx)
  have hz := mul_le_mul_of_nonneg_right hx (le_trans (by norm_num) hx)
  linarith only [hu, hz, mul_self_nonneg (r.H h 0 1)]

theorem det_g : (r.g h).det = -(r.D h ^ 2 * (yy (r.g h)).det) := by
  rw [Matrix.det_succ_row _ 1,c.row, Finset.sum_eq_single 0, Matrix.det_fin_three]
  · rw [Matrix.det_fin_two]
    have a : r.g h 0 1 = -r.D h := by rw [c.symm.apply,c.row,Pi.single_eq_same]
    have b : r.g h 2 1 = 0 := by rw [c.symm.apply,c.row,Pi.single_eq_of_ne]; decide
    have e : r.g h 3 1 = 0 := by rw [c.symm.apply,c.row,Pi.single_eq_of_ne]; decide
    simp only [Matrix.submatrix_apply]
    generalize r.g h = g at *
    erw [a,b,e,Pi.single_eq_same]
    simp only [zero_mul,mul_zero,sub_zero,add_zero]
    change (-1)^1 * -r.D h *
      (-r.D h * yy g 0 0 * yy g 1 1 - -r.D h * yy g 0 1 * yy g 1 0) = _
    ring
  · exact fun i _ hi => by rw [Pi.single_eq_of_ne hi,mul_zero,zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

omit [ArcTheory] [ElemTheory] in
theorem D_exact : ExactPrice 0 (r.D h) := by
  simpa only [D,neg_zero] using c.ray.speed.inv

theorem H_low : Low 0 (r.H h).det := by
  intro hn
  have hl : Low 0 (100 * (r.H h).det) :=
    ExactPrice.one.low.of_abs_le (by
      rw [abs_one]
      exact le_trans (by linarith only [c.det_lower]) (le_abs_self _))
  exact hl (by simpa only [zero_add] using (Price.ofNat 100).mul_high hn)

theorem det : ExactPrice 0 (r.J h).det := by
  have hl : Low 0 (r.g h).det := by
    rw [c.det_g,c.yy_eq,Matrix.det_smul]
    apply Low.neg
    simpa only [zero_add,mul_zero] using (c.D_exact.low.pow 2).mul
      (((Zs.chi_exact c.s.toSound c.time).low.pow 2).pow _ |>.mul c.H_low)
  have p := price_det c.price
  rw [mul_zero] at p
  refine ⟨p, fun hn => hl ?_⟩
  rw [g,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  simpa only [zero_add] using (p.mul c.firm.det.price).mul_high hn

theorem point : r.Point h := by
  have M := Fringe.invMatrix (P := Pad.loose (univ : Set K))
    (.const c.price) (fun _ _ => c.det.low)
  exact ⟨c.z_eq,c.q,c.y,c.read_eq,c.ice,c.ray,c.hol,c.maps,c.price,
    M.price (mem_univ 0),c.det,c.dq_pull,c.dz_pull,c.radial,c.symm,c.row,c.D_ne,c.yy_eq⟩

end Cell
end Ruling

/-! ## Uniform size bounds -/
open Filter

theorem bd_add {x y a b : K} (f : |x| ≤ a) (g : |y| ≤ b) :
    |x+y| ≤ a+b :=
  (abs_add_le ..).trans (add_le_add f g)

theorem bd_mul {x y a b : K} (f : |x| ≤ a) (g : |y| ≤ b) :
    |x*y| ≤ a*b :=
  (abs_mul ..).le.trans (mul_le_mul f g (abs_nonneg _) ((abs_nonneg _).trans f))

theorem bd_sum {n} {x : KV n} {a} (f : ∀ i, |x i| ≤ a) :
    |∑ i, x i| ≤ (n:K) * a := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (Finset.abs_sum_le_sum_abs x Finset.univ).trans (Finset.sum_le_sum (fun i _ => f i))

/-- Bound on a quantity and its ray derivative (in the annulus scale). -/
private def Grip (h c a : K) (f : K → K) : Prop :=
  |f h| ≤ a ∧ ∃ u, HasDifZ f h (chi h) u ∧ |u| ≤ c * a

namespace Grip

variable {h c a b : K} {f g : K → K}

private theorem congr (hf : Grip h c a f) (he : f =ᶠ[nhdsZ h] g) :
    Grip h c a g := by
  rcases hf with ⟨hl,u,hd,hb⟩
  exact ⟨(show f h = g h from mem_of_mem_nhdsZ (S := {t | f t = g t}) he) ▸ hl, u, hd.congr he,hb⟩

private theorem mul (hf : Grip h c a f) (hg : Grip h c b g) :
    Grip h c (a*b+a*b) (fun t => f t * g t) := by
  rcases hf with ⟨hf,u,hfu,hu⟩
  rcases hg with ⟨hg,v,hgv,hv⟩
  have l := bd_mul hf hg
  refine ⟨l.trans (le_add_of_nonneg_right ((abs_nonneg _).trans l)),_,hfu.mul hgv,?_⟩
  exact (bd_add (bd_mul hu hg) (bd_mul hf hv)).trans (by apply le_of_eq; ring)

private theorem sum {n} {f : K → KV n} (hf : ∀ i, Grip h c a (fun t => f t i)) :
    Grip h c ((n:K) * a) (fun t => ∑ i, f t i) := by
  choose u hd hb using fun i => (hf i).2
  refine ⟨bd_sum (fun i => (hf i).1),_,.sum (fun i _ => hd i),?_⟩
  rw [mul_left_comm]
  exact bd_sum hb

end Grip

namespace Ruling.Cell
set_option linter.unusedSectionVars false
variable [PorchTheory] [SpoolTheory] [ArcTheory] [ElemTheory] [Bell.WindowTheory]
  {d : Day} {r : Ruling d} {h : K} (c : r.Cell h)
include c

private theorem bound_metric (i j k) :
    |chi h * EE.Spot.dm d.g (r.x h) i j k| ≤ (PorchTheory.constant:K)*80 := by
  have hg : EE.IsMetric (d.g (r.x h)) :=
    ⟨c.firm.symm,isUnit_iff_ne_zero.mpr c.firm.det.ne_zero⟩
  have hs (l) : (EE.Spot.dm d.g (r.x h) l).IsSymm := by
    ext a b
    rw [Matrix.transpose_apply,EE.Spot.dm_apply,EE.Spot.dm_apply,
      show (fun y => d.g y b a) = _ from funext (fun y => (c.s.ground.symm y).apply a b)]
  rw [hg.eq_sum_christ hs, Finset.mul_sum]
  have f := c.s.ground.report.christ (c.s.dom c.ice)
  rw [c.srad_eq] at f
  let n : K := PorchTheory.constant
  refine (bd_sum (a := n*10+n*10) ?_).trans (by dsimp [n]; apply le_of_eq; ring)
  intro a
  rw [mul_add, ← mul_assoc, ← mul_assoc (chi h) _ (d.g _ j a)]
  exact bd_add (bd_mul (f a i j) (c.firm.bound a k)) (bd_mul (f a i k) (c.firm.bound j a))

private theorem grip_metric (i j) :
    Grip h PorchTheory.constant 3200 (fun t => d.g (r.x t) i j) := by
  have hg : HolAt (fun y => d.g y i j) (r.x h) :=
    ((c.s.metric c.ice).apply i).apply j
  have hx := c.hasDif_host.comp (c.s.hol_P r c.host)
  rw [(c.s.hol_P r c.host).difZ_dir_neg] at hx
  change HasDifZ r.x _ _ _ at hx
  have q := (hx.comp hg).dir_smul (chi h)
  rw [smul_eq_mul,mul_one,smul_eq_mul] at q
  refine ⟨(c.firm.bound i j).trans (by norm_num),_,q,?_⟩
  rw [← gradient hg, dotProduct, Finset.mul_sum]
  refine (bd_sum (a := PorchTheory.constant*80*10) ?_).trans (by apply le_of_eq; ring)
  intro k
  rw [← mul_assoc,Pi.neg_apply]
  exact bd_mul (c.bound_metric k i j)
    (by rw [abs_neg]; exact c.jacobi.radial k)

theorem full {u} (hu : u ∈ Zs d) : r.Cell u := ⟨c.s,c.ok,hu⟩

theorem around : ∀ᶠ u in nhdsZ h, r.Cell u :=
  mem_of_superset (disc_mem_nhdsZ wallFee)
    fun _ hu => c.full (Zs.disc_subset c.s.toSound c.time hu)

private theorem grip_angular (v : KV 3) (hv : v ⬝ᵥ r.n = 0) (hw : AbsV 1 v) (i) :
    Grip h PorchTheory.constant 10 (fun t => r.pen.angular r.leg (r.host t) v i) := by
  rw [← c.sdir_host] at hv
  obtain ⟨p,hp⟩ := c.s.hol_P r c.host
  have ha : HolAt (fun y => r.pen.angular r.leg y v) (r.host h) := by
    refine ⟨p,?_⟩
    intro g hg hm
    have := hp.hol_difZ (.disc ..) (hg.pair (.const (ktx 0 v))) (fun _ ht => ⟨hm ht,mem_univ _⟩)
    exact this
  have hh := c.hasDif_host.dir_smul (chi h)
  rw [smul_eq_mul,mul_one,smul_neg,← c.srad_host] at hh
  have q := hh.comp ha
  rw [ha.difZ_dir_neg] at q
  rw [Grip, ← c.srad_host]
  exact ⟨c.jacobi.angular_bound _ hv hw _,_,q.apply i, by
    rw [Pi.neg_apply,abs_neg]
    exact (c.jacobi.angular' _ hv hw _).trans (le_mul_of_one_le_right
      (Nat.cast_nonneg _) (by norm_num))⟩

private theorem grip_swing (j i) :
    Grip h PorchTheory.constant 100 (fun t => r.swing (Pi.single j 1) t i) := by
  let v := (5 : K)⁻¹ • r.axis.tangent r.y (Pi.single j 1)
  have hv : v ⬝ᵥ r.n = 0 := by
    simp only [v,n,smul_dotProduct,r.axis.tangent_dot c.ok.room.good,smul_zero]
  have hw : AbsV 1 v := by
    intro k
    rw [show v k = _ from Pi.smul_apply _ _ _,smul_eq_mul,abs_mul,abs_inv,abs_of_pos
      (by norm_num : (0:K)<5)]
    exact (mul_le_mul_of_nonneg_left (r.axis.tangent_single_bound c.ok.room.good j k)
      (by norm_num)).trans (by norm_num)
  have hc : Grip h PorchTheory.constant 5 (fun _ => 5) :=
    ⟨by norm_num,_,.const _, by rw [abs_zero]; positivity⟩
  rw [show (100:K) = 5*10+5*10 by norm_num]
  refine (hc.mul (c.grip_angular v hv hw i)).congr ?_
  filter_upwards [c.around] with t ht
  unfold Pencil.angular
  rw [← smul_eq_mul, ← Pi.smul_apply, ← (ht.s.hol_P r ht.host).difZ_dir_smul,
    ← ktx_smul,mul_zero,show (5:K) • v = _ from smul_inv_smul₀ (by norm_num) _]
  rfl

theorem swing_bound (j) :
    AbsV 100 (r.swing (Pi.single j 1) h) :=
  fun i => (c.grip_swing j i).1

private theorem grip_H (i j) :
    Grip h PorchTheory.constant 2048000000 (fun t => r.H t i j) := by
  let f t := r.swing (Pi.single i 1) t ⬝ᵥ
    (d.g (r.x t) *ᵥ r.swing (Pi.single j 1) t)
  have s (k) : Grip h PorchTheory.constant 2560000
      (fun t => (d.g (r.x t) *ᵥ r.swing (Pi.single j 1) t) k) := by
    rw [show (2560000:K) = ((4:ℕ):K)*(3200*100+3200*100) by norm_num]
    exact Grip.sum fun l => (c.grip_metric k l).mul (c.grip_swing j l)
  have h : Grip h PorchTheory.constant 2048000000 f := by
    rw [show (2048000000:K) = ((4:ℕ):K)*(100*2560000+100*2560000) by norm_num]
    exact Grip.sum fun k => (c.grip_swing i k).mul (s k)
  refine h.congr ?_
  filter_upwards [c.around] with t ht
  dsimp only [f]
  rw [← ht.Hform,single_one_dotProduct,Matrix.mulVec_single_one]
  rfl

theorem H_bound : AbsM 2048000000 (r.H h) := fun i j => (c.grip_H i j).1

theorem dH_bound :
    AbsM (PorchTheory.constant * 2048000000 / chi h) (r.thread.dH h) := by
  choose u hu hb using fun i j => (c.grip_H i j).2
  have hf : HasDifZ r.H h (chi h) (Matrix.of u) :=
    hasDifZ_pi_iff.mpr (fun i => hasDifZ_pi_iff.mpr (hu i))
  have hd := (hf.dir_smul (chi h)⁻¹).difZ
  rw [smul_eq_mul,inv_mul_cancel₀ c.chi_pos.ne'] at hd
  change AbsM _ (difZ r.H _ _)
  rw [hd]
  intro i j
  rw [Matrix.smul_apply,Matrix.of_apply,smul_eq_mul, abs_mul,abs_inv,abs_of_pos c.chi_pos,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hb i j) (inv_pos.mpr c.chi_pos).le

theorem price_dH : Price 0 (r.thread.dH h) := by
  have b := ((Price.natCast PorchTheory.constant).mul (Price.ofNat 2048000000)).div
    (Zs.chi_exact c.s.toSound c.time).low
  exact fun i j => (b.mono (by simp)).of_abs_le
    ((c.dH_bound i j).trans (le_abs_self _))

theorem speed_near : |r.pen.speed d.g r.leg (r.x h) + legSign r.leg| ≤ 1/2 :=
  c.ray.speed_bound.trans ((pow_le_pow_left₀ c.s.ground.ticks.slack_pos.le
    c.s.ground.ticks.slack_le 4).trans (by norm_num))

theorem speed_abs : |r.pen.speed d.g r.leg (r.x h)| ∈ Icc (1/2) 2 := by
  have he : |legSign r.leg| = (1 : K) := by
    cases r.leg <;> simp [legSign]
  have q := abs_abs_sub_abs_le_abs_sub (r.pen.speed d.g r.leg (r.x h)) (-legSign r.leg)
  rw [abs_neg,he,sub_neg_eq_add] at q
  have w := abs_le.mp (q.trans c.speed_near)
  constructor <;> linarith only [w.1,w.2]

theorem D_abs : |r.D h| ∈ Icc (1/2) 2 := by
  rw [D,abs_inv]
  have lo := one_div_le_one_div_of_le ((by norm_num : (0:K)<1/2).trans_le c.speed_abs.1)
    c.speed_abs.2
  have hi := one_div_le_one_div_of_le (by norm_num) c.speed_abs.1
  simpa only [mem_Icc,one_div,inv_inv] using And.intro lo hi

theorem D_neg (hr : r.leg = true) : r.D h < 0 := by
  have u := (abs_le.mp c.speed_near).2
  rw [show legSign r.leg = 1 by rw [hr];rfl] at u
  exact inv_neg''.mpr (by linarith only [u])

theorem D_pos (hr : r.leg = false) : 0 < r.D h := by
  have u := (abs_le.mp c.speed_near).1
  rw [show legSign r.leg = -1 by rw [hr];rfl] at u
  exact inv_pos.mpr (by linarith only [u])

end Ruling.Cell

/-- Uniform budget required in thread bounds. -/
def threadCost [PorchTheory] : ℕ :=
  (PorchTheory.constant + 1) * 2048000000

namespace Ruling.OK
variable [PorchTheory] [SpoolTheory] [ArcTheory] [ElemTheory] [Bell.WindowTheory]
  {d : Day} {r : Ruling d} (hr : r.OK) (s : Sun d)
include hr s

theorem bound [GenericAPI.SizeTheory] {N} (hN : threadCost ≤ N)
    {Z} (hZ : Z ∈ Zs d) : r.thread.Bound Z N := by
  have p : (threadCost : K) ≤ N := Nat.cast_le.mpr hN
  unfold threadCost at p
  push_cast at p
  have hp : (2048000000:K) ≤ N := by
    linarith only [p,Nat.cast_nonneg (α := K) PorchTheory.constant]
  have n : (2:K) ≤ N := le_trans (by norm_num) hp
  have w {h} (hh : h ∈ Icc 0 Z) : r.Cell h := ⟨s,hr,Zs.Icc s.toSound hZ hh⟩
  constructor
  · exact fun h hh => Cart.size_le_iff.mpr ⟨Nat.cast_nonneg _, by
      rintro ⟨i,j,k⟩
      exact ((w hh).H_bound i j).trans hp⟩
  · exact fun h hh => le_trans (by norm_num)
      (mul_le_mul hp (w hh).det_lower (by norm_num) (Nat.cast_nonneg _))
  · exact fun h hh => (w hh).D_abs.2.trans n
  · exact fun h hh => le_trans (by norm_num)
      (mul_le_mul n (w hh).D_abs.1 (by norm_num) (Nat.cast_nonneg _))
  · intro h hh
    refine Cart.size_le_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) (w hh).chi_pos.le,?_⟩
    rintro ⟨i,j,k⟩
    exact ((w hh).dH_bound i j).trans (div_le_div_of_nonneg_right
      (by linarith only [p]) (w hh).chi_pos.le)

end Ruling.OK

/-! ## Uniform regularity for the thread fields -/

namespace Ruling
variable {d : Day} (r : Ruling d)

def patchThread (v : KV 4) : Plane.Thread :=
  (r.change v).thread

theorem change_pt (h) : r.change (r.pt h) = r := by
  unfold change
  rw [pt_q,pt_y]

theorem patchThread_pt (h) : r.patchThread (r.pt h) = r.thread := by
  rw [patchThread,change_pt]

end Ruling

namespace Sun
variable {d : Day} (s : Sun d) (r : Ruling d)
  [PorchTheory] [SpoolTheory] [ArcTheory] [ElemTheory] {p : ℝ}
include s

theorem fringe_H (hp : σG/2 ≤ p) :
    Fringe (Mesh.disc p (patch d)).pad 0 (fun v => (r.patchThread v).H (v 1)) := by
  have ch := Axis.fringe_chi.restrict
    (Mesh.pad_mono (Mesh.disc_mono (by rarith [hp] : 0 ≤ p) s.patch_stage))
  have inv := (ch.pow 2).inv
    (fun v hv => (Zs.chi_exact s.toSound hv.2.1).low.pow 2)
  have j := s.jac r hp
  have g := (s.skin hp).metric.comp (s.chart_map r hp)
  have hf := inv.smul (((j.transpose.matMul g).matMul j).submatrix yyIx yyIx)
  refine (hf.mono (by simp)).congr ?_
  intro v hv
  dsimp only [patchThread,thread,H,Ruling.g,x,J]
  rw [pt_change]
  rfl

variable [Bell.WindowTheory]

theorem fringe_D (hp : σG/2 ≤ p) :
    Fringe (Mesh.disc p (patch d)).pad 0 (fun v => (r.patchThread v).D (v 1)) := by
  have f := (s.texture r hp).speed.comp (s.chart_map r hp)
  refine ((f.inv ?_).mono (by simp)).congr ?_
  · intro v hv
    obtain ⟨_,_,_,_,c,rfl⟩ := patch_cell s r hv
    exact c.ray.speed.low
  · intro v hv
    dsimp only [patchThread,thread,D]
    rw [x_change]
    rfl

end Sun

/-! The chart Ice is not disc-stable at all rates used in synthesis. A
clipped disc mesh gives the same plots while remaining Cozy. -/

section
variable {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X]
  {p q : ℝ} {S : Set X}

def trimmed (p q : ℝ) (S : Set X) : Mesh X where
  s := S
  cost := q
  hood x := disc p x ∩ {y | x ∈ S → y ∈ S}
  self _ := ⟨mem_disc_self, id⟩

omit [Zoom] in
theorem trimmed_cozy (h : p ≤ q) (k : ∀ x ∈ S, disc q x ⊆ S) :
    (trimmed p q S).Cozy where
  sub hx _ hy := hy.2 hx
  eq hx hy := by
    have e := hy.2 hx
    change _ ∈ S at hx
    simp [trimmed,hx,e,disc_eq hy.1]
  disc hx _ hy := ⟨disc_anti h hy, fun _ => k _ hx hy⟩

variable [Arcs X]

theorem pad_trimmed : (trimmed p q S).pad ≤ (Mesh.disc p S).pad :=
  Mesh.pad_mono ⟨Subset.rfl, fun _ _ => inter_subset_left⟩

theorem trimmed_pad : (Mesh.disc p S).pad ≤ (trimmed p q S).pad :=
  fun _ hg => ⟨⟨hg.plot.1,fun _ ht => ⟨hg.plot.2 ht, fun _ => hg.maps ht⟩⟩, hg.maps⟩

end

theorem Ruling.line_patchThread {d : Day} (r : Ruling d) (j q y) :
    (r.line j q y).patchThread = r.patchThread := rfl

namespace Sun
variable {d : Day} (s : Sun d) (r : Ruling d) [PorchTheory] [SpoolTheory]
  [ArcTheory] [ElemTheory] [Bell.WindowTheory] {p : ℝ}
include s

theorem fringe_dH (hp : σG/2 ≤ p) (hl : p ≤ wallFee) :
    Fringe (Mesh.disc p (patch d)).pad 0 (fun v => (r.patchThread v).dH (v 1)) := by
  have cozy := trimmed_cozy hl (fun _ => disc_patch s.toSound)
  have H := (s.fringe_H r hp).restrict (pad_trimmed (q := wallFee))
  have dH := (H.diff cozy (price_single 1)).restrict trimmed_pad
  refine (dH.congr ?_).reprice ?_
  · intro v hv
    obtain ⟨j,q,y,h,c,rfl⟩ := patch_cell s r hv
    dsimp only
    rw [← line_patchThread r j q y, patchThread_pt, pt_h, Plane.Thread.dH]
    conv => lhs; rw [← difZ_line]
    conv => rhs; rw [← difZ_line]
    simp only [← pt_add,pt_h,patchThread_pt,smul_eq_mul,mul_one]
  · intro v hv
    obtain ⟨j,q,y,h,c,rfl⟩ := patch_cell s r hv
    rw [← line_patchThread r j q y,patchThread_pt]
    exact c.price_dH

end Sun

namespace Ruling.OK

variable {d : Day} {r : Ruling d} (hr : r.OK) (s : Sun d)
include hr s

theorem cell {h} (hh : h ∈ Zs d) : r.Cell h := ⟨s,hr,hh⟩

variable [PorchTheory] [SpoolTheory] [ArcTheory] [ElemTheory] [Bell.WindowTheory]

theorem span {Z} (hZ : Z ∈ Zs d) (hp : 0 < Z) :
    r.thread.Span Z := by
  have sub := Zs.Icc s.toSound hZ
  have hf := (s.fringe_H r half_wall).comp (hr.pt_map _)
  have df := (s.fringe_D r half_wall).comp (hr.pt_map _)
  have vf := (s.fringe_dH r half_wall le_rfl).comp (hr.pt_map _)
  simp only [pt_h,patchThread_pt] at hf df vf
  have cozy := Mesh.cozy_disc (fun _ => Zs.disc_subset s.toSound)
  exact {
    ok := ⟨hp,Zs.lt s.toSound hZ⟩
    HGloss := ⟨hf.lift.mono sub, fun _ hh => hf.holAt cozy (sub hh)⟩
    DGloss := ⟨df.lift.mono sub, fun _ hh => df.holAt cozy (sub hh)⟩
    lift_dH := vf.lift.mono sub
    Hsym := fun _ hh => (hr.cell s (sub hh)).Hsym
    h00 := fun _ hh => lt_of_lt_of_le (by norm_num) ((hr.cell s (sub hh)).diag _)
    hdet := fun _ hh => lt_of_lt_of_le (by norm_num) ((hr.cell s (sub hh)).det_lower)
    dne := fun _ hh => (hr.cell s (sub hh)).D_ne }

end Ruling.OK

/-! ## Restriction to the characteristic plane

Modulo the ray, one can represent a vector by its screen coordinates.
Also the contravariant metric on covectors killing the ray is given
by the inverse screen pairing. -/

theorem inY_ker (v) : inY v 0 = 0 := rfl

theorem screen_inY (v) : screen (inY v) = v := screen_point ..

theorem split_ker (u : KV 4) (hu : u 0 = 0) :
    u = inY (screen u) + u 1 • (Pi.single 1 1 : KV 4) := by
  ext i
  fin_cases i
  · simp [hu,inY_ker]
  · simp [show inY (screen u) 1 = 0 from rfl]
  · simp; rfl
  · simp; rfl

theorem pair_inY (g : Sq 4 K) (u v) :
    inY u ⬝ᵥ (g *ᵥ inY v) = u ⬝ᵥ (yy g *ᵥ v) := by
  rw [dotProduct_comm,dot_inY,yy_mul,dotProduct_comm]

theorem flip_dot {n} {g : Sq n K} (hg : g.IsSymm) (u v) :
    u ⬝ᵥ (g *ᵥ v) = v ⬝ᵥ (g *ᵥ u) := by
  rw [← pull_dot, hg.eq,dotProduct_comm]

theorem pair_ker {g : Sq 4 K} (hg : g.IsSymm)
    (hw : ∀ u, u 0 = 0 → (g *ᵥ u) 1 = 0) {u v : KV 4}
    (hu : u 0 = 0) (hv : v 0 = 0) :
    u ⬝ᵥ (g *ᵥ v) = screen u ⬝ᵥ (yy g *ᵥ screen v) := by
  conv =>
    lhs
    rw [split_ker u hu,add_dotProduct,smul_dotProduct,single_one_dotProduct,hw _ hv,
      smul_zero,add_zero,flip_dot hg,split_ker v hv,add_dotProduct,smul_dotProduct,
      single_one_dotProduct,hw _ (inY_ker _),smul_zero,add_zero,flip_dot hg,pair_inY]

namespace Ruling.Cell
variable [PorchTheory] [SpoolTheory] [ArcTheory] [ElemTheory] [Bell.WindowTheory]
  {d : Day} {r : Ruling d} {h : K} (c : r.Cell h)
include c

theorem exists_preimage (z : KV 4) : ∃ u, r.J h *ᵥ u = z :=
  ⟨(r.J h)⁻¹ *ᵥ z, by rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr c.det.ne_zero),Matrix.one_mulVec]⟩

theorem pull_pair (T : Sq 4 K) (hs : T.IsSymm)
    (hw : ∀ v, r.dq h ⬝ᵥ v = 0 → r.pen.ray d.g r.leg (r.x h) ⬝ᵥ (T *ᵥ v) = 0)
    {u v} (hu : u 0 = 0) (hv : v 0 = 0) :
    (r.J h *ᵥ u) ⬝ᵥ (T *ᵥ (r.J h *ᵥ v)) =
      screen u ⬝ᵥ (yy ((r.J h)ᵀ * T * r.J h) *ᵥ screen v) := by
  rw [dotProduct_comm,← pull_dot,dotProduct_comm,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  refine pair_ker (by simp [Matrix.IsSymm,hs.eq,Matrix.mul_assoc]) ?_ hu hv
  intro u hu
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  have f := hw (r.J h *ᵥ u) (by rw [c.q_pull,hu])
  rw [← single_one_dotProduct 1 ((r.J h)ᵀ *ᵥ _),dotProduct_comm,pull_dot,
    c.radial,dotProduct_comm,smul_dotProduct,f,smul_zero]

theorem inverse_pair (t : KV 4) (e : KV 2)
    (he : (r.J h)ᵀ *ᵥ t = inY e) :
    t ⬝ᵥ ((d.g (r.x h))⁻¹ *ᵥ t) =
      (e ⬝ᵥ ((r.H h)⁻¹ *ᵥ e)) / chi h ^ 2 := by
  obtain ⟨v,hv⟩ := c.exists_preimage ((d.g (r.x h))⁻¹ *ᵥ t)
  have eq : r.g h *ᵥ v = inY e := by
    rw [g,← Matrix.mulVec_mulVec,hv,← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec t,Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr c.firm.det.ne_zero),Matrix.one_mulVec,he]
  have rr (u) : (r.g h *ᵥ u) 1 = -r.D h * u 0 := by
    change r.g h 1 ⬝ᵥ u = _
    rw [c.row,single_dotProduct]
  have hv0 : v 0 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (neg_ne_zero.mpr c.D_ne)
    rw [← rr,eq];rfl
  have yyv : yy (r.g h) *ᵥ screen v = e := by
    apply dot_ext
    intro u
    have h := pair_ker c.symm (fun u hu => by rw [rr,hu,mul_zero]) (inY_ker u) hv0
    rw [eq,dot_inY,screen_inY] at h
    exact (dotProduct_comm ..).trans (h.symm.trans (dotProduct_comm ..))
  rw [c.yy_eq,Matrix.smul_mulVec,← Matrix.mulVec_smul] at yyv
  have hs : (r.H h)⁻¹ *ᵥ e = (chi h ^ 2) • screen v := by
    rw [← yyv,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr c.H_low.ne_zero),Matrix.one_mulVec]
  rw [← hv, ← pull_dot, he,dotProduct_comm,dot_inY,
    hs,dotProduct_smul,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ c.chi_pos.ne'),
    dotProduct_comm]

theorem y_pull (v) :
    Cal.Jac (r.pen.y r.leg) (r.x h) *ᵥ (r.J h *ᵥ v) =
      r.axis.tangent r.y (screen v) := by
  have hy := (c.s.texture r half_wall).y.holAt c.s.cozy c.ice
  rw [← dif_jac hy]
  refine compareDif (x := r.pt h) (v := v) ((c.hasDif v).comp hy) ?_
    (fun _ hv => (c.near_eq hv).2.2)
  conv => arg 4; rw [← pt_y r h]
  exact r.axis.fill_dif c.ok.pt_room.good
    (hasDifZ_pi_iff.mpr fun _ => HasDifZ.id.apply _)

theorem transverse (e) :
    e ⬝ᵥ (Bell.transverse d.g r.pen r.leg (r.x h) *ᵥ e) =
      (r.screenTilt e ⬝ᵥ ((r.H h)⁻¹ *ᵥ r.screenTilt e)) / chi h ^ 2 := by
  let M := Cal.Jac (r.pen.y r.leg) (r.x h)
  have eq : Bell.transverse d.g r.pen r.leg (r.x h) =
      M * ((d.g (r.x h))⁻¹ * Mᵀ) := by rfl
  rw [eq, ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec, ← pull_dot]
  refine c.inverse_pair _ _ (dot_ext fun v => ?_)
  rw [pull_dot,pull_dot]
  rw [dotProduct_comm (inY _),dot_inY,dotProduct_comm (screen _)]
  exact (congrArg (dotProduct e) (c.y_pull v)).trans (r.axis.tilt_dot ..).symm

end Ruling.Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic
