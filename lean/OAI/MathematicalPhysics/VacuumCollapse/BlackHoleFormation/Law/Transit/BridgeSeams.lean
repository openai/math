module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit.BridgeSlabs
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Web
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Threshold

/-!
# Matching the seams

Across each seam the positive depths below and above are comparable.
The label jump, allowing for the bi-Lipschitz relabelling by the old
address map, is at most linear in depth.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open _root_.Filter _root_.Set Physical Transport Pulse SmoothBranching.Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

namespace Trunk
open Physical.Setup.Input (zero01 one01 Belt folded)

variable {I : Set ℝ} {a : Hearth} {L : Beacon} {F : ℝ → Ferry}
  {u : ∀ x, Setup a L (F x)} (h : Trunk I u)
  {c : ℝ} {b : Hy ℝ}

/-! ## The fold -/

section
open Pulse.Old SmoothBranching.World SmoothBranching.World.Panel
attribute [local irreducible] Old.Slab.line Old.Web.addr

-- On the belt the seam change works in either direction by inversion.

private def flip := folded ∘ sp

private lemma flip_cd {p} : ContDiffAt ℝ 1 flip p :=
  contDiffAt_const.tx ((contDiff_invert.of_le (by decide)).contDiffAt.comp p contDiffAt_id.sp)

private lemma twice {p} (t : p 0 = 0) (k : radClock (sp p) ∈ Icc (-75) 75) :
    flip (flip p) = p := by
  simp only [flip, folded, Function.comp_apply, sp_tx, invert_invert k]
  rw [← t, tx_sp]

private lemma belt_bounds {w} (s : Belt w) : radClock w ∈ Icc (-75) 75 :=
  ⟨s.1.le, s.2.le.trans (by norm_num)⟩

include h

private lemma horizon : a.c.h.Basic 2 (Iic 0) :=
  let ⟨_, _, _, r⟩ := h.seed; r.horizon

variable [AddressAPI]

private lemma flip_into {p} (t : p 0 = 0) (g : a.c.h.gap p = 0) :
    Belt (sp (flip p)) ∧ flip p ∈ a.b.ch := by
  obtain ⟨_, _, _, r⟩ := h.seed
  obtain ⟨n, unit, e⟩ := r.addr_iso.bij.surjOn (rad_angle (sp p))
  obtain ⟨w, s, _, m, r₀⟩ := r.meeting unit
  have eq : p = flip (tx 0 w) := by
    unfold Hearth.foldAddr at e
    rw [flip, Function.comp_apply, sp_tx, ← m, e, Graph.Horizon.cyl, h.horizon.zero (rad_angle _)]
    exact (RadGraph.proj_eq g).symm.trans (by rw [RadGraph.proj, RadGraph.base, t])
  rw [eq, twice rfl (by rw [sp_tx]; exact belt_bounds s), sp_tx, ← r₀]
  exact ⟨s, r.lines.bij.mapsTo (mk_mem_prod unit zero01)⟩

private lemma flip_back {p} (t : p 0 = 0) (m : p ∈ a.b.ch) : a.c.h.gap (flip p) = 0 := by
  obtain ⟨_, _, _, r⟩ := h.seed
  obtain ⟨⟨n, l⟩, ⟨unit, tl⟩, rfl⟩ := r.lines.bij.surjOn m
  obtain rfl := (r.lines.bot unit tl).mp t
  obtain ⟨_, _, _, e, r₀⟩ := r.meeting unit
  rw [Function.uncurry_apply_pair, r₀, flip, Function.comp_apply, sp_tx, ← e]
  exact h.horizon.gap_cyl (mem_Iic.mpr le_rfl) (r.addr_iso.bij.mapsTo unit)

omit h [AddressAPI] in
private lemma foot_zero {z : V 4} (t : z 0 = 0) :
    (a.b.web a.f.G).foot z = z := by
  rw [Web.foot, t, Evolution.flow_self]

omit [AddressAPI] in
private lemma seat {p} (pre : p ∈ Chamber.pre a.c) (s : Belt (sp (flip p)))
    (e : flip (flip p) = p) :
    flip p ∈ a.b.late.K ∧ 0 < (loft a).q (flip p) ∧
      (loft a).label (flip p) = angle (sp p) ∧
      ∀ x ∈ I, (u x).rear p = (u x).seat.future (flip p) := by
  have room : p ∈ a.trim.ann := ⟨pre.1, pre.2.le⟩
  have k := h.hearth.fold_iff.mpr ⟨mem_exterior_of_invert (belt_bounds s)
    (show flip (flip p) ∈ a.trim.ann from e.symm ▸ room), h.hearth.disk_launch s.disk⟩
  have tx' : tx 0 (sp (flip p)) = flip p := tx_sp (flip p)
  have k' : flip p ∈ a.b.late.K := by rw [← tx']; exact k
  have eq (x) (i : x ∈ I) : (u x).rear p = (u x).seat.future (flip p) :=
    let ⟨_, _, r⟩ := h.ready i
    (congrArg (u x).rear e.symm).trans (((r.surface s k).self_of_nhds).trans
      (congrArg _ tx'))
  obtain ⟨x, i⟩ := h.ne
  obtain ⟨_, _, r⟩ := h.ready i
  have inE := (r.incidence.chamber room).mpr pre.2
  rw [eq x i] at inE
  refine ⟨k', neg_pos.mpr ((r.incidence.future k').mp inE), ?_, eq⟩
  have pos := (radiusAt_pos (-75)).trans (lt_of_not_ge
    (mt (radClock_le_iff le_rfl).mpr s.1.not_ge))
  change dir (sp ((a.b.web a.f.G).foot (flip p))) = _
  rw [foot_zero rfl, ← angle_eq_dir (rad_pos_iff.mp pos)]
  simp only [flip, Function.comp_apply, folded, sp_tx, Attach.angle_invert]

-- Extend E-depth from the belt by flowing down first.

private def extension (a : Hearth) (y : V 4) :=
  -a.c.h.gap (flip ((a.b.web a.f.G).foot y))

private lemma extends_zero {y} (m : y ∈ a.b.ch) :
    extension a y = 0 ∧ ContDiffAt ℝ 1 (extension a) y := by
  have z := h.web.zero m
  have g : a.c.h.gap (flip ((a.b.web a.f.G).foot y)) = 0 := h.flip_back z.time z.mem
  have cd := h.horizon.reg.cd_gap_zero (by exact mem_Iic.mpr (le_refl 0)) g
  exact ⟨neg_eq_zero.mpr g, ((cd.of_le (by decide)).comp y (flip_cd.comp y
    ((h.foot_cd m).of_le (by decide)))).neg⟩

private lemma lower {z : Hy (V 4)} (s : Start I (fun _ => loft a) b z) :
    extension a z ≲ (loft a).q z :=
  let ⟨p, m, n⟩ := s.1.2
  (h.old_regular.regular m).vanish m n s
    ((h.extends_zero (old_axis.mp m).2).2.comp p contDiffAt_snd)
    (fun _ m => (h.extends_zero (old_axis.mp m).2).1)

/-- Crossing at the fold. For a pre-point at slice zero approaching
the axis, identify the *same* upstairs point in all the scenes. -/
lemma at_fold (i : Ev (b ∈ I)) {p : Hy (V 4)}
    (m : Ev (p ∈ Chamber.pre a.c ∧ p 0 = 0)) (small : -a.c.h.gap p ≺ 1) :
    ∃ z : Hy (V 4), Start I (fun _ => loft a) b z ∧
      (loft a).q z ≐ -a.c.h.gap p ∧
      Ev ((loft a).label z = angle (sp p) ∧
        ∀ x ∈ I, (u x).rear p = (u x).seat.future z) := by
  let y : Hy (V 4) := a.c.h.proj p
  have r := h.horizon.reg.mono (J := {0}) (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl))
  have ym : Ev (y 0 = 0 ∧ a.c.h.gap y = 0) :=
    m.right.mono fun t => ⟨t, r.gap_proj (mem_singleton_iff.mpr t)⟩
  obtain ⟨p₀, ⟨t, g⟩, yn⟩ := (r.compact_zero isCompact_singleton).exists_near (x := y) ym
  have d : dist p y ≲ -a.c.h.gap p := by
    refine .of_abs_le (.of_forall ?_)
    intro _
    rw [abs_neg, abs_of_nonneg dist_nonneg]
    exact a.c.h.dist_proj_le p
  have pn : Near (𝓝 p₀) p := yn.tendsto.congr_dist
    ((near_zero_iff.mpr (d.trans_strict small)).congr (.of_forall (dist_comm ..)))
  obtain ⟨belt, ch⟩ := h.flip_into t g
  obtain ⟨x, ix, bn⟩ := h.compact.exists_near i
  have ax : (x, flip p₀) ∈ axis I (fun _ => loft a) := old_axis.mpr ⟨ix, ch⟩
  have n := pn.map_nhds flip_cd.continuousAt
  have e := m.mono fun m => twice m.2 (Ioo_subset_Icc_self (radClock_annulus m.1.1.2))
  have s := (((n.map_nhds continuous_sp.continuousAt).ev belt.near).and
    (m.left.and e)).mono fun k => h.seat k.2.1 k.1 k.2.2
  have st : Start I (fun _ => loft a) b (flip p) :=
    ⟨⟨i.and s.left, _, ax, bn.prodMk n⟩, s.right.left⟩
  refine ⟨_, st, ⟨?_, ?_⟩, s.right.right⟩
  · have cd : ContDiffAt ℝ 1 ((loft a).q ∘ flip) p₀ :=
      (((h.hearth.shape.late.label_h ch.1).2.2 ch.2).of_le (by decide)).neg.comp p₀ flip_cd
    refine Bound.trans (.of_abs_le ?_) ((lip cd pn yn).trans d)
    filter_upwards [ym] with _ ym
    have zero : ((loft a).q ∘ flip) y = 0 := neg_eq_zero.mpr (h.flip_into ym.1 ym.2).2.2
    rw [zero, Real.dist_eq, sub_zero, abs_abs]
    exact le_rfl
  · refine Bound.trans (.of_ev_eq ?_) (h.lower st)
    exact e.mono fun e => by rw [extension, foot_zero rfl, e]

end

section
open scoped SmoothBranching.Ultra.Grow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E} {x y : Hy E} {d : Hy ℝ}

private lemma radial (nx : Near (𝓝 p) x) (ny : Near (𝓝 p) y)
    {v : Hy E} {v₀} (nv : Near (𝓝 v₀) v)
    (e : Ev (x - y = d • v)) {f : E → ℝ} (cd : ContDiffAt ℝ 1 f p)
    (pos : 0 < fderiv ℝ f p v₀)
    {q : Hy ℝ} (read : Ev (f x = q ∧ f y = 0)) :
    q ≐ d ∧ Ev (0 < q ↔ 0 < d) ∧ dist x y ≲ d := by
  obtain ⟨r, n, eq⟩ := secant cd nx ny nv e
  have eq : Ev (q = d * r) := by
    filter_upwards [read, eq] with _ R g
    rwa [R.1, R.2, sub_zero, smul_eq_mul] at g
  refine ⟨by ugrow [eq, unit_size n pos.ne'], ?_, secant_dist _ _ nv e⟩
  filter_upwards [eq, n.ev_pos pos] with _ e m
  rw [e, mul_pos_iff_of_pos_right m]

private lemma error (nx : Near (𝓝 p) x) (ny : Near (𝓝 p) y) (bound : dist x y ≲ d)
    {f : E → V 3} (cd : ContDiffAt ℝ 1 f p) {v w : Hy (V 3)}
    (read : Ev (f x = v ∧ f y = w)) :
    dist v w ≲ d :=
  .trans (.of_ev_eq (read.mono fun r => by rw [r.1, r.2])) ((lip cd nx ny).trans bound)

end

private lemma radial_sub (v s t : ℝ) (n : V 3) :
    Old.ap v s n - Old.ap v t n = (t-s) • -tx 0 (-n) := by
  rw [Old.ap, Old.ap, ← tx_sub, sub_self, ← sub_smul, sub_sub_sub_cancel_left,
    ← tx_neg, neg_zero, neg_neg, ← tx_smul, mul_zero]

/-! ## AP seam -/

section
open Pulse.Old

private def lipPoint (a : Hearth) (n : V 3) := ap a.b.v (a.b.edge n) n

include h

lemma lag_bottom (i : c ∈ I) {z} (t : z 0 = a.b.v) (lt : W z < 2) :
    (F c).lag z = a.b.edge (N z) - W z :=
  let ⟨_, _, r⟩ := h.ready i
  by
    rw [Ferry.lag, t.trans r.seam.symm, r.height (Kerr.ang z) (rad_N lt)]
    rfl

private lemma point_label (i : c ∈ I) {n} (unit : rad n = 1) :
    (F c).label (lipPoint a n) = n := by
  obtain ⟨_, _, r⟩ := h.ready i
  obtain ⟨n', k, e⟩ := r.foot.shape.addr_bij.surjOn unit
  have p : (F c).ray n' 0 = lipPoint a n := by
    rw [r.foot.shape.ray_zero k, e, Ferry.joint, r.height n unit, r.seam]
    rfl
  rw [← p, r.foot.shape.label_ray k zero01, e]

variable [AddressAPI]

/-- From the top of the loft to the bottom of the ferry.
Agreement of positions is static; comparison of labels uses as
intermediate address the angle of the point on the seam. -/
lemma at_cut {y : Hy (V 4)}
    (hy : Start I (fun _ => loft a) b y) (top : Ev (y ∈ (loft a).top)) :
    ∃ (z : Hy (V 4)) (n : Hy (V 3)),
      Start I (channel ∘ F) b z ∧
      Ev (z 0 = a.b.v ∧ rad n = 1 ∧
        ∀ x ∈ I, (u x).seat.future y = (u x).foot.pp z) ∧
      (loft a).q y ≐ (F b).lag z ∧
      dist ((loft a).label y) (a.foldAddr n) ≲ (F b).lag z ∧
      dist ((F b).label z) n ≲ (F b).lag z := by
  have sh := h.hearth.shape
  obtain ⟨p, m, np⟩ := hy.1.2
  obtain ⟨i, ch⟩ := old_axis.mp m
  obtain ⟨z, hz⟩ := ev_exists.mp ((hy.1.1.and top).mono fun k =>
    sh.late.cut.surjOn ⟨k.1.2, k.2⟩)
  obtain ⟨z₀, cut, nz⟩ := sh.cut.compact_hi.exists_near hz.left
  have cc := (sh.late.chart cut).1
  have e := ((nz.map_nhds cc.continuousAt).congr hz.right).unique np.snd
  have g : a.b.h (a.b.late.χ z₀) = 0 := e.symm ▸ ch.2
  have edge := (sh.late.horizon_cut cut).mp g
  have lt := cut.1.2.1
  have unit : Ev (rad (N z) = 1) := hz.left.mono fun k => rad_N k.1.2.1
  let w : Hy (V 4) := lipPoint a (N z)
  have nw : Near (𝓝 z₀) w := by
    have n := nz.map_nhds (cd_N (k := 0) lt).continuousAt
    have t := n.map_nhds (sh.cut.edge_cd (rad_N lt)).continuousAt
    have eq : ap a.b.v (a.b.edge (N z₀)) (N z₀) = z₀ := by
      rw [← cut.1.1, ← edge, ap_WN]
    exact eq ▸ ((Near.const a.b.v).prodMk (t.prodMk n)).map_nhds continuous_ap.continuousAt
  have sub : Ev (z - w = (F b).lag z • -inward z) := by
    filter_upwards [hz.left, hy.1.1] with _ k j
    rw [h.lag_bottom j.1 k.1.1 k.1.2.1]
    have e : z = ap a.b.v (W z) (N z) := by rw [← k.1.1, ap_WN]
    exact (congrArg (· - w) e).trans (radial_sub ..)
  let q := -(a.b.h ∘ a.b.late.χ)
  have cq : ContDiffAt ℝ 1 q z₀ :=
    ((((sh.late.label_h (sh.late.cut.mapsTo cut).1).2.2 g).comp z₀ cc).neg.of_le (by decide))
  have pos : 0 < fderiv ℝ q z₀ (-inward z₀) := by
    rw [map_neg, fderiv_neg, neg_apply, neg_neg]
    exact sh.late.inc_edge cut g
  have qval : Ev (q z = (loft a).q y ∧ q w = 0) :=
    (hz.right.and unit).mono fun k =>
      ⟨congrArg (loft a).q k.1, neg_eq_zero.mpr (h.web.top_bij.mapsTo k.2).1.2⟩
  obtain ⟨scale, sign, bound⟩ :=
    radial nz nw (nz.map_nhds (cd_inward (k := 0) lt).continuousAt).neg sub cq pos qval
  obtain ⟨_, _, r⟩ := h.ready i
  have c : z₀ ∈ (F p.1).ch :=
    ⟨r.cut_sub cut.1, (h.lag_bottom i cut.1.1 lt).trans (sub_eq_zero.mpr edge.symm)⟩
  have ib : Ev (b ∈ I) := hy.1.1.left
  refine ⟨z, N z, ⟨⟨?_, (p.1, z₀), new_axis.mpr ⟨i, c⟩, np.fst.prodMk nz⟩,
    (ev_iff.mp sign).mp hy.2⟩, ?_, scale, ?_, ?_⟩
  · exact (ib.and hz.left).mono fun k =>
      let ⟨_, _, r⟩ := h.ready k.1; ⟨k.1, r.cut_sub k.2.1⟩
  · filter_upwards [hz, unit] with _ k n
    refine ⟨k.1.1.1, n, fun x j => ?_⟩
    obtain ⟨_, _, r⟩ := h.ready j
    rw [← k.2]
    exact r.cut_hi k.1
  · have ax : (p.1, a.b.late.χ z₀) ∈ axis I (fun _ => loft a) := by rw [e]; exact m
    have cd : ContDiffAt ℝ 1 ((loft a).label ∘ a.b.late.χ) z₀ :=
      ((h.old_regular.regular ax).label.of_le (by decide)).comp z₀
        (f := fun z => (p.1, a.b.late.χ z))
        (contDiffAt_const.prodMk (cc.of_le (by decide)))
    exact error nz nw bound cd (hz.right.mono fun e => ⟨congrArg (loft a).label e, rfl⟩)
  · refine error (np.fst.prodMk nz) (np.fst.prodMk nw) ?_
      ((h.series.label_cd i c).of_le (by decide))
      ((ib.and unit).mono fun k => ⟨rfl, h.point_label k.1 k.2⟩)
    exact Bound.trans (.of_ev_eq (.of_forall (by simp [Prod.dist_eq]))) bound

end

end Trunk

/-! ## Deck seam -/

open Kerr

/-- Point on seam, given F angle and radial depth in F chart. -/
def exitY (f : Ferry) (n : V 3) (d : ℝ) := polar 0 (f.f n - d) n
def exitP (f : Ferry) (n : V 3) (d : ℝ) := f.toP (exitY f n d)

variable {I : Set ℝ} {a : Hearth} {L : Beacon} {F : ℝ → Ferry}

structure Landing {f : Ferry} (u : Setup a L f) (n : V 3) (d : ℝ) : Prop where
  unit : rad n = 1
  pos : 0 < d
  angle : ang (exitY f n d) = n
  depth : x (exitY f n d) = f.f n - d
  deck : x (exitY f n d) ∈ Ioo 0 wallX
  lag : 0 < f.lag (exitP f n d)
  top : f.toF (exitP f n d) 0 = 0
  eq : u.foot.pp (exitP f n d) = u.foot.ff (exitY f n d)

/-- Joint parametrization in an open set near a seam point at
parameter c. Uses stationary chart changes, and smooth extension
of the ray chart off the sphere. -/
def proxyY (F : ℝ → Ferry) (c : ℝ) (p : ℝ × V 3 × ℝ) :=
  (F c).toF ((F p.1).ray p.2.1 1) + p.2.2 • -tx 0 (-p.2.1)

def proxy (F : ℝ → Ferry) (c : ℝ) := (F c).toP ∘ proxyY F c

namespace Trunk
open Physical.Setup.Input (one01)

variable {u : ∀ x, Setup a L (F x)} (h : Trunk I u)
  {c : ℝ} {n : V 3} {b : Hy ℝ}
include h

lemma ray_end (i : c ∈ I) (k : rad n = 1) : (F c).ray n 1 ∈ (F c).ch :=
  (h.shape i).ray_bij.mapsTo (mk_mem_prod k one01)

private lemma proxyY_eq (i : c ∈ I) {r} (j : r ∈ I) (k : rad n = 1) (d : ℝ) :
    proxyY F c (r, n, d) = exitY (F r) n d := by
  dsimp only [proxyY]
  rw [(h.series.stationary i j).2.2.1, (h.shape j).ray_one k]
  exact (sub_eq_iff_eq_add'.mp (show exitY (F r) n d - Optics.edgePt (F r).f n =
    d • -tx 0 (-n) from (radial_sub ..).trans (by rw [sub_sub_cancel]))).symm

lemma proxy_eq (i : c ∈ I) {r} (j : r ∈ I) (k : rad n = 1) (d : ℝ) :
    proxy F c (r, n, d) = exitP (F r) n d := by
  rw [proxy, Function.comp_apply, h.proxyY_eq i j k, (h.series.stationary i j).2.1]
  rfl

lemma proxy_zero (i : c ∈ I) {r} (j : r ∈ I) (k : rad n = 1) :
    proxy F c (r, n, 0) = (F r).ray n 1 := by
  obtain ⟨_, p, f, _⟩ := h.series.stationary i j
  simpa only [proxy, Function.comp_apply, proxyY, zero_smul, add_zero, p, f] using
    (h.shape j).toP_toF ((h.shape j).ch_strip (h.ray_end j k))

private lemma proxyY_cd (i : c ∈ I) (k : rad n = 1) :
    ContDiffAt ℝ 1 (proxyY F c) (c, n, 0) := by
  have r : ContDiffAt ℝ 1 (fun z : ℝ × V 3 × ℝ => (F z.1).ray z.2.1 1) (c, n, 0) :=
    ((h.series.path_cd i k one01).of_le (by decide)).comp (c, n, (0 : ℝ))
      (f := fun z => (z.1, z.2.1, (1 : ℝ)))
      (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const))
  have s := (h.shape i).ch_strip (h.ray_end i k)
  exact ((((h.shape i).toF_cd s).of_le (by decide)).comp
    (c, n, (0 : ℝ)) (f := fun z => (F z.1).ray z.2.1 1) r).add
    (contDiffAt_snd.snd.smul (contDiffAt_const.tx contDiffAt_snd.fst.neg).neg)

private lemma proxyY_spot (i : c ∈ I) (k : rad n = 1) :
    proxyY F c (c, n, 0) ∈ (F c).topCH ∧
      x (proxyY F c (c, n, 0)) ∈ Ioo 0 wallX ∧ ang (proxyY F c (c, n, 0)) = n := by
  rw [h.proxyY_eq i i k, exitY, sub_zero]
  have v := (h.shape i).edge_val k
  have lt := v.2.trans wallX_lt_two
  simp only [Ferry.topCH, Ferry.deck, mem_ofPred_eq, x_polar _ lt k, ang_polar _ lt k]
  exact ⟨⟨⟨le_refl 0, Ioo_subset_Icc_self v⟩, rfl, trivial⟩, v, trivial⟩

omit h in private lemma inStrip {y} (m : x y ∈ Ioo 0 wallX) : y ∈ Ferry.strip :=
  ⟨m.1, m.2.trans (by norm_num [wallX])⟩

lemma proxy_cd (i : c ∈ I) (k : rad n = 1) :
    ContDiffAt ℝ 1 (proxy F c) (c, n, 0) :=
  (((h.shape i).toP_cd (inStrip (h.proxyY_spot i k).2.1)).of_le (by decide)).comp _
    (h.proxyY_cd i k)

lemma proxy_lag_cd (i : c ∈ I) (k : rad n = 1) :
    ContDiffAt ℝ 1 (fun p => (F p.1).lag (proxy F c p)) (c, n, 0) := by
  have m : proxy F c (c, n, 0) ∈ (F c).ch := by rw [h.proxy_zero i i k]; exact h.ray_end i k
  exact ((h.series.lag_cd i m).of_le (by decide)).comp (c, n, (0 : ℝ))
    (f := fun p => (p.1, proxy F c p)) (contDiffAt_fst.prodMk (h.proxy_cd i k))

lemma proxy_deriv (i : c ∈ I) (k : rad n = 1) :
    0 < fderiv ℝ (fun p => (F p.1).lag (proxy F c p)) (c, n, 0) (0, 0, 1) := by
  obtain ⟨m, x, a⟩ := h.proxyY_spot i k
  have sh := h.shape i
  have s := inStrip x
  have w := ((sh.ch_top m.1).mp m).2
  have dy : HasDerivAt (fun d => proxyY F c (c, n, d))
      (-Ferry.inward (proxyY F c (c, n, 0))) 0 := by
    rw [Ferry.inward, a]
    simpa only [one_smul, proxyY] using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (-tx 0 (-n))).const_add ((F c).toF ((F c).ray n 1))
  have dq := ((sh.lag_cd w).differentiableAt (by decide)).comp _
    ((sh.toP_cd s).differentiableAt (by decide))
  have d₁ := dq.hasFDerivAt.comp_hasDerivAt
    (f := fun d => proxyY F c (c, n, d)) 0 dy
  have d₂ := ((h.proxy_lag_cd i k).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    (f := fun d : ℝ => (c, n, d)) 0
    ((hasDerivAt_const 0 c).prodMk ((hasDerivAt_const 0 n).prodMk (hasDerivAt_id' 0)))
  rw [d₂.unique d₁, map_neg]
  exact neg_pos.mpr (sh.top_inward m)

private lemma land_single (i : c ∈ I) (k : rad n = 1)
    {d} (pos : 0 < d) (lag : 0 < (F c).lag (exitP (F c) n d))
    (v : x (exitY (F c) n d) ∈ Ioo 0 wallX) : Landing (u c) n d := by
  have sh := h.shape i
  have s := inStrip v
  have lt := (sub_lt_self _ pos).trans ((sh.edge_val k).2.trans wallX_lt_two)
  have a : ang (exitY (F c) n d) = n := ang_polar _ lt k
  have e : x (exitY (F c) n d) = _ := x_polar _ lt k
  have deck : exitY (F c) n d ∈ Ferry.deck := ⟨le_refl 0, Ioo_subset_Icc_self v⟩
  have top : exitY (F c) n d ∈ (F c).top :=
    ⟨deck, rfl, by rw [a, e]; exact (sub_lt_self _ pos).le⟩
  have early := sh.earlyF_deck.symm.subset top
  obtain ⟨_, _, r⟩ := h.ready i
  refine ⟨k, pos, a, e, v, lag, congrFun (sh.toF_toP s) 0, ?_⟩
  exact (r.foot.overlap (r.pp_src (early.1.2.resolve_left v.1.ne').2)
    (r.foot.srcF (.inr deck))).mpr
      ⟨by rw [Ferry.strip, mem_ofPred_eq, sh.toP_x s]; exact s, sh.toF_toP s⟩

lemma land {n : Hy (V 3)} {d : Hy ℝ} (i : Ev (b ∈ I)) (unit : Ev (rad n = 1))
    (small : Near (𝓝 0) d) (pos : Ev (0 < d ∨ 0 < (F b).lag (exitP (F b) n d))) :
    Ev (Landing (u b) n d) ∧
    (F b).lag (exitP (F b) n d) ≐ d ∧
    dist ((F b).label (exitP (F b) n d)) ((F b).addr n) ≲ d := by
  obtain ⟨c, j, nb⟩ := h.compact.exists_near i
  obtain ⟨m, k, nn⟩ := (isCompact_rad_eq 1).exists_near unit
  have n₀ := nb.prodMk (nn.prodMk (.const (0 : ℝ)))
  have n₁ := nb.prodMk (nn.prodMk small)
  have value := (i.and unit).mono fun t => h.proxy_eq j t.1 t.2 d
  have bot := (i.and unit).mono fun t => h.proxy_zero j t.1 t.2
  obtain ⟨scale, sign, bound⟩ := radial n₁ n₀ (.const (0, 0, (1 : ℝ)))
    (d := d) (.of_forall (by simp))
    (h.proxy_lag_cd j k) (h.proxy_deriv j k) (q := (F b).lag (exitP (F b) n d)) (by
      filter_upwards [value, bot, i, unit] with _ v z j k
      exact ⟨congrArg _ v, (congrArg (F b).lag z).trans (h.ray_end j k).2⟩)
  refine ⟨?_, scale, ?_⟩
  · have ny := (n₁.map_nhds (h.proxyY_cd j k).continuousAt).congr
      ((i.and unit).mono fun t => h.proxyY_eq j t.1 t.2 d)
    filter_upwards [i, unit, pos, sign, (ny.map_nhds continuous_x.continuousAt).mem
      (isOpen_Ioo.mem_nhds (h.proxyY_spot j k).2.1)] with _ j k p sign v
    have pd := p.elim id sign.mp
    exact h.land_single j k pd (sign.mpr pd) v
  · have m₀ : proxy F c (c, m, 0) ∈ (F c).ch := by
      rw [h.proxy_zero j j k]; exact h.ray_end j k
    refine error n₁ n₀ bound
      (((h.series.label_cd j m₀).of_le (by decide)).comp (c, m, (0 : ℝ))
        (f := fun p => (p.1, proxy F c p)) (contDiffAt_fst.prodMk (h.proxy_cd j k))) ?_
    filter_upwards [value, bot, i, unit] with _ v z j k
    exact ⟨congrArg (F b).label v, (congrArg (F b).label z).trans
      ((h.shape j).label_ray k one01)⟩

/-- Any near-axis top crossing gives a landing in seam coordinates. -/
lemma at_deck {z : Hy (V 4)} (m : Start I (channel ∘ F) b z)
    (top : Ev (z ∈ (channel (F b)).top)) :
    ∃ (n : Hy (V 3)) (d : Hy ℝ),
      Ev (z = exitP (F b) n d ∧ Landing (u b) n d) ∧
      (F b).lag z ≐ d ∧ dist ((F b).label z) ((F b).addr n) ≲ d := by
  have i : Ev (b ∈ I) := m.1.1.left
  obtain ⟨⟨c, p⟩, a, np⟩ := m.1.2
  obtain ⟨j, ch⟩ := new_axis.mp a
  change c ∈ I at j
  have sh := h.shape j
  obtain ⟨⟨k, r⟩, ⟨uk, rt⟩, e⟩ := sh.ray_bij.surjOn ch
  change (F c).ray k r = p at e
  subst p
  let y : Hy (V 4) := (F b).toF z
  have s := sh.ch_strip ch
  have ny : Near (𝓝 ((F c).toF ((F c).ray k r))) y :=
    (np.snd.map_nhds (sh.toF_cd s).continuousAt).congr
      (i.mono fun j' => congrFun (h.series.stationary j j').2.2.1 z)
  obtain rfl := (sh.ray_t uk rt).mp
    (tendsto_nhds_unique_of_eventuallyEq
      (ny.map_nhds (continuous_apply 0).continuousAt) tendsto_const_nhds top)
  have e : proxyY F c (c, k, 0) = (F c).toF ((F c).ray k 1) := by simp [proxyY]
  rw [← e] at ny
  obtain ⟨_, v, angle⟩ := h.proxyY_spot j uk
  have lt := v.2.trans wallX_lt_two
  let n : Hy (V 3) := ang y
  have nx := ny.map_nhds continuous_x.continuousAt
  have unit : Ev (rad n = 1) := (nx.ev (gt_mem_nhds lt)).mono fun l => rad_ang l
  have nn : Near (𝓝 k) n := by
    have t := ny.map_nhds (contDiffAt_ang (k := 1) lt).continuousAt
    rwa [angle] at t
  let d : Hy ℝ := (F b).f n - x y
  have small : Near (𝓝 0) d := by
    have u := ((np.fst.prodMk (nn.prodMk (.const (0 : ℝ)))).map_nhds
      (h.proxyY_cd j uk).continuousAt).map_nhds continuous_x.continuousAt
    have u : Near (𝓝 (x (proxyY F c (c, k, 0)))) ((F b).f n) := by
      refine u.congr ?_
      filter_upwards [i, unit] with _ i k
      rw [h.proxyY_eq j i k, exitY, sub_zero, x_polar _
        (((h.shape i).edge_val k).2.trans wallX_lt_two) k]
    have t := u.sub nx
    rwa [sub_self] at t
  have id : Ev (z = exitP (F b) n d) := by
    filter_upwards [i, top, np.snd.mem (strip_near s)] with _ i t s
    have t : y 0 = 0 := t
    have polar : Kerr.polar 0 (x y) n = y := by
      rw [← t]
      exact Old.ap_WN y
    rw [exitP, exitY, show (F b).f n - d = x y from sub_sub_cancel .., polar]
    exact ((h.shape i).toP_toF s).symm
  obtain ⟨l, scale, err⟩ := h.land i unit small (by
    filter_upwards [id, m.2] with _ e pos; right; rw [← e]; exact pos)
  exact ⟨n, d, id.and l,
    .trans (.of_ev_eq (id.mono fun e => by rw [e])) scale,
    .trans (.of_ev_eq (id.mono fun e => by rw [e])) err⟩

end Trunk

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit
