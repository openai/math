module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorGGeoTorCross
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Normal jet of target transport

On the foot we have just round rotations and longitude rotations.
The normal variations obey a linear system determined by the
normal curvature entries `rr`, `rp`, `pp`; we estimate the entries
at launch by comparison with the initial quadratic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped FastAdd

section
open scoped KArith
variable [Zoom]

open TS Tor

namespace TS

/-- Radial and momentum partial derivatives. -/
abbrev dr := part radial
abbrev dpRad := part vertical

/-- Normal Hessian entries. -/
abbrev rr (Q : TS K → K) := dr (dr Q)
abbrev rp (Q : TS K → K) := dpRad (dr Q)
abbrev pp (Q : TS K → K) := dpRad (dpRad Q)

end TS

namespace Testament

abbrev H (b : Testament K) := b.target b.Q

/-- Global target regularity data. -/
structure Tempo (b : Testament K) : Prop where
  freq (x) : HolAt b.freq x
  loft (z) : HolAt b.loft z

variable [ArcTheory] [ElemTheory]

namespace Tempo
variable {b : Testament K} (h : Tempo b) {z : TS K} (k : z.Crown)
include h k

omit [ElemTheory] in
theorem q : HolAt b.Q z :=
  holAt_clean (holAt_rehom k.unit.low.ne_zero (h.loft _))
    (holAt_rehom (show z.foot.2.2 0 ≠ 0 from k.unit.low.ne_zero) (h.loft _))

theorem target : HolAt b.H z := Booth.holAt_target k (h.freq _) (h.q k)

theorem dr_eq : dr b.H z = dr b.Q z := by
  unfold dr part H
  rw [Booth.target_space k (h.freq _) (h.q k) _ rfl, (level_I.noTilt z).radial,
    show radial.2.2 0 = 0 by rfl, mul_zero,mul_zero,add_zero,zero_add]

theorem dp_eq : dpRad b.H z = dpRad b.Q z := by
  unfold dpRad part H
  rw [Booth.target_space k (h.freq _) (h.q k) _ rfl, (level_I.noTilt z).vertical,
    show vertical.2.2 0 = 0 by rfl, mul_zero,mul_zero,add_zero,zero_add]

variable {B : TS K → K}

theorem advect_split (g : HolAt B z) :
    advect b.H B z = difZ B z (b.orbit z) + difZ B z (ham b.Q z) := by
  have e : (ham B z).2.2 0 = -difZ B z Z := by
    change -difZ B z (ex 0) = _
    rw [show Z = ex 0 by exact same rfl rfl rfl rfl rfl rfl rfl]
  rw [advect, g.difZ_dir_add, ham_skew g (h.target k), H,
    Booth.target_space k (h.freq _) (h.q k) _ rfl, e, ham_skew k.holAt_I g,
    ham_skew (h.q k) g, Booth.orbit,U]
  simp only [g.difZ_dir_add,g.difZ_dir_smul,smul_eq_mul]
  karith

variable (e : z.foot = z)
include e

omit [ElemTheory] in
theorem flat (v) : difZ b.Q z v = 0 :=
  difZ_clean (holAt_rehom k.unit.low.ne_zero (h.loft _)) e v

theorem none : NoTilt b.H z :=
  ⟨(h.dr_eq k).trans (h.flat k e _), (h.dp_eq k).trans (h.flat k e _)⟩

theorem orbit : tick + ham b.H z = b.orbit z :=
  Booth.foot_orbit k (h.freq _) (h.q k) (h.flat k e)

theorem advect_base (B : TS K → K) :
    advect b.H B z = difZ B z (b.orbit z) := by rw [advect, h.orbit k e]

theorem dr_advect (g : HolAt B z) :
    dr (advect b.H B) z = difZ (dr B) z (b.orbit z) +
      (dr B z * rp b.Q z - dpRad B z * rr b.Q z) := by
  have l : ∀ v, difZ (part radial b.H) z v = difZ (dr b.Q) z v :=
    difZ_congr ((cozy_daylight.around k).mono (fun _ => h.dr_eq))
  rw [dr,part,difZ_advect_foot (h.target k) g e radial
    ((cozy_daylight.around k).mono (fun _ m n => (h.none m n).radial)),
    h.advect_base k e,l,l]
  rfl

theorem dp_advect (g : HolAt B z) :
    dpRad (advect b.H B) z = difZ (dpRad B) z (b.orbit z) +
      (dr B z * pp b.Q z - dpRad B z * rp b.Q z) := by
  have l : ∀ v, difZ (part vertical b.H) z v = difZ (dpRad b.Q) z v :=
    difZ_congr ((cozy_daylight.around k).mono (fun _ => h.dp_eq))
  rw [dpRad,part,difZ_advect_foot (h.target k) g e vertical
    ((cozy_daylight.around k).mono (fun _ m n => (h.none m n).vertical)),
    h.advect_base k e,l,l]
  rw [show difZ (dpRad b.Q) z radial = rp b.Q z from (h.q k).difZ_comm ..]
  rfl

end Tempo
end Testament

namespace TS

def bracket (Q B : TS K → K) (z : TS K) := difZ B z (ham Q z)

end TS

namespace Testament.Tempo

variable [ArcTheory] {b : Testament K} (h : b.Tempo) {z : TS K} (k : z.Crown)
  (e : z.foot = z) {B : TS K → K} (g : HolAt B z)
include h k e

theorem ham_q : ham b.Q z = 0 :=
  Prod.ext rfl (Prod.ext (funext fun _ => h.flat k e _) (funext fun i =>
    show -difZ b.Q z (ex i) = 0 by rw [h.flat k e, neg_zero]))

theorem bracket_foot : bracket b.Q B z = 0 := by rw [bracket,h.ham_q k e,difZ_dir_zero]

include g
theorem dif_bracket (p : NoTilt B z) (v) : difZ (bracket b.Q B) z v = 0 := by
  have i := h.q k
  unfold bracket
  rw [(throughZ HasDifZ.id (hasDifZ_ham i v) g).difZ, h.ham_q k e, difZ_dir_zero, zero_add]
  have j : HolAt (part v b.Q) z := i.holAt_difZ_const v
  rw [ham_skew g j]
  have t : Tangent (ham B z) :=
    ⟨p.vertical, (congrArg Neg.neg p.radial).trans (neg_zero)⟩
  unfold part
  rw [t.dif_eq_zero e ((cozy_daylight.around k).mono (fun _ m n => h.flat m n v)), neg_zero]

end Testament.Tempo

/-! ## Initial quadratic -/

namespace Tor

variable [ArcTheory] [ElemTheory] {z : TS K} (k : z.Crown)
include k

theorem dr_initial : dr initialQ z = -nu * (z.2.1 1 - 3) * (z.I/3) := by
  rw [dr,part,difZ_initialQ k,(level_I.noTilt z).radial,
    show radial.2.2 1 = 0 by rfl,show radial.2.1 1 = 1 by rfl]
  karith

theorem dp_initial : dpRad initialQ z = nu * z.alt := by
  rw [dpRad,part,difZ_initialQ k,(level_I.noTilt z).vertical,
    show vertical.2.1 1 = 0 by rfl,show vertical.2.2 1 = 1 by rfl]
  karith

theorem rr_initial : rr initialQ z = -nu * (z.I/3) := by
  apply difZ_of_linear
  filter_upwards [(limZ_line z radial).tendsto.eventually (cozy_daylight.around k)] with t m
  rw [dr_initial m,dr_initial k,radial_eq,smul_hop,r_hop,level_I.hop,smul_eq_mul]
  karith

theorem rp_initial : rp initialQ z = 0 := by
  apply difZ_of_linear
  filter_upwards [(limZ_line z vertical).tendsto.eventually (cozy_daylight.around k)] with t m
  rw [dr_initial m,dr_initial k,vertical_eq,smul_hop,r_hop,level_I.hop,mul_zero,
    add_zero,smul_zero,add_zero]

theorem pp_initial : pp initialQ z = nu * (3/z.I) := by
  apply difZ_of_linear
  filter_upwards [(limZ_line z vertical).tendsto.eventually (cozy_daylight.around k)] with t m
  rw [dp_initial m,dp_initial k,alt,alt,vertical_eq,smul_hop,p_hop,level_I.hop,smul_eq_mul]
  simp only [div_eq_mul_inv]
  karith

end Tor

/-! ## Packages -/

theorem Stage.Good.tempo {s : Stage} (h : s.Good) : s.seed.pact.Tempo :=
  ⟨fun _ => ⟨_,h.ready.freq.hol _⟩,fun _ => ⟨_,h.ready.loft.hol _⟩⟩

end

namespace Tor

open TS
variable [Request] [Design] [Block] [Aria] {a : Note} {g : KV 4 → KMat 4 4} {e l : K}
  {b : Testament K} {π : TS K → TS K}

theorem Form.tempo (h : Form g e l b π) : b.Tempo :=
  ⟨fun _ => ⟨_,h.cargo.freq.hol _⟩,fun _ => ⟨_,h.cargo.loft.hol _⟩⟩

namespace View

variable [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory]
  (v : View a g e l b π) {z : TS K} (hz : a.desk.Deep z)
include v

private theorem second {u w : TS K} (m : Price 0 u) (n : Price 0 w) :
    Fringe a.desk.deep (s 299) (fun z =>
      difZ (part w b.Q) z u - difZ (part w initialQ) z u) := by
  have c := a.desk.cozy (m := false) (j := .short)
  have h : Fringe a.desk.deep (dust-Aurora.width) (fun z =>
      part w b.Q z - part w initialQ z) :=
    (v.q_error.diff c n).congr (fun _ hx =>
      (v.q.holAt c hx).difZ_sub (a.desk.initialQ.holAt c hx) w)
  refine ((h.diff c m).mono (show _ ≤ dust-Aurora.width-Aurora.width by price [])).congr
    fun _ hx => ?_
  exact ((v.q.holAt c hx).holAt_difZ_const w).difZ_sub
    ((a.desk.initialQ.holAt c hx).holAt_difZ_const w) u

include hz

theorem rr_est : Price (s 299) (rr b.Q z - -nu * (z.I/3)) := by
  rw [← rr_initial hz.crown]
  exact (v.second (price_ex 1) (price_ex 1)).price hz

theorem rp_est : Price (s 299) (rp b.Q z) := by
  rw [← sub_zero (rp b.Q z), ← rp_initial hz.crown]
  exact (v.second (price_ep 1) (price_ex 1)).price hz

theorem pp_est : Price (s 299) (pp b.Q z - nu * (3/z.I)) := by
  rw [← pp_initial hz.crown]
  exact (v.second (price_ep 1) (price_ep 1)).price hz

omit hz

theorem rate : Fringe a.desk.deep (s 295) (fun z => b.roundRate (z.1,z.c) - nu) :=
  ((v.f.mono (by price [])).add (a.desk.c.fringe.mul0K v.spin)).congr (fun _ _ =>
    (add_sub_right_comm ..).symm)

end View
end Tor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
