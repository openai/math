module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Gauge

/-!
# Glider flights: stationary reference

We compute the reference geodesic flow and its Jacobian determinant
using the glider-chart description. Identify launch socket covectors
(so we will not need second derivatives of the gauge shifts).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal throughout; use standing assumptions also for ancillary lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Geod DSL T.Glide
open ZoomCalc.Cart hiding uIcc
open scoped Matrix

-- Faster synthesizer paths

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

open Filter Set Meter

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [Zoom]
variable [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [ElemTheory]

/-! ## Column conventions -/

def step (i : Fin 3) : Coord K := (Pi.single i 1, 0)

def grid (f : Coord K → K4) (a : Coord K) : Mat4 K :=
  basis4 (fun i => difZ f a (step i)) (difZ f a (0,1))

theorem basis_up (J : Fin 3 → K4) (L) (i j) :
    basis4 J L i j.castSucc = J j i := by
  simp [basis4,pack]

theorem basis_last (J : Fin 3 → K4) (L) (i) :
    basis4 J L i (Fin.last 3) = L i := by
  simp only [basis4,pack,Matrix.of_apply,Fin.snoc_last]

theorem basis_left (A : Mat4 K) (J : Fin 3 → K4) (L) :
    A * basis4 J L = basis4 (fun i => A *ᵥ J i) (A *ᵥ L) := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [Matrix.mul_apply,basis_last];rfl
  · simp only [Matrix.mul_apply,basis_up];rfl

theorem grid_left {f : Coord K → K4} {a}
    (hf : HolAt f a) {g : K4 → K4} (hg : HolAt g (f a)) :
    grid (fun z => g (f z)) a = jac g (f a) * grid f a := by
  simp only [grid,basis_left,jac_mulVec hg,hg.difZ_comp hf]

theorem det_tail (A : Mat4 K) (h : ∀ i : Fin 3, A (Fin.last 3) i.castSucc = 0) :
    A.det = A (Fin.last 3) (Fin.last 3) *
      (A.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row _ (Fin.last 3), Fin.sum_univ_castSucc]
  simp only [h, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
    Fin.succAbove_last, Fin.val_last]
  norm_num

theorem det_basis (J : Fin 3 → K4) (L) (s : K)
    (hz : J 0 = s • axis 1) (ht : J 1 = s • axis 0)
    (hp : J 2 2 = -1) (hq : ∀ i, J i (Fin.last 3) = 0) :
    (basis4 J L).det = L (Fin.last 3) * s^2 := by
  rw [det_tail _ (by intro i; rw [basis_up,hq]), basis_last,
      Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply,basis_up,hz,ht]
  simp [axis,hp,pow_two]

theorem dual_rep {J : Fin 3 → K4} {L : K4}
    (hd : (basis4 J L).det ≠ 0) {p : K4} {k : Launch K} {t : K}
    (h : ∀ i, p ⬝ᵥ J i = k i) (hL : p ⬝ᵥ L = t) :
    ((basis4 J L)⁻¹)ᵀ *ᵥ pack k t = p := by
  have dk (i) : pack k t i.castSucc = k i :=
    by simp [pack]
  have dt : pack k t (Fin.last 3) = t := by simp only [pack,Fin.snoc_last]
  have e : (basis4 J L)ᵀ *ᵥ p = pack k t := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [dt,← hL,dotProduct_comm]
      simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,basis_last]
    · rw [dk,← h,dotProduct_comm]
      simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,basis_up]
  rw [← e,Matrix.mulVec_mulVec,← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ hd.isUnit,Matrix.transpose_one,Matrix.one_mulVec]

abbrev side (e : Bool) : K := Wing.sign e

theorem side_sq (e) : side e ^ 2 = 1 := by
  cases e <;> simp [side,Wing.sign]

theorem side_twice (e) (x) : side e * (side e * x) = x := by
  rw [← mul_assoc, ← pow_two, side_sq, one_mul]

section
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
variable {n : ℕ} {x : X} {f : X → KMat n n} {g : X → KV n}

theorem hol_mv (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (fun z => f z *ᵥ g z) x :=
  hf.bilinear hg (Matrix.mulVecBilin K K)

theorem dif_mv (hf : HolAt f x) (hg : HolAt g x) (u) :
    difZ (fun z => f z *ᵥ g z) x u =
      difZ f x u *ᵥ g x + f x *ᵥ difZ g x u :=
  hf.difZ_bilinear hg (Matrix.mulVecBilin K K) u
end

namespace Tower

variable (c : Tower)

def wind (q : K4) := jac c.b.chart q *ᵥ c.b.vel q

def force (q : K4) := -(c.b.gCart (c.b.chart q) *ᵥ c.wind q)

def ax (e : Bool) (q : K4) : Phase K := (c.b.chart q, side e • c.force q)

/-- Stationary track (extended using clipped pitch). -/
def y (e : Bool) (a : Coord K) : K4 :=
  c.b.advance (c.d.start e a.1, side e * a.2)

def keel (e : Bool) (a : Coord K) : Phase K :=
  c.ax e (c.y e a)

abbrev prow (e : Bool) (a : Coord K) := c.b.chart (c.y e a)

variable (e : Bool) {l : Launch K} {a : Coord K}

theorem y_zero (l) : c.y e (l,0) = c.d.start e l := by
  rw [y]
  dsimp only
  rw [mul_zero,c.reg.advance_zero (c.start_local e l).near]

theorem y_pitch (a) : c.y e a 2 = c.d.start e a.1 2 :=
  c.reg.advance_p (c.start_local ..).near _

theorem y_ang (a) : c.y e a 3 = c.d.pivot e + side e * a.2 :=
  c.reg.advance_s (c.start_local ..).near _

theorem y_local (a) : c.Local (c.y e a 2) := by
  rw [c.y_pitch]
  exact c.start_local ..

theorem y_hol (a) : HolAt (c.y e) a :=
  (c.reg.advance_hol (c.start_local ..).near _).comp
      (f := fun z : Coord K => (c.d.start e z.1, side e * z.2)) (x := a)
    (((c.start_hol ..).comp HolAt.id.fst).pair ((HolAt.const _).mul HolAt.id.snd))

theorem y_dif (a v) :
    difZ (c.y e) a v =
      difZ c.b.advance (c.d.start e a.1, side e * a.2)
        (difZ (c.d.start e) a.1 v.1, side e * v.2) := by
  have hi : HolAt (fun z => z) a := .id
  have f := c.start_hol e a.1
  have g := (HolAt.const (side e)).mul hi.snd
  unfold y
  rw [(c.reg.advance_hol (c.start_local ..).near _).difZ_comp
      (f := fun z : Coord K => (c.d.start e z.1, side e * z.2)) (x := a) ((f.comp hi.fst).pair g),
      (f.comp hi.fst).difZ_pair g,f.difZ_comp hi.fst,hi.difZ_fst,
      HolAt.difZ_mul (.const _) hi.snd,hi.difZ_snd,difZ_id,difZ_const,zero_mul,zero_add]

theorem y_time (a) :
    difZ (c.y e) a (0,1) = side e • c.b.vel (c.y e a) := by
  rw [c.y_dif]
  have g := (c.start_local e a.1).near
  dsimp only
  rw [difZ_dir_zero,← smul_zero (side e)]
  change difZ _ _ (side e • (0,1)) = _
  rw [(c.reg.advance_hol g _).difZ_dir_smul,(c.reg.advance_time g _).difZ]
  rfl

theorem slide_offset (v : K4) (h2 : v 2 = 0) (h3 : v 3 = 0) (t : K) (q : K4) :
    q + t • v = slide (t * v 0) (t * v 1) q := by
  ext i; fin_cases i <;> simp [slide,h2,h3]

theorem adv_slide {q : K4} (h : c.b.Near (q 2)) (t : K)
    {v : K4} (h2 : v 2 = 0) (h3 : v 3 = 0) :
    difZ c.b.advance (q,t) (v,0) = v := by
  refine Eq.trans (difZ_congr_line ?_) (difZ_id (c.b.advance (q,t)) v)
  refine Eventually.of_forall fun r => ?_
  simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,slide_offset v h2 h3]
  exact c.reg.advance_slide h t _ _

namespace Zone
variable {c} (h : c.Zone a.1)
include h

theorem y_p : c.y e a 2 = -a.1 2 :=
  (c.y_pitch ..).trans (h.start_p e)

theorem y_z : difZ (c.y e) a (step 0) = side e • axis 1 := by
  rw [c.y_dif,step]
  dsimp only
  rw [h.start_z, mul_zero, c.adv_slide (c.start_local ..).near]
  all_goals simp [axis]

theorem y_t : difZ (c.y e) a (step 1) = side e • axis 0 := by
  rw [c.y_dif,step]
  dsimp only
  rw [h.start_t, mul_zero, c.adv_slide (c.start_local ..).near]
  all_goals simp [axis]

theorem y_u : difZ (c.y e) a (step 2) 2 = -1 := by
  rw [← (c.y_hol e a).difZ_apply, funext (c.y_pitch e)]
  have hi : HolAt (fun z => z) a := .id
  have hs := c.start_hol e a.1
  rw [(hs.comp hi.fst).difZ_apply,hs.difZ_comp hi.fst,
      hi.difZ_fst,difZ_id,h.start_dif]
  rfl

omit h in
theorem y_s (v) : difZ (c.y e) a v 3 = side e * v.2 := by
  have hi : HolAt (fun z => z) a := .id
  have k := HolAt.const (x := a) (side e)
  rw [← (c.y_hol e a).difZ_apply, funext (c.y_ang e),
      HolAt.difZ_add (.const _) (k.mul hi.snd),k.difZ_mul hi.snd,
      hi.difZ_snd,difZ_id,difZ_const,difZ_const,zero_mul,zero_add,zero_add]

theorem grid_det : (grid (c.y e) a).det = side e := by
  rw [grid,det_basis _ _ _ (h.y_z e) (h.y_t e) (h.y_u e),
      side_sq, mul_one]
  · simpa using y_s (c := c) (a := a) e (0,1)
  · intro i
    simpa [step] using y_s (c := c) (a := a) e (step i)

theorem keel_det : c.M.Box 40 |(grid (c.prow e) a).det| := by
  have b := (c.y_local e a).band
  unfold prow
  rw [grid_left (c.y_hol e a) (c.reg.pilot_chart b),
      Matrix.det_mul,h.grid_det]
  rw [abs_mul, show |side e| = 1 by cases e <;> simp [side,Wing.sign], mul_one]
  exact c.jacDet b

theorem track :
    c.tab.track c.h.ann e (c.d.pivot e) a = c.y e a := by
  have h1 : c.y e a = c.b.gauss (-a.1 2)
      (c.b.ungauss (-a.1 2) (c.d.start e a.1) + (side e * a.2) • c.b.drift (-a.1 2)) := by
    rw [← h.start_p e];rfl
  dsimp only [Table.track]
  rw [← h.origin]
  change ![_, _, -a.1 2, _] = c.y e a
  ext i
  fin_cases i
  · exact (congrFun h1 0).symm
  · exact (congrFun h1 1).symm
  · exact (h.y_p e).symm
  · exact (c.y_ang ..).symm

theorem keel :
    c.tab.ref c.h c.m e a = c.keel e a := by
  have H := h.track e
  dsimp only [Kit.pivot,d] at H
  dsimp only [Table.ref]
  rw [H,← jac_mulVec (c.reg.pilot_chart (c.y_local ..).band),Matrix.mulVec_smul]
  unfold Tower.keel ax force wind
  rw [neg_smul,smul_neg]

end Zone

/-! ## Launch and covectors -/

abbrev unit (g : Background K) :=
  c.tab.unit c.h e g

abbrev chief := c.unit e c.b.gCart

def loaded (g : Background K) (l : Launch K) :=
  (c.unit e g).target (l,0)

/-- Phase launch (starting data for unit endpoint). -/
def seed (g : Background K) (l : Launch K) : Phase K :=
  (c.tab.q e l, (c.loaded e g l).root)

abbrev win := c.loaded e c.b.gCart

theorem prow_time (a) :
    difZ (c.prow e) a (0,1) = side e • c.wind (c.y e a) := by
  have hy := c.y_hol e a
  have hb := c.reg.pilot_chart (c.y_local e a).band
  unfold prow wind
  rw [hb.difZ_comp hy,c.y_time,hb.difZ_dir_smul,jac_mulVec hb]

theorem prow_label (l v) :
    difZ (c.prow e) (l,0) (v,0) = difZ (c.tab.q e) l v := by
  refine difZ_congr_line (Eventually.of_forall fun t => ?_)
  simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add,prow,y_zero]
  rfl

theorem lead (l) :
    c.tab.lead e l = side e • c.wind (c.d.start e l) := by
  rw [wind,jac_mulVec (c.reg.pilot_chart (c.start_local ..).band)]
  rfl

theorem frame (l) :
    (c.chief e).frame l = grid (c.prow e) (l,0) := by
  simp only [grid,step,c.prow_time,c.prow_label,c.y_zero,← c.lead]
  rfl

theorem Zone.frame {c : Tower} (h : c.Zone l) :
    c.M.Box 40 |((c.chief e).frame l).det| := by
  rw [c.frame]
  exact Zone.keel_det (a := (l,0)) e h

def needle (q : K4) : K4 :=
  (jac c.b.chart q)⁻¹ᵀ *ᵥ axis 3

theorem q_dif (l v) :
    difZ (c.tab.q e) l v =
      jac c.b.chart (c.d.start e l) *ᵥ difZ (c.d.start e) l v := by
  have hb := c.reg.pilot_chart (c.start_local e l).band
  rw [jac_mulVec hb]
  exact hb.difZ_comp (c.start_hol ..) _

variable {q : K4}

theorem needle_dot (hq : q ∈ c.b.band) (v) :
    c.needle q ⬝ᵥ (jac c.b.chart q *ᵥ v) = v 3 := by
  rw [needle,Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (c.reg.chart_det hq).isUnit,
      Matrix.one_mulVec,axis,single_dotProduct,one_mul]

theorem needle_wind (hq : q ∈ c.b.band) :
    c.needle q ⬝ᵥ c.wind q = 1 := by
  rw [wind,c.needle_dot hq,c.reg.vel_s hq]

theorem force_dot (hq : q ∈ c.b.band) (v) :
    c.force q ⬝ᵥ (jac c.b.chart q *ᵥ v) =
      -(c.b.len ^ 2 * lower c.b v q) := by
  have hx := c.reg.toCharted.into hq
  rw [force,neg_dotProduct, dotProduct_comm,lower,Spine.pilot_cart_pair,
      mul_inv_cancel_left₀ c.len.sq.pos.ne',Jacobian.pair_swap (c.reg.cart_symm hx)]
  rfl

theorem force_wind (hq : q ∈ c.b.band) :
    c.force q ⬝ᵥ c.wind q = 0 := by
  rw [wind,c.force_dot hq,lower,c.reg.null hq,mul_zero,neg_zero]

theorem force_inv (hq : q ∈ c.b.band) :
    (c.b.gCart (c.b.chart q))⁻¹ *ᵥ c.force q = -c.wind q := by
  rw [force, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (c.reg.cart_det (c.reg.toCharted.into hq)).ne.isUnit,Matrix.one_mulVec]

theorem j (l) :
    (c.chief e).j l =
      c.tab.axial (level c.h.ann l) • ![1,-slope c.h.ann (level c.h.ann l),0] := by
  simp [chief,unit,Table.unit,Table.guide]

namespace Zone
open scoped KArith

variable {c} (h : c.Zone l)
include h

theorem conormal :
    (c.win e l).n = side e • c.needle (c.d.start e l) := by
  have b := (c.start_local e l).band
  refine dual_rep (h.frame e).ne (fun i => ?_) ?_
  · change _ ⬝ᵥ difZ (c.tab.q e) l (Pi.single i 1) = 0
    rw [c.q_dif,smul_dotProduct,c.needle_dot b,h.start_dif]
    exact smul_zero _
  · change _ ⬝ᵥ c.tab.lead e l = _
    rw [c.lead,smul_dotProduct,dotProduct_smul,c.needle_wind b,
        smul_eq_mul,smul_eq_mul,side_twice]

theorem covector :
    (c.win e l).P = side e • c.force (c.d.start e l) := by
  have k := c.start_local e l
  refine dual_rep (h.frame e).ne (fun i => ?_) ?_
  · change _ ⬝ᵥ difZ (c.tab.q e) l (Pi.single i 1) = (c.chief e).j l i
    rw [c.q_dif,smul_dotProduct,c.force_dot k.band,c.j,
        h.axial e,smul_eq_mul,Pi.smul_apply,smul_eq_mul]
    have f (x : K) :
        side e * -(c.b.len ^ 2 * (Wing.sign e * x)) = -(c.b.len ^ 2 * x) := by
      rw [mul_neg,mul_left_comm,side_twice]
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
    · rw [h.start_z,lower_smul,f]
      exact (mul_one _).symm
    · have s : lower c.b (axis 0) (c.d.start e l) =
          -(slope c.h.ann (level c.h.ann l) * lower c.b (axis 1) (c.d.start e l)) := by
        rw [k.lowerT,h.start_p]; rfl
      rw [h.start_t,lower_smul,f,s]
      simp
      karith
    · rw [h.ker]
      simp
  · change _ ⬝ᵥ c.tab.lead e l = _
    rw [c.lead,smul_dotProduct,dotProduct_smul,c.force_wind k.band,
        smul_zero, smul_zero]

theorem quiet_back :
    (c.win e l).g⁻¹ *ᵥ (c.win e l).P = -(side e • c.wind (c.d.start e l)) := by
  rw [h.covector, Matrix.mulVec_smul]
  change side e • ((c.b.gCart (c.b.chart _))⁻¹ *ᵥ _) = _
  rw [c.force_inv (c.start_local e l).band,smul_neg]

theorem quiet_b : (c.win e l).b = 1 := by
  rw [Socket.b,Geod.bil,h.quiet_back,h.conormal,dotProduct_neg,neg_neg,
      smul_dotProduct,dotProduct_smul,c.needle_wind (c.start_local ..).band,
      smul_eq_mul,smul_eq_mul,side_twice]

theorem quiet_c : (c.win e l).c = 0 := by
  rw [Socket.c,Geod.bil,h.quiet_back,h.covector,dotProduct_neg,
      smul_dotProduct,dotProduct_smul,c.force_wind (c.start_local ..).band,
      smul_zero,smul_zero,neg_zero]

theorem quiet_delta : (c.win e l).delta = 1 := by
  rw [Socket.delta,h.quiet_b,h.quiet_c,mul_zero,sub_zero,one_pow]

theorem quiet_seed :
    c.seed e c.b.gCart l = c.keel e (l,0) := by
  rw [Tower.keel,c.y_zero,Tower.seed]
  refine Prod.ext rfl ?_
  change (c.win e l).root = _
  rw [Socket.root_def,Socket.rootWith,h.quiet_c,zero_div,zero_smul,
      add_zero,h.covector]
  rfl

end Zone

/-! ## The reference Hamilton trajectory -/

variable (hq : q ∈ c.b.band)
include hq

theorem cart_hol : HolAt c.b.gCart (c.b.chart q) :=
  c.reg.cart_reg.atZ (c.reg.toCharted.into hq)

theorem cart_symm : (c.b.gCart (c.b.chart q)).IsSymm :=
  c.reg.cart_symm (c.reg.toCharted.into hq)

theorem cart_det : (c.b.gCart (c.b.chart q)).det ≠ 0 :=
  (c.reg.cart_det (c.reg.toCharted.into hq)).ne

theorem geo :
    difZ c.b.vel q (c.b.vel q) = -connection (T.Glide.pull c.b.gCart c.b.chart) q (c.b.vel q) := by
  have p := pull_holAt (c.cart_hol hq) (c.reg.pilot_chart hq)
  have d : (T.Glide.pull c.b.gCart c.b.chart q).det ≠ 0 := by
    rw [T.Glide.pull,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    have j := c.reg.chart_det hq
    exact mul_ne_zero (mul_ne_zero j (c.cart_det hq)) j
  rw [← connection_scale p d c.len.sq.inv.pos.ne', eq_neg_iff_add_eq_zero]
  exact c.reg.geo hq

theorem wind_hol : HolAt c.wind q :=
  hol_mv (jac_holAt (c.reg.pilot_chart hq)) (c.vel_rate.atZ hq)

theorem accel : difZ c.wind q (c.b.vel q) =
    -connection c.b.gCart (c.b.chart q) (c.wind q) := by
  have h := c.reg.pilot_chart hq
  unfold wind
  rw [dif_mv (jac_holAt h) (c.vel_rate.atZ hq),
      difZ_jac h, jac_mulVec h, c.geo hq, h.difZ_dir_neg,
      connection_pull (c.cart_hol hq) h (c.cart_symm hq)
        (c.cart_det hq) (c.reg.chart_det hq), jac_mulVec h]
  abel

theorem force_hol : HolAt c.force q :=
  (hol_mv ((c.cart_hol hq).comp (c.reg.pilot_chart hq)) (c.wind_hol hq)).neg

theorem force_der :
    difZ c.force q (c.b.vel q) =
      fun i => -pair (difZ c.b.gCart (c.b.chart q) (Pi.single i 1))
        (c.wind q) (c.wind q) / 2 := by
  have h := c.reg.pilot_chart hq
  have g := c.cart_hol hq
  unfold force
  rw [(hol_mv (g.comp h) (c.wind_hol hq)).difZ_neg,
      dif_mv (g.comp h) (c.wind_hol hq), g.difZ_comp h, c.accel hq,
      ← jac_mulVec h, ← wind,
      Matrix.mulVec_neg,connection,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (c.cart_det hq).isUnit,Matrix.one_mulVec,
      ← sub_eq_add_neg,sub_sub_cancel]
  funext i
  exact (neg_div ..).symm

theorem ax_hol : HolAt (c.ax e) q :=
  (c.reg.pilot_chart hq).pair ((HolAt.const _).smul (c.force_hol hq))

theorem ax_vel : Geod.vel c.b.gCart (c.ax e q) = side e • c.wind q := by
  unfold Geod.vel ax
  dsimp only
  rw [Matrix.mulVec_smul,c.force_inv hq,smul_neg,neg_neg]

theorem ax_der :
    difZ (c.ax e) q (side e • c.b.vel q) = ham c.b.gCart (c.ax e q) := by
  rw [ham,c.ax_vel e hq]
  unfold ax
  have h := c.reg.pilot_chart hq
  have g := c.force_hol hq
  rw [h.difZ_pair ((HolAt.const _).smul g), h.difZ_dir_smul, ← jac_mulVec h,
      g.difZ_const_smul, g.difZ_dir_smul, smul_smul, ← pow_two, side_sq,
      one_smul, c.force_der hq]
  refine Prod.ext rfl ?_
  ext i
  dsimp only
  rw [Geod.bil,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,side_twice]
  rfl

omit hq

theorem keel_hol (a) : HolAt (c.keel e) a :=
  (c.ax_hol e (c.y_local ..).band).comp (c.y_hol e a)

theorem keel_der (a) :
    difZ (c.keel e) a (0,1) = ham c.b.gCart (c.keel e a) := by
  have b := (c.y_local e a).band
  unfold keel
  rw [(c.ax_hol e b).difZ_comp (c.y_hol e a),c.y_time,c.ax_der e b]

/-! ## Liftability -/

def span : Set (Coord K) := {a | Price 0 a.2}

theorem span_wide : WideZ span := by
  refine ⟨0,fun x hx y hy => ?_⟩
  change Price 0 y.2
  rw [← sub_add_cancel y.2 x.2]
  exact (mem_disc.mp hy).snd.price.add hx

theorem side_price : Price 0 (side e) := by
  cases e
  · exact .one
  · exact Price.one.neg

theorem y_reg : ShiftRate (c.fee 614) span (c.y e) := by
  have ii := ShiftRate.id (U := span) le_rfl
  have q := (c.start_shift e).comp ii.fst (mapsTo_univ ..) (c.fee_pos _)
  have v := ii.snd.const_smul (s := 0) (by rw [neg_zero];exact side_price e) le_rfl
  rw [zero_add] at q v
  have w := c.width
  refine ((c.reg.advance_rate le_rfl).comp (q.pair (v.mono (c.fee_pos _)))
    (fun a ha => ⟨(c.start_local e _).near,?_⟩) (by positivity)).mono
      (by price [c.weight,c.wle])
  rw [neg_zero,← zero_add (0:ℝ)]
  exact (side_price e).mul ha

theorem keel_reg : Adapted (c.fee 615) span (c.keel e) := by
  have C := c.reg.chart_reg.restrict c.road_band
  have w := c.width
  have v : Rate (c.w + c.w) c.road c.wind :=
    (C.jac c.road_wide).mulVec (c.vel_rate.restrict c.road_band) w w
  have g := c.reg.cart_reg.comp_shift C
    (fun _ h => c.reg.toCharted.into (c.road_band h)) w w
  have z := add_nonneg w w
  have f := (g.mulVec v z z).neg.toAdapted
  have k : Adapted _ c.road (c.ax e) :=
    (C.toAdapted.mono (by price [w])).pair ((Adapted.const _).smul f)
  exact (k.comp_shift (c.y_reg e) (fun a _ => (c.y_local ..).road)
    (by positivity)).mono (by price [c.weight,c.wle])

/-- Parameterized on [0,1]. -/
def ribbon (a : Coord K) (t : K) := c.keel e (a.1,a.2*t)

theorem ribbon_zero (a) : c.ribbon e a 0 = c.keel e (a.1,0) := by
  rw [ribbon,mul_zero]

theorem ribbon_one (a) : c.ribbon e a 1 = c.keel e a := by
  rw [ribbon,mul_one]

theorem ribbon_solves (ha : |a.2| ≤ 14) :
    SolvesZ (fun _ z => a.2 • ham c.b.gCart z) (c.ribbon e a) (Icc 0 1) := by
  let i (t) := (a.1,a.2*t)
  have L : LiftsOn i (Icc 0 1) := (LiftsOn.const _).pair ((LiftsOn.const _).mul .id)
  have M : MapsTo i (Icc 0 1) span := by
    intro t ht
    change Price 0 (a.2*t)
    rw [← zero_add (0:ℝ)]
    exact ((Price.ofNat 14).of_abs_le (by simpa using ha)).mul
      (Price.one.of_le ht.1 ht.2)
  have Y := c.keel_reg e
  have D := (Y.difZ_along (.const (0,1)) span_wide).lifts
  simp only [c.keel_der] at D
  have X := Y.lifts.comp L M
  have A := (LiftsOn.const a.2).smul (D.comp L M)
  refine ⟨X,A,fun sub => (integralZ_eq_sub (X.mono sub) (A.mono sub)
    (fun t _ => ?_)).symm⟩
  have h : HasDifZ i t 1 (a.2 • ((0,1) : Coord K)) := by
    simpa using (HasDifZ.const a.1).pair ((HasDifZ.const a.2).mul
      (HasDifZ.id (x := t) (v := 1)))
  have k := c.keel_hol e (i t)
  have r := h.comp k
  rw [k.difZ_dir_smul, c.keel_der] at r
  exact r

theorem Zone.level {c : Tower} (h : c.Zone a.1) :
    c.h.level (c.keel e a).1 = level c.h.ann a.1 := by
  change c.h.ann.x (c.b.pitch (c.b.chart (c.y e a))) = _
  rw [(c.y_local e a).pitch,h.y_p e]
  rfl

theorem keel_momentum (a) : c.R.O c.U 12 (c.keel e a).2 := by
  have k := c.y_local e a
  have w : c.R.O c.U 5 (c.wind (c.y e a)) := by
    rw [wind,jac_mulVec (c.reg.pilot_chart k.band)]
    exact c.cart_vel k.band
  exact (((c.sign e).ok.unmag).smul ((c.cartR k.tube).mv w).neg).up

/-! ## Exact agreement on the reference ray -/

variable {g : Background K}

theorem still (l) : Still c.h c.b.gCart l :=
  ⟨_,lt_add_of_pos_right _ zero_lt_one, fun _ _ => rfl⟩

theorem still_near (h : Still c.h g l) : ∀ᶠ l' in nhdsZ l, Still c.h g l' := by
  obtain ⟨r,h,p⟩ := h
  exact (Spine.pilot_abs_lt
    (contAtZ_iff_limZ.mp (c.level_hol l).contAtZ) h).mono fun _ h' => ⟨r,h',p⟩

theorem still_keel (z : c.Zone a.1) (h : Still c.h g a.1) :
    g =ᶠ[nhdsZ (c.keel e a).1] c.b.gCart := by
  obtain ⟨r,h,p⟩ := h
  have H := c.reg.pitch_reg.atZ (c.y_local e a).tube
  have K : HolAt c.h.level (c.keel e a).1 :=
    (HolAt.const _).mul (H.sub (.const _))
  rw [← z.level e] at h
  exact (Spine.pilot_abs_lt (contAtZ_iff_limZ.mp K.contAtZ) h).mono fun _ k => p _ k.le

theorem still_socket (z : c.Zone l) (h : Still c.h g l) :
    c.loaded e g l = c.win e l := by
  have x := eq_of_eventuallyEq_nhdsZ (c.still_keel (a := (l,0)) e z h)
  rw [(z.quiet_seed e).symm] at x
  change g (c.tab.q e l) = _ at x
  change Socket.mk (g (c.tab.q e l)) _ _ = _
  rw [x]
  rfl

/-! ## Preparation for paired flight estimates

The only launch quantities we need differentiated through a pairing are
the seed components. Thanks to the dual basis formulas, we don't need to
differentiate the frame.
-/

namespace Hop

variable {c} {l' v : Launch K} {ε : K} (h : c.Hop ε l l') (hv : size v ≤ 1)
include h hv

theorem conormal : c.M.Jet ε l l' v v 240
    (fun z => (c.win e z).n) (fun z => (c.win e z).n) := by
  have p := h.along e
  have j := ((p.jac_chart.comp (h.start e)).jet ((c.M.unit hv).refl h.nn)
    (c.jacOK p.r.band) h.one).mi (c.jacDet p.l.band) (c.jacDet p.r.band)
  have k := (Jet.const ((c.signM e).refl h.nn)).smul
    (j.transpose.mv (Jet.const ((c.axis_ok 3).refl h.nn)))
  exact (k.pad 240).congr
    (h.lft.near.mono fun _ z => (z.conormal e).symm)
    (h.rgt.near.mono fun _ z => (z.conormal e).symm)

theorem covector : c.M.Jet ε l l' v v 240
    (fun z => (c.win e z).P) (fun z => (c.win e z).P) := by
  have p := h.along e
  have U := (c.M.unit hv).refl h.nn
  have j := (p.jac_chart.comp (h.start e)).jet U (c.jacOK p.r.band) h.one
  have s := (p.vel.comp (h.start e)).jet U (c.velOK p.r.band) h.one
  have g := ((p.cart.comp p.chart).comp (h.start e)).jet U (c.cartOK p.r.tube) h.one
  have k := (Jet.const ((c.signM e).refl h.nn)).smul
    (g.mv (j.mv s)).neg
  exact (k.pad 240).congr
    (h.lft.near.mono fun _ z => (z.covector e).symm)
    (h.rgt.near.mono fun _ z => (z.covector e).symm)

end Hop

/-- Transversality at the unit launch. -/
structure Gleam (g : Background K) (l : Launch K) : Prop where
  b : c.M.Box 1 (c.loaded e g l).b
  delta : c.M.Box 1 (c.loaded e g l).delta

structure Fit (ε : K) (l l' : Launch K) (g g' : Background K) : Prop where
  hop : c.Hop ε l l'
  metric : c.M.Slope ε 300 (c.tab.q e l) (c.tab.q e l') g g'
  value : c.M.OK 100 (g' (c.tab.q e l'))
  dl : c.M.Box 100 |(g (c.tab.q e l)).det|
  dr : c.M.Box 100 |(g' (c.tab.q e l')).det|

namespace Fit
variable {c e} {l' v : Launch K} {ε : K} {g' : Background K}
variable (h : c.Fit e ε l l' g g')
include h

local notation "J" => c.M.Jet ε l l' v v
local notation "L" => c.loaded e g
local notation "R" => c.loaded e g'

theorem entries (hv : size v ≤ 1) :
    J 400 (fun z => (L z).b) (fun z => (R z).b) ∧
    J 400 (fun z => (L z).c) (fun z => (R z).c) ∧
    J 400 (fun z => (L z).delta) (fun z => (R z).delta) := by
  have j := ((h.metric.comp (h.hop.launch e)).jet
    ((c.M.unit hv).refl h.hop.nn) h.value h.hop.one).mi h.dl h.dr
  have n := h.hop.conormal e hv
  have p := h.hop.covector e hv
  have a := n.dot (j.mv n)
  have b := (n.dot (j.mv p)).neg
  have k := p.dot (j.mv p)
  exact ⟨b.up,k.up,(b.sq.sub (a.mul k)).up⟩

omit h in
theorem gleam (h : c.Fit e ε l l' g c.b.gCart) : c.Gleam e g l := by
  obtain ⟨b,-,d⟩ := h.entries (v := 0) ((size_eq_zero.mpr rfl).trans_le zero_le_one)
  refine ⟨c.perturb h.hop.tiny ?_ b.val.gap, c.perturb h.hop.tiny ?_ d.val.gap⟩
  · rw [h.hop.rgt.quiet_b]
    exact c.M.box_const 1
  · rw [h.hop.rgt.quiet_delta]
    exact c.M.box_const 1

variable (gl : c.Gleam e g l) (b : c.Gleam e g' l')
include gl b

theorem root (hv : size v ≤ 1) :
    J 450 (fun z => (L z).root) (fun z => (R z).root) := by
  obtain ⟨u,v,w⟩ := h.entries hv
  have i := (u.add (w.sqrt gl.delta b.delta)).inv
    (gl.b.add gl.delta.sqrt) (b.b.add b.delta.sqrt)
  simp only [Socket.root_def,Socket.rootWith,div_eq_mul_inv]
  exact ((h.hop.covector e hv).add
    ((v.mul i).smul (h.hop.conormal e hv))).up

theorem seed_slope : c.M.Slope ε 450 l l' (c.seed e g) (c.seed e g') := by
  have j := h.hop.launch e
  have k := h.root gl b (v := 0) ((size_eq_zero.mpr rfl).trans_le zero_le_one)
  refine ⟨j.hl.pair k.hl,j.hr.pair k.hr,j.gap.pair k.val.gap,fun v hv => ?_⟩
  unfold seed
  rw [j.hl.difZ_pair k.hl,j.hr.difZ_pair k.hr]
  exact (j.test v hv).pair (h.root gl b hv).der

end Fit

end Tower

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter
