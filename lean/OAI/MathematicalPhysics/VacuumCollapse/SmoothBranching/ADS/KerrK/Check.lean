module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllKerrBLAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom

/-!
# Transfer of Kerr identities

Transfer on the open domain (nonzero denominators) and, away
from its boundary, verification of holomorphy and bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.Check

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix

open ZoomCalc Ultra AxK
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix
open Ext.EE.Spot

section
open scoped ZoomCalc.ZRead
variable [Zoom]

variable {a : K} {p : KV 4} {u : Hy ℝ} {x : Hy (V 4)}

lemma rrplus (ha : Reads a u) : Reads (rplus a) (Kerr.rplus u) := by
  unfold rplus Kerr.rplus
  zread [ha]

lemma rplus_le (a : K) : rplus a ≤ 2 :=
  (rrplus (.rep a)).le (.ofNat 2) (Ev.of_forall (Kerr.rplus_le _))

lemma rplus_pos (a : K) : 0 < rplus a :=
  add_pos_of_pos_of_nonneg zero_lt_one (K.sqrt_nonneg _)

lemma rplus_zero : rplus 0 = 2 :=
  (rrplus .zero).eq (.ofNat 2) (Ev.of_forall Kerr.rplus_zero)

lemma delta_pos {r : K} (ha : |a| < 1) (hr : rplus a < r) :
    0 < delta a r := by
  have h : 0 ≤ 1 - a ^ 2 := sub_nonneg.mpr (by simpa using (pow_lt_pow_left₀ ha (abs_nonneg _) (by decide : 2 ≠ 0)).le)
  unfold rplus at hr
  have h' : K.sqrt (1 - a ^ 2) < r - 1 := (lt_sub_iff_add_lt').mpr hr
  have t := pow_lt_pow_left₀ h' (K.sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [K.sq_sqrt h] at t
  unfold delta
  linarith only [t]

lemma sigma_pos (a : K) (h : 0 < srad p) : 0 < sigma a p :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos h)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma radius (h : (a,p) ∈ outer) : 0 < srad p :=
  (rplus_pos _).trans h.2

/-! ### The formulas draw on the outer domain -/

lemma dsp : DrawsAt ksp sp p :=
  .pi fun i => DrawsAt.id.apply i.succ

lemma dsrad (hr : 0 < srad p) : DrawsAt srad Ax.srad p := by
  refine DrawsAt.sqrt (f := fun x => ksp x ⬝ᵥ ksp x) (g := fun x => sp x ⬝ᵥ sp x)
    (DrawsAt.sum fun i _ => (dsp.apply i).mul (dsp.apply i)) ?_
  exact (K.sqrt_pos.mp hr)

lemma ddr (hr : 0 < srad p) : DrawsAt dr Ax.dr p := by
  apply DrawsAt.pi
  intro i
  let H := ((dsrad hr).inv hr.ne').smul dsp
  fin_cases i
  exact DrawsAt.zero
  exact H.apply 0
  exact H.apply 1
  exact H.apply 2

lemma daxis : DrawsAt axis Ax.axis p := by
  apply DrawsAt.pi
  intro i
  have H := DrawsAt.id (a := p)
  fin_cases i
  exact DrawsAt.zero
  exact (H.apply 2).neg
  exact H.apply 1
  exact DrawsAt.zero

lemma reads_one : Reads (1 : KMat 4 4) 1 := by
  intro i j
  simp only [Matrix.one_apply]
  split <;> zread

lemma rank {f g : K × KV 4 → KV 4} {F G : Hy (ℝ × V 4 → V 4)}
    {z} (hf : DrawsAt f F z) (hg : DrawsAt g G z) :
    DrawsAt (fun x => Matrix.vecMulVec (f x) (g x))
      (fun x => Matrix.vecMulVec (F x) (G x)) z :=
  .matrix fun i j => (hf.apply i).mul (hg.apply j)

variable [AxK.Theory]

lemma dbl (h : (a,p) ∈ outer) :
    DrawsAt (Function.uncurry bl) (Function.uncurry Kerr.bl) (a,p) := by
  have hr := radius h
  have hs := (sigma_pos a hr).ne'
  have hd := (delta_pos h.1 h.2).ne'
  have ha := (DrawsAt.id (a := (a,p))).fst
  have x := (DrawsAt.id (a := (a,p))).snd
  have r := (dsrad hr).comp (f := Prod.snd (α := K)) (a := (a,p)) x
  have n := (ddr hr).comp (f := Prod.snd (α := K)) (a := (a,p)) x
  have v := daxis.comp (f := Prod.snd (α := K)) (a := (a,p)) x
  have t := DrawsAt.const (a := (a,p)) reads_dt
  have s := (r.pow 2).add ((ha.pow 2).mul (((x.apply 3).div r hr.ne').pow 2))
  have two := DrawsAt.const (a := (a,p)) (Reads.ofNat (A := K) 2)
  have d := ((r.pow 2).sub (two.mul r)).add (ha.pow 2)
  have u := (r.pow 2).inv (pow_ne_zero _ hr.ne')
  have one := DrawsAt.const (a := (a,p)) reads_one
  have b := u.smul ((one.sub (rank t t)).sub (rank n n))
  have g := t.sub (ha.smul (u.smul v))
  have A := one.sub ((ha.div s hs).smul (rank v g))
  exact (((s.div d hd).smul (rank n n)).sub ((d.div s hs).smul (rank g g))).add
    (s.smul ((A.transpose.matrix_mul b).matrix_mul A))

lemma model_bl :
    ModelsOn (Function.uncurry bl) (Function.uncurry Kerr.bl) outer :=
  modelsOn_of_drawsAt fun _ h => dbl h

lemma tame_bl : TameZ (Function.uncurry Kerr.bl) outer :=
  tameZ_of_drawsAt (f := Function.uncurry bl) fun _ h => dbl h

lemma draw_fixed (h : (a,p) ∈ outer) (ha : Reads a u) :
    DrawsAt (bl a) (Kerr.bl u) p := by
  have t := (dbl h).comp (f := fun x => (a,x)) (a := p) ((DrawsAt.const ha).pair .id)
  exact t

lemma read_bl (h : (a,p) ∈ outer) (ha : Reads a u) (hp : Reads p x) :
    Reads (bl a p) (Kerr.bl u x) :=
  (draw_fixed h ha).reads hp

lemma ev_outer (h : (a,p) ∈ outer) (ha : Reads a u) (hp : Reads p x) :
    Ev (|u| < 1 ∧ Kerr.rplus u < Ax.srad x) :=
  (ha.abs.ev_lt .one h.1).and
    ((rrplus ha).ev_lt (model_srad.reads (Set.mem_univ _) hp) h.2)

/-! ### Metric and vacuum -/

section
variable [Kerr.BLTheory]

lemma det_bl (h : (a,p) ∈ outer) :
    (bl a p).det = -((sigma a p / srad p ^ 2) ^ 2) := by
  have r := model_srad.reads (Set.mem_univ _) (.rep p)
  have d := (draw_fixed h (.rep a)).det.reads (.rep p)
  refine d.eq ?_ ((ev_outer h (.rep a) (.rep p)).mono fun t => Kerr.det_bl t.1 t.2)
  have hr := (radius h).ne'
  unfold sigma Kerr.sigma
  zread [Reads.rep a, Reads.rep p, r]
  · exact hr
  · exact pow_ne_zero _ hr

lemma det_ne (h : (a,p) ∈ outer) : (bl a p).det ≠ 0 := by
  rw [det_bl h]
  have r := radius h
  exact neg_ne_zero.mpr (pow_ne_zero _ (div_ne_zero (sigma_pos a r).ne' (pow_ne_zero _ r.ne')))

lemma ricci_bl [TransferTheory] (h : (a,p) ∈ outer) : ricci (bl a) p = 0 :=
  let r := (draw_fixed h (.rep a)).ricci_coord (det_ne h)
  (r.reads (.rep p)).eq .zero
    ((ev_outer h (.rep a) (.rep p)).mono fun t => Kerr.ricci_bl t.1 t.2)

/-! ### Symmetries -/

lemma toric_bl (h : (a,p) ∈ outer) : ToricAt (bl a) p := by
  have s := read_bl h (.rep a) (.rep p)
  constructor
  · intro t
    have hr : rplus a < srad (shiftT t p) := (srad_shiftT _ _).symm ▸ h.2
    have r := model_shiftT.reads (Set.mem_univ _) ((Reads.rep t).pair (.rep p))
    have d := read_bl (p := shiftT t p) ⟨h.1,hr⟩ (.rep a) r
    exact d.eq s (Ev.of_forall ((Kerr.toric_bl _ _).time _))
  · intro t
    have hr : rplus a < srad (rot t p) := by rw [srad_rot]; exact h.2
    have r := model_rot.reads (Set.mem_univ _) ((Reads.rep t).pair (.rep p))
    have m := model_rotM.reads (Set.mem_univ _) (.rep t)
    have d := read_bl (p := rot t p) ⟨h.1,hr⟩ (.rep a) r
    refine d.eq ?_ (Ev.of_forall ((Kerr.toric_bl _ _).axial _))
    zread [m, s]

lemma rev_bl (h : (a,p) ∈ outer) : ReversibleAt (bl a) p := by
  have hr : rplus a < srad (rev p) := by rw [srad_rev]; exact h.2
  have r := model_rev.reads (Set.mem_univ _) (.rep p)
  have d := read_bl (p := rev p) ⟨h.1,hr⟩ (.rep a) r
  refine d.eq ?_ (Ev.of_forall (Kerr.rev_bl _ _))
  zread [reads_revM, read_bl h (.rep a) (.rep p)]

end

def P : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun A := parityM * A * parityM
  map_add' A B := by rw [mul_add, add_mul]
  map_smul' t A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma even_bl : EvenAt (bl a) p := by
  have one : P 1 = 1 := (by rw [mul_one, parityM_mul_self] :
    parityM * 1 * parityM = 1)
  have mul (A B) : P (A * B) = P A * P B := by
    dsimp [P]
    simp only [mul_assoc]
    rw [← mul_assoc parityM parityM, parityM_mul_self, one_mul]
  have tr (A) : P Aᵀ = (P A)ᵀ := by simp [P, transpose_parityM, mul_assoc]
  have rank (x y) : P (Matrix.vecMulVec x y) =
      Matrix.vecMulVec (parityM *ᵥ x) (parityM *ᵥ y) := by
    have v := Matrix.vecMul_transpose parityM y
    rw [transpose_parityM] at v
    dsimp [P]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, v]
  have t : parityM *ᵥ dt = dt := by
    rw [parityM_mulVec]
    apply ext4
    · rfl
    all_goals exact neg_zero
  have v : parityM *ᵥ axis p = axis (parity p) := by
    rw [parityM_mulVec]
    apply ext4
    · rfl
    · rfl
    · rfl
    · exact neg_zero
  have g : parityM *ᵥ gamma a p = gamma a (parity p) := by
    simp only [gamma, axialForm, Matrix.mulVec_sub, Matrix.mulVec_smul, t, v, srad_parity]
  have n : parityM *ᵥ dr p = dr (parity p) := by rw [parityM_mulVec, dr_parity]
  have s : sigma a (parity p) = sigma a p := by
    rw [sigma, sigma, srad_parity, show parity p 3 = -p 3 from rfl, neg_div, neg_sq]
  change bl a (parity p) = P (bl a p)
  simp only [bl, unitAngular, adjust, square, map_add, map_sub, map_smul,
    mul, one, rank, tr, t, v, n, s, g, srad_parity]

/-! ### Polar formulas -/

section

omit [Zoom] [AxK.Theory] in
lemma vec {α β : Type} [Reps α β]
    {a b c d : α} {x y z w : Hy β}
    (ha : Reads a x) (hb : Reads b y) (hc : Reads c z) (hd : Reads d w) :
    Reads (vec4 a b c d) (vec4 x y z w) := by
  intro i
  fin_cases i
  exact ha
  exact hb
  exact hc
  exact hd

omit [AxK.Theory] in
@[local zread] lemma read_pm {a b c d e : K} {x y z w t : Hy ℝ}
    (ha : Reads a x) (hb : Reads b y) (hc : Reads c z) (hd : Reads d w) (he : Reads e t) :
    Reads (polarMatrix a b c d e) (Kerr.polarMatrix x y z w t) :=
  vec (vec ha hb .zero .zero) (vec hb hc .zero .zero)
    (vec .zero .zero hd .zero) (vec .zero .zero .zero he)

omit [AxK.Theory] in
@[local zread] lemma read_delta {b : K} {v : Hy ℝ} (ha : Reads a u) (hb : Reads b v) :
    Reads (KerrK.delta a b) (Kerr.delta u v) := by
  unfold KerrK.delta Kerr.delta
  zread [ha, hb]

omit [AxK.Theory] in
@[local zread] lemma read_ps {b c : K} {v w : Hy ℝ} (ha : Reads a u) (hb : Reads b v)
    (hc : Reads c w) :
    Reads (sigmaPolar a b c) (Kerr.sigmaPolar u v w) := by
  unfold sigmaPolar Kerr.sigmaPolar
  zread [ha, hb, hc]

structure Region (a : K) (q : KV 4) : Prop where
  small : |a| < 1
  dom : q ∈ polarDom
  lt : rplus a < q 2

variable {q : KV 4} (h : Region a q)
include h

omit [AxK.Theory] in
lemma ps_ne : sigmaPolar a (q 2) (q 3) ≠ 0 :=
  (add_pos_of_pos_of_nonneg (sq_pos_of_pos h.dom.1)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'

omit [AxK.Theory] in
lemma rp : Reads (polarBL a q) (Kerr.polarBL (rep a) (rep q)) := by
  have hs := ps_ne h
  have hd := (delta_pos h.small h.lt).ne'
  dsimp only [polarBL, Kerr.polarBL]
  zread [Reads.rep a, Reads.rep q] <;> assumption

lemma rpi : Reads (polarInvBL a q) (Kerr.polarInvBL (rep a) (rep q)) := by
  have hs := ps_ne h
  have hd := (delta_pos h.small h.lt).ne'
  have hdc := mul_ne_zero hd (pow_ne_zero 2 (cos_pos h.dom).ne')
  dsimp only [polarInvBL, Kerr.polarInvBL]
  zread [Reads.rep a, Reads.rep q] <;> assumption

omit [AxK.Theory] in
lemma evp :
    Ev (|rep a| < 1 ∧ rep q ∈ Ax.polarDom ∧ Kerr.rplus (rep a) < rep q 2) := by
  have ra := Reads.rep a
  have rq := Reads.rep q
  have h₁ := Reads.zero.ev_lt (rq.apply 2) h.dom.1
  have h₂ := (rq.apply 3).abs.ev_lt (.div .pi_const (.ofNat 2) two_ne_zero) h.dom.2
  exact (ra.abs.ev_lt .one h.small).and ((h₁.and h₂).and ((rrplus ra).ev_lt (rq.apply 2) h.lt))

variable [Kerr.BLTheory]

omit [AxK.Theory] in
lemma det_polarBL : (polarBL a q).det = -((sigmaPolar a (q 2) (q 3) * K.cos (q 3)) ^ 2) := by
  have d := (DrawsAt.const (a := a) (rp h)).det.reads (.rep a)
  refine d.eq ?_ ((evp h).mono fun t => Kerr.det_polarBL t.1 t.2.1 t.2.2)
  zread [Reads.rep a, Reads.rep q]

lemma inv_polarBL : (polarBL a q)⁻¹ = polarInvBL a q := by
  have n : (polarBL a q).det ≠ 0 := by
    rw [det_polarBL h]
    exact neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (ps_ne h) (cos_pos h.dom).ne'))
  have d := DrawsAt.const (a := a) (rp h)
  exact ((d.matrix_inv n).reads (.rep a)).eq (rpi h)
    ((evp h).mono fun t => Kerr.inv_polarBL t.1 t.2.1 t.2.2)

lemma polar_bl : (polarJac q)ᵀ * bl a (polar q) * polarJac q = polarBL a q := by
  have e : Ev ((Ax.polarJac (rep q))ᵀ * Kerr.bl (rep a) (Ax.polar (rep q)) *
      Ax.polarJac (rep q) = Kerr.polarBL (rep a) (rep q)) :=
    (evp h).mono fun t => by
      rw [← Kerr.pullback_bl t.1 t.2.1 t.2.2, Coord.pullback, Ax.jacmat_polar]
      rfl
  refine Reads.eq ?_ (rp h) e
  have j := model_polarJac.reads (Set.mem_univ _) (.rep q)
  have r := model_polar.reads (Set.mem_univ _) (.rep q)
  have ho : (a,polar q) ∈ outer :=
    ⟨h.small, show rplus a < srad (polar q) by rw [srad_polar h.dom]; exact h.lt⟩
  zread [j, read_bl ho (.rep a) r]

end

/-! ### Schwarzschild formulas -/

omit [AxK.Theory] in
@[local zread] lemma rank_read {q : KV 4} {y : Hy (V 4)} (hp : Reads p x) (hq : Reads q y) :
    Reads (Matrix.vecMulVec p q) (Matrix.vecMulVec x y) :=
  fun i j => (hp.apply i).mul (hq.apply j)

omit [AxK.Theory] in
@[local zread] lemma square_read (hp : Reads p x) : Reads (square p) (Kerr.square x) :=
  rank_read hp hp

attribute [local zread] AxK.Theory.reads_dt reads_one

omit [AxK.Theory] in
@[local zread] lemma reads_eta : Reads (keta 4) (eta 4) := by
  intro i j
  simp only [keta, eta, Matrix.diagonal_apply]
  split_ifs <;> zread

lemma rsrad : Reads (srad p) (Ax.srad (rep p)) :=
  model_srad.reads (Set.mem_univ _) (.rep p)

lemma rdr (hp : 0 < srad p) : Reads (dr p) (Ax.dr (rep p)) :=
  model_dr.reads hp (.rep p)

lemma D_dr [Kerr.BLExtraTheory] [TransferTheory] (hp : 0 < srad p) (i j : Fin 4) :
    Cal.D i (fun y => dr y j) p =
      (srad p)⁻¹ * (1 - square dt - square (dr p)) i j := by
  have d := (((ddr hp).apply j).spot_D i).reads (.rep p)
  refine d.eq ?_ ((Reads.zero.ev_lt rsrad hp).mono fun t => Kerr.D_dr t i j)
  zread [rsrad (p := p), rdr hp]
  exact hp.ne'

section
variable (hp : 2 < srad p)
include hp

omit [AxK.Theory] in
lemma outer_zero : (0,p) ∈ outer :=
  ⟨by simp, show rplus 0 < srad p by rw [rplus_zero]; exact hp⟩

lemma ev_zero : Ev (2 < Ax.srad (rep p)) :=
  (Reads.ofNat 2).ev_lt rsrad hp

variable [Kerr.BLTheory]

lemma bl_zero :
    bl 0 p = keta 4 + (2 / srad p) • square dt + (2 / (srad p - 2)) • square (dr p) := by
  refine (read_bl (outer_zero hp) .zero (.rep p)).eq ?_ ((ev_zero hp).mono Kerr.bl_zero)
  have hr := radius (outer_zero hp)
  zread [rsrad (p := p), rdr hr]
  · exact hr.ne'
  · exact sub_ne_zero.mpr hp.ne'

variable [Kerr.BLExtraTheory]

lemma inv_bl_zero :
    (bl 0 p)⁻¹ = keta 4 - (2 / srad p) • square (dr p) - (2 / (srad p - 2)) • square dt := by
  have h := outer_zero hp
  have d := ((draw_fixed h .zero).matrix_inv (det_ne h)).reads (.rep p)
  refine d.eq ?_ ((ev_zero hp).mono Kerr.inv_bl_zero)
  have hr := radius h
  zread [rsrad (p := p), rdr hr]
  · exact hr.ne'
  · exact sub_ne_zero.mpr hp.ne'

lemma christ_zero [TransferTheory] (k : Fin 4) :
    Matrix.of (christ (bl 0) p k) =
      let r := srad p
      let f := 1 - 2 / r
      let n := dr p
      (dt k / (r^2 * f)) • (Matrix.vecMulVec dt n + Matrix.vecMulVec n dt)
        + (n k / r^2) • (f • square dt - f⁻¹ • square n +
            (2:K) • (1 - square dt - square n)) := by
  have h := outer_zero hp
  have d := ((draw_fixed h .zero).spot_christ (det_ne h)).reads (.rep p)
  refine Reads.eq ?_ ?_ ((ev_zero hp).mono fun t => Kerr.christ_zero t k)
  · exact d k
  · have hr := radius h
    have hn := hr.ne'
    have hf := sub_ne_zero.mpr ((div_lt_one hr).mpr hp).ne'
    have hs := pow_ne_zero 2 hn
    have hd := mul_ne_zero hs hf
    dsimp only
    zread [rsrad (p := p), rdr hr] <;> assumption

end

/-! ### Bounds on the formulas

We track the prices of denominators at one point. The data also
specifies a disc on which this pricing persists. Away from the
horizon this gives holomorphy of width 0.
-/

structure Rates (a : K) (p : KV 4) (w d : ℝ) : Prop where
  nonpos : w ≤ 0
  small : Price 0 a
  radius : ExactPrice w (srad p)
  delta : ExactPrice d (KerrK.delta a (srad p))

namespace Rates

variable {w d : ℝ} (h : Rates a p w d)
include h

lemma spatial : Price w (ksp p) :=
  price_srad_iff.mp h.radius.price

omit [AxK.Theory] in
lemma radius_sq : ExactPrice (w+w) (srad p ^ 2) := by
  rw [sq]; exact h.radius.mul h.radius

lemma area : ExactPrice (w+w) (sigma a p) := by
  have z : Price w (p 3) := h.spatial 2
  have t := z.div h.radius.low
  constructor
  · exact h.radius_sq.price.add (((h.small.pow 2).mul (t.pow 2)).mono (by linarith [h.nonpos]))
  · apply h.radius_sq.low.of_abs_le
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans (le_abs_self _)

lemma axial : Price w (axis p) := by
  intro i
  fin_cases i
  exact Price.zero
  exact (h.spatial 1).neg
  exact h.spatial 0
  exact Price.zero

lemma mixed : Price 0 (gamma a p) :=
  price_dt.sub ((h.small.smul (h.radius_sq.low.inv.smul h.axial)).mono (by linarith [h.nonpos]))

omit h [AxK.Theory] in
lemma rank_price {v u : KV 4} {r s} (hv : Price r v) (hu : Price s u) :
    Price (r+s) (Matrix.vecMulVec v u) :=
  fun i j => (hv i).mul (hu j)

omit h [AxK.Theory] in
lemma square_price {v : KV 4} (hv : Price 0 v) : Price 0 (square v) := by
  simpa [square] using rank_price hv hv

lemma coframe : Price 0 (adjust a p) :=
  Price.one.sub (((h.small.div h.area.low).smul (rank_price h.axial h.mixed)).mono
    (by linarith [h.nonpos]))

lemma price (hd : d = w+w) : Price 0 (bl a p) := by
  have n := square_price (price_dr p)
  have u := h.radius_sq.low.inv.smul ((Price.one.sub (square_price price_dt)).sub n)
  have first := (h.area.price.div h.delta.low).smul n
  have second := (h.delta.price.div h.area.low).smul (square_price h.mixed)
  have third := h.area.price.smul ((h.coframe.transposeZ.mul u).mul h.coframe)
  subst d
  simp only [sub_self, add_zero, zero_add, add_neg_cancel] at first second third
  exact (first.sub second).add third

lemma persists {b : K} {q : KV 4} {l : ℝ} (hl : 0 ≤ l) (hd : d ≤ w+l)
    (hy : (b,q) ∈ disc l (a,p)) : Rates b q w d := by
  have db : High l (b-a) := (mem_disc.mp hy).fst
  have dr : High l (srad q - srad p) := by
    obtain ⟨m,t,j⟩ := (mem_disc.mp hy).snd
    exact ⟨m,t,price_srad_sub j⟩
  have b' := h.small.add ((db.mono hl).price)
  have r' := h.radius.add (dr.mono (h.nonpos.trans hl))
  rw [add_sub_cancel] at b' r'
  refine ⟨h.nonpos,b',r',?_⟩
  have u := ((r'.price.add h.radius.price).sub ((Price.ofNat 2).mono h.nonpos)).mul_high dr
  have v := ((b'.add h.small).mono h.nonpos).mul_high db
  have j := h.delta.add ((u.add v).mono hd)
  convert j using 1
  unfold KerrK.delta
  ring

omit h [AxK.Theory] in
lemma hol_rank {U} {f g : K × KV 4 → KV 4} (hf : Hol f U) (hg : Hol g U) :
    Hol (fun x => Matrix.vecMulVec (f x) (g x)) U :=
  fun _ r e i j => (hf.apply i).mul (hg.apply j) r e

lemma hol [ArcTheory] {l : ℝ} (hl : 0 ≤ l) (hd : d ≤ w+l) :
    Hol (Function.uncurry bl) (disc l (a,p)) := by
  have t (x : K × KV 4) (hx : x ∈ disc l (a,p)) := h.persists hl hd (b := x.1) (q := x.2) hx
  have m : Set.MapsTo Prod.snd (disc l (a,p)) (disc l p) :=
    fun _ hx => (mem_disc.mp hx).snd
  have aa : Hol Prod.fst (disc l (a,p)) := Hol.id.fst
  have pp : Hol Prod.snd (disc l (a,p)) := Hol.id.snd
  have lo := h.radius.low.mono (h.nonpos.trans hl)
  have r := (hol_srad lo).comp pp m
  have n := (hol_dr lo).comp pp m
  have v := hol_axis.comp pp (fun _ _ => Set.mem_univ _)
  have z := (pp.apply 3).div r (fun x hx => (t x hx).radius)
  have s := (r.pow 2).add ((aa.pow 2).mul (z.pow 2))
  have D := ((r.pow 2).sub ((Hol.const 2).mul r)).add (aa.pow 2)
  have u := (r.pow 2).inv (fun x hx => (t x hx).radius_sq)
  have g := (Hol.const dt).sub (aa.smul (u.smul v))
  have B := u.smul (((Hol.const 1).sub (.const (square dt))).sub (hol_rank n n))
  have A := (Hol.const 1).sub ((aa.div s (fun x hx => (t x hx).area)).smul (hol_rank v g))
  have i := (s.div D (fun x hx => (t x hx).delta)).smul (hol_rank n n)
  have j := (D.div s (fun x hx => (t x hx).area)).smul (hol_rank g g)
  exact (i.sub j).add (s.smul ((A.transposeZ.matMulZ B).matMulZ A))

end Rates

omit [AxK.Theory] in
lemma some_rates (h : (a,p) ∈ outer) : ∃ w d, Rates a p w d := by
  obtain ⟨w,r⟩ := exists_exact (radius h).ne'
  obtain ⟨d,s⟩ := exists_exact (delta_pos h.1 h.2).ne'
  refine ⟨w,d,?_,?_,r,s⟩
  · have lo : 1 ≤ srad p :=
      (le_add_of_nonneg_right (K.sqrt_nonneg _)).trans h.2.le
    exact r.price.le (ExactPrice.one.low.of_abs_le
      (by rw [abs_one]; exact lo.trans (le_abs_self _)))
  · exact Price.one.of_abs_le (by rw [abs_one]; exact h.1.le)

omit [AxK.Theory] in
lemma symm_bl (a : K) (p : KV 4) : (bl a p).IsSymm := by
  have sq (v) : (square v)ᵀ = square v := by ext; exact mul_comm _ _
  have u : (unitAngular p)ᵀ = unitAngular p := by simp [unitAngular, sq]
  simp [Matrix.IsSymm, bl, u, sq, mul_assoc]

lemma metric_bl [ArcTheory] [Kerr.BLTheory] (h : (a,p) ∈ outer) :
    IsMetricAt (bl a) p where
  eventually_isSymm := Filter.Eventually.of_forall (symm_bl a)
  det_ne := det_ne h
  nice := by
    obtain ⟨w,d,H⟩ := some_rates h
    have hd : d ≤ w + max 0 (d-w) := by linarith [le_max_right 0 (d-w)]
    have f := H.hol (le_max_left ..) hd
    have m : Set.MapsTo (fun x => (a,x)) (disc (max 0 (d-w)) p)
        (disc (max 0 (d-w)) (a,p)) := by
      intro x hx
      have z : High (max 0 (d-w)) (a-a) := by rw [sub_self]; exact High.zero
      exact z.pair (mem_disc.mp hx)
    have g := f.comp ((Hol.const a).pair Hol.id) m
    exact fun i j => ⟨_, g.entryZ i j⟩

section
variable (ha : |a| ≤ 1/2) (hp : 2.1 ≤ srad p)
include ha hp

omit [AxK.Theory] in
lemma deep : (a,p) ∈ outer :=
  ⟨ha.trans_lt (by norm_num), (rplus_le a).trans_lt ((by norm_num : (2:K) < 2.1).trans_le hp)⟩

omit [AxK.Theory] in
lemma good_rates : ∃ w, Rates a p w (w+w) := by
  obtain ⟨w,d,h⟩ := some_rates (deep ha hp)
  refine ⟨w,h.nonpos,h.small,h.radius,?_,?_⟩
  · have t := (Price.ofNat 2).mul h.radius.price
    have b := h.small.pow 2
    exact (h.radius_sq.price.sub (t.mono (by linarith [h.nonpos]))).add
      (b.mono (by linarith [h.nonpos]))
  · have j := h.radius_sq.low.div (Price.ofNat 21) (by norm_num)
    rw [sub_zero] at j
    apply j.of_abs_le
    have r := radius (deep ha hp)
    rw [abs_of_nonneg (by positivity)]
    apply le_trans _ (le_abs_self _)
    unfold KerrK.delta
    nlinarith only [sq_nonneg a, mul_nonneg (sub_nonneg.mpr hp) r.le]

lemma hol_bl [ArcTheory] :
    Hol (Function.uncurry bl) (disc 0 (a,p)) :=
  let ⟨_,h⟩ := good_rates ha hp
  h.hol le_rfl (by linarith [h.nonpos])

lemma price_bl : Price 0 (bl a p) :=
  let ⟨_,h⟩ := good_rates ha hp
  h.price rfl

lemma price_inv_bl [Kerr.BLTheory] : Price 0 (bl a p)⁻¹ := by
  obtain ⟨w,h⟩ := good_rates ha hp
  have e := h.area.div h.radius_sq
  rw [sub_self] at e
  have l : Low 0 (bl a p).det := by
    rw [det_bl (deep ha hp), sq]
    simpa using (e.mul e).neg.low
  simpa using (h.price rfl).matrix_invZ l

end

end

public theorem provider [AxK.Theory] [Kerr.BLTheory] [Kerr.BLExtraTheory]
    [TransferTheory] [ArcTheory] : KerrK.Theory where
  rplus_le := rplus_le
  rplus_pos := rplus_pos
  rplus_zero := rplus_zero
  delta_pos := delta_pos
  sigma_pos a _ h := sigma_pos a h
  toric_bl := toric_bl
  rev_bl := rev_bl
  model_bl := fun [Zoom] => model_bl
  tame_bl := fun [Zoom] => tame_bl
  metric_bl := metric_bl
  ricci_bl := ricci_bl
  det_bl := det_bl
  bl_zero h := bl_zero h
  inv_bl_zero h := inv_bl_zero h
  D_dr := D_dr
  christ_zero h k := christ_zero h k
  hol_bl ha hp := hol_bl ha hp
  price_bl := price_bl
  price_inv_bl ha hp := price_inv_bl ha hp
  even_bl _ := even_bl
  polar_bl ha hq hr := polar_bl ⟨ha,hq,hr⟩
  det_polarBL ha hq hr := det_polarBL ⟨ha,hq,hr⟩
  inv_polarBL ha hq hr := inv_polarBL ⟨ha,hq,hr⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.KerrK.Check.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.Check
