module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.FlatCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Fiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# The equation for the explicit fields

Implement `Radial.Frame` in the ring of germs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Screen AxK
open Screen.SS hiding D
open scoped Matrix

open Model Cal Filter

variable [Zoom]

/-- Spatial tracefree quadratic data. -/
structure STF (S : T4) : Prop where
  symm : S.IsSymm
  spatial : S *ᵥ dt = 0
  trace : (∑ i, S i i) = 0

namespace Equation
open scoped TensorLinear

open KerrK (square)

lemma dt_zero : dt 0 = 1 := rfl
lemma dt_succ (i : Fin 3) : dt i.succ = 0 := by fin_cases i <;> rfl

lemma dt_dot (x : X4) : dt ⬝ᵥ x = x 0 := by
  rw [dotProduct, Fin.sum_univ_succ, dt_zero, one_mul]
  simp only [dt_succ, zero_mul, Finset.sum_const_zero, add_zero]

lemma keta_dt : keta 4 = 1 - (2:K) • square dt := by
  ext i j
  simp only [keta_four, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, KerrK.square, Matrix.vecMulVec_apply, Matrix.one_apply]
  cases i using Fin.cases
  · cases j using Fin.cases <;> simp [dt_zero, dt_succ, sgn_zero, Ne.symm (Fin.succ_ne_zero _)]
    norm_num
  · simp [dt_succ, sgn_succ]

def z (x : X4) : K := (srad x)⁻¹
def lapse (x : X4) : K := f (z x)
def linv (x : X4) : K := (lapse x)⁻¹
def source (x : X4) : K := logPart (z x) - 16/15

variable {x : X4}

lemma dr_zero : dr x 0 = 0 := rfl
lemma dr_succ (i : Fin 3) : dr x i.succ = z x * x i.succ := rfl

lemma dr_sq (hx : 0 < srad x) : dr x ⬝ᵥ dr x = 1 := by
  rw [dr, ktx_dotProduct, smul_dotProduct, dotProduct_smul,
    show ksp x ⬝ᵥ ksp x = srad x ^ 2 from (K.sq_sqrt (K.sqrt_pos.mp hx).le).symm]
  simp only [smul_eq_mul]
  field_simp
  ring

lemma rpos (hx : 2 < srad x) : 0 < srad x := lt_trans (by positivity) hx

lemma lapse_pos (hx : 2 < srad x) : 0 < lapse x := by
  rw [lapse, f, z, sub_pos, ← div_eq_mul_inv]
  exact (div_lt_one (rpos hx)).mpr hx

section
variable [AxK.Theory] [ZoomTheory] (hx : 2 < srad x)
include hx

omit [ZoomTheory] in
lemma nice_r : nice srad x := by
  obtain ⟨_, h⟩ := exists_low (rpos hx).ne'
  exact ⟨_, hol_srad h⟩

lemma collar : ∀ᶠ y in hood x, 2 < srad y :=
  (((nice_r hx).sub (nice_const 2)).eventually_pos (sub_pos.mpr hx)).mono fun _ => sub_pos.mp

lemma nice_z : nice z x := (nice_r hx).inv (rpos hx).ne'

lemma D_z (i : I4) : D i z x = -(z x ^ 2) * dr x i := by
  unfold z
  rw [D_inv (nice_r hx) (rpos hx).ne', D_srad (rpos hx)]
  ring

lemma nice_dr : niceV dr x := by
  intro j
  cases j using Fin.cases
  · exact nice_const 0
  · exact (nice_z hx).mul (nice_proj _)

lemma D_dr (i j : I4) :
    D i (fun y => dr y j) x = z x * tan (dr x) i j := by
  simp only [tan, Matrix.sub_apply, square, Matrix.vecMulVec_apply, Matrix.one_apply]
  cases j using Fin.cases
  · cases i using Fin.cases <;> simp [dr_zero, dt_zero, dt_succ, D_const]
  · simp only [dr_succ, dt_succ]
    rw [D_mul (nice_z hx) (nice_proj _), D_z hx, D_proj]
    ring

lemma nice_lapse : nice lapse x :=
  (nice_const 1).sub ((nice_const 2).mul (nice_z hx))

lemma nice_linv : nice linv x := (nice_lapse hx).inv (lapse_pos hx).ne'

lemma D_lapse (i : I4) : D i lapse x = 2*z x ^ 2 * dr x i := by
  unfold lapse f
  rw [D_sub (nice_const _) ((nice_const _).mul (nice_z hx)),
    D_const, D_const_mul _ (nice_z hx), D_z hx]
  ring

variable [ElemTheory] [ArcTheory]

omit [AxK.Theory] [ZoomTheory] [ElemTheory] [ArcTheory] in
lemma log_ne : 3 * lapse x ≠ 0 := mul_ne_zero (by norm_num) (lapse_pos hx).ne'

lemma nice_log : nice (fun y => K.log (3 * lapse y)) x := by
  obtain ⟨_, hp⟩ := exists_low (log_ne hx)
  exact HolAt.comp ⟨_, hol_log hp⟩ (nice_zoom.mp ((nice_const _).mul (nice_lapse hx)))

lemma nice_source : nice source x := (nice_log hx).sub (nice_const _)

lemma D_source (i : I4) : D i source x = (2*(z x ^ 2 * linv x)) * dr x i := by
  have h : D i (fun y => K.log (3 * lapse y)) x =
      D i (fun y => 3 * lapse y) x / (3 * lapse x) :=
    (((nice_zoom.mp ((nice_const _).mul (nice_lapse hx))).hasDifZ _).log (log_ne hx)).difZ
  change D i (fun y => K.log (3 * lapse y) - 16/15) x = _
  rw [D_sub (nice_log hx) (nice_const _), D_const, sub_zero,
    h, D_const_mul _ (nice_lapse hx), D_lapse hx, linv]
  ring
end

/-! ## The germ frame -/

open EE.Spot EE.Spot.Fiber

section
variable [ZoomTheory]

local notation "R" => Fiber x K

def t : I4 → R := fun i => C x (dt i)
def n : I4 → R := germV x dr
def P : Matrix I4 I4 R := 1 - Matrix.vecMulVec t t - Matrix.vecMulVec n n

lemma rt : RepV (t (x := x)) (fun _ => dt) := fun _ => rep_C _ _

variable [AxK.Theory] (hx : 2 < srad x)
include hx

lemma rn : RepV (n (x := x)) dr := repV (nice_dr hx)
lemma rP : RepM (P (x := x)) (fun y => tan (dr y)) :=
  fun i j => ((RepM.one i j).sub ((rt i).mul (rt j))).sub ((rn hx i).mul (rn hx j))

lemma rz : Rep (germ x z) z := rep (nice_z hx)
lemma rf : Rep (germ x lapse) lapse := rep (nice_lapse hx)
lemma ry : Rep (germ x linv) linv := rep (nice_linv hx)

def W : Radial.Frame R where
  D := coord x
  t := t
  n := n
  P := P
  z := germ x z
  f := germ x lapse
  y := germ x linv
  tt := ((rt.dot rt).iff Rep.one).mpr (.of_forall fun _ => dt_dot _)
  nn := (((rn hx).dot (rn hx)).iff Rep.one).mpr
    ((collar hx).mono fun _ h => dr_sq (rpos h))
  tn := ((rt.dot (rn hx)).iff Rep.zero).mpr (.of_forall fun _ => dt_dot _)
  proj := by unfold P; abel
  schwarz := ((rf hx).iff (Rep.one.sub (Rep.two.mul (rz hx)))).mpr (.of_forall fun _ => rfl)
  fy := (((rf hx).mul (ry hx)).iff Rep.one).mpr
    ((collar hx).mono fun _ h => mul_inv_cancel₀ (lapse_pos h).ne')
  Dt i j := isConst_C _ _ i
  Dn i j := (((rn hx j).deriv i).iff ((rz hx).mul (rP hx i j))).mpr
    ((collar hx).mono fun _ h => D_dr h i j)
  Dz i := (((rz hx).deriv i).iff (((rz hx).pow 2).neg.mul (rn hx i))).mpr
    ((collar hx).mono fun _ h => D_z h i)

omit [AxK.Theory] [ZoomTheory] in
lemma schwarz_eq :
    schwarz 1 x = radial (dr x) (-lapse x) (linv x) 1 := by
  rw [schwarz, schwarzFar, keta_dt, mul_one]
  change _ + (2*z x / lapse x) • square (dr x) = _
  have h : 2*z x / lapse x = linv x - 1 := by
    rw [div_eq_iff (lapse_pos hx).ne', sub_mul, linv, inv_mul_cancel₀ (lapse_pos hx).ne', lapse, f]
    ring
  rw [h, lapse, f, z, radial, tan]
  module

lemma g_rep : RepM (W hx).g (schwarz 1) := by
  intro i j
  refine ((((rf hx).neg.mul (rt i)).mul (rt j)).add
    (((ry hx).mul (rn hx i)).mul (rn hx j)) |>.add (rP hx i j)).congr ?_
  filter_upwards [collar hx] with y hy
  rw [schwarz_eq hy]
  simp only [radial, square, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, one_mul, mul_assoc]

lemma frame : Frame (W hx).g (schwarz 1) :=
  ⟨g_rep hx, ((g_rep hx).det.isUnit_iff).mp (W hx).metric.isUnit_det⟩

omit hx [AxK.Theory] in
lemma matrix_rep (S : T4) : RepM (S.map (C x)) (fun _ => S) := fun _ _ => rep_C _ _

def quad {S : T4} (hS : STF S) : (W hx).STF where
  S := S.map (C x)
  symm := (hS.symm.map _).eq
  trace := by
    simp only [Matrix.map_apply, ← map_sum, hS.trace, map_zero]
  spatial := (((matrix_rep S).mulVec rt).iff RepV.zero).mpr (.of_forall fun _ => hS.spatial)
  const i j k := isConst_C _ _ i

lemma quadY {S : T4} (hS : STF S) :
    Rep (quad hx hS).quad.Y (fun x => Y S (dr x)) :=
  (rn hx).dot ((matrix_rep S).mulVec (rn hx))

def spin2 (S : T4) (N : X4) : T4 :=
  (2:K) • (tan N * S * tan N) + Y S N • tan N

lemma quadT {S : T4} (hS : STF S) :
    RepM (quad hx hS).quad.T (fun x => spin2 S (dr x)) :=
  ((((rP hx).mul (matrix_rep S)).mul (rP hx)).smul Rep.two).add
    ((rP hx).smul (quadY hx hS))

lemma rr : Rep (germ x srad) srad := rep (nice_r hx)

variable [ElemTheory] [ArcTheory]

lemma rs : Rep (germ x source) source := rep (nice_source hx)

def seed : (W hx).Seed where
  r := germ x srad
  s := germ x source
  rz := (((rr hx).mul (rz hx)).iff Rep.one).mpr
    ((collar hx).mono fun _ h => mul_inv_cancel₀ (rpos h).ne')
  Dr i := by
    rw [one_mul]
    exact
      (((rr hx).deriv i).iff (rn hx i)).mpr
        ((collar hx).mono fun _ h => D_srad (rpos h) i)
  Ds i := by
    rw [Radial.Frame.Amps.F_eq]
    exact (((rs hx).deriv i).iff ((Rep.two.mul (((rz hx).pow 2).mul (ry hx))).mul (rn hx i))).mpr
      ((collar hx).mono fun _ h => D_source h i)

end

/-! ## The fields in radial amplitudes -/

def sa (x : X4) : K := srad x ^ 2 + (8/3)*srad x + 10
def sb (x : X4) : K := srad x ^ 2 + (20/3)*srad x - 3
def sh (x : X4) : K := (2/3)*(srad x ^ 2 + 7*srad x) + 7

def eb (x : X4) : K :=
  srad x*(srad x-2)*source x + 2*srad x - 2 - (8/15)*z x*linv x - (4/5)*z x
def eh (x : X4) : K :=
  (srad x^2 - 12/5)*source x + 2*srad x + 118/75 - (8/5)*z x
def es (x : X4) : K := (2/15)*source x + 32/225

def raw (S : T4) (x : X4) : T4 := srad x ^ 2 • polar S (z x) (dr x)

lemma storm_raw (S : T4) : storm S = normalization⁻¹ • raw S := rfl

lemma rz_mul (hx : 2 < srad x) : srad x * z x = 1 := mul_inv_cancel₀ (rpos hx).ne'

lemma static_eq (hx : 2 < srad x) :
    static x = radial (dr x) (-lapse x * sa x) (linv x * sb x) (sh x) := by
  change srad x ^ 2 • kottler (z x) (dr x) = _
  simp only [linv, lapse]
  tensor_linear unfolding [kottler, radial, sa, sb, sh, linv, lapse] [rz_mul hx]

lemma eb_eq (hx : 2 < srad x) : eb x = srad x ^ 2 * H (z x) := by
  simp only [eb, H, source, linv, lapse, div_eq_mul_inv, mul_inv_rev]
  tensor_linear unfolding [lapse, f] [rz_mul hx]

lemma eh_eq (hx : 2 < srad x) :
    eh x + 3 * es x = srad x ^ 2 * J (z x) := by
  tensor_linear unfolding [eh, es, J, source] [rz_mul hx]

lemma es_eq (hx : 2 < srad x) :
    es x = srad x ^ 2 * Gcoef (z x) := by
  tensor_linear unfolding [es, source, Gcoef] [rz_mul hx]

lemma raw_eq (hx : 2 < srad x) (S : T4) :
    raw S x =
      Y S (dr x) • radial (dr x) (-lapse x * -eb x) (linv x * eb x) (eh x)
      + es x • spin2 S (dr x) := by
  rw [eb_eq hx, show eh x = _ from eq_sub_of_add_eq (eh_eq hx), es_eq hx, linv, lapse]
  tensor_linear unfolding [raw, Model.polar, radial, spin2, Z]

section
variable [ZoomTheory]

local notation "R" => Fiber x K

lemma rnumb {m : ℕ} [m.AtLeastTwo] : Rep (ofNat(m) : R) (fun _ => ofNat(m)) := by
  simpa only [map_ofNat] using rep_C x (ofNat(m) : K)

lemma rrat {m k : ℕ} [m.AtLeastTwo] [k.AtLeastTwo] :
    Rep (algebraMap ℚ R (ofNat(m) / ofNat(k))) (fun _ => ofNat(m) / ofNat(k)) := by
  simpa only [show algebraMap ℚ K (ofNat(m) / ofNat(k)) =
    ofNat(m) / ofNat(k) by rw [map_div₀, map_ofNat, map_ofNat]]
    using (Rep.alg (x := x) (E := K) (ofNat(m) / ofNat(k)))

variable [AxK.Theory] (hx : 2 < srad x)
include hx

variable [ElemTheory] [ArcTheory]

lemma rsa : Rep (seed hx).static.A sa :=
  (((rr hx).pow 2).add (rrat.mul (rr hx))).add rnumb

lemma rsb : Rep (seed hx).static.B sb :=
  (((rr hx).pow 2).add (rrat.mul (rr hx))).sub rnumb

lemma rsh : Rep (seed hx).static.H sh :=
  (rrat.mul (((rr hx).pow 2).add (rnumb.mul (rr hx)))).add rnumb

lemma reb : Rep (seed hx).electric.B eb :=
  ((((((rr hx).mul ((rr hx).sub rnumb)).mul (rs hx)).add (rnumb.mul (rr hx))).sub rnumb).sub
    ((rrat.mul (rz hx)).mul (ry hx))).sub (rrat.mul (rz hx))

lemma reh : Rep (seed hx).electric.H eh :=
  ((((((rr hx).pow 2).sub rrat).mul (rs hx)).add (rnumb.mul (rr hx))).add rrat).sub
    (rrat.mul (rz hx))

lemma res : Rep (seed hx).electric.S es :=
  (rrat.mul (rs hx)).add rrat

omit [ElemTheory] [ArcTheory] in
lemma rep_perturb (s : (W hx).Amps) (o : (W hx).Angle)
    {a b c d y : X4 → K} {T : Inn}
    (ha : Rep s.A a) (hb : Rep s.B b) (hc : Rep s.H c) (hd : Rep s.S d)
    (ho : Rep o.Y y) (ht : RepM o.T T) :
    RepM (s.perturb o) (fun x =>
      y x • radial (dr x) (-lapse x * a x) (linv x * b x) (c x) + d x • T x) := by
  intro i j
  simp only [Radial.Frame.Amps.perturb, Radial.Frame.Angle.table,
    Matrix.of_apply, zero_mul, add_zero, radial, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, square, Matrix.vecMulVec_apply]
  rw [mul_assoc _ ((W hx).t i), mul_assoc _ ((W hx).n i)]
  exact (ho.mul (((((rf hx).neg.mul ha).mul ((rt i).mul (rt j)))).add
    (((ry hx).mul hb).mul ((rn hx i).mul (rn hx j))) |>.add (hc.mul (rP hx i j)))).add
      (hd.mul (ht i j))

lemma rep_static : RepM ((seed hx).static.perturb (W hx).mono) static := by
  refine (rep_perturb hx (seed hx).static (W hx).mono (rsa hx) (rsb hx) (rsh hx)
    Rep.zero Rep.one RepM.zero).congr ?_
  filter_upwards [collar hx] with y hy
  rw [one_smul, zero_smul, add_zero, static_eq hy]

variable {S : T4}

lemma rep_raw (hS : STF S) :
    RepM ((seed hx).electric.perturb (quad hx hS).quad) (raw S) :=
  (rep_perturb hx (seed hx).electric (quad hx hS).quad (reb hx).neg (reb hx) (reh hx) (res hx)
    (quadY hx hS) (quadT hx hS)).congr ((collar hx).mono fun _ h => (raw_eq h S).symm)

/-! ## Linearized Ricci -/

theorem linRicci_static : linRicci (schwarz 1) static x = (-3:K) • schwarz 1 x :=
  ((frame hx).linRicci (rep_static hx)).eq ((g_rep hx).smul rnumb.neg) (seed hx).static_ric

theorem linRicci_raw (hS : STF S) : linRicci (schwarz 1) (raw S) x = 0 :=
  ((frame hx).linRicci (rep_raw hx hS)).eq RepM.zero ((seed hx).electric_ric _)

theorem linRicci_storm (hS : STF S) : linRicci (schwarz 1) (storm S) x = 0 :=
  ((linRicci_linear _).smul normalization⁻¹ (rep_raw hx hS).nice).trans (by
    rw [linRicci_raw hx hS, smul_zero])

omit [ElemTheory] [ArcTheory] in
lemma schwarz_metric : EE.IsMetric (schwarz 1 x) :=
  ((g_rep hx).isMetric_iff.mp (W hx).metric).isMetric

omit [ElemTheory] [ArcTheory] in
lemma einstein_eq (vac : ricci (schwarz 1) x = 0) (h : Inn) :
    linEinstein 0 (schwarz 1) h x =
      EE.rev (schwarz 1 x) (schwarz 1 x)⁻¹ (linRicci (schwarz 1) h x) := by
  rw [linEinstein, (schwarz_metric hx).linEinstein_vac (Fintype.card_fin _)]
  · rw [zero_smul, sub_zero, linRicci]
  · rw [zero_smul]; exact vac

theorem equation_static (vac : ricci (schwarz 1) x = 0) :
    linEinstein 0 (schwarz 1) static x = (3:K) • schwarz 1 x := by
  rw [einstein_eq hx vac, linRicci_static hx, EE.rev_smul,
    (schwarz_metric hx).rev_self (Fintype.card_fin _), neg_smul, smul_neg, neg_neg]

theorem equation_storm (vac : ricci (schwarz 1) x = 0) (hS : STF S) :
    linEinstein 0 (schwarz 1) (storm S) x = 0 := by
  rw [einstein_eq hx vac, linRicci_storm hx hS, EE.rev_zero]
end

/-! ## The boundary normal connection combination -/

section
variable {R : Type} [CommRing R]

/-- Contraction needed for screen second fundamental form variation. -/
def contraction (N : I4 → R) (B : I4 → Matrix I4 I4 R) : Matrix I4 I4 R :=
  Matrix.of fun i j => ∑ k, N k * (B i j k + B j i k - B k i j)

open Radial.Frame

omit [Zoom] in
lemma contraction_eq [Algebra ℚ R] {W : Radial.Frame R} (s : W.Amps) (o : W.Angle) :
    contraction W.n (W.D.nabla W.g (s.perturb o)) =
      (2 * W.y) • s.radialRow o := by
  have sym : (s.perturb o)ᵀ = s.perturb o := by
    tensor_linear over ℚ unfolding [Amps.perturb, Angle.table] [W.Ps, o.Ts]
  have gn : W.gᵀ *ᵥ W.n = W.y • W.n := by
    tensor_linear over ℚ unfolding [g] [W.Ps, W.Pn, W.nn, W.tn]
  have co := s.connection o
  rw [EE.CoordD.nabla, co.christ]
  tensor_linear over ℚ unfolding [contraction, EE.nabla]
    [sym, gn, co.dcomp, co.dtors, s.δ_n o]
end

def faceE (h : Inn) (x : X4) : T4 :=
  contraction (dr x) (nabla (schwarz 1) h x)

section
variable (h : srad x = 3)
include h

lemma two : 2 < srad x := by rw [h]; norm_num

lemma z₀ : z x = 1/3 := by rw [z, h, one_div]
lemma lapse₀ : lapse x = 1/3 := by rw [lapse, f, z₀ h]; norm_num
lemma linv₀ : linv x = 3 := by rw [linv, lapse₀ h, one_div, inv_inv]

lemma source₀ : source x = -(16/15) := by
  change K.log (3 * lapse x) - 16/15 = _
  rw [lapse₀ h, show (3:K)*(1/3)=1 by norm_num, K.log_one, zero_sub]

lemma sa₀ : sa x = 27 := by rw [sa, h]; norm_num
lemma sb₀ : sb x = 26 := by rw [sb, h]; norm_num
lemma sh₀ : sh x = 27 := by rw [sh, h]; norm_num
lemma eb₀ : eb x = 0 := by rw [eb, h, z₀ h, linv₀ h, source₀ h]; norm_num
lemma eh₀ : eh x = 0 := by rw [eh, h, z₀ h, source₀ h]; norm_num
lemma es₀ : es x = 0 := by rw [es, source₀ h]; norm_num

lemma schwarz₀ : schwarz 1 x = radial (dr x) (-(1/3)) 3 1 := by
  rw [schwarz_eq (two h), lapse₀ h, linv₀ h]

lemma static₀ : static x = radial (dr x) (-9) 78 27 := by
  rw [static_eq (two h), lapse₀ h, linv₀ h, sa₀ h, sb₀ h, sh₀ h]
  norm_num

lemma raw₀ (S : T4) : raw S x = 0 := by
  rw [raw_eq (two h), eb₀ h, eh₀ h, es₀ h]
  simp [radial]

lemma storm₀ (S : T4) : storm S x = 0 := by
  rw [storm_raw, Pi.smul_apply, raw₀ h, smul_zero]

variable [AxK.Theory] [ZoomTheory] [ElemTheory] [ArcTheory]

open Radial.Frame

local notation "w" => W (two h)
local notation "e" => seed (two h)

lemma values :
    value (e).r = 3 ∧
    value (e).s = -(16/15) ∧
    value (w).z = 1/3 ∧
    value (w).f = 1/3 ∧
    value (w).y = 3 ∧
    (∀ i, value ((w).t i) = dt i) ∧
    (∀ i, value ((w).n i) = dr x i) ∧
    (∀ i j, value ((w).P i j) = tan (dr x) i j) :=
  ⟨(rr (two h)).value_eq.trans h,
    (rs (two h)).value_eq.trans (source₀ h),
    (rz (two h)).value_eq.trans (z₀ h),
    (rf (two h)).value_eq.trans (lapse₀ h),
    (ry (two h)).value_eq.trans (linv₀ h),
    fun i => (rt i).value_eq,
    fun i => (rn (two h) i).value_eq,
    fun i j => (rP (two h) i j).value_eq⟩

local macro "eval_face " h:ident : tactic =>
  `(tactic|
    simp only [map_ofNat, map_one, map_zero, map_neg, map_add, map_sub, map_mul, map_pow,
      RingHom.map_rat_algebraMap, values $h] <;>
    simp only [map_div₀, map_ofNat, map_one])

lemma static_row :
    value (e).static.m = 14/27 ∧ value (e).static.b = 19/3 ∧ value (e).static.v = -(14/9) := by
  rw [Amps.m, (e).static_a, Amps.F_eq, (e).static_b, Amps.v, (e).static_c]
  dsimp only [Seed.static]
  eval_face h
  norm_num

lemma static_faceE :
    faceE static x = radial (dr x) (28/9) 38 (-(28/3)) := by
  have hd : RepM ((2 * (w).y) • (e).static.radialRow (w).mono) (faceE static) := by
    rw [← contraction_eq]
    have hr := (frame (two h)).nabla (rep_static (two h))
    intro i j
    exact Rep.sum (s := Finset.univ) fun k => (rn (two h) k).mul (((hr i j k).add (hr j i k)).sub (hr k i j))
  ext i j
  rw [← (hd i j).value_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Amps.radialRow, mono, Angle.table,
    Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply, mul_zero, add_zero, one_mul,
    map_add, map_mul, map_ofNat, static_row h, values h]
  tensor_linear unfolding [radial, square]

/-! ## Screen derivative of the electric response -/

lemma radial_D {a : Fiber x K} {φ : X4 → K}
    (ha : (w).IsRad a) (hr : Rep a φ) (i : I4) :
    D i φ x = dr x i * value ((w).diff a) := by
  rw [← (hr.deriv i).value_eq]
  change value ((w).D i a) = _
  rw [ha.eqn, map_mul]
  simp only [values h]

lemma electric_row :
    value ((w).diff (e).electric.B) = 16/45 ∧
    value ((w).diff (e).electric.H) = 8/45 ∧
    value ((w).diff (e).electric.S) = 4/45 := by
  rw [Amps.diff_B, Amps.diff_H, Amps.diff_S, (e).electric_b, (e).electric_c, (e).electric_d]
  eval_face h
  norm_num

structure Starts (x : X4) (φ : X4 → K) (u : K) : Prop where
  reg : nice φ x
  value : φ x = 0
  D_eq : ∀ i, D i φ x = dr x i * u

namespace Starts
variable {φ ψ : X4 → K} {u v : K}
omit h [ElemTheory] [ArcTheory] [AxK.Theory]

lemma congr (h : Starts x φ u) (hu : u = v) (hp : φ =ᶠ[hood x] ψ) : Starts x ψ v where
  reg := h.reg.congr hp
  value := (hood_self hp).symm.trans h.value
  D_eq i := by rw [← D_congr h.reg hp, h.D_eq, hu]

lemma add (h : Starts x φ u) (k : Starts x ψ v) :
    Starts x (fun y => φ y + ψ y) (u + v) where
  reg := h.reg.add k.reg
  value := by rw [h.value, k.value, add_zero]
  D_eq i := by rw [D_add h.reg k.reg, h.D_eq, k.D_eq, mul_add]

lemma mul (h : Starts x φ u) (k : nice ψ x) :
    Starts x (fun y => φ y * ψ y) (u * ψ x) where
  reg := h.reg.mul k
  value := by rw [h.value, zero_mul]
  D_eq i := by rw [D_mul h.reg k, h.D_eq, h.value]; ring

lemma left (h : Starts x φ u) (k : nice ψ x) :
    Starts x (fun y => ψ y * φ y) (ψ x * u) :=
  (h.mul k).congr (mul_comm ..) (.of_forall fun _ => mul_comm ..)

end Starts

lemma startB : Starts x eb (16/45) :=
  ⟨(reb (two h)).nice, eb₀ h, fun i => by
    rw [radial_D h (e).electric.rB (reb (two h)), (electric_row h).1]⟩

lemma startH : Starts x eh (8/45) :=
  ⟨(reh (two h)).nice, eh₀ h, fun i => by
    rw [radial_D h (e).electric.rH (reh (two h)), (electric_row h).2.1]⟩

lemma startS : Starts x es (4/45) :=
  ⟨(res (two h)).nice, es₀ h, fun i => by
    rw [radial_D h (e).electric.rS (res (two h)), (electric_row h).2.2]⟩

lemma raw_start (S : T4) (i j : I4) :
    Starts x (fun y => raw S y i j) (4/45 * slope S (dr x) i j) := by
  have hn := nice_dr (two h)
  have hp := (rP (two h)).nice
  have hs := (matrix_rep (x := x) S).nice
  have hy : nice (fun y => Y S (dr y)) x := hn.dot (hs.mulVec hn)
  have ht : niceM (fun y => spin2 S (dr y)) x :=
    (((hp.mul hs).mul hp).smul (nice_const 2)).add (hp.smul hy)
  have a := ((startB h).left (nice_lapse (two h))).mul (nice_const (dt i * dt j))
  have b := ((startB h).left (nice_linv (two h))).mul ((hn i).mul (hn j))
  have c := (startH h).mul (hp i j)
  have d := (startS h).mul (ht i j)
  refine ((((a.add b).add c).left hy).add d).congr ?_ ?_
  · rw [lapse₀ h, linv₀ h]
    tensor_linear unfolding [Model.slope, radial, square, Z, spin2]
  · filter_upwards [collar (two h)] with y hy
    rw [raw_eq hy, neg_mul_neg]
    rfl

lemma storm_start (S : T4) (i j : I4) :
    Starts x (fun y => storm S y i j) (ν * slope S (dr x) i j) :=
  ((raw_start h S i j).left (nice_const normalization⁻¹)).congr
    (by rw [ν, div_mul_eq_div_div]; ring) (.of_forall fun _ => rfl)

lemma storm_nice (S : T4) : niceM (storm S) x :=
  fun i j => (storm_start h S i j).reg

lemma storm_diff (S : T4) (v : X4) :
    difZ (storm S) x v = (dr x ⬝ᵥ v) • ν • slope S (dr x) := by
  rw [difZ_eq_sum_D (niceM_zoom.mp (storm_nice h S))]
  have hd (i j k : I4) : D i (storm S) x j k = dr x i * (ν * slope S (dr x) j k) := by
    rw [D_zoom, (storm_nice h S).difZ_D, (storm_start h S j k).D_eq]
  tensor_linear [hd]

lemma storm_faceE (S : T4) :
    faceE (storm S) x =
    let N := dr x
    let L := slope S N
    ν • (Matrix.vecMulVec N (L *ᵥ N) + Matrix.vecMulVec (L *ᵥ N) N - L) := by
  have hd (i j k : I4) : dm (storm S) x i j k = dr x i * (ν * slope S (dr x) j k) :=
    (storm_start h S j k).D_eq i
  rw [faceE, nabla, storm₀ h]
  tensor_linear unfolding [contraction, EE.nabla] [hd, dr_sq (rpos (two h))]

end

/-! ## Null contraction -/

lemma signal_Y (A n : KV 3) : Y (signalMatrix A) (ktx 0 n) = signal A n := by
  have h (u a N : X4) : Y ((2:K)⁻¹ • (Matrix.vecMulVec u a + Matrix.vecMulVec a u)) N =
      (u ⬝ᵥ N) * (a ⬝ᵥ N) := by tensor_linear unfolding [Model.Y]
  unfold signalMatrix
  rw [h]
  simp [ktx_dotProduct, signal]

lemma tan_sym (N : X4) : (tan N)ᵀ = tan N := by
  tensor_linear unfolding [tan, square]

lemma photon_aux (S : T4) (N U k : X4) (t : K) (ht : t^2 = 27)
    (a : dt ⬝ᵥ k = t) (b : N ⬝ᵥ k = 0)
    (c : k - t • dt = (3:K) • U) (e : U ⬝ᵥ k = 3) :
    k ⬝ᵥ (slope S N *ᵥ k) = 9 * (7 * Y S N + 2 * Y S U) := by
  have d : tan N *ᵥ k = (3:K) • U := by
    rw [← c]; tensor_linear unfolding [tan, square] [a, b]
  tensor_linear unfolding [Model.slope, radial, square, Z, Model.Y] [a, b, d, e, ht, tan_sym N]

lemma photon (S : T4) (n u : KV 3) (t : K)
    (hn : n ⬝ᵥ u = 0) (hu : u ⬝ᵥ u = 1) (ht : t^2 = 27) :
    let k := ktx t ((3:K) • u)
    k ⬝ᵥ (slope S (ktx 0 n) *ᵥ k) =
      9 * (7 * Y S (ktx 0 n) + 2 * Y S (ktx 0 u)) := by
  intro k
  have a : dt ⬝ᵥ k = t := dt_dot k
  have b : ktx 0 n ⬝ᵥ k = 0 := by simp [k, ktx_dotProduct, dotProduct_smul, hn]
  have c : k - t • dt = (3:K) • ktx 0 u := by
    ext i
    cases i using Fin.cases <;> simp [k, dt_zero, dt_succ]
  have e : ktx 0 u ⬝ᵥ k = 3 := by simp [k, ktx_dotProduct, dotProduct_smul, hu]
  exact photon_aux _ _ _ _ _ ht a b c e

theorem elect_null [AxK.Theory] [ZoomTheory] [ElemTheory] [ArcTheory]
    (A : KV 3) (x v : X4) (u : KV 3) (t : K)
    (hx : srad x = 3) (hn : sdir x ⬝ᵥ u = 0) (hu : u ⬝ᵥ u = 1) (ht : t^2 = 27) :
    let k := ktx t ((3:K) • u)
    k ⬝ᵥ (difZ (elect A) x v *ᵥ k) =
      (dr x ⬝ᵥ v) * 9 * ν * (7 * signal A (sdir x) + 2 * signal A u) := by
  dsimp only
  rw [elect, storm_diff hx, show dr x = ktx 0 (sdir x) from rfl, smul_smul,
    Matrix.smul_mulVec, dotProduct_smul, photon _ _ _ _ hn hu ht, signal_Y, signal_Y, smul_eq_mul]
  ring

end Equation

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide
