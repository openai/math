module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Tensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# The shear marking, from the first jet of an adapted metric

We abstract out the necessary jet data of the metric at the boundary,
in a form directly accessible from the AP radial equations (`FirstJet`).
First we compute connection coefficients in the ambient Cartesian
coordinates. Then we relate AP cuts and marked cuts by implicit
differentiation twice, and check the geometric characterization of the
marking (round frame and transverse second fundamental form). See
`reading_cast`: this becomes exactly a prescription for the spin-two
part of the radial angular strain.

Also the expansion test, and calibration on stationary end data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Geometry

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Set
open scoped ComplexConjugate _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open _root_.Filter
open Kerr (x polar ang)
open SmoothBranching.NP (cyl)
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Topology

/-! ## The first metric jet on past null infinity -/

section

/-- A point of past null infinity or an ambient vector written in the
same form (time, direction). -/
def rim (v : ℝ) (N : V 3) : V 4 := polar v 0 N

/-- Null generator times lapse, plus angular block. -/
def face (l : ℝ) (N : V 3) (X Y : V 4) : ℝ :=
  l * (X 0 * (N ⬝ᵥ sp Y) + Y 0 * (N ⬝ᵥ sp X)) +
    ((sp X ⬝ᵥ sp Y) - (N ⬝ᵥ sp X) * (N ⬝ᵥ sp Y)) / 4

/-- First transverse derivative on scri tangents (in polar coordinates).
`K` is shear plus expansion; the mixed term sees angular lapse variation. -/
def rate (L : Shift) (K : Mat 3 3) (s : ℝ) (A : V 3) (t : ℝ) (B : V 3) : ℝ :=
  (L.2 ⬝ᵥ A) * t + (L.2 ⬝ᵥ B) * s + 2 * bil K A B

/-- The portion of the first jet needed for reading news. -/
structure FirstJet (L : Tilt) (g : V 4 → Mat 4 4) (v : ℝ) (N : V 3) (K : Mat 3 3) : Prop where
  sky : N ∈ News.sky
  metric : Coord.IsMetricAt 1 g (rim v N)
  diffL : DifferentiableAt ℝ L v
  base : ∀ᶠ y in 𝓝 (v,N), y.2 ∈ News.sky → ∀ X Y,
    bil (g (rim y.1 y.2)) X Y = face (aim (L y.1) y.2) y.2 X Y
  radial {A B} (hA : N ⬝ᵥ A = 0) (hB : N ⬝ᵥ B = 0) (s t : ℝ) :
    HasDerivWithinAt
      (fun w => bil (g (polar v w N)) (polar s w A) (polar t w B))
      (rate (L v) K s A t B) (Ici 0) 0

variable {L : Tilt} {g : V 4 → Mat 4 4} {v : ℝ} {N : V 3} {K : Mat 3 3}
variable {A B C : V 3}

/-- Transverse vector of unit depth speed. -/
def plunge (N : V 3) (s : ℝ) (A : V 3) : V 4 := tx 0 (-N) + rim s A

lemma rim_zero (v N) : rim v N 0 = v := rfl
lemma rim_eq (v N) : rim v N = tx v ((2:ℝ) • N) := by rw [rim, polar, sub_zero]
lemma sp_rim (v N) : sp (rim v N) = (2:ℝ) • N := by rw [rim_eq, sp_tx]
lemma x_rim (hN : N ∈ News.sky) (v) : x (rim v N) = 0 :=
  Kerr.x_polar _ zero_lt_two hN
lemma x_lt_rim (hN : N ∈ News.sky) (v) : x (rim v N) < 2 := by
  rw [x_rim hN]; exact zero_lt_two
lemma ang_rim (hN : N ∈ News.sky) (v) : ang (rim v N) = N :=
  Kerr.ang_polar _ zero_lt_two hN

lemma plunge_zero (N s A) : plunge N s A 0 = s := zero_add s
lemma sp_plunge (N s A) : sp (plunge N s A) = -N + (2:ℝ) • A := by
  rw [plunge, sp_add, sp_tx, sp_rim]

lemma d_polar (v N) : HasDerivAt (fun w => polar v w N) (tx 0 (-N)) 0 := by
  simpa only [polar, neg_one_smul] using
    (hasDerivAt_const 0 v).tx (((hasDerivAt_id' (0:ℝ)).const_sub 2).smul_const N)

section

variable {t : ℝ} {f : ℝ → ℝ} {s : ℝ} {b : ℝ → Shift} {d : Shift} {a : ℝ → V 3}

lemma d_rim (hf : HasDerivAt f s t) (ha : HasDerivAt a A t) :
    HasDerivAt (fun x => rim (f x) (a x)) (rim s A) t := by
  simp only [rim_eq]
  exact hf.tx (ha.const_smul (2:ℝ))

lemma d_vec (hb : HasDerivAt b d t) :
    HasDerivAt (fun x => (b x).2) d.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ (V 3)).hasFDerivAt.comp_hasDerivAt t hb

lemma d_aim (hb : HasDerivAt b d t) (ha : HasDerivAt a A t) :
    HasDerivAt (fun x => aim (b x) (a x)) (aim d (a t) + (b t).2 ⬝ᵥ A) t := by
  have hc : HasDerivAt (fun x => (b x).1) d.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (V 3)).hasFDerivAt.comp_hasDerivAt t hb
  rw [aim, add_assoc]
  exact hc.add ((d_vec hb).dotProduct ha)

lemma d_shift {D : Shift} (hL : HasDerivAt L D (f t)) (hf : HasDerivAt f s t)
    (ha : HasDerivAt a A t) :
    HasDerivAt (fun x => aim (L (f x)) (a x)) (s * aim D (a t) + (L (f t)).2 ⬝ᵥ A) t := by
  rw [← aim_smul]
  exact d_aim (hL.scomp t hf) ha

def changeFace (l : ℝ) (N : V 3) (k : ℝ) (A : V 3) (X Y : V 4) : ℝ :=
  k * (X 0 * (N ⬝ᵥ sp Y) + Y 0 * (N ⬝ᵥ sp X)) +
    l * (X 0 * (A ⬝ᵥ sp Y) + Y 0 * (A ⬝ᵥ sp X)) +
    (-((A ⬝ᵥ sp X) * (N ⬝ᵥ sp Y) + (N ⬝ᵥ sp X) * (A ⬝ᵥ sp Y))) / 4

lemma d_face (hf : HasDerivAt f s t) (ha : HasDerivAt a A t) (X Y) :
    HasDerivAt (fun x => face (f x) (a x) X Y) (changeFace (f t) (a t) s A X Y) t := by
  have d (Z) : HasDerivAt (fun x => a x ⬝ᵥ sp Z) (A ⬝ᵥ sp Z) t := by
    simpa only [dotProduct_zero, add_zero] using ha.dotProduct (hasDerivAt_const t (sp Z))
  exact (hf.mul (((d Y).const_mul _).add ((d X).const_mul _))).add
    ((((d X).mul (d Y)).const_sub _).div_const 4)

end

lemma sphere_curve (hN : N ∈ News.sky) (hA : N ⬝ᵥ A = 0) :
    ∃ a, a 0 = N ∧ HasDerivAt a A (0:ℝ) ∧ ∀ᶠ t in 𝓝 0, a t ∈ News.sky := by
  let b (t : ℝ) := N + t • A
  have db : HasDerivAt b A 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add N
  have hb : b 0 = N := by simp only [b, zero_smul, add_zero]
  have hn : b 0 ≠ 0 := hb.symm ▸ sky_ne hN
  refine ⟨dir ∘ b, by rw [Function.comp_apply, hb, dir_eq hN], ?_,
    (db.continuousAt.eventually_ne hn).mono fun _ h => rad_dir h⟩
  have d := (differentiableAt_dir hn).hasFDerivAt.comp_hasDerivAt _ db
  rwa [hb, d_dir_sky hN, screen_mulVec, hA, zero_smul, sub_zero] at d

namespace FirstJet

variable (h : FirstJet L g v N K)
include h

lemma dot : N ⬝ᵥ N = 1 := rad_eq_one.mp h.sky

lemma diff : DifferentiableAt ℝ g (rim v N) :=
  h.metric.contDiffAt.differentiableAt one_ne_zero

lemma bil_face (X Y) :
    bil (g (rim v N)) X Y = face (aim (L v) N) N X Y := h.base.self_of_nhds h.sky _ _

private lemma tangent_path {s} {f : ℝ → ℝ} {a : ℝ → V 3}
    (df : HasDerivAt f s 0) (da : HasDerivAt a A 0) (ef : f 0 = v) (ea : a 0 = N)
    (ha : ∀ᶠ t in 𝓝 0, a t ∈ News.sky) (X Y) :
    bil (fderiv ℝ g (rim v N) (rim s A)) X Y =
      changeFace (aim (L v) N) N (s * aim (deriv L v) N + (L v).2 ⬝ᵥ A) A X Y := by
  subst v N
  have dg := h.diff.hasFDerivAt.comp_hasDerivAt _ (d_rim df da)
  have d := dg.bil (hasDerivAt_const _ X) (hasDerivAt_const _ Y)
  rw [bil_zero_left, bil_zero_right, add_zero, add_zero] at d
  refine d.unique ((d_face (d_shift h.diffL.hasDerivAt df da) da X Y).congr_of_eventuallyEq ?_)
  filter_upwards [(df.continuousAt.prodMk_nhds da.continuousAt).eventually h.base, ha] with t e ht
  exact e ht X Y

lemma tangent (hA : N ⬝ᵥ A = 0) (s X Y) :
    bil (fderiv ℝ g (rim v N) (rim s A)) X Y =
      changeFace (aim (L v) N) N (s * aim (deriv L v) N + (L v).2 ⬝ᵥ A) A X Y := by
  obtain ⟨a,ea,da,ha⟩ := sphere_curve h.sky hA
  have df := ((hasDerivAt_id' (0:ℝ)).mul_const s).const_add v
  rw [one_mul] at df
  exact h.tangent_path df da (by rw [zero_mul, add_zero]) ea ha X Y

lemma depth (hA : N ⬝ᵥ A = 0) (hB : N ⬝ᵥ B = 0) (s t) :
    bil (fderiv ℝ g (rim v N) (tx 0 (-N))) (rim s A) (rim t B) =
      rate (L v) K s A t B + A ⬝ᵥ B := by
  have dg := h.diff.hasFDerivAt.comp_hasDerivAt 0 (d_polar v N)
  have e := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _
    (dg.bil (d_polar s A) (d_polar t B)).hasDerivWithinAt (h.radial hA hB s t)
  rw [← e]
  simp only [Function.comp_apply, ← rim.eq_def]
  rw [h.bil_face, h.bil_face]
  simp only [face, sp_rim, sp_tx, neg_dotProduct, dotProduct_neg, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hA, hB]
  ring

lemma rim_rim (hA : N ⬝ᵥ A = 0) (hB : N ⬝ᵥ B = 0) (s t) :
    bil (g (rim v N)) (rim s A) (rim t B) = A ⬝ᵥ B := by
  rw [h.bil_face]
  simp only [face, sp_rim, smul_dotProduct, dotProduct_smul, smul_eq_mul, hA, hB]
  ring

lemma rim_time (s Y) :
    bil (g (rim v N)) (rim s 0) Y = aim (L v) N * s * (N ⬝ᵥ sp Y) := by
  rw [h.bil_face, face, sp_rim, rim_zero, smul_zero, dotProduct_zero, zero_dotProduct]
  ring

lemma plunge_rim (hC : N ⬝ᵥ C = 0) (r s A) :
    bil (g (rim v N)) (plunge N r C) (rim s A) =
      aim (L v) N * (2*r*(N ⬝ᵥ A) - s) + C ⬝ᵥ A := by
  rw [h.bil_face, face]
  simp only [sp_rim, sp_plunge, rim_zero, plunge_zero, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, neg_dotProduct, dotProduct_neg, h.dot, hC]
  ring

lemma plunge_self (hC : N ⬝ᵥ C = 0) (r) :
    bil (g (rim v N)) (plunge N r C) (plunge N r C) =
      C ⬝ᵥ C - aim (L v) N * (2*r) := by
  rw [h.bil_face, face]
  simp only [sp_plunge, plunge_zero, dotProduct_add, add_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, neg_dotProduct, dotProduct_neg, h.dot,
    hC, dotProduct_comm C N]
  ring

end FirstJet

/-- Second variation of AP true time, excluding the acceleration terms. -/
def bend (L : Tilt) (v : ℝ) (N : V 3) (s : ℝ) (A : V 3) (t : ℝ) (B : V 3) : ℝ :=
  (s * aim (deriv L v) N + (L v).2 ⬝ᵥ A) * t + s * ((L v).2 ⬝ᵥ B)

namespace FirstJet

variable (h : FirstJet L g v N K)
include h

/-- Connection on scri tangents, paired with an arbitrary plunge. -/
lemma connection [CurvatureAPI] (hA : N ⬝ᵥ A = 0) (hB : N ⬝ᵥ B = 0)
    (hC : N ⬝ᵥ C = 0) (r s t) :
    bil (g (rim v N)) (plunge N r C)
      (Coord.christApply g (rim v N) (rim s A) (rim t B)) =
      2 * aim (L v) N * r * (A ⬝ᵥ B) - bend L v N s A t B - bil K A B := by
  have e := map_add (fderiv ℝ g (rim v N)) (tx 0 (-N)) (rim r C)
  rw [← plunge] at e
  rw [h.metric.bil_christApply, e, add_bil, h.depth hA hB, h.tangent hA, h.tangent hB,
    h.tangent hC]
  simp only [changeFace, rate, bend, rim_zero, sp_rim, plunge_zero, sp_plunge, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_neg, h.dot, dotProduct_comm A N, dotProduct_comm B N,
    dotProduct_comm B A, dotProduct_comm C A, dotProduct_comm C B, hA, hB, hC,
    mul_zero, zero_mul, add_zero, zero_add]
  ring

end FirstJet
end

/-! ## Angular and time derivatives in the mark -/

section

open _root_.Matrix
open SmoothBranching.NP (q ea da)

/-- Ambient gradient in angle space. -/
def slopeVec (f : V 3 → ℝ) (N : V 3) : V 3 := fun j => pd j f N

section

variable {N : V 3} {f : V 3 → ℝ}

lemma fderiv_angle (f : V 3 → ℝ) (N A : V 3) :
    fderiv ℝ f N A = slopeVec f N ⬝ᵥ A := by
  rw [fderiv_apply_eq_sum_pd, dotProduct_comm]; rfl

lemma ahess_symm (hf : ContDiffAt ℝ ∞ f N) : (ahess f N).IsSymm := by
  ext i j
  exact pd_comm (hf.of_le (by decide)) j i

lemma d_slopeVec {a : ℝ → V 3} {A t} (hf : ContDiffAt ℝ ∞ f (a t))
    (ha : HasDerivAt a A t) :
    HasDerivAt (fun s => slopeVec f (a s)) ((ahess f (a t))ᵀ *ᵥ A) t := by
  refine hasDerivAt_pi.mpr fun j => ?_
  have d : DifferentiableAt ℝ (pd j f) (a t) :=
    (hf.pd j (show ∞ + 1 ≤ (∞ : ℕ∞ω) from le_rfl)).differentiableAt (by decide)
  have d' := d.hasFDerivAt.comp_hasDerivAt t ha
  rw [fderiv_angle] at d'
  exact d'

end

structure Edge (i : Fin 3) (c : ℝ → V 4) : Prop where
  fixed (s) : c s 0 = c 0 0
  deriv : HasDerivAt c (ea i (c 0)) 0

lemma exists_edge (i p) : ∃ c, c 0 = p ∧ Edge i c := by
  refine ⟨fun s => p + s • ea i p, by simp only [zero_smul, add_zero], fun s => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, ea, tx_zero, smul_zero]
  · rw [zero_smul, add_zero]
    exact (by simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (ea i p)).const_add p)

variable {i : Fin 3} {c : ℝ → V 4} {p : V 4}

lemma Edge.near (e : Edge i c) : Tendsto c (𝓝 0) (𝓝 (c 0)) := e.deriv.continuousAt

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V 4 → F}

lemma Edge.d (e : Edge i c) (h : ContDiffAt ℝ ∞ f (c 0)) :
    HasDerivAt (fun s => f (c s)) (da i f (c 0)) 0 :=
  (h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ e.deriv

lemma cd_da (h : ContDiffAt ℝ ∞ f p) (j) : ContDiffAt ℝ ∞ (da j f) p :=
  (h.fderiv_right le_rfl).clm_apply (contDiffAt_const.tx
    (((cd_screen _).comp p contDiff_sp.contDiffAt).matrix_col j))

/-- Gradient of the difference between the two cut times
(AP at fixed sweep time, and mark at fixed cylinder time). -/
def skew (B : Bridge) (T : Tilt) (p : V 4) : V 3 :=
  (T (B.whenCut T p)).2 - slopeVec (B.decode (p 0)) (B.ray p)

structure Cut (B : Bridge) (T L : Tilt) (p : V 4) : Prop where
  good : B.Good
  sweep : Sweep T L
  ne : sp p ≠ 0

variable {T L : Tilt} {B : Bridge}

local notation "time" => B.whenCut T
local notation "ray" => B.ray
local notation "loc" => B.mark T
local notation "N" => ray p
local notation "v" => time p
local notation "H" => B.decode (p 0)
local notation "k" => B.ratio N
local notation "ℓ" => aim (L v) N

lemma loc_rim (B : Bridge) (T p) :
    B.mark T p = rim (B.whenCut T p) (B.ray p) := rfl

namespace Cut

variable (h : Cut B T L p)
include h

lemma near : ∀ᶠ y in 𝓝 p, Cut B T L y :=
  (continuous_sp.continuousAt.eventually_ne h.ne).mono fun _ hy => ⟨h.good,h.sweep,hy⟩

lemma sky : N ∈ News.sky := h.good.sky_ray h.ne
lemma pos : 0 < ℓ := h.sweep.pos _ h.sky
lemma ratio : 0 < k := h.good.pos h.sky
lemma unit : 0 < B.R := h.good.unit

lemma cut_eq : aim (T v) N = H N :=
  h.sweep.target _ _

lemma cd_H : ContDiffAt ℝ ∞ H N :=
  (h.good.cd_decode _ h.sky).comp (f := fun y => (p 0,y)) N
    (contDiffAt_const.prodMk contDiffAt_id)
lemma cd_ray : ContDiffAt ℝ ∞ ray p := h.good.cd_ray h.ne
lemma cd_time : ContDiffAt ℝ ∞ time p := h.good.cd_when h.sweep h.ne
lemma cd_loc : ContDiffAt ℝ ∞ loc p := h.good.cd_mark h.sweep h.ne

lemma ray_dot : N ⬝ᵥ N = 1 := rad_eq_one.mp h.sky

lemma ray_tangent (i) : N ⬝ᵥ da i ray p = 0 := by
  obtain ⟨a,rfl,e⟩ := exists_edge i p
  have d := e.d h.cd_ray
  have E := (d.dotProduct d).unique ((hasDerivAt_const _ 1).congr_of_eventuallyEq
    ((e.near.eventually h.near).mono fun _ hy => hy.ray_dot))
  rwa [dotProduct_comm, ← two_mul, mul_eq_zero, or_iff_right two_ne_zero] at E

lemma ray_accel (i j) :
    N ⬝ᵥ da i (da j ray) p = -(da i ray p ⬝ᵥ da j ray p) := by
  obtain ⟨a,rfl,e⟩ := exists_edge i p
  exact eq_neg_of_add_eq_zero_right
    (((e.d h.cd_ray).dotProduct (e.d (cd_da h.cd_ray j))).unique
      ((hasDerivAt_const _ 0).congr_of_eventuallyEq
        ((e.near.eventually h.near).mono fun _ hy => hy.ray_tangent j)))

lemma da_loc (i) :
    da i loc p = rim (da i time p) (da i ray p) := by
  obtain ⟨a,rfl,e⟩ := exists_edge i p
  exact (e.d h.cd_loc).unique (d_rim (e.d h.cd_time) (e.d h.cd_ray))

lemma da2_loc (i j) :
    da i (da j loc) p = rim (da i (da j time) p) (da i (da j ray) p) := by
  obtain ⟨a,rfl,e⟩ := exists_edge i p
  exact (e.d (cd_da h.cd_loc j)).unique
    ((d_rim (e.d (cd_da h.cd_time j)) (e.d (cd_da h.cd_ray j))).congr_of_eventuallyEq
      ((e.near.eventually h.near).mono fun _ hy => hy.da_loc j))

/-- Implicit differentiation on the marking cut. -/
lemma da_cut (i) : da i time p * ℓ + skew B T p ⬝ᵥ da i ray p = 0 := by
  rw [skew, sub_dotProduct, ← add_sub_assoc, sub_eq_zero, ← fderiv_angle]
  obtain ⟨a,rfl,e⟩ := exists_edge i p
  have d := e.d h.cd_ray
  have dH := (h.cd_H.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 d
  refine (d_shift (h.sweep.deriv _) (e.d h.cd_time) d).unique (dH.congr_of_eventuallyEq ?_)
  filter_upwards [e.near.eventually h.near] with s hs
  rw [hs.cut_eq, Function.comp_apply, e.fixed]

omit h in
lemma d_skew (e : Edge i c) (hc : Cut B T L (c 0)) :
    HasDerivAt (fun s => skew B T (c s))
      (da i time (c 0) • (L (time (c 0))).2 -
        (ahess (B.decode (c 0 0)) (ray (c 0)))ᵀ *ᵥ da i ray (c 0)) 0 := by
  simp only [skew, e.fixed]
  exact (d_vec ((hc.sweep.deriv _).scomp 0 (e.d hc.cd_time))).sub
    (d_slopeVec hc.cd_H (e.d hc.cd_ray))

lemma da2_cut (i j) :
    da i (da j time) p * ℓ + skew B T p ⬝ᵥ da i (da j ray) p +
        bend L v N (da i time p) (da i ray p) (da j time p) (da j ray p) =
      bil (ahess H N) (da i ray p) (da j ray p) := by
  obtain ⟨a,rfl,e⟩ := exists_edge i p
  have d := d_shift (h.sweep.cdL.differentiable (by decide) _).hasDerivAt
    (e.d h.cd_time) (e.d h.cd_ray)
  have E := (((e.d (cd_da h.cd_time j)).mul d).add
    ((d_skew e h).dotProduct (e.d (cd_da h.cd_ray j)))).unique
      ((hasDerivAt_const _ 0).congr_of_eventuallyEq
        ((e.near.eventually h.near).mono fun _ hy => hy.da_cut j))
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, mulVec_transpose, ← dotProduct_mulVec] at E
  rw [bend, bil]
  linear_combination E

omit h in
private lemma dt {p' : V 4} (df : ContDiffAt ℝ ∞ f p') :
    HasDerivAt (fun s => f (tx s (sp p'))) (pd 0 f p') (p' 0) := by
  simpa only [tx_sp] using hasDerivAt_tx_left (f := f) (t := p' 0) (x := sp p')
    (by rw [tx_sp]; exact df.differentiableAt (by decide))

/-- Cylinder time vector, with the orientation of `News`. -/
lemma pd_loc :
    pd 0 loc p = rim (-(B.R * k * ℓ)⁻¹) 0 := by
  -- Cylinder time only changes sweep time, not angle.
  have er (s) : ray (tx s (sp p)) = N :=
    B.ray_eq_of_dir_eq (by rw [sp_tx])
  have dr : HasDerivAt (fun s => ray (tx s (sp p))) 0 (p 0) := by
    simp only [er]; exact hasDerivAt_const ..
  rw [(dt h.cd_loc).unique (d_rim (dt h.cd_time) dr)]
  have d := (h.sweep.deriv_aim _ N).comp (p 0) (dt h.cd_time)
  have d' : HasDerivAt (fun s => B.decode s N) (-1 / (B.R * k)) (p 0) :=
    ((hasDerivAt_id' (p 0)).const_sub (B.off N)).div_const (B.R * k)
  have e := d.unique (d'.congr_of_eventuallyEq (.of_forall fun s => by
    simp only [Function.comp_apply, Bridge.whenCut, er, tx_zero, h.sweep.target]))
  rw [tx_sp] at e
  rw [← one_div, ← neg_div, div_mul_eq_div_div, ← e]
  rw [mul_div_cancel_left₀ _ h.pos.ne']

lemma da_turn (hp : p ∈ cyl) (i) :
    B.jac N *ᵥ da i ray p = (screen (sp p)).col i := by
  rw [B.jac_apply, screen_mulVec, h.ray_tangent, zero_smul, sub_zero]
  obtain ⟨a,rfl,e⟩ := exists_edge i p
  have d := (h.good.diff_turn h.sky).hasFDerivAt.comp_hasDerivAt 0 (e.d h.cd_ray)
  have d' := (differentiableAt_dir h.ne).hasFDerivAt.comp_hasDerivAt 0 e.deriv.sp
  rw [d_dir_sky hp, ea, sp_tx] at d'
  have he := d.unique (d'.congr_of_eventuallyEq
    ((e.near.eventually h.near).mono fun _ hy => (hy.good.ray_spec hy.ne).2))
  rw [he]
  change screen _ *ᵥ (screen _).col i = _
  rw [← mulVec_single_one, mulVec_mulVec, screen_idem hp]

lemma target_null (hp : p ∈ cyl) : (B.jac N)ᵀ *ᵥ sp p = 0 := by
  simpa only [h.good.turn_ray hp] using h.good.jacT_null h.sky

lemma col_jac (hp : p ∈ cyl) (i) :
    (B.jac N)ᵀ.col i = k ^ 2 • da i ray p := by
  have e := congrArg ((B.jac N)ᵀ *ᵥ ·) (h.da_turn hp i)
  rw [← mulVec_single_one, mulVec_mulVec, mulVec_mulVec, mul_screen (h.target_null hp),
    h.good.conformal h.sky, smul_mulVec, screen_mulVec, h.ray_tangent, zero_smul, sub_zero,
    mulVec_single_one] at e
  exact e.symm

lemma cut_dot (hp : p ∈ cyl) (i j) :
    k ^ 2 * (da i ray p ⬝ᵥ da j ray p) = q p i j := by
  rw [← smul_eq_mul, ← smul_dotProduct, ← h.col_jac hp]
  change (B.jac N *ᵥ da j ray p) i = _
  rw [h.da_turn hp]
  rfl

end Cut

/-- The inverse angular differential (on tangent planes). -/
def back (B : Bridge) (n' : V 3) : Mat 3 3 :=
  (B.ratio n' ^ 2)⁻¹ • (B.jac n')ᵀ

namespace Cut

variable (h : Cut B T L p)
include h

lemma back_col (hp : p ∈ cyl) (i) : (back B N).col i = da i ray p := by
  change (k^2)⁻¹ • (B.jac N)ᵀ.col i = _
  rw [h.col_jac hp, inv_smul_smul₀ (pow_ne_zero _ h.ratio.ne')]

lemma back_null (hp : p ∈ cyl) : back B N *ᵥ sp p = 0 := by
  rw [back, smul_mulVec, h.target_null hp, smul_zero]

lemma back_jac : back B N * B.jac N = screen N := by
  rw [back, smul_mul_assoc, h.good.conformal h.sky,
    inv_smul_smul₀ (pow_ne_zero _ h.ratio.ne')]

end Cut
end

/-! ## Second fundamental form and reading theorem -/

section

open _root_.Matrix
open SmoothBranching.NP (q ea da)

variable {B : Bridge} {T L : Tilt} {g : V 4 → Mat 4 4} {K : Mat 3 3} {p : V 4}

namespace Readout

local notation "time" => B.whenCut T
local notation "ray" => B.ray
local notation "loc" => B.mark T
local notation "N" => ray p
local notation "v" => time p
local notation "H" => B.decode (p 0)
local notation "k" => B.ratio N
local notation "ℓ" => aim (L v) N

local notation "R" => B.R
local notation "F" => skew B T p

section

variable (B T L K p)

/-- Angular component of the transverse normal, with depth speed 1. -/
def drift : V 3 := (N ⬝ᵥ F) • N - F
local notation "C" => drift B T p

/-- Time component of the depth-normalized normal. -/
def speed : ℝ := (C ⬝ᵥ C) / (2*ℓ)

/-- Transverse null normal (with the marking normalization). -/
def normal : V 4 := (R / k) • plunge N (speed B T L p) C

/-- Corrected form in AP angles. -/
def form : Mat 3 3 := K + ahess H N + (N ⬝ᵥ F) • 1

/-- Minus transverse second form, in marked angles. -/
def second : Mat 3 3 := (R*k) • pull (form B T K p) (back B N)

end

local notation "C" => drift B T p
local notation "r" => speed B T L p
local notation "W" => normal B T L p
local notation "Z" => plunge N r C

variable (h : Cut B T L p) (hp : p ∈ cyl) (j : FirstJet L g (B.whenCut T p) (B.ray p) K)
include h

lemma drift_tangent : N ⬝ᵥ C = 0 := by
  rw [drift, dotProduct_sub, dotProduct_smul, h.ray_dot, smul_eq_mul, mul_one, sub_self]

lemma dx : DifferentiableAt ℝ x (loc p) :=
  Kerr.differentiableAt_x (x_lt_rim h.sky _)

omit h in
lemma scale_smul : B.scale = fun z => R⁻¹ • x z := by
  funext z; rw [Bridge.scale, smul_eq_mul, div_eq_mul_inv, mul_comm]

lemma dscale : DifferentiableAt ℝ B.scale (loc p) := by
  rw [scale_smul]; exact (dx h).const_smul R⁻¹

lemma dzero : ∀ᶠ y in 𝓝[cyl] p, B.scale (loc y) = 0 :=
  (h.near.filter_mono nhdsWithin_le_nhds).mono fun _ hy => by
    rw [Bridge.scale, loc_rim, x_rim hy.sky, zero_div]

include j

lemma null : bil (g (loc p)) W W = 0 := by
  rw [normal, bil_smul_left, bil_smul_right, loc_rim, j.plunge_self (drift_tangent h),
    ← mul_assoc ℓ 2, mul_comm ℓ 2, speed, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h.pos.ne'),
    sub_self, mul_zero, mul_zero]

lemma orthogonal (i) : bil (g (loc p)) W (da i loc p) = 0 := by
  rw [normal, bil_smul_left, loc_rim, h.da_loc, j.plunge_rim (drift_tangent h),
    h.ray_tangent, drift, sub_dotProduct, smul_dotProduct, h.ray_tangent, smul_zero]
  apply mul_eq_zero_of_right
  linear_combination -(h.da_cut i)

lemma gradient (Y) : fderiv ℝ B.scale (loc p) Y = k * bil (g (loc p)) (pd 0 loc p) Y := by
  rw [scale_smul, fderiv_fun_const_smul (dx h), _root_.smul_apply, smul_eq_mul,
    h.pd_loc, loc_rim, Kerr.fderiv_x (x_lt_rim h.sky _), ang_rim h.sky, j.rim_time]
  field_simp [h.unit.ne', h.ratio.ne', h.pos.ne']

lemma transverse : k^2 * bil (g (loc p)) W (pd 0 loc p) = 1 := by
  rw [normal, bil_smul_left, loc_rim, h.pd_loc, j.plunge_rim (drift_tangent h),
    dotProduct_zero, dotProduct_zero, add_zero, mul_zero, zero_sub, neg_neg]
  field_simp [h.unit.ne', h.ratio.ne', h.pos.ne']

include hp in
lemma round : News.RoundAt g B.scale loc (fun _ => k) (fun _ => W) p where
  positive := h.ratio
  cdW := contDiffAt_const
  cdV := contDiffAt_const
  cut a b := by
    rw [loc_rim, h.da_loc, h.da_loc, j.rim_rim (h.ray_tangent a) (h.ray_tangent b)]
    exact h.cut_dot hp a b
  gradient := gradient h j
  null := null h j
  normal := orthogonal h j
  transverse := transverse h j

lemma second_raw [CurvatureAPI] (a b) :
    bil (g (loc p)) Z (News.d₂ g loc a b p) =
      -bil (form B T K p) (da a ray p) (da b ray p) := by
  rw [News.d₂, bil_add_right, loc_rim, h.da2_loc, j.plunge_rim (drift_tangent h),
    h.da_loc, h.da_loc, j.connection (h.ray_tangent a) (h.ray_tangent b) (drift_tangent h),
    drift, sub_dotProduct, smul_dotProduct, smul_eq_mul, h.ray_accel, form, add_bil, add_bil,
    smul_bil, bil_one]
  linear_combination -(h.da2_cut a b)

local notation "II" => second B T K p

variable {σ : News}

include hp

lemma second_entry [CurvatureAPI] (a b) :
    k^2 * bil (g (loc p)) W (News.d₂ g loc a b p) = -II a b := by
  rw [normal, bil_smul_left, second_raw h j, second, Matrix.smul_apply, smul_eq_mul,
    pull_apply, h.back_col hp, h.back_col hp]
  field_simp [h.ratio.ne']

lemma insignia [News.Insignia.API] [CurvatureAPI] (hs : News.AngularAt σ p) :
    News.Insignia g B.scale loc σ p ↔ ∃ t : ℝ, σ p - II = t • q p := by
  have rr := round h hp j
  constructor
  · intro hi
    obtain ⟨_,t,e⟩ := hi.shearAt hp j.metric.isSymm
      (h.cd_loc.differentiableAt (by decide)) (dscale h) (dzero h) rr
    refine ⟨t, ?_⟩
    ext a b
    rw [Matrix.sub_apply, sub_eq_add_neg, ← second_entry h hp j]
    exact e a b
  · rintro ⟨t,e⟩
    refine ⟨_, _, rr, hs, t, fun a b => ?_⟩
    rw [second_entry h hp j, ← sub_eq_add_neg, ← Matrix.sub_apply, e]
    rfl

omit j hp

lemma second_symm (hK : K.IsSymm) : (II).IsSymm :=
  (((hK.add (ahess_symm h.cd_H)).add (isSymm_one.smul _)).pull _).smul _

include hp in
lemma second_tangent : II *ᵥ sp p = 0 := by
  rw [second, smul_mulVec, pull_mulVec, h.back_null hp, mulVec_zero, mulVec_zero, smul_zero]

local notation "M" => B.jac N

variable {u : Q} (hu : u ≠ 0) (he : n u = B.ray p)
include hu he

omit h he in
lemma pack_one : pack u 1 = 0 := by
  rw [← pack_project hu, mul_one, screen_idem (n_sky hu), pack_screen hu]

lemma pack_second :
    pack u (pull II M) = (R*k) • (pack u K + pack u (ahess H N)) := by
  have e (m) : pack u (pull m (screen N)) = pack u m := by
    rw [pull, screen_transpose, ← he, pack_project hu]
  rw [second, smul_pull, ← pull_mul, h.back_jac, pack_smul, e, form, pack_add, pack_add,
    pack_smul, pack_one hu, smul_zero, add_zero]

include hp

lemma pure_trace_iff {m : Mat 3 3} (hm : m.IsSymm) (ht : m *ᵥ sp p = 0) :
    (∃ t : ℝ, m = t • q p) ↔ pack u (pull m M) = 0 := by
  rw [pack_eq_zero_iff hu (hm.pull M) (by
    rw [he, pull_mulVec, B.jac_null h.sky, mulVec_zero, mulVec_zero]), he]
  have turn := h.good.turn_ray hp
  have e : pull (q p) M = k^2 • screen N := by
    change pull (screen (sp p)) M = _
    rw [← turn]
    exact h.good.jac_screen h.sky
  constructor
  · rintro ⟨t,rfl⟩
    rw [smul_pull, e, smul_smul]; exact ⟨_,rfl⟩
  · rintro ⟨t,em⟩
    have sy : (q p).IsSymm := screen_transpose _
    have ta : q p *ᵥ sp p = 0 := screen_null hp
    refine ⟨t / k^2, h.good.pull_inj h.sky
      (by rw [turn, ht]) (by rw [hm.eq, turn, ht])
      (by rw [turn, smul_mulVec, ta, smul_zero])
      (by rw [transpose_smul, sy.eq, turn, smul_mulVec, ta, smul_zero]) ?_⟩
    change pull m M = pull (_ • q p) M
    rw [em, smul_pull, e, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ h.ratio.ne')]

include j

theorem reading [News.Insignia.API] [CurvatureAPI]
    (hK : K.IsSymm) (hs : News.AngularAt σ p) :
    News.Insignia g B.scale loc σ p ↔
      pack u K = pack u (pull (σ p) M) / (R*k : ℝ) - pack u (ahess H N) := by
  have hn := Complex.ofReal_ne_zero.mpr (h.good.factor h.sky).ne'
  rw [insignia h hp j hs,
    pure_trace_iff h hp hu he (hs.symm.sub (second_symm h hK))
      (by rw [sub_mulVec, hs.tangent, second_tangent h hp, sub_self]),
    sub_pull, pack_sub, pack_second h hu he, Complex.real_smul, sub_eq_zero,
    eq_sub_iff_add_eq, eq_div_iff hn, mul_comm _ (↑(R*k) : ℂ), eq_comm]

end Readout

/-- In AP spin coordinates, the marking condition exactly prescribes
the trace-free radial rate. -/
theorem reading_cast [News.Insignia.API] [CurvatureAPI] {y : Sky} {σ : News}
    (hB : B.Good) (hs : Sweep T L) (hy : y.2 ≠ 0)
    (hj : FirstJet L g y.1 (n y.2) K) (hK : K.IsSymm) (ha : News.AngularAt σ (B.cast T y)) :
    News.Insignia g B.scale (B.mark T) σ (B.cast T y) ↔ pack y.2 K = B.aimed σ T y := by
  have hp := hB.cyl_cast T hy
  have h : Cut B T L (B.cast T y) := ⟨hB, hs, sky_ne hp⟩
  have e := hB.ray_cast T hy
  rw [Readout.reading h hp (by rwa [e, hB.when_cast hs hy]) hy e.symm hK ha, e]
  rfl

end

/-! ## The expansion and the reference stationary jet -/

open _root_.Matrix
open SmoothBranching.NP (q ea da)

variable {L : Tilt} {g : V 4 → Mat 4 4} {v : ℝ} {N : V 3} {K : Mat 3 3}

lemma continuous_rim : Continuous (fun y : ℝ × V 3 => rim y.1 y.2) :=
  (Kerr.contDiff_polar (k := 0) contDiff_fst contDiff_const contDiff_snd).continuous

lemma rim_dx (hN : N ∈ News.sky) (v X) :
    fderiv ℝ x (rim v N) X = -(N ⬝ᵥ sp X) := by
  rw [Kerr.fderiv_x (x_lt_rim hN _), ang_rim hN]

lemma rim_da (hN : N ∈ News.sky) (v X) :
    fderiv ℝ ang (rim v N) X = (2:ℝ)⁻¹ • (sp X - (N ⬝ᵥ sp X) • N) := by
  rw [Kerr.fderiv_ang (x_lt_rim hN _), ang_rim hN, x_rim hN, sub_zero]

lemma rim_tangent (hN : N ∈ News.sky) (v X) : N ⬝ᵥ fderiv ℝ ang (rim v N) X = 0 := by
  rw [rim_da hN, dotProduct_smul, dotProduct_sub, dotProduct_smul, rad_eq_one.mp hN,
    smul_eq_mul (N ⬝ᵥ _), mul_one, sub_self, smul_zero]

lemma face_eq (hN : N ∈ News.sky) (v l X Y) :
    face l N X Y = -(l * X 0 * fderiv ℝ x (rim v N) Y + l * Y 0 * fderiv ℝ x (rim v N) X) +
      (fderiv ℝ ang (rim v N) X) ⬝ᵥ (fderiv ℝ ang (rim v N) Y) := by
  simp only [face, rim_dx hN, rim_da hN, smul_dotProduct, dotProduct_smul,
    dotProduct_sub, sub_dotProduct, smul_eq_mul, rad_eq_one.mp hN, dotProduct_comm (sp X) N]
  ring

variable {w : ℝ} {A : V 3}

lemma polar_dx (hN : N ∈ News.sky) (hw : w < 2) (hA : N ⬝ᵥ A = 0) (v s) :
    fderiv ℝ x (polar v w N) (polar s w A) = 0 := by
  rw [Kerr.fderiv_x (by rwa [Kerr.x_polar _ hw hN]), Kerr.ang_polar _ hw hN, Kerr.sp_polar,
    dotProduct_smul, hA, smul_zero, neg_zero]

lemma polar_da (hN : N ∈ News.sky) (hw : w < 2) (hA : N ⬝ᵥ A = 0) (v s) :
    fderiv ℝ ang (polar v w N) (polar s w A) = A := by
  rw [Kerr.fderiv_ang (by rwa [Kerr.x_polar _ hw hN]), Kerr.x_polar _ hw hN,
    Kerr.ang_polar _ hw hN, Kerr.sp_polar, dotProduct_smul, hA, smul_zero, zero_smul,
    sub_zero, inv_smul_smul₀ (sub_pos.mpr hw).ne']

/-! ### Expansion -/

/-- Sum of angular lengths in a redundant frame, to test expansion. -/
def lengths (g : V 4 → Mat 4 4) (z : V 4) : ℝ :=
  ∑ i : Fin 3, bil (g z) (meridian i z) (meridian i z)

lemma meridian_polar (hN : N ∈ News.sky) (hw : w < 2) (i v) :
    meridian i (polar v w N) = polar 0 w ((screen N).col i) := by
  rw [meridian, Kerr.x_polar _ hw hN, Kerr.ang_polar _ hw hN, ← mulVec_single_one,
    screen_mulVec, dotProduct_single, mul_one]
  rfl

lemma diff_meridian {z} (hz : x z < 2) (i) : DifferentiableAt ℝ (meridian i) z := by
  have dx := Kerr.differentiableAt_x hz
  have da := Kerr.differentiableAt_ang hz
  exact (differentiableAt_const _).tx (((differentiableAt_const _).sub dx).smul
    ((differentiableAt_const _).sub ((differentiableAt_pi.mp da i).smul da)))

namespace FirstJet

variable (j : FirstJet L g v N K)
include j

lemma diff_lengths : DifferentiableAt ℝ (lengths g) (rim v N) :=
  let d := diff_meridian (x_lt_rim j.sky v)
  DifferentiableAt.fun_sum (fun i _ => j.diff.bil (d i) (d i))

lemma expansion (hs : K.IsSymm) (ht : K *ᵥ N = 0) :
    fderiv ℝ (lengths g) (rim v N) (depthVec (rim v N)) = 2 * K.trace := by
  have e : pull K (screen N) = K := by
    rw [pull, screen_transpose, screen_mul (by rw [hs.eq, ht]), mul_screen ht]
  rw [depthVec, ang_rim j.sky]
  refine (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _
    (j.diff_lengths.hasFDerivAt.comp_hasDerivAt 0 (d_polar v N)).hasDerivWithinAt ?_
  simp only [Function.comp_def, lengths, trace, diag_apply, Finset.mul_sum]
  refine HasDerivWithinAt.fun_sum (fun i _ => ?_)
  have hi : N ⬝ᵥ (screen N).col i = 0 := by
    rw [← mulVec_single_one, dotProduct_mulVec, ← mulVec_transpose, screen_transpose,
      screen_null j.sky, zero_dotProduct]
  have d := j.radial hi hi 0 0
  rw [rate, mul_zero, add_zero, zero_add, ← pull_apply, e] at d
  refine d.congr_of_eventuallyEq ?_ (by rw [meridian_polar j.sky zero_lt_two])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_two)] with w hw
  rw [meridian_polar j.sky hw]

end FirstJet

/-! ### Stationary calibration -/

def Stationary (m : ℝ) (g : V 4 → Mat 4 4) (z : V 4) : Prop :=
  ∀ᶠ y in 𝓝 z, ∀ X Y, bil (g y) X Y =
    -(x y ^ 2 * (1 - 2 * m * x y)) * X 0 * Y 0 -
      (X 0 * fderiv ℝ x y Y + Y 0 * fderiv ℝ x y X) +
        (fderiv ℝ ang y X) ⬝ᵥ (fderiv ℝ ang y Y)

private lemma lapse_flat (m : ℝ) :
    HasDerivAt (fun w => -(w ^ 2 * (1 - 2*m*w))) 0 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have sq : HasDerivAt (fun w => w ^ 2) 0 (0:ℝ) := by
    simpa only [pow_two, zero_mul, mul_zero, add_zero] using! d.mul d
  simpa only [pow_two, zero_mul, add_zero, neg_zero] using!
    (sq.mul ((d.const_mul (2*m)).const_sub 1)).neg

variable {m : ℝ}

lemma stationary_jet (hN : N ∈ News.sky)
    (hg : Coord.IsMetricAt 1 g (rim v N)) (hz : Stationary m g (rim v N)) :
    FirstJet level g v N 0 where
  sky := hN
  metric := hg
  diffL := differentiableAt_const _
  base := by
    filter_upwards [(continuous_rim.tendsto (v,N)).eventually hz] with y h hn X Y
    rw [h, aim_level, face_eq hn y.1, x_rim hn]
    simp only [pow_two, zero_mul, neg_zero, zero_sub, one_mul]
  radial {A B} hA hB s t := by
    have d := (((lapse_flat m).mul_const s).mul_const t).add_const (A ⬝ᵥ B)
    rw [zero_mul, zero_mul] at d
    simp only [rate, level, zero_dotProduct, zero_mul, zero_bil, mul_zero, add_zero]
    refine (d.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [(d_polar v N).continuousAt.eventually hz, gt_mem_nhds zero_lt_two] with u h hu
    rw [h, polar_dx hN hu hA, polar_dx hN hu hB, polar_da hN hu hA, polar_da hN hu hB,
      Kerr.x_polar _ hu hN, Kerr.polar_zero, Kerr.polar_zero,
      mul_zero, mul_zero, add_zero, sub_zero]

theorem stationary_read [News.Insignia.API] [CurvatureAPI] (m : ℝ)
    {p : Sky} {B : Bridge} {σ : News} (hu : p.2 ≠ 0) (hB : B.Good)
    (hg : Coord.IsMetricAt 1 g (event (here p))) (hz : Stationary m g (event (here p)))
    (ha : News.AngularAt σ (B.cast straight p)) :
    News.Insignia g B.scale (B.mark straight) σ (B.cast straight p) ↔
      B.aimed σ straight p = 0 := by
  rw [reading_cast hB sweep_straight hu (stationary_jet (n_sky hu) hg hz) isSymm_zero ha, pack_zero,
    eq_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Geometry
