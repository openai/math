module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Angles
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticBackdrop
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit

/-!
# Inner transport

Mq. We first work in the pulse frame. The metric there is negligibly
different in C¹ from the one used to build the phases. Differentiate
the eikonal equation, infer transport for each relevant near-null
frequency; transform this bound back to the ambient frame.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Damping Branching.Ultra SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.EAlg Filter Set MeasureTheory SmoothBranching.Ultra.Budget
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Topology ContDiff Interval

sb_fix_matrix

open Sky Matrix

lemma dot_ext {v w : V 4} (h : ∀ z, v ⬝ᵥ z = w ⬝ᵥ z) : v = w :=
  funext fun i => by simpa only [dotProduct_single_one] using h (Pi.single i 1)

lemma dot_T (v w : V 4) (A : Mat 4 4) :
    Aᵀ *ᵥ v ⬝ᵥ w = v ⬝ᵥ A *ᵥ w := by rw [mulVec_transpose, dotProduct_mulVec]

section
variable {G : Fabric} {x : V 4} {u : Scalar}

lemma grad_hess (h : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (grad u) x ∧
      ∀ a b, fderiv ℝ (grad u) x a ⬝ᵥ b = fderiv ℝ (grad u) x b ⬝ᵥ a := by
  have d := row.hasFDerivAt.comp x ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt
  change HasFDerivAt (grad u) _ x at d
  refine ⟨d.differentiableAt, fun a b => ?_⟩
  rw [d.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, row_dot] using
    (h.isSymmSndFDerivAt (by simp) a b)

/-- A nearly eikonal phase almost transports its gradient. -/
lemma eikonal (h : GoodAt G x) (hu : ContDiffAt ℝ 2 u x) :
    let k := grad u x
    force (fderiv ℝ G x) (v G x k) (v G x k) -
      fderiv ℝ (grad u) x ((2:ℝ) • v G x k) =
      -grad (fun y => P G y (grad u y)) x := by
  intro k
  let A := (met G x)⁻¹
  have dv := (grad_hess hu).1.hasFDerivAt
  have dm := mat.hasFDerivAt.comp x h.diff.hasFDerivAt
  have da := (differentiableAt_matrix_inv h.det).hasFDerivAt.comp x dm
  have d := (dotProductB.hasFDerivAt.comp x dv).clm_apply
    ((mulVecB.hasFDerivAt.comp x da).clm_apply dv)
  change HasFDerivAt (fun y => P G y (grad u y)) _ x at d
  refine dot_ext fun z => ?_
  rw [neg_dotProduct, grad_dot, d.fderiv, sub_dotProduct, force_apply,
    (grad_hess hu).2, dotProduct_smul]
  let B := mat (fderiv ℝ G x z)
  let w := fderiv ℝ (grad u) x z
  change bil B (A *ᵥ k) (A *ᵥ k) - 2 * (w ⬝ᵥ A *ᵥ k) =
    -(k ⬝ᵥ (A *ᵥ w + (fderiv ℝ (fun C : Mat 4 4 => C⁻¹) (met G x)) B *ᵥ k) + w ⬝ᵥ A *ᵥ k)
  have symm : Aᵀ = A := (met_symm G x).inv.eq
  rw [dotProduct_add, ← dot_T k w, symm, dotProduct_comm _ w, fderiv_matrix_inv h.det,
    bil_mulVec_left, bil_mulVec_right, symm, neg_mulVec, dotProduct_neg]
  unfold bil A
  ring

end

namespace Inset

open SmoothBranching.Rig.Phase

def base (k : Fabric) : Fabric := fun z => Pulse.mink + k z

variable [Zoom]

/-- Frame metric match at one point. `G` is already pulled back. -/
structure Model (G k : Hy Fabric) (U : Hy HalfPhase) (y : Hy (V 4)) : Prop where
  phase : ∃ p a, Strong p a k U
  loc : ‖y‖ ≲[poly] 1
  diff : Ev (DifferentiableAt ℝ G y)
  err : ‖G y - base k y‖ ≺[poly] 1
  err_der : ‖fderiv ℝ G y - fderiv ℝ (base k) y‖ ≺[poly] 1

variable [Early]

lemma rapid {x : Hy ℝ} (h : ∀ j : ℕ, x ≲[subp] b ^ j) : x ≺[poly] 1 := by
  apply b_huge.strict_poly_iff.mpr
  intro d hd
  obtain ⟨c, hc⟩ := std_zero_iff.mp hd
  obtain ⟨j, hj⟩ := exists_nat_gt c
  have s := h (j+1)
  simp only [pow_succ] at s
  have e : Ev (0 < b^j ∧ b⁻¹^d * b^j ≤ 1 ∧ 0 < b⁻¹^d) := by
    filter_upwards [hc, b_pos, show Ev (b < 1) by ugrow [b_tick] ] with _ hc hb hb'
    rw [Real.inv_rpow hb.le, hc]
    refine ⟨by positivity, (inv_mul_le_one₀ (by positivity)).mpr ?_, by positivity⟩
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hb hb'.le hj.le
  ugrow [e, s, b_tick]

section
variable {A B : Hy (Mat 4 4)}

lemma gray_mem (a : Gray A) {s} (hs : s ∈ 𝓝 (eta 4)) : Ev (A ∈ s) := by
  obtain ⟨δ, hδ, e⟩ := Metric.mem_nhds_iff.mp hs
  have h : Ev (A ∈ Metric.ball (eta 4) δ) := by
    have d : 1 ≲ δ := ⟨δ⁻¹, by positivity, .of_forall (by simp [abs_of_pos hδ, hδ.ne'])⟩
    have p : Ev (0 < δ) := .of_forall hδ
    simp only [Metric.mem_ball, dist_eq_norm]
    unfold Gray at a
    ugrow [a, d, p, b_tick]
  exact h.mono fun h => e h

lemma gray_det (a : Gray A) : Ev (A.det ≠ 0) :=
  gray_mem a ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds
    (show (eta 4).det ≠ 0 by simp [det_eta]))

lemma gray_compare (a : Gray A) (d : Gray B) : ‖A⁻¹ - B⁻¹‖ ≲ ‖A-B‖ := by
  obtain ⟨C, s, hs, h⟩ := (contDiffAt_matrix_inv (show (eta 4).det ≠ 0 by
    simp [det_eta])).exists_lipschitzOnWith
  have e : Ev (‖A⁻¹ - B⁻¹‖ ≤ C * ‖A-B‖) :=
    ((gray_mem a hs).and (gray_mem d hs)).mono fun e => h.norm_sub_le e.1 e.2
  ugrow [e, Ultra.Bound.const C]

lemma gray_inv (a : Gray A) : Gray A⁻¹ := by
  have t := gray_compare a (B := eta 4)
    (by unfold Gray; simp only [sub_self, norm_zero]; ugrow [])
  simp only [inv_eta] at t
  unfold Gray at *; ugrow [t, a]

lemma gray_norm (a : Gray A) : ‖A‖ ≲ 1 := by
  unfold Gray at a
  vgrow! [a, Ultra.Bound.const ‖eta 4‖, b_tick]

end

def blade (U : HalfPhase) (y : V 4) (h : Half) (n : V 3) := grad (U h n) y

namespace Model

variable {G k : Hy Fabric} {U : Hy HalfPhase} {y p : Hy (V 4)} {n : Hy (V 3)}
  {h : Hy Half} (a : Model G k U y)
include a

omit [Early] in
lemma width : Ev (1 ≤ M y) ∧ M y ≐[poly] 1 := by
  unfold M
  ugrow [a.loc, rad_tick y]

omit [Early] in
lemma diff_base : Ev (DifferentiableAt ℝ (base k) y) :=
  let ⟨_, _, p⟩ := a.phase
  (diff_of_jet (p.size a.loc)).mono fun h => h.const_add _

omit [Early] in
lemma mink : Gray (met (base k) y) := by
  obtain ⟨_, _, p⟩ := a.phase
  simp only [Gray, met, base, map_add, Pulse.mat_mink, add_sub_cancel_left]
  ugrow [map_size mat (k y), (p.size a.loc).val, a.width]

omit [Early] in
lemma mat_err : ‖met G y - met (base k) y‖ ≺[poly] 1 := by
  simp only [met, ← map_sub]
  ugrow [a.err, map_size mat (G y-base k y)]

lemma minkG : Gray (met G y) := by
  have e : Ev (met G y - eta 4 =
      met G y - met (base k) y + (met (base k) y - eta 4)) :=
    .of_forall (sub_add_sub_cancel ..).symm
  have m := a.mink
  unfold Gray at *
  vgrow [e, m, a.mat_err, b_tick, subp_poly]

lemma inv_err : ‖(met G y)⁻¹ - (met (base k) y)⁻¹‖ ≺[poly] 1 := by
  ugrow [gray_compare a.minkG a.mink, a.mat_err]

lemma good : Ev (GoodAt G y) :=
  (a.diff.and (gray_det a.minkG)).mono fun e => ⟨e.1, e.2⟩

lemma good_base : Ev (GoodAt (base k) y) :=
  (a.diff_base.and (gray_det a.mink)).mono fun e => ⟨e.1, e.2⟩

-- Edge and chart declared relative to model, rather than actual inverse metric.

lemma edge (hp : ‖p‖ ≐[subp] 1) (c : Ev (P G y p = 0)) :
    Edge (met (base k) y)⁻¹ p := by
  have e : Ev (bil ((met G y)⁻¹ - (met (base k) y)⁻¹) p p =
      -bil (met (base k) y)⁻¹ p p) := c.mono fun c => by
    rw [sub_bil, show bil (met G y)⁻¹ p p = 0 from c, zero_sub]
  refine ⟨hp, ?_⟩
  tempoB [e, hp, a.inv_err, bil_size ((met G y)⁻¹ - (met (base k) y)⁻¹) p p]

omit [Early] in
lemma chart (s : Side h y) : Chart (met (base k) y)⁻¹ (blade U y h) := by
  obtain ⟨_, _, u⟩ := a.phase
  refine ⟨fun hn => (u.small hn s a.loc).val.trans (by ugrow [a.width]), ?_,
    fun hn hm => u.angle hn hm s a.loc⟩
  intro n hn
  change eik k (U h n) y ≲[subp] b
  ugrow [(u.error hn s a.loc 1).val]

omit [Early] in
lemma cd (hn : On n) : Ev (ContDiffAt ℝ 2 (U h n) y) := by
  obtain ⟨_, _, u⟩ := a.phase
  filter_upwards [hn, u.cd 2] with _ hn e
  exact (e h n hn).contDiffAt

omit [Early] in
lemma grad_der (s : Side h y) (hn : On n) :
    ‖fderiv ℝ (grad (U h n)) y‖ ≲[subp] √b / M y := by
  obtain ⟨_, _, u⟩ := a.phase
  have t := (u.small hn s a.loc).fderiv.val
  unfold bend at t
  simpa only [fderiv_sub_const] using t

omit [Early] in
lemma base_der : ‖fderiv ℝ (base k) y‖ ≲[subp] √b / M y := by
  obtain ⟨_, _, u⟩ := a.phase
  unfold base
  simpa only [fderiv_const_add] using (u.size a.loc).fderiv.val

lemma ride (s : Side h y) (hn : On n) :
    let l : Hy (V 4) := blade U y h n
    let w : Hy (V 4) := v (base k) y l
    ‖force (fderiv ℝ (base k) y) w w - fderiv ℝ (grad (U h n)) y ((2:ℝ) • w)‖ ≺[poly] 1 := by
  intro l w
  obtain ⟨_, _, u⟩ := a.phase
  have r : ‖fderiv ℝ (eik k (U h n)) y‖ ≺[poly] 1 := rapid fun j => (u.error hn s a.loc j).fderiv.val
  have e : Ev (force (fderiv ℝ (base k) y) w w - fderiv ℝ (grad (U h n)) y ((2:ℝ) • w) =
      -row (fderiv ℝ (eik k (U h n)) y)) :=
    (a.good_base.and (a.cd (h := h) hn)).mono fun e => eikonal e.1 e.2
  vgrow [e, r, Ultra.Bound.const ‖row‖]

omit [Zoom] [Early] a in
lemma force_split (d e : Grad) (v w : V 4) (R : ℝ) :
    force d v v - R • R • force e w w =
      force (d-e) v v + force e (v-R • w) v + R • force e w (v-R • w) := by
  refine dot_ext fun z => ?_
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, force_apply, _root_.sub_apply, map_sub,
    sub_bil, bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right, smul_eq_mul]
  ring

/-- Hamiltonian cost of following one phase. Both the quadratic force
and transport on the phase gradient are insensitive to the small
angular slip. -/
lemma slip (s : Side h y) (hn : On n) (hp : ‖p‖ ≲[subp] 1)
    {R : Hy ℝ} (hr : R ≲[subp] 1)
    (hs : ‖p-R • blade U y h n‖ ≲[subp] span b) :
    ‖(H G (y, p)).2 - R • fderiv ℝ (grad (U h n)) y (H G (y, p)).1‖
      ≲[subp] b^(1.25:ℝ) / M y := by
  let l : Hy (V 4) := blade U y h n
  let v' : Hy (V 4) := v G y p
  let w : Hy (V 4) := v (base k) y l
  let d : Hy Grad := fderiv ℝ G y
  let e : Hy Grad := fderiv ℝ (base k) y
  have nw : ‖w‖ ≲[subp] 1 := by
    unfold w v
    ugrow [vec_size (met (base k) y)⁻¹ l, (a.chart s).freq hn, gray_norm (gray_inv a.mink)]
  have dw : ‖v'-R • w‖ ≲[subp] b^(0.75:ℝ) := by
    have eq : Ev (v'-R • w = ((met G y)⁻¹ - (met (base k) y)⁻¹) *ᵥ p +
        (met (base k) y)⁻¹ *ᵥ (p-R • l)) := by
      filter_upwards with _
      rw [sub_mulVec, mulVec_sub, mulVec_smul, sub_add_sub_cancel]
      rfl
    unfold span at hs
    vgrow [eq, vec_size ((met G y)⁻¹ - (met (base k) y)⁻¹) p, a.inv_err, hp, b_tick, subp_poly,
      vec_size (met (base k) y)⁻¹ (p-R • l), hs, gray_norm (gray_inv a.mink)]
  have nv : ‖v'‖ ≲[subp] 1 := by vgrow! [dw, hr, nw, b_tick]
  have f : ‖force d v' v' - R • R • force e w w‖ ≲[subp] b^(1.25:ℝ)/M y := by
    simp only [force_split]
    vgrow [force_size (d-e) v' v', force_size e (v'-R • w) v', force_size e w (v'-R • w),
      nw, dw, nv, a.err_der, a.base_der, hr, a.width, b_tick, subp_poly]
  let L : Hy (V 4 →L[ℝ] V 4) := fderiv ℝ (grad (U h n)) y
  have eq : Ev ((H G (y, p)).2 - R • L (H G (y, p)).1 =
      force d v' v' - R • R • force e w w +
        R • R • (force e w w - L ((2:ℝ) • w)) - R • L ((2:ℝ) • (v'-R • w))) := by
    filter_upwards [a.good] with _ h
    rw [H_force h, H_fst]
    change force d v' v' - R • L ((2:ℝ) • v') = _
    rw [smul_sub (2:ℝ), smul_comm (2:ℝ) R, map_sub, map_smul L R]
    simp only [smul_sub]
    abel
  have r := a.ride s hn
  simp only at r
  vgrow [eq, f, hr, dw, a.grad_der s hn, r, a.width, b_tick, subp_poly]

end Model

end Inset

open Inset SmoothBranching.Rig.Phase

/-! ## Frame change -/

structure Lens where
  origin : V 4
  E : Mat 4 4
  δ : ℝ

namespace Lens
open scoped SmoothBranching.Ultra.JGrow

section
variable (l : Lens)

def zoom (x : V 4) := l.δ⁻¹ • (l.E⁻¹ *ᵥ (x-l.origin))

def back (y : V 4) := l.origin + l.δ • (l.E *ᵥ y)

def k (p : V 4) := l.Eᵀ *ᵥ p

def draw (G : Fabric) (y : V 4) := Pulse.action l.E *ᵥ G (l.back y)

def pilot (s : Finset (V 3)) (U : HalfPhase) (h : Half) : Pilot :=
  ⟨s, l.E, fun x => blade U (l.zoom x) h⟩

lemma back_zoom (e : l.E.det ≠ 0) (d : l.δ ≠ 0) (x : V 4) :
    l.back (l.zoom x) = x := by
  rw [back, zoom, mulVec_smul, smul_inv_smul₀ d, mulVec_mulVec, mat_mul_inv e, one_mulVec,
    add_sub_cancel]

lemma back_der (y : V 4) :
    HasFDerivAt l.back (l.δ • mulVecB l.E) y :=
  ((mulVecB l.E).hasFDerivAt.const_smul l.δ).const_add l.origin

lemma zoom_der (x : V 4) :
    HasFDerivAt l.zoom (l.δ⁻¹ • mulVecB l.E⁻¹) x := by
  exact (((mulVecB l.E⁻¹).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const l.origin)).const_smul l.δ⁻¹)

lemma vel (G : Fabric) (y p : V 4) (e : l.E.det ≠ 0) :
    v (l.draw G) y (l.k p) = l.E⁻¹ *ᵥ v G (l.back y) p := by
  unfold v met draw k
  rw [Pulse.mat_action, inv_pull, mulVec_mulVec, mul_assoc, ← transpose_mul, mat_mul_inv e,
    transpose_one, mul_one, mulVec_mulVec]

lemma quad (G : Fabric) (y p : V 4) (e : l.E.det ≠ 0) :
    P (l.draw G) y (l.k p) = P G (l.back y) p := by
  change l.k p ⬝ᵥ v (l.draw G) y (l.k p) = _
  rw [vel _ _ _ _ e, k, dot_T, mulVec_mulVec, mat_mul_inv e, one_mulVec]
  rfl

lemma force_k {G : Fabric} {y : V 4} (p : V 4) (e : l.E.det ≠ 0)
    (h : GoodAt G (l.back y)) :
    (H (l.draw G) (y, l.k p)).2 = l.δ • l.k (H G (l.back y, p)).2 := by
  have d : DifferentiableAt ℝ (P G · p) (l.back y) :=
    (form p p).differentiableAt.comp _ ((differentiableAt_matrix_inv h.det).comp _
      (mat.differentiableAt.comp _ h.diff))
  have eq : (P (l.draw G) · (l.k p)) = (P G · p) ∘ l.back := funext fun _ => quad _ _ _ _ e
  refine dot_ext fun w => ?_
  rw [H_snd, H_snd, eq, neg_dotProduct, grad_dot, (d.hasFDerivAt.comp y (l.back_der y)).fderiv,
    smul_dotProduct, k, dot_T, neg_dotProduct, grad_dot, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, map_smul, smul_neg]
  rfl

lemma rescale_slip (s : Finset (V 3)) (U : HalfPhase) (h : Half) (n : V 3)
    {G : Fabric} {x : V 4} (p : V 4) (R : ℝ)
    (e : l.E.det ≠ 0) (d : l.δ ≠ 0) (hg : GoodAt G x)
    (hu : ContDiffAt ℝ 2 (U h n) (l.zoom x)) :
    let w := H (l.draw G) (l.zoom x, l.k p)
    l.k (H G (x, p)).2 - R • fderiv ℝ ((l.pilot s U h).blade n) (x, p) (H G (x, p)) =
      l.δ⁻¹ • (w.2 - R • fderiv ℝ (grad (U h n)) (l.zoom x) w.1) := by
  have t := (grad_hess hu).1.hasFDerivAt.comp (x, p)
    ((l.zoom_der x).comp (f := Prod.fst) (x, p) hasFDerivAt_fst)
  change HasFDerivAt ((l.pilot s U h).blade n) _ _ at t
  dsimp only
  rw [t.fderiv, force_k _ _ e (by rwa [back_zoom _ e d]), H_fst,
    vel _ _ _ _ e, back_zoom _ e d, smul_sub, inv_smul_smul₀ d, smul_comm _ R]
  congr 2
  change fderiv ℝ (grad (U h n)) (l.zoom x) (l.δ⁻¹ • (l.E⁻¹ *ᵥ (H G (x, p)).1)) = _
  rw [H_fst, mulVec_smul, map_smul]

end

/-! ## Ambient transport at a core point -/

def half (b : ℝ) (l : Lens) (s : Finset (V 3)) (U : HalfPhase) (h : Half) :=
  (l.pilot s U h).song b

variable [Zoom] [Depth]

structure Site (l : Hy Lens) (x : Hy (V 4)) (D : Hy ℝ) : Prop where
  E : ‖l.E‖ ≲[subp] 1
  det : Ev (l.E.det ≠ 0)
  inv : ‖l.E⁻¹‖ ≲[subp] 1
  rad : l.δ ≐[subp] r
  loc : ‖l.zoom x‖ ≲[poly] 1
  dist : M (l.zoom x) ≐[subp] D/r

structure Core (l : Hy Lens) (x : Hy (V 4)) (D : Hy ℝ)
    (G K : Hy Fabric) (U : Hy HalfPhase) (s : Hy (Finset (V 3))) : Prop extends Site l x D where
  net : Net s
  model : Model (l.draw G) K U (l.zoom x)

variable [Early] {l : Hy Lens} {x p : Hy (V 4)} {D : Hy ℝ}

namespace Site

variable (a : Site l x D)
include a

lemma dn : Ev (l.δ ≠ 0) := by ugrow [a.rad, r_pos]

omit [Early] in
lemma freq (p : Hy (V 4)) : ‖l.k p‖ ≐[subp] ‖p‖ := by
  have e : Ev (l.E⁻¹ᵀ *ᵥ (l.Eᵀ *ᵥ p) = p) := a.det.mono fun e => by
    rw [mulVec_mulVec, ← transpose_mul, mat_mul_inv e, transpose_one, one_mulVec]
  have u := vec_size l.Eᵀ p
  have v := vec_size l.E⁻¹ᵀ (l.Eᵀ *ᵥ p)
  simp only [norm_transpose] at u v
  unfold k
  vgrow [e, u, v, a.E, a.inv]

omit [Early] in
lemma plot : Plot poly 1 r l.zoom x := by
  have j : AllJetAt poly 1 (fun y : V 4 => (r/l.δ) • (l.E⁻¹ *ᵥ y)) 0 := by
    have m : AllJetAt poly 1 (fun _ : V 4 => l.E⁻¹) 0 := .const (by ugrow [a.inv, subp_poly])
    have y : AllJetAt poly 1 (fun z : V 4 => z) 0 := by jgrow []
    exact ((m.map mulVecB).clm_apply y).const_smul (c := r/l.δ) (B := 1) (by ugrow [a.rad, subp_poly])
      |>.mono (by ugrow [])
  refine ((AllJetAt.const a.loc).add j).congr ?_
  filter_upwards with _
  exact .of_forall fun y => by
    dsimp only [zoom]
    rw [add_sub_right_comm, mulVec_add, mulVec_smul, smul_add, smul_smul, inv_mul_eq_div]

end Site

variable {G K : Hy Fabric} {U : Hy HalfPhase} {s : Hy (Finset (V 3))} {h : Hy Half}

abbrev sky (l : Lens) (K : Fabric) (x : V 4) := (met (base K) (l.zoom x))⁻¹

namespace Core

variable (a : Core l x D G K U s)
include a

lemma gray : Gray (l.sky K x) := gray_inv a.model.mink

variable (hp : ‖p‖ ≐ 1)
include hp

lemma edge (hn : Ev (Future G x p)) : Edge (l.sky K x) (l.k p) := by
  refine a.model.edge (by ugrow [hp, a.toSite.freq p]) ?_
  filter_upwards [hn, a.det, a.toSite.dn] with _ hn e d
  rw [quad _ _ _ _ e, back_zoom _ e d, hn.1]

variable (side : Side h (l.zoom x))
include side

lemma ready : Pilot.Ready (l.pilot s U h) x p (l.sky K x) := by
  refine ⟨a.net, a.model.chart side, hp, a.E.mono subp_poly, ?_⟩
  intro n hn
  obtain ⟨_, _, u⟩ := a.model.phase
  have j := (u.small hn side a.loc).mono (B := 1) (by ugrow [a.model.width, b_tick])
  have j' : AllJetAt poly 1 (grad (U h n)) (l.zoom x) := by
    refine ((j.add (AllJetAt.const (c := tip n) (by ugrow [hn.tip]))).mono_budget subp_poly).congr ?_
    exact .of_forall (.of_forall fun _ => (sub_add_cancel ..).symm)
  exact a.toSite.plot.comp_left
    (j'.congr_point (.of_forall (by intro; simp)))

lemma size : l.half b s U h (x, p) ≲[subp] √b * r / D := by
  obtain ⟨_, _, u⟩ := a.model.phase
  refine (a.ready hp side).song_size ?_
  intro n hn
  exact (u.small hn side a.loc).val.trans (by ugrow [a.dist, a.model.width, r_pos])

lemma transport (hn : Ev (Future G x p)) (hg : Ev (GoodAt G x))
    (force : ‖(H G (x, p)).2‖ ≲[subp] √b/D)
    {F : Hy ℝ}
    (clock : F * l.k p 0 - l.k (H G (x, p)).2 0 ≲[subp] b^(1.25:ℝ)/D) :
    F + lie G (l.half b s U h) (x, p) ≲[subp] b^(1.25:ℝ)/D := by
  have edge := a.edge hp hn
  refine (a.ready hp side).transport a.gray edge force a.E clock ?_
  intro n nn R hs
  have r : R ≲[subp] 1 := by
    change l.k p 0 / blade U (l.zoom x) h n 0 ≲[subp] 1
    ugrow [edge.time a.gray, (a.model.chart side).time nn]
  have eq := (a.det.and (a.toSite.dn.and (hg.and (a.model.cd (h := h) nn)))).mono fun e =>
    rescale_slip l s U h n p R e.1 e.2.1 e.2.2.1 e.2.2.2
  simp only at eq
  change ‖l.k _ - _‖ ≲[subp] _
  vgrow [eq, a.model.slip side nn edge.freq.1 r hs, a.rad, a.dist, a.model.width, r_pos]

end Core

/-! ## Half phases and seam -/

def step (r : ℝ) (l : Lens) (x : V 4) :=
  Real.smoothTransition (((x 0-l.origin 0)/r + 1)/2)

def whole (b r : ℝ) (l : Lens) (s : Finset (V 3)) (U : HalfPhase) :=
  splice (l.step r) (l.half b s U .past) (l.half b s U .future)

omit [Zoom] [Depth] [Early] in
lemma homo (b r : ℝ) (l : Lens) (s : Finset (V 3)) (U : HalfPhase) :
    DegreeZero (l.whole b r s U) := by
  intro x k t hk ht
  simp only [whole, splice, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, half]
  rw [Pilot.homo _ _ hk ht, Pilot.homo _ _ hk ht]

abbrev Seam (l : Hy Lens) (x : Hy (V 4)) := Ev (|x 0 - l.origin 0| ≤ r)

structure Station (l : Hy Lens) (x : Hy (V 4)) (D : Hy ℝ) (G K : Hy Fabric)
    (U : Hy HalfPhase) (s : Hy (Finset (V 3)))
    (g h : Hy Fabric) (f : Hy Symbol) (w : Hy ℝ) : Prop extends Core l x D G K U s where
  scene : Scene 1 g G h f x w D
  past : Ev (x 0-l.origin 0 ≤ r) → Side Half.past (l.zoom x)
  future : Ev (-r ≤ x 0-l.origin 0) → Side Half.future (l.zoom x)
  low : Seam l x → b^(1.1:ℝ) ≲ r*w
  jump : ∃ (p : Hy Profile) (a : Hy ℝ), Strong p a K U ∧ a ≲[subp] √b ∧
    (Seam l x → ∀ n : Hy (V 3), On n →
      a^2 * pd 0 (Profile.phi p n) (l.zoom x) ≺[spare] r*w)
  force {p : Hy (V 4)} (hp : ‖p‖ ≐ 1) : ‖(H G (x, p)).2‖ ≲[subp] √b/D
  clock {p : Hy (V 4)} (hp : ‖p‖ ≐ 1) (hn : Ev (Future G x p)) :
    (lie G f (x, p) - lie g f (x, p)) * l.k p 0 - l.k (H G (x, p)).2 0
      ≲[subp] b^(1.25:ℝ)/D

lemma step_plot (e : Seam l x) : Plot Budget.base 1 r (l.step r) x := by
  let a : Hy ℝ := (x 0-l.origin 0)/r
  have small : a ≲ 1 := by unfold a; unfold Seam at e; ugrow [e, r_pos]
  have j : AllJetAt Budget.base 1 (fun z : V 4 => ((a+z 0)+1)/2) 0 := by jgrow [small]
  refine (j.comp_left (fixed_jet Real.smoothTransition.contDiff (by simp only [Pi.zero_apply]; ugrow [small]))).congr ?_
  filter_upwards [rp] with _ nr
  refine .of_forall fun y => ?_
  simp only [step, a, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [add_sub_right_comm, add_div _ _ r, mul_div_cancel_left₀ _ nr]

namespace Station

variable {g sh : Hy Fabric} {f : Hy Symbol} {w : Hy ℝ}
  (a : Station l x D G K U s g sh f w)
include a

lemma seam_offset (e : Seam l x) {n : Hy (V 3)} (hn : On n)
    (past : Side Half.past (l.zoom x)) (future : Side Half.future (l.zoom x)) :
    ‖offset (blade U (l.zoom x) .future) n - offset (blade U (l.zoom x) .past) n‖ ≲[subp] b ∧
    blade U (l.zoom x) .future n 0 - blade U (l.zoom x) .past n 0 ≺[spare] r*w := by
  obtain ⟨q, A, ph, amp, tax⟩ := a.jump
  obtain ⟨z, h⟩ := ph.jump hn future past a.loc
  change ‖bend U .future n (l.zoom x)-bend U .past n (l.zoom x)‖ ≲[subp] b ∧ _
  constructor
  · vgrow! [h, z, amp, b_tick]
  have c := tax e n hn
  have eq : Ev (blade U (l.zoom x) .future n 0 - blade U (l.zoom x) .past n 0 =
      (bend U .future n (l.zoom x)-bend U .past n (l.zoom x)-
        A^2 • grad (Profile.phi q n) (l.zoom x)) 0 +
        A^2 * pd 0 (Profile.phi q n) (l.zoom x)) := by
    filter_upwards with _; simp [blade, bend, grad]
  vgrow [h, c, eq, a.low e, b_tick, spare_mac, mac_subp]

variable (hp : ‖p‖ ≐ 1)
include hp

lemma mark_half (sd : Side h (l.zoom x)) : Mark 1 g G f (l.half b s U h) x p w := by
  constructor
  · refine (a.toCore.ready hp sd).song_jet.mono ?_
    tempoB [a.dist, a.model.width, a.scene.scale, r_pos]
  · tempoB [a.toCore.size hp sd, a.scene.low, r_pos]
  intro hn
  tempoB [a.scene.charge, a.scene.low, r_pos,
    a.toCore.transport hp sd hn a.scene.good.2 (a.force hp) (a.clock hp hn)]

lemma seam_song (e : Seam l x) (past : Side Half.past (l.zoom x)) (future : Side Half.future (l.zoom x))
    (cone : Ev (Future G x p)) :
    l.half b s U .future (x, p) - l.half b s U .past (x, p) ≺[spare] r*w := by
  have c := a.toCore
  have d := c.edge hp cone
  have t := c.ready hp past
  obtain ⟨n, hn, u⟩ := (t.full c.gray d).2
  obtain ⟨h, j⟩ := a.seam_offset e hn past future
  have hp' : wave (blade U (l.zoom x) .past n) - l.half b s U .past (x, p) ≲[subp] b^(1.25:ℝ) :=
    t.central c.gray d hn (by simp only [sub_self, norm_zero]; ugrow []) u
  have hf : wave (blade U (l.zoom x) .future n) - l.half b s U .future (x, p) ≲[subp] b^(1.25:ℝ) :=
    (c.ready hp future).central c.gray d hn h u
  have k := wave_near ((a.model.chart future).near hn) ((a.model.chart past).near hn)
  have eq : Ev (l.half b s U .future (x, p) - l.half b s U .past (x, p) =
      (wave (blade U (l.zoom x) .future n) - wave (blade U (l.zoom x) .past n)) -
      (wave (blade U (l.zoom x) .future n) - l.half b s U .future (x, p)) +
      (wave (blade U (l.zoom x) .past n) - l.half b s U .past (x, p))) := by
    filter_upwards with _; abel
  tempoB [eq, a.low e, hp', hf, j, k]

lemma mark : Mark 1 g G f (l.whole b r s U) x p w ∧
    l.whole b r s U (x, p) ≲[subp] √b*r/D := by
  by_cases e : Seam l x
  · have past := a.past (e.mono fun e => (abs_le.mp e).2)
    have future := a.future (e.mono fun e => (abs_le.mp e).1)
    refine ⟨a.scene.splice hp (by ugrow []) (step_plot e) (a.mark_half hp past)
      (a.mark_half hp future) (a.seam_song hp e past future), ?_⟩
    simp only [whole, splice, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
    ugrow [a.toCore.size hp past, a.toCore.size hp future, (step_plot e).value]
  obtain ⟨h, side, he⟩ : ∃ h : Hy Half, Side h (l.zoom x) ∧
      Ev (l.whole b r s U =ᶠ[𝓝 (x, p)] l.half b s U h) := by
    have c : Ev (Continuous (fun z : Space => z.1 0 - l.origin 0)) := by
      filter_upwards with _; fun_prop
    simp only [Seam, ← ev_not, not_le, lt_abs] at e
    rcases ev_or.mp e with e|e
    · refine ⟨_, a.future (by ugrow [e, r_pos]), ?_⟩
      filter_upwards [e, c, r_pos] with _ e c r0
      filter_upwards [c.continuousAt.eventually (lt_mem_nhds e)] with y hy
      have h : l.step r y.1 = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith [(one_lt_div r0).mpr hy])
      simp [whole, splice, h]
    · refine ⟨_, a.past (by ugrow [e, r_pos]), ?_⟩
      filter_upwards [e, c, r_pos] with _ e c r0
      filter_upwards [c.neg.continuousAt.eventually (lt_mem_nhds e)] with y hy
      have h : l.step r y.1 = 0 :=
        Real.smoothTransition.zero_of_nonpos (by
          change r < -(y.1 0-l.origin 0) at hy
          have j := (one_lt_div r0).mpr hy
          rw [neg_div] at j
          linarith)
      simp [whole, splice, h]
  exact ⟨(a.mark_half hp side).germ he, by ugrow [a.toCore.size hp side, he.mono (fun e => e.eq_of_nhds)]⟩

end Station
end Lens

/-!
# The vertex core

Mq. Verify the hypotheses of inner transport on each pulse core.
Match phase coordinates to annular coordinates, and pull the metric
to the phase frame. Compare the macroscopic clock near a site with
log frequency there. Concludes supply of escape symbols.
-/

open Lens

variable [Zoom] [Early]

lemma micro_move {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : Hy (V 4)} (hx : ‖x‖ ≐ 1) (m : ‖x-y‖ ≺[poly] 1)
    {f : Hy (V 4 → F)} (j : ∀ z : Hy (V 4), ‖z‖ ≐ 1 → AllJetAt subp 1 f z) :
    ‖f x - f y‖ ≺[poly] 1 := by
  let s : Hy (Set (V 4)) := Metric.closedBall x ‖x-y‖
  have h : Ev (∀ z ∈ s, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ b⁻¹) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    simp only [s, Metric.mem_closedBall, dist_eq_norm] at hz
    have a := j z (by vgrow! [hz, hx, m])
    exact (diff_of_jet a).and (by ugrow [a.fderiv.val, b_tick])
  have e : Ev (‖f x - f y‖ ≤ b⁻¹ * ‖x-y‖) := by
    filter_upwards [h] with _ h
    exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (h z hz).1) (fun z hz => (h z hz).2)
      (by simp [s, dist_eq_norm, norm_sub_rev]) (by simp [s])
  ugrow [e, m, b_tick]

variable [Depth]

structure Dock (l : Hy Lens) (x : Hy (V 4)) (D : Hy ℝ)
    (g G h : Hy Fabric) (f : Hy Symbol) (w : Hy ℝ) : Prop extends Site l x D where
  scene : Scene 1 g G h f x w D
  size : r*w ≲[subp] 1
  close : ‖x-l.origin‖ ≺[poly] 1

namespace Dock

variable {l : Hy Lens} {x p : Hy (V 4)} {g G h : Hy Fabric} {f : Hy Symbol}
  {D w : Hy ℝ}
  (a : Dock l x D g G h f w)
include a

lemma range : D ≐[poly] r := by
  have e : Ev (1 ≤ M (l.zoom x)) :=
    .of_forall (le_add_of_nonneg_right (rad_nonneg _))
  have m : M (l.zoom x) ≲[poly] 1 := by unfold M; ugrow [rad_tick (l.zoom x), a.loc]
  tempoB [a.dist, r_pos, e, m]

lemma Gval : ‖G x - h x - g l.origin‖ ≺[poly] 1 := by
  obtain ⟨_, _, m⟩ := a.scene.portrait
  have n := micro_move a.scene.loc a.close fun _ hz => (m.field_jet hz).mono_budget m.high
  have e : Ev (G x - h x - g l.origin = (G-g-h) x + (g x-g l.origin)) := by
    filter_upwards with _
    simp only [Pi.sub_apply]; abel
  vgrow [e, n, a.scene.cheap.val]

variable [Slow] [Deep]

lemma Gder : r * ‖fderiv ℝ G x - fderiv ℝ h x‖ ≺[poly] 1 := by
  have e : Ev (fderiv ℝ G x - fderiv ℝ h x =
      (fderiv ℝ G x - fderiv ℝ g x - fderiv ℝ h x) + fderiv ℝ g x) := by
    filter_upwards with _; abel
  vgrow [e, a.scene.residual, a.scene.field.fderiv.val, a.size, r_small, r_pos, subp_poly, poly_far]

lemma force (hp : ‖p‖ ≐ 1) : ‖(H G (x, p)).2‖ ≲[subp] √b/D := by
  let z : Hy (V 4) := v G x p
  have e : Ev ((H G (x, p)).2 = Exit.force (fderiv ℝ G x) z z) := a.scene.good.2.mono H_force
  vgrow! [e, force_size (fderiv ℝ G x) z z, a.Gder, a.scene.h_der, a.scene.Gvel
    (k := p) (by ugrow [hp]), a.range, b_tick, r_pos, subp_poly]

omit [Slow] [Deep] in
lemma back : Ev (l.back (l.zoom x) = x) :=
  (a.det.and a.toSite.dn).mono fun h => back_zoom _ h.1 h.2 _

omit [Slow] [Deep] in
lemma draw {g' : Hy Fabric} (d : Ev (DifferentiableAt ℝ g' x)) :
    Ev (HasFDerivAt (l.draw g')
      ((mulVecB (Pulse.action l.E)).comp
        ((fderiv ℝ g' x).comp (l.δ • mulVecB l.E))) (l.zoom x)) := by
  filter_upwards [a.back, d] with _ e d
  have m := ((show DifferentiableAt ℝ g' (l.back (l.zoom x)) by rwa [e]).hasFDerivAt.comp
    (l.zoom x) (l.back_der _))
  rw [e] at m
  exact (mulVecB (Pulse.action l.E)).hasFDerivAt.comp _ m

lemma core {K : Hy Fabric} {U : Hy HalfPhase} {s : Hy (Finset (V 3))}
    (ortho : Ev (pull (met g l.origin) l.E = eta 4))
    (bound : ‖Pulse.action l.E‖ ≲[subp] 1)
    (net : Sky.Net s)
    (phase : ∃ p t, Strong p t K U)
    (matchJet : AllJetAt poly r (l.draw h - K) (l.zoom x)) :
    Core l x D G K U s := by
  let y : Hy (V 4) := l.zoom x
  let B : Hy (_ →L[ℝ] _) := mulVecB (Pulse.action l.E)
  let J : Hy (_ →L[ℝ] _) := l.δ • mulVecB l.E
  have d := a.draw a.scene.diff.right.left
  have m := a.draw a.scene.diff.right.right
  have mB : ‖B‖ ≲[poly] 1 :=
    by unfold B; tempoB [bound, map_size mulVecB (Pulse.action l.E)]
  refine ⟨a.toSite, net, phase, a.loc, d.mono HasFDerivAt.differentiableAt, ?_, ?_⟩
  · have e : Ev (l.draw G y - base K y =
        B (G x - h x - g l.origin) + (l.draw h-K) y) := by
      filter_upwards [a.back, ortho] with _ b e
      have v : B (g l.origin) = Pulse.mink := by
        apply mat_injective
        rw [Pulse.mat_mink]
        change mat (Pulse.action l.E *ᵥ _) = _
        rw [Pulse.mat_action]
        exact e
      rw [map_sub, map_sub, v, Pi.sub_apply]
      unfold y Lens.draw Inset.base
      rw [b]
      change B (G x) - _ = _ + (B (h x) - _)
      abel
    change ‖l.draw G y - base K y‖ ≺[poly] 1
    vgrow [e, a.Gval, mB, matchJet.val, r_small, poly_far]
  obtain ⟨_, _, ph⟩ := phase
  have e : Ev (fderiv ℝ (l.draw G) y - fderiv ℝ (base K) y =
      B.comp ((fderiv ℝ G x - fderiv ℝ h x).comp J) + fderiv ℝ (l.draw h-K) y) := by
    unfold y
    filter_upwards [d, m, diff_of_jet (ph.size a.loc)] with _ d m dk
    unfold Inset.base
    rw [d.fderiv, fderiv_const_add, fderiv_sub m.differentiableAt dk, m.fderiv,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    unfold B J
    abel
  have mJ : ‖J‖ ≲[poly] r := by
    unfold J
    simp only [norm_smul]
    tempoB [map_size mulVecB l.E, a.rad, a.E]
  vgrow [e, mB, mJ, a.Gder, matchJet.fderiv.val, r_small, poly_far]

/-- Actual Hamilton derivative of the macroscopic clock versus
log-frequency cost in the pulse frame. -/
lemma clock {Y : Hy Field} (t : Clocked g Y f)
    (cav : ∀ δ : Hy ℝ, Ev (0 < δ) → δ ≐[spare] 1 → Ev (x ∈ cavity δ))
    {L : Hy ℝ} (len : L ≐[subp] 1)
    (axis : Ev (Y l.origin = L • (l.E *ᵥ tx 1 0)))
    (hp : ‖p‖ ≐ 1) (hn : Ev (Future G x p)) (time : l.k p 0 ≐[subp] 1) :
    (lie G f (x, p) - lie g f (x, p)) * l.k p 0 - l.k (H G (x, p)).2 0
      ≲[subp] b^(1.25:ℝ)/D := by
  let z : Hy Space := H G (x, p)
  have pp : ‖p‖ ≐[spare] 1 := by ugrow [hp]
  obtain ⟨δ, hδ, mδ, c⟩ := t.agrees
  have ag := c x p a.scene.loc hp (cav δ hδ mδ) (by
    tempoB [hn.mono (fun h => h.1), a.scene.quad_diff pp, a.scene.small])
  let e : Hy (V 4) := Y x-Y l.origin
  have err : ‖e‖ ≺[poly] 1 := micro_move a.scene.loc a.close fun _ h =>
    (t.jet h).mono_budget (spare_mac.trans mac_subp)
  let W : Hy ℝ := p ⬝ᵥ Y x
  have ax : Ev (∀ q, q ⬝ᵥ Y x = L * l.k q 0 + q ⬝ᵥ e) := by
    unfold e
    filter_upwards [axis] with _ h q
    rw [dotProduct_sub, h, dotProduct_smul, ← dot_T, k]
    rw [show tx 1 0 = (Pi.single 0 1 : V 4) by ext i; refine Fin.cases ?_ ?_ i <;> simp]
    rw [dotProduct_single_one, smul_eq_mul, add_sub_cancel]
  have freq : W ≐[subp] 1 := by unfold W; tempoB [ax.all p, dot_size p e, hp, err, time, len]
  have nz : Ev (p ⬝ᵥ Y x ≠ 0) := by ugrow [freq]
  have j := t.jet a.scene.loc
  have eq : Ev ((lie G f (x, p) * l.k p 0 - l.k z.2 0) * W =
      (z.2 ⬝ᵥ e + p ⬝ᵥ fderiv ℝ Y x z.1)*l.k p 0 - l.k z.2 0 * (p ⬝ᵥ e)) := by
    filter_upwards [ag, nz, diff_of_jet j, ax] with _ ag n dy ax
    simp only [Real.log_abs] at ag
    have h := ((((dotProductB.hasFDerivAt.comp (x, p) hasFDerivAt_snd).clm_apply
      (dy.hasFDerivAt.comp (f := Prod.fst) (x, p) hasFDerivAt_fst)).log n).congr_of_eventuallyEq ag)
    rw [sub_mul, mul_right_comm (lie ..), lie, h.fderiv]
    change W⁻¹ * ((p ⬝ᵥ fderiv ℝ Y x z.1) + z.2 ⬝ᵥ Y x) * W * _ - _ * (p ⬝ᵥ Y x) = _
    rw [mul_right_comm W⁻¹, inv_mul_cancel₀ (show W ≠ 0 from n), ax z.2, ax p]
    ring
  have n : ‖z.1‖ ≲[subp] 1 := by simp only [z, H_fst, norm_smul]; ugrow [a.scene.Gvel pp]
  have h : lie G f (x, p) * l.k p 0 - l.k z.2 0 ≺[poly] 1/D := by
    vgrow [eq, freq, a.force hp, a.toSite.freq z.2, time, n, j.fderiv.val,
      dot_size z.2 e, dot_size p e, dot_size p (fderiv ℝ Y x z.1), err, hp,
      spare_mac, mac_subp, subp_poly, a.range, b_tick, r_pos, r_small, poly_far]
  have e : Ev ((lie G f (x, p)-lie g f (x, p)) * l.k p 0 - l.k z.2 0 =
      lie G f (x, p) * l.k p 0 - l.k z.2 0 - lie g f (x, p) * l.k p 0) := by
    filter_upwards with _; rw [sub_mul, sub_right_comm]
  tempo [h, e, time, a.scene.lie_g pp, a.range]

end Dock

/-! ## At a site -/

variable [Bench]

def scale (d : Kit) (j : ℤ) (i : Lift) := 2^(-j) * (d.vertex i).L

def lens (d : Hy Kit) (j : Hy ℤ) (i : Hy Lift) : Hy Lens :=
  ⟨hub d j i, (d.vertex i).E, scale d j i * r⟩

omit [Early] [Bench] in
lemma lens_draw (d : Hy Kit) (j : Hy ℤ) (i : Hy Lift) (h : Hy Fabric) :
    Ev ((lens d j i).draw (recenter j h) = Optic.inFrame r (d.vertex i) h) := by
  filter_upwards with _
  funext y
  simp only [lens, draw, Optic.inFrame, recenter_apply, Lens.back, hub, dy, smul_add, smul_smul,
    scale, _root_.zpow_neg, ← mul_assoc, mul_inv_cancel₀ (show (2:ℝ)^j ≠ 0 by positivity), one_mul, one_smul]

omit [Zoom] [Early] [Depth] [Bench] in
lemma lift_axis (d : Kit) (p : ℕ) (j : ℤ) (i : Lift)
    (hp : p ∣ d.period) (he : ∀ x ∈ X, d.Y (dy p x) = dy p (d.Y x))
    (vx : (d.v i.1).x ∈ X)
    (ax : d.Y (d.v i.1).x = (d.v i.1).L • ((d.v i.1).E *ᵥ tx 1 0)) :
    Hat j d.Y (hub d j i) = scale d j i • ((d.vertex i).E *ᵥ tx 1 0) := by
  let k := i.2 * (d.period:ℤ)
  change Hat j d.Y (dy (-j) (dy k (d.v i.1).x)) = _
  have e : Hat j d.Y = Hat (j-k) d.Y := by
    obtain ⟨u, hu⟩ := hp
    have m := (Hat_periodic he).int_mul (i.2 * u) (j-k)
    rwa [Int.cast_id, show i.2 * u * p = k by unfold k; rw [hu, Nat.cast_mul]; ring,
      sub_add_cancel] at m
  rw [e, Hat_eq _ _ (dy_mem _ (dy_mem _ vx)), ← dy_add,
    ← dy_add, show j-k + -j+k = 0 by omega, dy_zero, ax]
  change dy (-(j-k)) _ = (2^(-j) * (2^k * (d.v i.1).L)) • ((d.v i.1).E *ᵥ _)
  rw [dy, smul_smul, show -(j-k) = -j+k by omega, zpow_add₀ (by norm_num), mul_assoc]

structure NearHub (d : Hy Kit) (j : Hy ℤ) (i : Hy Lift) (x : Hy (V 4)) : Prop where
  input : Input.Strong d
  big : Ev (d.big i)
  spot : Ev (x ∈ spotBand)
  close : ‖x-hub d j i‖ ≲[poly] r

variable {d : Hy Kit} {j : Hy ℤ} {i : Hy Lift} {x : Hy (V 4)}

namespace NearHub

variable (a : NearHub d j i x)
include a

section
omit [Early]

lemma has : Ev (d.has i) := a.big.mono fun h => h.1

lemma foundation : Optic.Foundation d := a.input.toFoundation

lemma ortho :
    Ev (pull (met (recenter j d.g) (lens d j i).origin) (lens d j i).E = eta 4) := by
  simp only [lens, hub, met, recenter_apply, dy_dy_neg]
  exact (a.foundation.vg a.has).mono Vertex.Good.pull

lemma chamber : Ev (hub d j i ∈ Rig.cavity Bench.cabin) := by
  filter_upwards [a.input.cavity, a.has] with _ c h
  exact cavity_dy _ (cavity_dy _ (c _ h))

lemma axis :
    Ev (Hat j d.Y (lens d j i).origin =
      scale d j i • ((lens d j i).E *ᵥ tx 1 0)) := by
  obtain ⟨_, _, _, m⟩ := a.input.mirror
  filter_upwards [a.input.cavity, a.has, m.period, m.old_Yecho, a.input.clock] with _ c h p e v
  exact lift_axis _ _ _ _ p.2 e (cavity_mem (c _ h)) (v _ h)

end

lemma action : ‖Pulse.action (lens d j i).E‖ ≲[subp] 1 :=
  let ⟨_, h⟩ := NearStd.of_bounded (a.foundation.frame _ a.has)
  have c : ContDiff ℝ 0 Pulse.action :=
    contDiff_iff_contDiffAt.mpr fun _ =>
      contDiffWithinAt_univ.mp (Pulse.smooth_action contDiffWithinAt_id)
  (h.map_const c.continuous).bound_norm.mono mac_subp

omit [Early] in
lemma scale_pos : Ev (0 < scale d j i) :=
  (a.foundation.vg a.has).mono fun v => mul_pos (by positivity) v.pos

variable [Slow] [Deep]

lemma tiny : ‖x-hub d j i‖ ≺[poly] 1 := by tempo [a.close]

lemma deck_mem : Ev (i ∈ deck d j) :=
  mem_near a.foundation a.spot a.has (by ugrow [a.tiny])

lemma norm_hub : ‖hub d j i‖ ≐ 1 := by
  vgrow! [norm_spot a.spot, a.tiny]

lemma len : scale d j i ≐[subp] 1 := by
  have e : Ev (rad (hub d j i) = 2^(-j) * rad (d.vertex i).x) := .of_forall (rad_dy ..)
  unfold scale
  tempoB [rad_tick (hub d j i), a.norm_hub, e, a.foundation.length _ a.has]

lemma site : Site (lens d j i) x (gap d j x) := by
  let l : Hy Lens := lens d j i
  have basis := a.foundation.basis a.has
  have E : ‖l.E‖ ≲[subp] 1 := basis.bound.mono mac_subp
  have I : ‖l.E⁻¹‖ ≲[subp] 1 := basis.inv_bound.mono mac_subp
  have det : Ev (l.E.det ≠ 0) := basis.actual.mono fun h => h.det
  have δ : l.δ ≐[subp] r := by change scale d j i * r ≐[subp] r; ugrow [a.len]
  let z : Hy (V 4) := x-hub d j i
  have zoom : ‖l.zoom x‖ ≐[subp] ‖z‖/r := by
    have e : Ev (z = l.E *ᵥ (l.E⁻¹ *ᵥ z)) := det.mono fun h => by
      rw [mulVec_mulVec, mat_mul_inv h, one_mulVec]
    change ‖l.δ⁻¹ • (l.E⁻¹ *ᵥ z)‖ ≐[subp] _
    simp only [norm_smul]
    vgrow [δ, r_pos, vec_size l.E⁻¹ z, I, e, vec_size l.E (l.E⁻¹ *ᵥ z), E]
  refine ⟨E, det, I, δ, by tempo [zoom, a.close], ?_⟩
  unfold M
  ugrow [gap_match a.input a.spot a.big a.tiny, r_pos, rad_tick (l.zoom x), zoom]

lemma side (h : Half)
    (t : Ev (-h.sign * (x 0 - (lens d j i).origin 0) ≤ r)) :
    Side h ((lens d j i).zoom x) := by
  let l : Hy Lens := lens d j i
  refine ⟨l.E 0, a.foundation.temporal a.has, ?_⟩
  have e : Ev (0 ≤ max 0 (-h.sign * (l.E 0 ⬝ᵥ l.zoom x)) ∧
      max 0 (-h.sign * (l.E 0 ⬝ᵥ l.zoom x)) * l.δ ≤ r ∧ 0 < l.δ) := by
    filter_upwards [a.site.det, t, a.scale_pos, r_pos] with _ det t s r
    have p : 0 < l.δ := mul_pos s r
    have z : l.δ * (l.E 0 ⬝ᵥ l.zoom x) = x 0-l.origin 0 := by
      have u := congrFun (back_zoom l det p.ne' x) 0
      rw [← u]
      exact (add_sub_cancel_left ..).symm
    refine ⟨le_max_left .., ?_, p⟩
    cases max_choice 0 (-h.sign * (l.E 0 ⬝ᵥ l.zoom x)) with
    | inl h => rw [h, zero_mul]; exact r.le
    | inr h => rw [h, mul_assoc, mul_comm _ l.δ, z]; exact t
  ugrow [e, a.site.rad]

lemma cavity [Bench.Brief] (δ : Hy ℝ) (p : Ev (0 < δ)) (v : δ ≐[spare] 1) :
    Ev (x ∈ Rig.cavity δ) := by
  let y : Hy (V 4) := hub d j i
  have e : Ev (y 0 < 0 ∧ rad (sp y) < Bench.cabin * |y 0|) := a.chamber
  have eq : Ev (sp (x-y) = sp x-sp y ∧ x 0 = (x-y) 0 + y 0) := by
    filter_upwards with _; simp [sp_sub]
  change Ev (x 0 < 0 ∧ rad (sp x) < δ * |x 0|)
  vgrow! [e, eq.left, eq.right, Sky.parts y, a.norm_hub, rad_tick (sp y),
    Sky.parts (x-y), a.tiny, rad_tick (sp x), Bench.cabin_small, p, v, spare_mac, mac_subp, subp_poly]

end NearHub

variable [Slow] [Deep] [Bench.Brief]
  {G h : Hy Fabric} {f : Hy Symbol} {s : Hy Tiles}
  {K : Hy (ℕ → Fabric)} {U : Hy (ℕ → HalfPhase)}

namespace Bundle

variable (a : Bundle d G h f s K U)
include a

lemma station {t : Hy (Finset (V 3))} (nt : Sky.Net t)
    (c : NearHub d j i x) :
    Station (lens d j i) x (gap d j x) (recenter j G) (K i.1) (U i.1) t
      (recenter j d.g) (recenter j h) (F j f) (bill s j x) := by
  let l : Hy Lens := lens d j i
  have dock : Dock l x (gap d j x) (recenter j d.g) (recenter j G)
      (recenter j h) (F j f) (bill s j x) :=
    ⟨c.site, a.scene j c.spot, a.size j x, c.tiny⟩
  have ph := a.phase i.1 c.has
  have model : Core l x (gap d j x) (recenter j G) (K i.1) (U i.1) t :=
    dock.core c.ortho c.action nt ⟨_, _, ph⟩
      ((a.shell.inner i c.big (l.zoom x) c.site.loc).congr
        ((lens_draw d j i h).mono fun e => .of_forall fun _ => by dsimp only [l]; rw [e]))
  refine ⟨model, dock.scene, ?_, ?_, a.seam_low j x c.deck_mem,
    ⟨_, _, ph, ?_, ?_⟩, fun hp => dock.force hp, ?_⟩
  · intro t
    exact c.side _ (by simpa [Half.sign] using t)
  · intro t
    exact c.side _ (t.mono fun h => by rw [Half.sign, neg_one_mul]; exact neg_le.mp h)
  · unfold Kit.strongAmp
    ugrow [a.input.amp (i := i.1) c.has]
  · intro e n hn
    exact a.seam j x c.has c.deck_mem e n hn _
  · intro p hp hn
    exact dock.clock (a.canvas.clocked j) c.cavity c.len c.axis hp hn
      ((model.edge hp hn).time model.gray)

lemma accepted : Accepted d G f s := by
  obtain ⟨t, nt⟩ := Sky.net_exists
  apply a.accept (e := fun j i =>
    Lens.whole b r ⟨hub d j i, (d.vertex i).E, scale d j i * r⟩ t (U i.1))
  constructor
  · intros
    apply Eventually.of_forall
    intro _
    exact Lens.homo ..
  intro j i hi x k hx hk close
  exact (a.station nt ⟨a.input, hi, hx, close⟩).mark hk

end Bundle

end

section
open SmoothBranching SmoothBranching.Rig

theorem supply [Damping.EscapeAPI] : Supply where
  weak hd := supplyWeak hd
  strong hd := by
    intro g h base echo k shell outer H phases
    exact strong_of_accept hd base echo shell outer phases (fun _ _ _ => Bundle.accepted)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Exit.supply

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit
