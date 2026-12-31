module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Fiber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabLaserFastJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Fiber geometry and prolongation of the wave equation

The exterior acceleration as a change of variables from
`EAlg.Reduced.form`. First, the quasilinear and variational aspects.
Then, how its underlying geometry interacts with the change.
For both, here we work abstractly in the frame/parameters, before
specializing to fields in particular chambers. Internal to the proofs
of the Bank contracts. In order:

* `smooth` and related lemmas: sound domain of the equation;
* `change_frame`: by homogeneity, the fiber prolongation computes the
  actual equation;
* `fastQuad_transfer`: conversion of collinear interaction coefficients
  (we use only the top-weight part of the change);
* `lc_frame`: change for the linearization;
* `del_eq`, `restored`, `vary_args`: tools for also tracking single-phase
  waves through such changes;
* `Transition`, `coat_transition`: TT and stress calculations;
* `aligned`: how to get an exactly affine change;
* `back_square`: acceleration to Cartesian stress.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build

set_option autoImplicit false

public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothAt

open _root_.Matrix WJ House
open EAlg hiding polar polar_cd
open Render (VField)
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10
local notation "G" => Ten ℝ

open _root_.Filter
open scoped Topology
open Prolong Function

local notation "Z" => Param × G
local notation "D" => (Fin 4 → G)
local notation "Cd" => ContDiffAt ℝ ∞

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-! ## Smooth domain -/

theorem decode_cd {c : E → Cell} {u : E → G} (hc : Cd c x) (hu : Cd u x) :
    Cd (fun t => decode (c t) (u t)) x := by
  unfold decode
  smooth_at

theorem decode_zero (c) : decode c 0 = c.1 := by simp [decode]

theorem gradDecode_mv (c u v) :
    gradDecode c u *ᵥ v = fderiv ℝ (decode c) u v :=
  samples_mulVec _ (map_add _) (map_smul _) _

theorem gradDecode_cd {c : E → Cell} {u : E → G} (hc : Cd c x) (hu : Cd u x) :
    Cd (fun t => gradDecode (c t) (u t)) x := by
  have d : Cd (fun t => fderiv ℝ (decode (c t)) (u t)) x :=
    ContDiffAt.fderiv (f := fun t => decode (c t))
      (decode_cd (hc.comp _ contDiffAt_fst) contDiffAt_snd) hu le_rfl
  exact samples_cd (fun _ => d.clm_apply contDiffAt_const)

theorem gradDecode_zero (c) : gradDecode c 0 = 1 := by
  apply ext_mulVec
  intro v
  rw [one_mulVec, gradDecode_mv]
  have l := Varies.line 0 v
  have d : Cd (decode c) 0 := decode_cd contDiffAt_const contDiffAt_id
  have q := (Varies.const c.2).dot l
  have e := q.map' (Real.hasDerivAt_exp _).hasFDerivAt
  have hi := e.smul ((Varies.const c.1).add (l.sub (q.smul (Varies.const c.1))))
  refine ((l.map (d.differentiableAt (by decide))).unique hi).trans ?_
  simp

theorem localMetric_cd {f : E → Frame} {u : E → G} (hf : Cd f x) (hu : Cd u x) :
    Cd (fun t => localMetric (f t) (u t)) x := by
  unfold localMetric pull
  smooth_at [decode_cd]

theorem encode_cd {f : E → Frame} {u : E → G} (hf : Cd f x) (hu : Cd u x)
    (h : Sliced (localMetric (f x) (u x))) : Cd (fun t => encode (f t) (u t)) x :=
  Reduced.encode_cd (localMetric_cd hf hu) (Reduced.sliced_entry h).ne'

theorem link_mv (f u v) :
    link f u *ᵥ v = fderiv ℝ (encode f) u v :=
  samples_mulVec _ (map_add _) (map_smul _) _

theorem link_cd {f : E → Frame} {u : E → G} (hf : Cd f x) (hu : Cd u x)
    (h : Sliced (localMetric (f x) (u x))) : Cd (fun t => link (f t) (u t)) x := by
  have d : Cd (fun t => fderiv ℝ (encode (f t)) (u t)) x :=
    ContDiffAt.fderiv (f := fun t => encode (f t))
      (encode_cd (hf.comp _ contDiffAt_fst) contDiffAt_snd h) hu le_rfl
  exact samples_cd (fun _ => d.clm_apply contDiffAt_const)

theorem lapse_cd {ξ : E → X} {g : E → G} (hξ : Cd ξ x) (hg : Cd g x)
    (h : Sliced (mat (g x))) : Cd (fun t => lapse (ξ t) (g t)) x := by
  unfold lapse bil
  smooth_at
  exact h.det_ne

theorem den_cd {q : E → Charge} {g : E → G} (hq : Cd q x) (hg : Cd g x)
    (h : Sliced (mat (g x))) : Cd (fun t => den (q t) (g t)) x := by
  unfold den
  smooth_at [lapse_cd]
  exact h

theorem backing_cd {c : E → Cell} {q : E → Charge} {u : E → G}
    (hc : Cd c x) (hq : Cd q x) (hu : Cd u x)
    (h : Sliced (mat (decode (c x) (u x)))) :
    Cd (fun t => backing (c t) (q t) (u t)) x := by
  unfold backing
  smooth_at [den_cd, dewitt_cd, gradDecode_cd, decode_cd]
  · exact h
  · exact h.det_ne

section

variable {p : E → Param}

theorem val_cd (hp : Cd p x) : Cd (fun t => (p t).val) x := hp

theorem jet_cd (hp : Cd p x) : Cd (fun t => (p t).jet) x :=
  (val_cd hp).fst

theorem frame_cd (hp : Cd p x) : Cd (fun t => (p t).frame) x :=
  (val_cd hp).fst.fst.fst

theorem cell_cd (hp : Cd p x) : Cd (fun t => (p t).cell) x :=
  (val_cd hp).fst.fst.fst.fst

theorem time_cd (hp : Cd p x) : Cd (fun t => (p t).time) x :=
  (val_cd hp).snd.fst.fst

theorem charge_cd (hp : Cd p x) : Cd (fun t => (p t).charge) x :=
  (val_cd hp).snd.fst.snd

theorem canon_cd (hp : Cd p x) : Cd (fun t => (p t).canon) x :=
  (val_cd hp).snd.snd

variable {u : E → Ten ℝ}

theorem ratio_cd (hp : Cd p x) (hu : Cd u x) (h : Sound (p x) (u x)) :
    Cd (fun t => ratio (p t) (u t)) x := by
  unfold ratio
  smooth_at [lapse_cd, time_cd, decode_cd, cell_cd, den_cd, charge_cd]
  · exact h.cart
  · exact h.den_pos.ne'

theorem via_cd (hp : Cd p x) (hu : Cd u x) (h : Sound (p x) (u x)) :
    Cd (fun t => via (p t) (u t)) x := by
  unfold via
  smooth_at [ratio_cd, link_cd, frame_cd]
  · exact h
  · exact h.sliced
  · exact h.det

end

theorem ratio_pos {p u} (s : Sound p u) : 0 < ratio p u :=
  div_pos s.time_pos s.den_pos

theorem via_det {p u} (s : Sound p u) : (via p u).det ≠ 0 := by
  rw [via, det_smul, det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero (pow_ne_zero _ (ratio_pos s).ne') (inv_ne_zero s.det)

theorem isOpen_sound : IsOpen { z : Z | Sound z.1 z.2 } := by
  refine isOpen_iff_mem_nhds.mpr (fun z (s : Sound z.1 z.2) => ?_)
  change ∀ᶠ z' in 𝓝 z, Sound z'.1 z'.2
  have a : Cd Prod.fst z := contDiffAt_fst
  have b : Cd Prod.snd z := contDiffAt_snd
  have hc := decode_cd (cell_cd a) b
  have hl := lapse_cd (time_cd a) hc s.cart
  have hd := den_cd (charge_cd a) hc s.cart
  have hk := link_cd (frame_cd a) b s.sliced
  filter_upwards [
    ((mat.contDiff.contDiffAt.comp z hc).continuousAt.tendsto.eventually_sliced s.cart
      (.of_forall fun _ => isSymm_mat _)),
    ((localMetric_cd (frame_cd a) b).continuousAt.tendsto.eventually_sliced s.sliced
      (.of_forall fun _ => (isSymm_mat _).pull _)),
    hk.matrix_det.continuousAt.eventually_ne s.det,
    hl.continuousAt.tendsto.eventually (lt_mem_nhds s.time_pos),
    hd.continuousAt.tendsto.eventually (lt_mem_nhds s.den_pos)]
    with z h i j k l using ⟨h, i, j, k, l⟩

/-! ## Smoothness of the prolonged change and wave coefficients -/

private theorem LH_cd {z : E → Z} (hz : Cd z x) (h : Sound (z x).1 (z x).2) :
    Cd (fun t => L (z t)) x ∧ Cd (fun t => H (z t)) x := by
  have h₀ : Cd (uncurry encode) ((z x).1.frame, (z x).2) :=
    encode_cd contDiffAt_fst contDiffAt_snd h.sliced
  have h₁ := h₀.fderiv_right (m := ∞) le_rfl
  have h₂ := h₁.fderiv_right (m := ∞) le_rfl
  have i := (frame_cd hz.fst).prodMk hz.snd
  exact ⟨h₁.comp x i, h₂.comp x i⟩

private theorem both_cd {p : E → Param} {s : E → ℝ} {d : E → D}
    (hp : Cd p x) (hs : Cd s x) (hd : Cd d x) (i) :
    Cd (fun t => both (p t) (s t) (d t) i) x := by
  unfold both
  smooth_at [jet_cd]

private theorem push_cd {z : E → Z} {s : E → ℝ} {d : E → D} {g : E → Hess G}
    (hz : Cd z x) (hs : Cd s x) (hd : Cd d x) (hg : Cd g x) (h : Sound (z x).1 (z x).2) :
    Cd (fun t => push (z t) (s t) (d t) (g t)) x := by
  obtain ⟨hL, hH⟩ := LH_cd hz h
  unfold push
  smooth_at [encode_cd, frame_cd, both_cd, jet_cd]
  exact h.sliced

private theorem rhs_cd {z : E → Z} {d : E → ℝ × D}
    (hz : Cd z x) (hd : Cd d x) (h : Sound (z x).1 (z x).2) :
    Cd (fun t => rhs (z t) (d t)) x := by
  unfold rhs
  have j := (canon_cd hz.fst).prodMk (push_cd hz hd.fst hd.snd (contDiffAt_const (c := 0)) h)
  refine (via_cd hz.fst hz.snd h).matrix_mulVec ?_
  exact QForm.Smooth.resid (Reduced.qform_smooth h.good) hd.fst j

private theorem polar_cd {z : Z} (h : Sound z.1 z.2) : Cd polar z := by
  unfold polar
  apply SmoothAt.real_smul contDiffAt_const
  refine ContDiffAt.fderiv (f := fun w => fderiv ℝ (rhs w)) (g := fun _ => 0)
    ?_ contDiffAt_const le_rfl
  refine ContDiffAt.fderiv (f := fun w : (Param × G) × ℝ × D => rhs w.1) (g := Prod.snd)
    ?_ contDiffAt_snd le_rfl
  exact rhs_cd contDiffAt_fst.fst contDiffAt_snd h

open ContinuousLinearMap in
theorem smooth {p u} (h : Sound p u) : qform.Smooth (p, u) := by
  have a : Cd Prod.fst (p, u) := contDiffAt_fst
  have b : Cd Prod.snd (p, u) := contDiffAt_snd
  let v : ℝ × D := (1, 0)
  let i := inr ℝ ℝ D
  have d := polar_cd (z := (p, u)) h
  have dv := d.clm_apply (contDiffAt_const (c := v))
  refine ⟨?_, dv.clm_apply (contDiffAt_const (c := v)), ?_, ?_⟩
  · exact (ratio_cd a b h).smul (Reduced.psym_cd
      (encode_cd (frame_cd a) b h.sliced) h.good)
  · exact (dv.add ((contDiffAt_const (c := apply ℝ G v)).clm_comp d)).clm_comp
      (contDiffAt_const (c := i))
  · let e := (compL ℝ D (ℝ × D) G).flip i
    exact ((contDiffAt_const (c := e)).clm_comp d).clm_comp (contDiffAt_const (c := i))

/-! ## Prolonged equation -/

-- Homogeneity identifies the prolonged RHS with its Taylor quadratic.

private theorem quadratic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ∀ x, Cd f x)
    (hq : ∀ (s : ℝ) x, f (s • x) = s ^ 2 • f x) (d : E) :
    (2⁻¹ : ℝ) • (fderiv ℝ (fderiv ℝ f) 0 d d) = f d := by
  have df (s : ℝ) : fderiv ℝ f (s • d) d = (2 * s) • f d := by
    have l := Varies.line s 1
    have a := (l.smul (Varies.const d)).map ((hf _).differentiableAt (by decide))
    have b := (l.smul l).smul (Varies.const (f d))
    have h := a.unique (b.congr (.of_forall fun t => by simp only [hq, sq, smul_eq_mul]))
    simpa only [smul_zero, add_zero, one_smul, smul_eq_mul, mul_one, one_mul, two_mul] using h
  have h := (hf 0).fderiv_right (m := ∞) le_rfl
  have a := ((Varies.line 0 d).map (h.differentiableAt (by decide))).apply_const d
  have b := Varies.line 0 ((2 : ℝ) • f d)
  have e := a.unique (b.congr (.of_forall fun t => by
    dsimp only; rw [zero_add, zero_add, df, smul_smul, mul_comm t]))
  rw [e, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem push_scale (z) (t s : ℝ) (d) :
    push z (t * s) (t • d) 0 = scaleJ t (push z s d 0) := by
  have b (i) : both z.1 (t * s) (t • d) i = t • both z.1 s d i := by
    rw [both, both, mul_smul]; rfl
  rw [push, scaleJ, push]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · dsimp only
    rw [b, map_smul]; rfl
  · simp only [b, map_smul, _root_.smul_apply, Pi.zero_apply,
      Pi.smul_apply, mul_pow, smul_smul, ← sq]
    rw [smul_add, ← map_smul (L z), Prod.smul_mk (t^2) (s^2 • z.1.jet.2 i j), smul_zero, smul_smul]

-- Exact polarization at all scales, with no symmetry choice needed.

private theorem polar_eq {z : Z} (h : Sound z.1 z.2) (d) :
    polar z d d = rhs z d := by
  refine quadratic (rhs z) (fun _ => rhs_cd contDiffAt_const contDiffAt_id h) ?_ d
  rintro t ⟨s, v⟩
  simp only [rhs, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, push_scale]
  rw [QForm.scale_resid, mulVec_smul]

private theorem rhs_eq {p u} (h : Sound p u) (s : ℝ) (d) :
    (qform.form s).rhs (p, u, d) = rhs (p, u) (s, d) := by
  let v : ℝ × D := (1, 0)
  let w : ℝ × D := (0, d)
  let q := polar (p, u)
  rw [← polar_eq h]
  change s ^ 2 • q v v + s • (q v w + q w v) + q w w = q (s, d) (s, d)
  have e : (s, d) = s • v + w := by
    simp only [v, w, Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_eq_mul, mul_one,
      add_zero, zero_add]
  rw [e]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_add, sq, mul_smul, add_assoc]
  rw [add_left_comm (s • q v w)]

private theorem L_snd {p u} (h : Sound p u) (v) :
    L (p, u) (0, v) = link p.frame u *ᵥ v := by
  have d : Cd (uncurry encode) (p.frame, u) :=
    encode_cd contDiffAt_fst contDiffAt_snd h.sliced
  have a : Cd (encode p.frame) u :=
    encode_cd contDiffAt_const contDiffAt_id h.sliced
  have l := Varies.line u v
  rw [link_mv]
  exact (((Varies.const _).prodMk l).map (d.differentiableAt (by decide))).unique
    (l.map (a.differentiableAt (by decide)))

-- Hessian dependence, transported by `link` (cancelling `via`
-- up to the normalization ratio).

private theorem push_hess {p u} (h : Sound p u) (s d g) :
    (push (p, u) s d g).2 = (push (p, u) s d 0).2 +
      fun i j => link p.frame u *ᵥ g i j := by
  funext i j
  simp only [push, Pi.add_apply, Pi.zero_apply, ← L_snd h]
  rw [add_right_comm, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem box_mv {p u} (h : Sound p u) (a : M) (g : Hess G) :
    via p u *ᵥ boxJet a (fun i j => link p.frame u *ᵥ g i j) =
      boxJet (ratio p u • a) g := by
  simp only [via, boxJet, mulVec_sum, mulVec_smul, smul_mulVec, inv_mv h.det,
    Matrix.smul_apply, smul_smul, smul_eq_mul, mul_comm _ (ratio p u)]

private theorem prolonged {p u} (h : Sound p u) (s d g) :
    (qform.form s).resid (p, (u, d), g) =
      via p u *ᵥ (Reduced.qform.form s).resid (p.canon, push (p, u) s d g) := by
  rw [Form.resid, rhs_eq h, rhs, Form.resid, Form.resid]
  dsimp only
  conv_rhs =>
    rw [push_hess h _ _ g, ← boxJetL_apply, map_add, boxJetL_apply, boxJetL_apply,
      add_sub_right_comm, neg_add, mulVec_add]
    rhs
    rw [mulVec_neg, box_mv h]
  rw [neg_sub, sub_eq_add_neg]
  rfl

theorem near_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : Cd f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((h.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).eventually (by decide)).mono fun _ h =>
    h.differentiableAt one_ne_zero

/-- Chain rule calculation for the actual equation. -/
theorem change_frame [Reduced.ReducedAPI] {p : Param} {f : X → Frame}
    {u : X → G} {y} (hf : Cd f y) (hu : Cd u y)
    (hp : p.jet = j2 f y) (h : Sound p (u y)) :
    form.resid (p, j2 u y) =
      via p (u y) *ᵥ Reduced.form.resid (p.canon, j2 (fun t => encode (f t) (u t)) y) := by
  refine (prolonged h 1 (grad u y) (hess u y)).trans ?_
  rw [Reduced.qform_one]
  suffices e : push (p, u y) 1 (grad u y) (hess u y) =
      j2 (fun t => encode (f t) (u t)) y by rw [e]

  let v := fun t => (f t, u t)
  let c := uncurry encode
  have hv := hf.prodMk hu
  have frame : p.frame = f y := congrArg (fun j => j.1.1) hp
  have sl : Sliced (localMetric (f y) (u y)) := frame ▸ h.sliced
  have hc : Cd c (v y) := encode_cd contDiffAt_fst contDiffAt_snd sl
  have df := hf.differentiableAt (by decide)
  have du := hu.differentiableAt (by decide)
  have d (j) : pd j (c ∘ v) =ᶠ[𝓝 y]
      fun t => (fderiv ℝ c ∘ v) t (pd j f t, pd j u t) := by
    filter_upwards [near_diff hf, near_diff hu,
      hv.continuousAt.tendsto.eventually (near_diff hc)] with t a b e
    rw [pd_comp (f := v) e (a.prodMk b), pd_prodMk a b]
    rfl

  simp only [push, L, H, both, hp, frame, one_pow, one_smul]
  refine Prod.ext (Prod.ext rfl (funext fun j => (d j).self_of_nhds.symm)) ?_
  funext i j
  symm
  have dc := (hc.fderiv_right (m := ∞) le_rfl).differentiableAt (by decide)
  have a := (hf.pd j (m := ∞) le_rfl).differentiableAt (by decide)
  have b := (hu.pd j (m := ∞) le_rfl).differentiableAt (by decide)
  refine (d j).pd_eq.trans ?_
  rw [pd_clm_apply (dc.comp y (df.prodMk du)) (a.prodMk b), pd_comp dc (df.prodMk du),
    pd_prodMk df du, pd_prodMk a b]
  exact add_comm ..

/-! ## Collinear interactions -/

theorem symb_bil (a : M) (ξ : X) : symb a ξ = bil a ξ ξ := by
  simp only [symb, boxJet, smul_eq_mul, bil, mulVec, dotProduct, Finset.mul_sum]
  simp only [mul_left_comm]

theorem vary_symb {f : ℝ → M} {a b} (h : Varies f a b) (ξ) :
    Varies (fun t => symb (f t) ξ) (symb a ξ) (symb b ξ) :=
  h.clm (symbL ξ)

theorem symb_add (a b : M) (ξ) : symb (a + b) ξ = symb a ξ + symb b ξ :=
  map_add (symbL ξ) a b

theorem reduced_d_a {u} (h : Reduced.Good u) (p k) :
    fderiv ℝ Reduced.qform.a (p, u) (0, k) = fderiv ℝ Reduced.psym u k :=
  DFunLike.congr_fun ((Reduced.psym_diff h).hasFDerivAt.comp
    (f := Prod.snd) (p, u) hasFDerivAt_snd).fderiv (0, k)

section

variable {p : Param} {u : Ten ℝ} {ξ : V 4}

local notation "v" => encode p.frame u
local notation "T" => link p.frame u

theorem drift (h : Sound p u) (hp : symb (Reduced.psym v) ξ = 0) (k) :
    symb (fderiv ℝ qform.a (p, u) (0, k)) ξ =
      ratio p u * symb (fderiv ℝ Reduced.psym v (T *ᵥ k)) ξ := by
  have a : Cd (encode p.frame) u := encode_cd contDiffAt_const contDiffAt_id h.sliced
  have b : Cd (ratio p) u := ratio_cd contDiffAt_const contDiffAt_id h
  have l := Varies.line u k
  have hi := ((Varies.const p).prodMk l).map ((smooth h).1.differentiableAt (by decide))
  have lo := (l.map (b.differentiableAt (by decide))).smul
    ((l.map (a.differentiableAt (by decide))).map (Reduced.psym_diff h.good))
  rw [hi.unique lo, symb_add, symb_smul, hp, mul_zero, zero_add, symb_smul, link_mv]

private theorem push_top (h : Sound p u) (ξ k) :
    push (p, u) 0 (modGrad ξ k) 0 =
      ((v, modGrad ξ (T *ᵥ k)), topHess ξ (H (p, u) (0, k) (0, k))) := by
  have b (i) : both p 0 (modGrad ξ k) i = ξ i • ((0, k) : Frame × G) := by
    simp only [both, modGrad, zero_smul, Prod.smul_mk, smul_zero]
  rw [push]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · dsimp only
    rw [b, map_smul, L_snd h]; rfl
  · simp only [b, topHess, Pi.zero_apply, sq, zero_mul, zero_smul,
      Prod.mk_zero_zero, map_zero, zero_add, map_smul, _root_.smul_apply, smul_smul]
    rw [mul_comm]

/-- Top-weight calculation. At null, the connection term (Hessian
of the change of variables) drops out. -/
private theorem quadratic_top (h : Sound p u) (hp : symb (Reduced.psym v) ξ = 0) (k) :
    qform.q (p, u) (modGrad ξ k) (modGrad ξ k) =
      via p u *ᵥ Reduced.qform.q (p.canon, v) (modGrad ξ (T *ᵥ k)) (modGrad ξ (T *ᵥ k)) := by
  have e := rhs_eq h 0 (modGrad ξ k)
  rw [rhs, push_top h, Form.resid] at e
  dsimp only at e
  have hp' : symb ((Reduced.qform.form 0).a (p.canon, v)) ξ = 0 := hp
  simpa only [boxJet_topHess, hp', QForm.form_rhs, sq, zero_mul, zero_smul, zero_add,
    zero_sub, neg_neg] using e

theorem fastQuad_transfer (h : Sound p u) (hp : symb (Reduced.psym v) ξ = 0)
    {a b : Fast G} (h₀ : b.1.1.1 = T *ᵥ a.1.1.1)
    (h₁ : b.2.1.1 = T *ᵥ a.2.1.1) (h₂ : b.2.2 = T *ᵥ a.2.2) :
    qform.fastQuad (p, u) ξ a = via p u *ᵥ Reduced.qform.fastQuad (p.canon, v) ξ b := by
  simp only [QForm.fastQuad, h₀, h₁, h₂]
  rw [quadratic_top h hp, drift h hp, mulVec_sub, reduced_d_a h.good,
    mulVec_smul, via, smul_mulVec, smul_mulVec, inv_mv h.det, smul_smul, mul_comm]

theorem polarize {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (q : QForm P SymIx) (z ξ a b) :
    q.cross z ξ a b = q.fastQuad z ξ (a + b) - q.fastQuad z ξ a - q.fastQuad z ξ b := by
  simp only [QForm.fastQuad_eq, QForm.cross_eq, map_add, _root_.add_apply]
  abel

theorem cross_transfer (h : Sound p u) (hp : symb (Reduced.psym v) ξ = 0)
    {a b c d : Fast G} (h₀ : b.1.1.1 = T *ᵥ a.1.1.1)
    (h₁ : b.2.1.1 = T *ᵥ a.2.1.1) (h₂ : b.2.2 = T *ᵥ a.2.2)
    (g₀ : d.1.1.1 = T *ᵥ c.1.1.1)
    (g₁ : d.2.1.1 = T *ᵥ c.2.1.1) (g₂ : d.2.2 = T *ᵥ c.2.2) :
    qform.cross (p, u) ξ a c = via p u *ᵥ Reduced.qform.cross (p.canon, v) ξ b d := by
  rw [polarize, polarize, mulVec_sub, mulVec_sub, fastQuad_transfer h hp h₀ h₁ h₂,
    fastQuad_transfer h hp g₀ g₁ g₂, fastQuad_transfer h hp (b := b + d)] <;>
    simp only [Prod.fst_add, Prod.snd_add, mulVec_add, h₀, h₁, h₂, g₀, g₁, g₂]

end

/-! ## Variations and the linear operator -/

section

variable {P : ℝ → V 4 → E} {u v : V 4 → E} {y : V 4}

-- Variations of jets by applications of GeometryAPI to the joint map.

theorem vary_j1 (h : ContDiffAt ℝ 2 (uncurry P) (0, y))
    (e : ∀ᶠ z in 𝓝 y, Varies (fun t => P t z) (u z) (v z)) :
    Varies (fun t => j1 (P t) y) (j1 u y) (j1 v y) := by
  let p (t : ℝ) (z : X) := (t, z)
  let w (_ : X) := ((1, 0) : ℝ × X)
  have hp (t) : DifferentiableAt ℝ (p t) y :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hw : DifferentiableAt ℝ w y := differentiableAt_const _
  have l : Varies (fun t => j1 (p t) y) (j1 (p 0) y) (j1 w y) :=
    .j1_line_of_eventuallyEq (hp 0) hw (fun t => .of_forall fun z => by simp [p, w])
  have a := l.j1_map (.of_forall hp) (hp 0) hw h
  have eu : u =ᶠ[𝓝 y] P 0 := e.mono fun _ g => g.value.symm
  have ev : v =ᶠ[𝓝 y] fun z => fderiv ℝ (uncurry P) (p 0 z) (w z) := by
    filter_upwards [e, (hp 0).continuousAt.tendsto.eventually (h.eventually (by decide))]
      with z g d
    have r : Varies (fun t => p t z) (p 0 z) (w z) :=
      (Varies.line _ _).congr (.of_forall fun t => by simp [p, w])
    exact g.unique (r.map (d.differentiableAt (by decide)))
  rw [j1_congr eu, j1_congr ev]
  exact a

theorem pd_joint (h : Cd (uncurry P) (0, y)) (i) :
    Cd (uncurry (fun t => pd i (P t))) (0, y) := by
  have g : Cd (uncurry fun z : ℝ × X => P z.1) ((0, y), y) :=
    h.comp (f := fun z => (z.1.1, z.2)) ((0, y), y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have d : Cd (fun z : ℝ × X => fderiv ℝ (P z.1) z.2) (0, y) :=
    g.fderiv contDiffAt_snd le_rfl
  exact d.clm_apply contDiffAt_const

theorem vary_j2 (h : Cd (uncurry P) (0, y))
    (e : ∀ᶠ z in 𝓝 y, Varies (fun t => P t z) (u z) (v z)) :
    Varies (fun t => j2 (P t) y) (j2 u y) (j2 v y) := by
  have d := h.of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  refine (vary_j1 d e).prodMk (Varies.pi fun i => Varies.pi fun j => ?_)
  have t : ContinuousAt (fun z => ((0 : ℝ), z)) y :=
    continuousAt_const.prodMk continuousAt_id
  have g : ∀ᶠ z in 𝓝 y, Varies (fun t => pd j (P t) z) (pd j u z) (pd j v z) := by
    filter_upwards [t.tendsto.eventually (d.eventually (by decide)), e.eventually_nhds]
      with z a b using (vary_j1 a b).snd.apply j
  exact (vary_j1 ((pd_joint h j).of_le (by decide)) g).snd.apply i

theorem j2_zero (z : X) : j2 (0 : X → E) z = 0 := by
  simpa only [zero_smul] using j2_smul (0 : ℝ) (0 : X → E) z

theorem vary_j2_line (hu : Cd u y) (hv : Cd v y) :
    Varies (fun t => j2 (u + t • v) y) (j2 u y) (j2 v y) :=
  (Varies.line _ _).congr (.of_forall fun t =>
    (j2_line (hu.of_le (by decide)) (hv.of_le (by decide)) t).symm)

end

private theorem vary_frame {f : X → Frame} {u v : X → G} {y}
    (hf : Cd f y) (hu : Cd u y) (hv : Cd v y) (h : Sliced (localMetric (f y) (u y))) :
    Varies (fun t => j2 (fun z => encode (f z) (u z + t • v z)) y)
      (j2 (fun z => encode (f z) (u z)) y)
      (j2 (fun z => link (f z) (u z) *ᵥ v z) y) := by
  apply vary_j2
  · unfold uncurry
    smooth_at [encode_cd]
    simpa only [zero_smul, add_zero] using h
  · have ev := (localMetric_cd hf hu).continuousAt.tendsto.eventually_sliced h
      (.of_forall fun _ => (isSymm_mat _).pull _)
    filter_upwards [ev] with z hz
    have d : Cd (encode (f z)) (u z) := encode_cd contDiffAt_const contDiffAt_id hz
    rw [link_mv]
    exact (Varies.line _ _).map (d.differentiableAt (by decide))

theorem resid_diff {z : Param × Jet2 G} (h : Sound z.1 z.2.1.1) :
    DifferentiableAt ℝ form.resid z :=
  ((QForm.Smooth.form (smooth h) 1).resid).differentiableAt (by decide)

/-- Linearized equation at a solution, keeping parameters fixed.
By varying the change of frame on actual fields; the canonical
residual is assumed zero so the derivative of via drops out. -/
theorem lc_frame [Reduced.ReducedAPI] {p : Param} {f : X → Frame}
    {u v : X → G} {y} (hf : Cd f y) (hu : Cd u y) (hv : Cd v y)
    (hp : p.jet = j2 f y) (h : Sound p (u y))
    (hz : Reduced.form.resid (p.canon, j2 (fun z => encode (f z) (u z)) y) = 0) :
    (form.lin (p, j2 u y)).resid (j2 v y) =
      via p (u y) *ᵥ
        (Reduced.form.lin (p.canon, j2 (fun z => encode (f z) (u z)) y)).resid
          (j2 (fun z => link (f z) (u z) *ᵥ v z) y) := by
  have sl : Sliced (localMetric (f y) (u y)) := by
    rw [show f y = p.frame from congrArg (fun j => j.1.1) hp.symm]
    exact h.sliced
  have g : Reduced.Good (encode (f y) (u y)) := Reduced.good_encode sl
  rewrite [(QForm.Smooth.form (smooth h) 1).lin_resid (z := (p, j2 u y)),
    Reduced.lin_resid (z := (p.canon, j2 (fun z => encode (f z) (u z)) y)) g]

  have d : Cd (uncurry via) (p, u y) := via_cd contDiffAt_fst contDiffAt_snd h
  have l := (Varies.const p).prodMk (Varies.line (u y) (v y))
  have hi := ((Varies.const p).prodMk (vary_j2_line hu hv)).map (resid_diff h)
  have r := (Varies.const p.canon).prodMk (vary_frame hf hu hv sl)
  have lo := (l.map (d.differentiableAt (by decide))).mv (r.map (Reduced.resid_diff g))

  refine (hi.unique (lo.congr ?_)).trans (by rw [hz, mulVec_zero, zero_add]; rfl)
  filter_upwards [l.tendsto.eventually (isOpen_sound.eventually_mem h)] with t ht
  exact (change_frame hf (hu.add (hv.const_smul t)) hp ht).symm

/-- Transport read off the second-order operator by multiplication. -/
theorem transport_eq (l : LC SymIx ℝ) {φ : X → ℝ} {u : X → G} {y}
    (hφ : Cd φ y) (hu : Cd u y) :
    l.transport (jCov φ y) (j1 u y) =
      l.resid (j2 (fun z => (φ z - φ y) • u z) y) := by
  symm
  apply congrArg l.resid
  let f := fun z => φ z - φ y
  have hf : Cd f y := hφ.sub contDiffAt_const
  have df := hf.differentiableAt (by decide)
  have du := hu.differentiableAt (by decide)
  have dz : f y = 0 := sub_self _
  have e j : pd j (f • u) =ᶠ[𝓝 y] pd j φ • u + f • pd j u := by
    filter_upwards [near_diff hf, near_diff hu] with z a b
    rw [pd_smul a b, pd_sub_const]; rfl
  refine Prod.ext (Prod.ext ?_ (funext fun j => ?_)) (funext fun i => funext fun j => ?_)
  · change f y • u y = 0
    rw [dz, zero_smul]
  · refine (e j).self_of_nhds.trans ?_
    change pd j φ y • u y + f y • pd j u y = _
    rw [dz, zero_smul, add_zero]; rfl
  · have a := (hφ.pd j (m := ∞) le_rfl).differentiableAt (by decide)
    have b := (hu.pd j (m := ∞) le_rfl).differentiableAt (by decide)
    refine (e j).pd_eq.trans ?_
    rw [pd_add (a.smul du) (df.smul b), pd_smul a du, pd_smul df b, pd_sub_const,
      dz, zero_smul, add_zero, add_comm, add_comm (pd i (pd j φ) y • u y),
      ← add_assoc]
    rfl

/-! ## Testing on modulated fields

We will transfer deleted residuals between charts by restoring the
singular term. Use the freedom in the potential of the phase covector
to test at any angle; then extend to zero wavelength.

We give tools here for evaluation at a chosen angle, the dependence
on wavelength, and the variations of the arguments used for deletion.
-/

local notation "Wave" => (X × ℝ → G)
local notation "Ph" => (X → ℝ)

section

variable {u : V 4 → Ten ℝ} {φ : V 4 → ℝ} {v : V 4 × ℝ → Ten ℝ}
  {y : V 4} {θ p : ℝ}

/-- Modulated field, setting the angle at y by a phase constant. -/
@[expose] def sample (p : ℝ) (u : X → G) (φ : Ph) (v : Wave) (y : X) (θ : ℝ) : X → G :=
  u + p • (v ∘ angle (fun z => φ z - (φ y - p * θ)) p)

private theorem angle_eq (φ : Ph) (y θ) (hp : p ≠ 0) :
    angle (fun z => φ z - (φ y - p * θ)) p y = (y, θ) := by
  simp only [angle, sub_sub_cancel, inv_mul_cancel_left₀ hp]

theorem sample_self (hp : p ≠ 0) :
    sample p u φ v y θ y = u y + p • v (y, θ) := by
  rw [sample, Pi.add_apply, Pi.smul_apply, Function.comp_apply, angle_eq _ _ _ hp]

theorem sample_cd (hp : p ≠ 0)
    (hu : Cd u y) (hφ : Cd φ y) (hv : Cd v (y, θ)) :
    Cd (sample p u φ v y θ) y := by
  have d := cd_angle (hφ.sub (contDiffAt_const (c := φ y - p * θ))) p
  refine hu.add (ContDiffAt.const_smul p (ContDiffAt.comp y ?_ d))
  rwa [angle_eq _ _ _ hp]

/-- Restore the singular term. -/
theorem del_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (q : QForm P SymIx) (a : P) (hp : p ≠ 0)
    (hu : Cd u y) (hφ : Cd φ y) (hv : Cd v (y, θ)) :
    q.Del ((p, a, j2 u y), jCov φ y, jFast v (y, θ)) =
      (q.form 1).resid (a, j2 (sample p u φ v y θ) y) +
        (p⁻¹ * symb (q.a (a, u y)) (grad φ y)) • dTheta (dTheta v) (y, θ) := by
  let ψ := fun z => φ z - (φ y - p * θ)
  have d : Cd ψ y := hφ.sub contDiffAt_const
  have e : angle ψ p y = (y, θ) := angle_eq _ _ _ hp
  have k : jCov ψ y = jCov φ y := by
    have h i : pd i ψ = pd i φ := funext fun _ => pd_sub_const _
    unfold jCov grad hess
    simp only [h]
  have dg : grad ψ y = grad φ y := congrArg Prod.fst k
  have dv : Cd v (angle ψ p y) := e.symm ▸ hv
  rw [← k, ← dg, ← e]
  exact q.del_eval _ hp _ (hu.of_le (by decide)) (d.of_le (by decide))
    (dv.of_le (by decide))

end

private theorem angle_map (q : G →L[ℝ] G) {v w : Wave} {y z θ}
    (hv : DifferentiableAt ℝ v (y, θ)) (hw : DifferentiableAt ℝ w (z, θ))
    (e : ∀ᶠ t in 𝓝 θ, w (z, t) = q (v (y, t))) :
    dTheta w (z, θ) = q (dTheta v (y, θ)) :=
  (dTheta_slice hw).unique
    ((q.hasFDerivAt.comp_hasDerivAt θ (dTheta_slice hv)).congr_of_eventuallyEq e)

theorem angles_map (q : G →L[ℝ] G) {v w : Wave} {y z θ}
    (hv : ContDiffAt ℝ 2 v (y, θ)) (hw : ContDiffAt ℝ 2 w (z, θ))
    (e : ∀ t, w (z, t) = q (v (y, t))) :
    dTheta w (z, θ) = q (dTheta v (y, θ)) ∧
      dTheta (dTheta w) (z, θ) = q (dTheta (dTheta v) (y, θ)) := by
  have c (a : X) : ContinuousAt (fun t => (a, t)) θ :=
    continuousAt_const.prodMk continuousAt_id
  have h : ∀ᶠ t in 𝓝 θ, dTheta w (z, t) = q (dTheta v (y, t)) := by
    filter_upwards [(c y).tendsto.eventually (hv.eventually (by decide)),
      (c z).tendsto.eventually (hw.eventually (by decide))] with t a b
    exact angle_map q (a.differentiableAt (by decide)) (b.differentiableAt (by decide))
      (.of_forall e)
  exact ⟨h.self_of_nhds, angle_map q
    ((cd_dTheta hv (m := 1) (by decide)).differentiableAt (by decide))
    ((cd_dTheta hw (m := 1) (by decide)).differentiableAt (by decide)) h⟩

theorem angles_mv (A : N) {v w : Wave} {y z θ}
    (hv : ContDiffAt ℝ 2 v (y, θ)) (hw : ContDiffAt ℝ 2 w (z, θ))
    (e : ∀ t, w (z, t) = A *ᵥ v (y, t)) :
    dTheta w (z, θ) = A *ᵥ dTheta v (y, θ) ∧
      dTheta (dTheta w) (z, θ) = A *ᵥ dTheta (dTheta v) (y, θ) :=
  angles_map A.mulVecLin.toContinuousLinearMap hv hw e

omit [NormedSpace ℝ E] in
theorem through_zero {f g : ℝ → E} {p} (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (e : ∀ᶠ t in 𝓝 p, t ≠ 0 → f t = g t) : f p = g p := by
  by_cases hp : p = 0
  · subst p
    have h : f =ᶠ[𝓝[≠] 0] g := by
      filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with t a b using a b
    exact tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
      (hg.tendsto.mono_left nhdsWithin_le_nhds) h
  exact e.self_of_nhds hp

theorem jCov_line {φ ψ : Ph} {y} (h : Cd φ y) (g : Cd ψ y) (t : ℝ) :
    jCov (φ + t • ψ) y = jCov φ y + t • jCov ψ y := by
  rw [← jCov_smul]
  exact jCov_add (h.of_le (by decide)) ((g.of_le (by decide)).const_smul t)

theorem jFast_line {v w : Wave} {z} (h : Cd v z) (g : Cd w z) (t : ℝ) :
    jFast (v + t • w) z = jFast v z + t • jFast w z := by
  rw [← jFast_smul]
  exact jFast_add (h.of_le (by decide)) ((g.of_le (by decide)).const_smul t)

/-! ### Specialization to the exterior arguments -/

section

open Cyl

variable {m : Mint} {b : Bool} {p : ℝ} {y : V 4} {θ : ℝ} {u k : Fabric}
variable {φ ψ : V 4 → ℝ} {v w : V 4 × ℝ → Ten ℝ} {β γ : VField}

local notation "e" => putAt b
local notation "x₀" => putAt b y

theorem put_cd (b y) : Cd (putAt b) y :=
  (contDiff_putAt b).contDiffAt

theorem grad_comp {f : X → X} {φ : Ph} (hf : Cd f y) (h : Cd φ (f y)) :
    grad (φ ∘ f) y = (jacmat f y)ᵀ *ᵥ grad φ (f y) := by
  funext i
  rw [grad, pd_comp (h.differentiableAt (by decide)) (hf.differentiableAt (by decide)),
    fderiv_apply_eq_sum_pd]
  rfl

theorem wave_cd {f : X → X} (hf : Cd f y) (hv : Cd v (f y, θ)) :
    Cd (fun z : X × ℝ => v (f z.1, z.2)) (y, θ) := by
  smooth_at

theorem diff_args (s : m.Open b p u v y θ) (φ β τ) :
    let j := m.args b p u φ v β τ (y, θ)
    DifferentiableAt ℝ qform.Del j ∧ DifferentiableAt ℝ Eik j := by
  intro j
  have a := smooth ((m.sound_param b β τ y _).mpr s.1)
  have c := smooth ((m.sound_param b β τ y _).mpr s.2)
  exact ⟨(QForm.cd_Del qform p j.1.2 j.2.1 j.2.2 a c).differentiableAt (by decide),
    (Eik_cd (j := j) a).differentiableAt (by decide)⟩

theorem del_cont (s : m.Open b p u v y θ) (φ β τ) :
    ContinuousAt (fun t => qform.Del (m.args b t u φ v β τ (y, θ))) p := by
  have h : ContinuousAt (fun t => m.args b t u φ v β τ (y, θ)) p :=
    (continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const
  exact (diff_args s φ β τ).1.continuousAt.tendsto.comp h.tendsto

theorem open_wavelength (s : m.Open b p u v y θ) :
    ∀ᶠ t in 𝓝 p, m.Open b t u v y θ := by
  have c : ContinuousAt (fun t => (m.par b y, u x₀ + t • v (x₀, θ))) p :=
    continuousAt_const.prodMk (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
  exact (c.tendsto.eventually (isOpen_sound.eventually_mem s.2)).mono fun _ g => ⟨s.1, g⟩

theorem open_line (s : m.Open b p u v y θ) (k w) :
    ∀ᶠ t : ℝ in 𝓝 0, m.Open b p (u + t • k) (v + t • w) y θ := by
  have c := Varies.const (m.par b y)
  have a := Varies.line (u x₀) (k x₀)
  have d := a.add ((Varies.line (v (x₀, θ)) (w (x₀, θ))).const_smul p)
  exact ((c.prodMk a).tendsto.eventually (isOpen_sound.eventually_mem s.1)).and
    ((c.prodMk d).tendsto.eventually (isOpen_sound.eventually_mem s.2))

theorem regular_line {z : X} (h : Regular u φ v β z θ) (g : Regular k ψ w γ z θ)
    (t : ℝ) : Regular (u + t • k) (φ + t • ψ) (v + t • w) (β + t • γ) z θ :=
  ⟨h.u_cd.add (g.u_cd.const_smul t), h.φ_cd.add (g.φ_cd.const_smul t),
    h.v_cd.add (g.v_cd.const_smul t), h.β_cd.add (g.β_cd.const_smul t)⟩

variable (m b y)

theorem restored (hp : p ≠ 0) (h : Regular u φ v β x₀ θ) (τ) :
    let j := m.args b p u φ v β τ (y, θ)
    qform.Del j =
      form.resid (m.param b β τ y, j2 (sample p u φ v x₀ θ ∘ e) y) +
        (p⁻¹ * Eik j) • dTheta (dTheta v) (x₀, θ) := by
  have he := put_cd b y
  have hw := wave_cd he h.v_cd
  have d : dTheta (dTheta (fun z : X × ℝ => v (e z.1, z.2))) (y, θ) =
      dTheta (dTheta v) (x₀, θ) :=
    (angles_map (.id ℝ _) (h.v_cd.of_le (by decide)) (hw.of_le (by decide)) (fun _ => rfl)).2
  dsimp only
  rw [← d]
  exact del_eq qform _ hp (h.u_cd.comp y he) (h.φ_cd.comp y he) hw

theorem vary_args (p)
    (h : Regular u φ v β x₀ θ) (g : Regular k ψ w γ x₀ θ) (τ r)
    (hp : ∀ t : ℝ, dp b (β + t • γ) (τ + t • r) y = dp b β τ y + t • dp b γ r y) :
    Varies (fun t =>
        m.args b p (u + t • k) (φ + t • ψ) (v + t • w) (β + t • γ) (τ + t • r) (y, θ))
      (m.args b p u φ v β τ (y, θ))
      (dargs b k ψ w γ r (y, θ)) := by
  have he := put_cd b y
  have a : Varies (fun t => m.param b (β + t • γ) (τ + t • r) y)
      (m.param b β τ y) (dp b γ r y) :=
    (Varies.line _ _).congr (.of_forall fun t => by simp only [Mint.param, hp, add_assoc])
  have d := vary_j2_line (h.u_cd.comp y he) (g.u_cd.comp y he)
  refine ((Varies.const p).prodMk (a.prodMk d)).prodMk (Varies.prodMk ?_ ?_)
  · exact (Varies.line _ _).congr (.of_forall fun t =>
      (jCov_line (h.φ_cd.comp y he) (g.φ_cd.comp y he) t).symm)
  · exact (Varies.line _ _).congr (.of_forall fun t =>
      (jFast_line (wave_cd he h.v_cd) (wave_cd he g.v_cd) t).symm)

end

/-! ## Fiber geometry -/

section

open EAlg.Reduced (body size psym tt sC normE)

/-- Change between linearizations of metric fibers. Matrix size ten
except the Jacobian. From metric g with input conversion B (to metric
variation); to canonical variable v with output conversion lift v;
through Jacobian J and amplitude conversion T.

Applications:
* B is the identity (Cartesian variation) or the derivative of the
  exterior decoding; J is a chamber Jacobian.
* B itself is a canonical lift, changing between two canonical
  encodings, e.g. chamber and zoom.

Input and output metrics here refer to normalized metrics (in the
output, the `body`); a accounts for the scalar factor not in J. -/
structure Transition (g : G) (B : N) (v : G) (J : M) (T : N) (a : ℝ) : Prop where
  /-- Normalized output. -/
  good : Reduced.Good v
  /-- Jacobian nonsingular. -/
  det : J.det ≠ 0
  /-- Scale. -/
  pos : 0 < a
  /-- Metric relation. -/
  body : Reduced.body v = a • (pullMat J *ᵥ g)
  /-- Matching input tangent-variable map B and output tangent-variable map
  lift v, with amplitude conversion T. -/
  lift : Reduced.lift v * T = a • (pullMat J * B)

private theorem code_diff {J g} (h : Sliced (pull (mat g) J)) :
    DifferentiableAt ℝ (codeFiber J) g :=
  (codeFiber_cd (n := 1) contDiffAt_const contDiffAt_id h).differentiableAt one_ne_zero

theorem link_eq {f u} (s : Sliced (localMetric f u)) :
    link f u = coatMat f.2 (decode f.1 u) * gradDecode f.1 u := by
  refine ext_mulVec fun v => ?_
  rw [link_mv, ← mulVec_mulVec, gradDecode_mv, coatMat_mulVec]
  exact DFunLike.congr_fun (fderiv_comp u (code_diff s)
    ((decode_cd contDiffAt_const contDiffAt_id).differentiableAt (by decide))) v

theorem link_at_zero {f : Frame} (s : Sliced (pull (mat f.1.1) f.2)) :
    link f 0 = coatMat f.2 f.1.1 := by
  have h : Sliced (localMetric f 0) := by rwa [localMetric, decode_zero]
  rw [link_eq h, decode_zero, gradDecode_zero, Matrix.mul_one]

theorem strand_dot (J g) : strand J ⬝ᵥ g = pull (mat g) J 1 1 := by
  change mat (pullMat J *ᵥ g) 1 1 = _
  rw [mat_pullMat]; rfl

theorem coat_transition {J g} (s : Sliced (pull (mat g) J)) :
    Transition g 1 (codeFiber J g) J (coatMat J g) (pull (mat g) J 1 1)⁻¹ := by
  let v := codeFiber J g
  let r := pull (mat g) J 1 1
  have dec : Reduced.decode v = pull (mat g) J := Reduced.decode_encode_sliced s
  have er : Real.exp (2 * size v) = r := by rw [← Reduced.decode_entry, dec]
  have hd := (pull_det_ne_iff.mp s.det_ne).2
  have hr := Reduced.sliced_entry s
  refine ⟨Reduced.good_encode s, hd, inv_pos.mpr hr, ?_, ?_⟩
  · rw [codeFiber, Reduced.body_encode hr.ne', pullMat_mulVec]; rfl

  refine ext_mulVec fun u => ?_
  rw [Matrix.mul_one, ← mulVec_mulVec, smul_mulVec]
  have e := decode_coatMat s u
  rw [Reduced.fderiv_decode, er] at e
  apply mat_injective
  rw [map_smul, mat_pullMat, ← smul_right_inj hr.ne', smul_inv_smul₀ hr.ne']
  exact e

/-- When the strand of the frame is used to initialize the cell,
the whole encoding is affine. -/
theorem aligned {J g} (s : Sliced (pull (mat g) J)) (u) :
    encode (init (strand J) g, J) u = codeFiber J g + coatMat J g *ᵥ u := by
  have h := coat_transition s
  let v := codeFiber J g
  let k := coatMat J g *ᵥ u
  let r := pull (mat g) J 1 1
  let c := init (strand J) g
  have hr : r ≠ 0 := (Reduced.sliced_entry s).ne'
  have dec : Reduced.decode v = pull (mat g) J := Reduced.decode_encode_sliced s
  have er : Real.exp (2 * size v) = r := by rw [← Reduced.decode_entry, dec]
  have b : body v = r⁻¹ • (pullMat J *ᵥ g) := h.body
  have l : Reduced.lift v *ᵥ k = r⁻¹ • (pullMat J *ᵥ u) := by
    unfold k
    rw [mulVec_mulVec, h.lift, Matrix.mul_one, smul_mulVec]
  have a : 2 * size k = c.2 ⬝ᵥ u := by
    rw [← Reduced.size_lift v, l, Reduced.size_smul]
    simp only [c, init, smul_dotProduct, smul_eq_mul, strand_dot]
    change r⁻¹ * (strand J ⬝ᵥ u) = _
    rw [strand_dot]
  have add : body (v + k) =
      r⁻¹ • (pullMat J *ᵥ (g + (u - (c.2 ⬝ᵥ u) • g))) := by
    rw [mulVec_add, mulVec_sub, mulVec_smul, smul_add, smul_sub, smul_comm r⁻¹ (c.2 ⬝ᵥ u),
      ← b, ← l, Reduced.lift_mulVec, a, add_sub_cancel_right]
    rw [Reduced.body, map_add, add_right_comm]; rfl
  suffices dec' : Reduced.decode (v + k) = pull (mat (decode c u)) J by
    change Reduced.encode (pull (mat (decode c u)) J) = _
    rw [← dec', Reduced.encode_decode]
  rw [Reduced.decode, add, Reduced.size_add, mul_add, Real.exp_add, er, a, mul_comm r,
    map_smul, mul_smul, smul_inv_smul₀ hr]
  rw [pull, ← mat_pullMat, decode, mulVec_smul, map_smul]
  rfl

theorem aligned_link {J g} (s : Sliced (pull (mat g) J)) (u) :
    link (init (strand J) g, J) u = coatMat J g := by
  refine ext_mulVec fun k => ?_
  rw [link_mv, funext (aligned s)]
  exact DFunLike.congr_fun (((coatMat J g).mulVecLin.toContinuousLinearMap.hasFDerivAt
    (x := u)).const_add (codeFiber J g)).fderiv k

theorem pullMat_smul (r : ℝ) (J) : pullMat (r • J) = r ^ 2 • pullMat J := by
  refine ext_mulVec fun u => ?_
  apply mat_injective
  rw [mat_pullMat, smul_mulVec, map_smul, mat_pullMat]
  exact pull_smul ..

namespace Transition

variable {g : Ten ℝ} {B : Mat 10 10} {v : Ten ℝ} {J : Mat 4 4} {T : Mat 10 10} {a : ℝ}
variable (h : Transition g B v J T a)

include h

theorem resize {r : ℝ} (hr : r ≠ 0) :
    Transition g B v (r • J) T (a / r ^ 2) := by
  have r2 := sq_pos_of_ne_zero hr
  refine ⟨h.good, ?_, div_pos h.pos r2, ?_, ?_⟩
  · rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ hr) h.det
  · rw [h.body, pullMat_smul, smul_mulVec, smul_smul, div_mul_cancel₀ _ r2.ne']
  · rw [h.lift, pullMat_smul, Matrix.smul_mul, smul_smul, div_mul_cancel₀ _ r2.ne']

theorem nonsing (hB : B.det ≠ 0) : T.det ≠ 0 := by
  have e : (Reduced.lift v * T).det ≠ 0 := by
    rw [h.lift, det_smul, det_mul]
    exact mul_ne_zero (pow_ne_zero _ h.pos.ne') (mul_ne_zero (pullMat_det h.det) hB)
  rw [det_mul] at e
  exact (mul_ne_zero_iff.mp e).2

theorem weight_pos : 0 < a * Reduced.den v :=
  mul_pos h.pos h.good.den_pos

/-- Principal normalization. The weight `a * Reduced.den v` is
the time lapse in the input metric (if τ is pulled to canonical time). -/
theorem principal (ξ η) :
    (a * Reduced.den v) * bil (psym v) (Jᵀ *ᵥ ξ) (Jᵀ *ᵥ η) =
      bil (mat g)⁻¹ ξ η := by
  rw [mul_assoc, psym, smul_bil, mul_inv_cancel_left₀ h.good.den_pos.ne',
    Reduced.invG, h.body, map_smul, mat_inv_real_smul, smul_bil,
    mul_inv_cancel_left₀ h.pos.ne']
  rw [← bil_pull, pull, transpose_transpose, Matrix.mul_assoc,
    inv_mat_pullMat_transpose h.det, ← Matrix.mul_assoc, mul_inv_mat h.det, Matrix.one_mul]

theorem weight {τ} (hτ : Jᵀ *ᵥ τ = Pi.single 0 1) :
    a * Reduced.den v = lapse τ g := by
  rw [lapse, ← h.principal, hτ, bil_single, h.good.goodA.2,
    mul_neg_one, neg_neg]

theorem constraint (ξ k) :
    sC v (Jᵀ *ᵥ ξ) *ᵥ T *ᵥ k =
      Jᵀ *ᵥ lorenz g ξ *ᵥ B *ᵥ k := by
  rw [sC, mulVec_mulVec, Matrix.mul_assoc, h.lift, Matrix.mul_smul, h.body,
    lorenz_smul_left h.pos.ne', Matrix.smul_mul, smul_inv_smul₀ h.pos.ne',
    ← mulVec_mulVec, ← mulVec_mulVec, lorenz_mulVec, lorenz_mulVec,
    rev_pullMat h.det, mat_pullMat, mulVec_mulVec ξ, inv_mat_pullMat_transpose h.det]
  rw [mulVec_mulVec ξ, Matrix.mul_assoc, ← Matrix.mul_assoc J, mul_inv_mat h.det,
    Matrix.one_mul, ← mulVec_mulVec, ← mulVec_mulVec]

private theorem flux :
    dewitt (Reduced.body v) * (Reduced.lift v * T) =
      a • (stressMat J * (dewitt g * B)) := by
  rw [h.body, dewitt_smul h.pos.ne', h.lift, Matrix.mul_smul]
  congr 1
  refine ext_mulVec fun x => ?_
  simp only [← mulVec_mulVec]
  exact dewitt_pullMat h.det g _

/-- Converting the link to stress. -/
theorem stress :
    normE v * T = (a * Reduced.den v) • (stressMat J * (dewitt g * B)) := by
  rw [normE, Matrix.smul_mul, Matrix.mul_assoc, h.flux, smul_smul, mul_comm _ a]

theorem feed :
    (a * Reduced.den v) • (feedMat J v * (dewitt g * B)) = T := by
  rw [feedMat, Matrix.mul_assoc, ← Matrix.mul_smul, ← h.stress,
    ← Matrix.mul_assoc, inv_mul_mat h.good.normE_det, Matrix.one_mul]

/-- TT bilinear form, as a matrix. -/
theorem TT :
    Tᵀ * tt v * T = (dvol g)⁻¹ • (Bᵀ * dewitt g * B) := by
  have d : (pullMat J)ᵀ * stressMat J = |J.det| • 1 := by
    rw [stressMat, Matrix.mul_smul, ← transpose_mul, ← pullMat_mul,
      mul_inv_mat h.det, pullMat_one, transpose_one]
  rw [tt, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, h.flux, ← Matrix.mul_assoc, ← transpose_mul, h.body, dvol_smul,
    dvol_pullMat, h.lift, transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (stressMat J), d, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, smul_smul, smul_smul, smul_smul, Matrix.mul_assoc]
  congr 1
  rw [mul_inv, mul_inv]
  field_simp [h.pos.ne', abs_ne_zero.mpr h.det]

theorem constraint_iff (ξ k) :
    sC v (Jᵀ *ᵥ ξ) *ᵥ T *ᵥ k = 0 ↔ lorenz g ξ *ᵥ B *ᵥ k = 0 := by
  have d : Jᵀ.det ≠ 0 := by rw [det_transpose]; exact h.det
  rw [h.constraint]
  conv_rhs => rw [← (mv_inj d).eq_iff, mulVec_zero]

open Stab.Laser

theorem lor_iff (ξ A) :
    lorOK v (Jᵀ *ᵥ ξ) (cmul T A) ↔
      lorenz g ξ *ᵥ B *ᵥ reVec A = 0 ∧ lorenz g ξ *ᵥ B *ᵥ imVec A = 0 := by
  rw [lorOK_parts_iff, reVec_cmul, imVec_cmul, h.constraint_iff, h.constraint_iff]

theorem pair (A C) :
    pairTT v (cmul T A) (cmul T C) =
      2 * (A ⬝ᵥ cmul ((dvol g)⁻¹ • (Bᵀ * dewitt g * B)) C) := by
  rw [pairTT, cmul_dot, ← cmul_mul, ← cmul_mul, h.TT]

end Transition

theorem Transition.post {g B v J T a} (h : Transition g B v J T a) (R) :
    Transition g (B * R) v J (T * R) a :=
  { h with
    lift := by
      rw [← Matrix.mul_assoc, h.lift, Matrix.smul_mul, Matrix.mul_assoc] }

theorem frame_transition {f u} (s : Sliced (localMetric f u)) :
    ∃ a, Transition (decode f.1 u) (gradDecode f.1 u) (encode f u) f.2 (link f u) a := by
  rw [link_eq s]
  have h := (coat_transition s).post (gradDecode f.1 u)
  rw [Matrix.one_mul] at h
  exact ⟨_, h⟩

section

variable {p : Param} {u : Ten ℝ} {J : Mat 4 4} {a : ℝ}

theorem back_square (s : Sound p u)
    (h : Transition (decode p.cell u) (gradDecode p.cell u)
      (encode p.frame u) J (link p.frame u) a)
    (t : Jᵀ *ᵥ p.time = Pi.single 0 1) :
    feedMat J (encode p.frame u) * backing p.cell p.charge u = (via p u)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [backing, via, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ratio, div_mul_cancel₀ _ s.den_pos.ne', ← Matrix.mul_smul, ← h.weight t, h.feed,
    inv_mul_mat s.det]

theorem symbol_square
    (h : Transition (decode p.cell u) (gradDecode p.cell u)
      (encode p.frame u) J (link p.frame u) a)
    (t : Jᵀ *ᵥ p.time = Pi.single 0 1) (ξ η) :
    bil (qform.a (p, u)) (Jᵀ *ᵥ ξ) (Jᵀ *ᵥ η) =
      (den p.charge (decode p.cell u))⁻¹ * bil (mat (decode p.cell u))⁻¹ ξ η := by
  simp only [qform, smul_bil, ratio]
  rw [div_eq_inv_mul, ← h.weight t, mul_assoc, h.principal]

end

end

/-! ## At the zero unknown -/

section

variable {m : Mint} {b : Bool} {y : V 4}

theorem local_zero (m : Mint) (b y) :
    localMetric (m.frame b y) 0 = gout b m.g y := by
  rw [localMetric, decode_zero]; rfl

theorem encode_zero (m : Mint) (b y) : encode (m.frame b y) 0 = m.base b y := by
  rw [encode, local_zero]; rfl

theorem link_zero (s : Sound (m.par b y) 0) : link (m.frame b y) 0 = m.T b y := by
  rw [link_eq (f := m.frame b y) s.sliced, decode_zero, gradDecode_zero, Matrix.mul_one]
  rfl

theorem T_germ (s : Sound (m.par b y) 0) (h : Cd (m.par b) y) :
    m.T b =ᶠ[𝓝 y] (fun t => link (m.frame b t) 0) :=
  ((h.continuousAt.prodMk_nhds continuousAt_const).eventually
    (isOpen_sound.eventually_mem (x := (m.par b y, 0)) s)).mono
    fun _ g => (link_zero g).symm

theorem lin_zero_cd {p} (s : Sound p 0) :
    Cd (fun p => form.lin (p, 0)) p :=
  Form.smoothAt.lin (z := (p, 0)) ((smooth s).form 1) |>.comp p
    (contDiffAt_id.prodMk contDiffAt_const)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.Build
