module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Wave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignHClass
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shocks and attenuation for the torus waves

Wave adapters for `DampDesign`; geometric optics part
(no sign calculus estimates).

* `Regular.minorant`: construct the He escape function in the laser shock regime.
* Estimates on effective attenuation η: HPath and a difference estimate
  using just the values of principal coefficients.
* `Damp.Baffle.rate`: damping improves the recurrence rate on marked rays.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He

set_option autoImplicit false

open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

open Set Filter Ultra PDE Micro Stab.Laser Axis
open scoped Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "Fields " ι:arg => ℝ → WC 3 ι

variable {I : Type}

@[expose] public def topMatrix (w : Fields I) : V 4 → A :=
  Ground.uncurry fun t => (w t).a

public lemma topMatrix_tx (w : Fields I) (t : ℝ) (x : V 3) :
    topMatrix w (tx t x) = (w t).a x := by
  rw [topMatrix, Ground.uncurry, sp_tx, tx_zero]

public lemma ham_eq (w : Fields I) (t) (z) :
    ham w t z = branch ((w t).a z.1, z.2) := by
  rw [ham, WC.p, pol_false, one_mul]; rfl

public lemma wc_strict {w : WC 3 I} {M} (h : w.Hyp M) (x) : Strict (w.a x) := by
  intro ξ hξ
  have d : 0 < ξ ⬝ᵥ ξ := Real.sqrt_pos.mp (rad_pos_iff.mpr hξ)
  exact pos_of_mul_pos_right (d.trans_le (h.pos x ξ)) (zero_le_one.trans h.one_le)

variable [Fintype I]
variable {w : Fields I} {T : Set ℝ} {k : ℕ} {t : ℝ}

private lemma rc_strict (h : WC.Region T k w) (ht : t ∈ T) (x) :
    Strict ((w t).a x) :=
  let ⟨_, g⟩ := h.hyp ht
  wc_strict g x

private lemma rc_cd (h : WC.Region T k w) (ht : t ∈ T) (x) :
    ContDiffAt ℝ k (topMatrix w) (tx t x) :=
  (h.cd ht x).fst

private lemma rc_per (h : WC.Region T k w) (ht : t ∈ T) (x j) :
    (w t).a (x + latt j) = (w t).a x :=
  congrArg Prod.fst (h.per ht x j)

omit [Fintype I] in
private lemma top_comp (w : Fields I) (q : Q) :
    (w q.1).a q.2.1 = topMatrix w (Axis.base q) :=
  (topMatrix_tx ..).symm

private lemma rc_cd' (h : WC.Region T k w) (ht : t ∈ T) (z) :
    ContDiffAt ℝ k (fun q : Q => (w q.1).a q.2.1) (t, z) := by
  simp only [top_comp]
  exact (rc_cd h ht z.1).comp (t, z) (f := Axis.base) cd_base.contDiffAt

/-! ## Compatibility of wave Hamiltonians -/

private lemma ham_class (h : WC.Region T k w) (ht : t ∈ T) :
    HClass k 1 (ham w t) where
  cd {z} hz := by
    rw [show ham w t = _ from funext (ham_eq w t)]
    have b := (rc_cd' h ht z).comp z (f := fun y => (t, y))
      (contDiffAt_const.prodMk contDiffAt_id)
    exact (cd_branch (rc_strict h ht _) hz).comp z
      (f := fun y => ((w t).a y.1, y.2)) (b.prodMk contDiffAt_snd)
  dil _ _ hr := by
    rw [ham_eq, ham_eq, dilPhase, Real.rpow_one]
    exact branch_smul _ _ hr.le
  deck {z} _ j := by
    rw [ham_eq, ham_eq]
    exact congrArg (fun a => branch (a, z.2)) (rc_per h ht z.1 j)

private lemma d_ham (h : WC.Region T 1 w) (ht : t ∈ T)
    {z : PS 3} (hz : z.2 ≠ 0) (v : PS 3) :
    fderiv ℝ (ham w t) z v =
      fderiv ℝ branch (topMatrix w (tx t z.1), z.2)
        (fderiv ℝ (topMatrix w) (tx t z.1) (tx 0 v.1), v.2) := by
  have e : ham w t = branch ∘ (fun y => (topMatrix w (tx t y.1), y.2)) := by
    funext y
    rw [Function.comp_apply, topMatrix_tx, ham_eq]
  have s : Strict (topMatrix w (tx t z.1)) := by
    rw [topMatrix_tx]
    exact rc_strict h ht _
  have a := ((rc_cd h ht z.1).differentiableAt (by simp)).hasFDerivAt.comp z
    (f := fun y : PS 3 => tx t y.1)
    ((txCLE 3).hasFDerivAt.comp z ((hasFDerivAt_const ..).prodMk hasFDerivAt_fst))
  have b := ((cd_branch s hz).differentiableAt one_ne_zero).hasFDerivAt.comp z
    (f := fun y : PS 3 => (topMatrix w (tx t y.1), y.2)) (a.prodMk hasFDerivAt_snd)
  rw [e, b.fderiv]; rfl

private lemma vf (h : WC.Region T 1 w) (ht : t ∈ T)
    {z : PS 3} (hz : z.2 ≠ 0) :
    hamVF (ham w t) z = field (topMatrix w) (t, z) := by
  unfold hamVF
  apply Prod.ext <;> funext i
  · simp only [d_ham h ht hz, show tx 0 (0 : V 3) = 0 from (txCLE 3).map_zero, map_zero]
    rfl
  · have single : tx 0 (Pi.single i 1) = Pi.single i.succ 1 := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · simp
      · simp [Pi.single_apply]
    simp only [d_ham h ht hz, single]
    rfl

private lemma flux_joint (h : WC.Region T 1 w) (ht : t ∈ T)
    {z : PS 3} (hz : z.2 ≠ 0)
    {g : Q → ℝ} (hg : DifferentiableAt ℝ g (t, z)) :
    hTime (Function.curry g) t z + hamApply (ham w t) (Function.curry g t) z =
      flux (field (topMatrix w)) g (t, z) := by
  have a : hTime (Function.curry g) t z = fderiv ℝ g (t, z) (1, 0) :=
    (hg.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).deriv
  have b (v : PS 3) :
      fderiv ℝ (Function.curry g t) z v = fderiv ℝ g (t, z) (0, v) :=
    congrArg (fun L : PS 3 →L[ℝ] ℝ => L v)
      (hg.hasFDerivAt.comp z ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id z))).fderiv
  rw [a, hamApply, vf h ht hz, b, ← map_add]
  simp [flux]

private lemma hpath_global {g : Q → ℝ} (hg : Global k g) :
    HPath univ k 0 (Function.curry g) where
  cd _ _ hz := hg.cd hz
  dil {t} _ z _ _ hr := by
    rw [Real.rpow_zero, one_smul]
    exact hg.hom (t, z) hr
  deck {t} _ z _ j := hg.per j (t, z)

private lemma flux_dil (h : WC.Region T 1 w) (ht : t ∈ T)
    {z : PS 3} (hz : z.2 ≠ 0)
    {g : Q → ℝ} (hg : Global k g) (hk : 1 ≤ k)
    {r : ℝ} (hr : 0 < r) :
    hTime (Function.curry g) t z + hamApply (ham w t) (Function.curry g t) z =
      flux (field (topMatrix w)) g (t, dilPhase r z) := by
  have nz : (dilPhase r z).2 ≠ 0 := smul_ne_zero hr.ne' hz
  have cls : HClass 1 0 (Function.curry g t) := by
    have b := hpath_global hg
    refine ⟨?_, fun n _ => b.dil trivial n, fun n => b.deck trivial n⟩
    exact fun {y} n => ((hg.cd n).comp y (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by exact_mod_cast hk)
  have ham := ((ham_class h ht).hamApply (k := 0) cls).dil hz hr
  norm_num only [add_zero, sub_self, Real.rpow_zero, one_smul] at ham
  rw [← flux_joint h ht nz ((hg.cd nz).differentiableAt
    (by exact_mod_cast Nat.ne_zero_of_lt hk)), ham]
  have e : (fun s => Function.curry g s (dilPhase r z)) =
      (fun s => Function.curry g s z) := funext fun s => hg.hom (s, z) hr
  simp only [hTime, e]

private def scale (g : Q → ℝ) := fun q => 4 * g q

private lemma scale_flux {g : Q → ℝ} {q} (hg : DifferentiableAt ℝ g q)
    (X : Field) : flux X (scale g) q = 4 * flux X g q :=
  congrArg (fun L : Q →L[ℝ] ℝ => L (1, X q)) (hg.hasFDerivAt.const_mul 4).fderiv

private lemma tiny_scale {s : Scale} {g : Hy (Q → ℝ)} (hg : Tiny s k g) :
    Tiny s k (scale g) where
  glob := hg.glob.mono fun h =>
    ⟨fun n => contDiffAt_const.mul (h.cd n),
      fun q _ hr => congrArg (4*·) (h.hom q hr),
      fun j q => congrArg (4*·) (h.per j q)⟩
  near n hn := by
    obtain ⟨a, b⟩ := hg.near n hn
    have h : 4 ≲[s.poly] 1 := by ugrow []
    exact ⟨by unfold scale; simpa only [one_mul, smul_eq_mul] using a.const_smul h, by unfold scale; ugrow [b]⟩

/-! ## Feeding the torus escape lemma -/

private def err (w v : Fields I) := Ground.uncurry fun t x => (v t).b x - (w t).b x

private lemma grad_cost (a b : V 4 → A) (x) :
    ‖fderiv ℝ a x - fderiv ℝ b x‖ ≤ 4 * ‖grad a x - grad b x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
  rw [sub_apply, ← sum_smul_grad, ← sum_smul_grad, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i : Fin 4, ‖y‖ * ‖grad a x - grad b x‖ := by
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← smul_sub, norm_smul]
      exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm (grad a x - grad b x) i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; rarith

private def fee (w v : Fields I) := error (topMatrix w) (topMatrix v) (err w v)

private lemma delta_cost (w v : Fields I) (t : ℝ) (z : PS 3) :
    delta w v t z.1 ≤ 4 * fee w v (t, z) := by
  have e : err w v (tx t z.1) = (v t).b z.1 - (w t).b z.1 := by
    rw [err, Ground.uncurry, sp_tx, tx_zero]
  simp only [fee, error, Axis.base, topMatrix_tx, e, delta]
  rw [mul_add, mul_add]
  have h (a : ℝ) (h : 0 ≤ a) : a ≤ 4 * a := by rarith [h]
  exact add_le_add (add_le_add (h _ (norm_nonneg _))
    (grad_cost (topMatrix v) (topMatrix w) _)) (h _ (norm_nonneg _))

variable {P : ℝ}

private lemma per (h : Regular P w) {x} (hx : x ∈ slab (Icc 0 P)) (j : Freq) :
    topMatrix w (x + latt4 j) = topMatrix w x ∧
    grad (topMatrix w) (x + latt4 j) = grad (topMatrix w) x ∧
    (w (x 0)).b (sp x + latt j) = (w (x 0)).b (sp x) := by
  obtain ⟨T, st, h⟩ := h
  have he : (fun y => topMatrix w (y + latt4 j)) =ᶠ[𝓝 x] topMatrix w := by
    filter_upwards [(continuous_apply 0).continuousAt (h.isOpen.mem_nhds (st hx))]
      with y hy
    rw [topMatrix, Ground.uncurry, sp_add_latt4, time_add_latt4]
    exact rc_per h hy _ _
  refine ⟨he.eq_of_nhds, ?_, congrArg (fun v => v.2.1) (h.per (st hx) (sp x) j)⟩
  have f := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at f
  funext i
  rw [grad, pd, f]
  rfl

private lemma slabData (h : Regular P w) {v} (hv : Regular P v) :
    SlabData (Icc 0 P) (topMatrix w) (topMatrix v) (err w v) where
  per hx j := by
    obtain ⟨a, b, c⟩ := per h hx j
    obtain ⟨a', b', c'⟩ := per hv hx j
    refine ⟨a, a', b, b', ?_⟩
    rw [err, Ground.uncurry, time_add_latt4, sp_add_latt4, c, c']
    rfl

private lemma reg_base (h : Regular P w) (p : V 4) (hp : p ∈ slab (Icc 0 P)) :
    Strict (topMatrix w p) ∧ ContDiffAt ℝ 1 (topMatrix w) p := by
  obtain ⟨T, st, h⟩ := h
  refine ⟨rc_strict h (st hp) _, ?_⟩
  rw [← tx_sp p]
  exact (rc_cd h (st hp) _).of_le (by norm_num)

private lemma scaled_dil (h : Regular P w) (ht : t ∈ Icc 0 P)
    {g : Q → ℝ} (hg : Global k g) (hs : Global k (scale g)) (hk : 1 ≤ k)
    {z : PS 3} (hz : z.2 ≠ 0) :
    hTime (Function.curry (scale g)) t z +
        hamApply (ham w t) (Function.curry (scale g) t) z =
      4 * flux (field (topMatrix w)) g (t, z.1, dir z.2) := by
  obtain ⟨T, st, h⟩ := h
  have hr := inv_pos.mpr (rad_pos_iff.mpr hz)
  rw [flux_dil (h.of_le (by decide)) (st ht) hz hs hk hr]
  refine scale_flux ((hg.cd ?_).differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hk)) _
  exact smul_ne_zero hr.ne' hz

private lemma unit_near (ξ : Hy (V 3)) (hu : Ev (rad ξ = 1)) :
    ∃ x, x ≠ 0 ∧ Near (𝓝 x) ξ := by
  obtain ⟨x, hx, hn⟩ := (isCompact_rad_eq 1).exists_near hu
  exact ⟨x, rad_pos_iff.mp (zero_lt_one.trans_eq (show rad x = 1 from hx).symm), hn⟩

private lemma tiny_small {s : Scale} {g : Hy (Q → ℝ)} (hg : Tiny s k g)
    {q : Hy Q} (ht : Ev (q.1 ∈ Icc 0 P)) (hz : Ev (q.2.2 ≠ 0)) :
    g q ≺ 1 := by
  let p : Hy Q := (q.1, q.2.1, dir q.2.2)
  have l := (hg.at_any (q := p) isCompact_Icc ht (unit_near _ (hz.mono rad_dir))).2
  have e : Ev (g p = g q) := by
    filter_upwards [hg.glob, hz] with i a h
    exact a.hom q (inv_pos.mpr (rad_pos_iff.mpr h))
  ugrow [e, l]

public theorem Regular.minorant (s : Scale) (h : Regular P w) {v : Hy (Fields I)}
    (reg : Ev (Regular P v))
    (shock : Shock s (slab (Icc 0 P))
      (Ground.uncurry fun t => (w t).a)
      (Ground.uncurry fun t => (v t).a)
      (Ground.uncurry fun t x => (v t).b x - (w t).b x)) :
    ∃ g : Hy (ℝ → PS 3 → ℝ), Minorant s.poly P w v g := by
  change Shock _ _ (topMatrix w) (topMatrix v) (err w v) at shock
  obtain ⟨close, g, hg, f⟩ := torus (show 50000 ≠ 0 by decide) isCompact_Icc
    (isCompact_rad_eq 1) (by simp) (reg_base h) (reg.mono (slabData h)) shock
  have hs := tiny_scale hg
  refine ⟨Function.curry (scale g), ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    simpa only [topMatrix_tx] using close (tx t x) ht
  · exact hs.glob.mono fun a => ⟨_, subset_univ _, isOpen_univ, hpath_global a⟩
  · intro t ht z hz
    exact (hs.at_any (q := (t, z)) isCompact_Icc ht (unit_near _ hz)).1
  · intro t ht z hz
    exact tiny_small (q := (t, z)) hs ht hz
  · filter_upwards [reg, hg.glob, hs.glob, f] with i hr hg hs f t ht z hz
    rw [scaled_dil hr ht hg hs (by decide) hz, ← mul_neg]
    exact (delta_cost w v t (z.1, dir z.2)).trans
      (mul_le_mul_of_nonneg_left
        (le_neg.mpr (f _ ⟨ht, rad_dir hz⟩)) (by norm_num))

/-! ## The attenuation factor -/

namespace Damp
open SmoothBranching.Extensions

private abbrev weight (d : Damp) (t : ℝ) (x : V 3) :=
  d.pulse t * d.mass * d.pad x ^ 2

private def F (d : Damp) (qa : Q × A) :=
  let q := qa.1
  let a := qa.2
  d.weight q.1 q.2.1 *
    ((-branch (a, q.2.2) + d.vel q.2.1 ⬝ᵥ q.2.2) / (2 * √(disc a q.2.2)))

omit [Fintype I] in
private lemma eta_eq (d : Damp) (w : Fields I) (t : ℝ) (z : PS 3) :
    d.eta w t z = F d ((t, z), (w t).a z.1) := by
  rw [eta, ham_eq]
  rfl

variable {d : Damp}

private lemma cd_F (hd : d.Good P) {q : Q} {a : A}
    (h : Strict a) (hz : q.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ d.F (q, a) := by
  have fst : ContDiff ℝ ∞ (fun x : Q × A => x.1) := contDiff_fst
  have w := ((hd.cp.comp fst.fst).mul (contDiff_const (c := d.mass))).mul
    ((hd.cc.comp fst.snd.fst).pow 2)
  have y := contDiff_snd.prodMk fst.snd.snd
  have b := (cd_branch h hz).comp (q, a) (f := fun x => (x.2, x.1.2.2)) y.contDiffAt
  have v := isBoundedBilinearMap_dotProduct.contDiff_comp (hd.cv.comp fst.snd.fst) fst.snd.snd
  have disc := cd_disc.comp y
  exact w.contDiffAt.mul ((b.neg.add v.contDiffAt).div
    (contDiffAt_const.mul (disc.contDiffAt.sqrt (h _ hz).ne'))
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (h _ hz)).ne'))

private lemma F_per (hd : d.Good P) (j : Freq) (q : Q) (a : A) :
    d.F (transQ j q, a) = d.F (q, a) := by
  have e : latt j = grid j := rfl
  simp only [F, weight, transQ, e, hd.pc _ _, hd.pv _ _]

omit [Fintype I] in
public lemma eta_dil (d : Damp) (w : Fields I) (t : ℝ) (z : PS 3)
    {r : ℝ} (hr : 0 < r) :
    d.eta w t (dilPhase r z) = d.eta w t z := by
  simp only [eta_eq, F, dilPhase, branch_smul _ _ hr.le, disc_smul,
    dotProduct_smul, smul_eq_mul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [← mul_neg, ← mul_add, mul_left_comm (2:ℝ) r, mul_div_mul_left _ _ hr.ne']

public lemma Good.eta_path (hd : d.Good P) (h : WC.Region T k w) :
    HPath T k 0 (d.eta w) where
  cd {t} ht z hz := by
    rw [show Function.uncurry (d.eta w) = d.F ∘ (fun q => (q, (w q.1).a q.2.1))
      from funext fun _ => eta_eq ..]
    exact ((cd_F hd (rc_strict h ht _) (q := (t, z)) hz).of_le
      (by exact_mod_cast le_top (a := (k : ℕ∞)))).comp (t, z)
        (f := fun q => (q, (w q.1).a q.2.1)) (contDiffAt_id.prodMk (rc_cd' h ht z))
  dil _ _ _ _ hr := by rw [eta_dil _ _ _ _ hr, Real.rpow_zero, one_smul]
  deck {t} ht z _ j := by
    rw [eta_eq, eta_eq]
    change d.F (transQ j (t, z), (w t).a (z.1 + latt j)) = _
    rw [rc_per h ht, F_per hd]

/-- Even without regularity of v. -/
public lemma Good.eta_bound (hd : d.Good P) (h : Regular P w)
    (v : Hy (Fields I)) {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 P))
    (z : Hy (PS 3)) (nz : Ev (z.2 ≠ 0))
    (c : ‖(v t).a z.1 - (w t).a z.1‖ ≺ 1) :
    d.eta v t z ≲ 1 ∧ d.eta v t z - d.eta w t z ≲ ‖(v t).a z.1 - (w t).a z.1‖ := by
  obtain ⟨T, sub, h⟩ := h
  obtain ⟨t₀, h₀, nt⟩ := isCompact_Icc.exists_near ht
  obtain ⟨x, nx⟩ := exists_near_of_norm_le (.of_forall (norm_reduce_le z.1))
  obtain ⟨ξ, hξ, nξ⟩ := unit_near (dir z.2) (nz.mono rad_dir)
  let q : Hy Q := (t, reduce z.1, dir z.2)
  have nq : Near (𝓝 (t₀, x, ξ)) q := nt.prodMk (nx.prodMk nξ)
  have nw : Near (𝓝 ((w t₀).a x)) ((w t).a z.1) := by
    refine (nq.map_nhds (rc_cd' h (sub h₀) _).continuousAt).congr ?_
    filter_upwards [ht] with i hi
    change (w t).a (reduce z.1) = _
    obtain ⟨j, e⟩ := exists_reduce z.1
    rw [e, rc_per h (sub hi)]
  have nv : Near (𝓝 ((w t₀).a x)) ((v t).a z.1) :=
    nw.trans_dist (by simpa only [dist_eq_norm_sub', near_zero_iff] using c)
  have eq (u : Hy (Fields I)) : Ev (d.eta u t z = d.F (q, (u t).a z.1)) := by
    filter_upwards [nz] with i n
    have r := inv_pos.mpr (rad_pos_iff.mpr n)
    obtain ⟨j, hj⟩ := exists_reduce z.1
    unfold q
    rw [← eta_dil _ _ _ _ r, eta_eq, hj]
    exact (F_per hd j (t, z.1, dir z.2) _).symm
  have cd := cd_F hd (rc_strict h (sub h₀) x) (q := (t₀, x, ξ)) hξ
  constructor
  · have val := norm_bdd ((nq.prodMk nv).map_nhds cd.continuousAt)
    ugrow [val, eq v]
  · obtain ⟨C, V, hV, lip⟩ := (cd.of_le (by simp)).exists_lipschitzOnWith
    have e : Ev (‖d.eta v t z - d.eta w t z‖ ≤ C * ‖(v t).a z.1 - (w t).a z.1‖) := by
      filter_upwards [eq v, eq w, (nq.prodMk nv).mem hV, (nq.prodMk nw).mem hV] with i a b c d
      rw [a, b]
      simpa [Prod.norm_def] using lip.norm_sub_le c d
    ugrow [e]

/-! ## Damping on marked orbits -/

variable {L : ℝ} {Y : Set (ℝ → V 3)}

public lemma Baffle.transfer {a a' : Ground A} {Y' : Set (ℝ → V 3)}
    (h : d.Baffle P L a Y) (hp : 0 ≤ P)
    (e : ∀ t ∈ Icc 0 P, ∀ x, ‖x‖ ≤ 1/2 → d.pulse t ≠ 0 → d.pad x ≠ 0 →
      a t x = a' t x)
    (path : ∀ y' ∈ Y', ∃ y ∈ Y, EqOn y y' (Icc 0 P)) :
    d.Baffle P L a' Y' where
  active t ht x hx h₁ h₂ := by
    rw [← e t ht x hx h₁ h₂]
    exact h.active t ht x hx h₁ h₂
  strength y' hy' := by
    obtain ⟨y, hy, g⟩ := path y' hy'
    refine (h.strength y hy).trans_eq (intervalIntegral.integral_congr ?_)
    rw [uIcc_of_le hp]
    intro t ht
    dsimp only
    rw [g ht]

private lemma wn (hd : d.Good P) (t : ℝ) (x : V 3) : 0 ≤ d.weight t x :=
  mul_nonneg (mul_nonneg (hd.np t) (MeasureTheory.integral_nonneg hd.nc)) (sq_nonneg _)

public lemma Baffle.eta_lower (h : d.Baffle P L (fun t => (w t).a) Y)
    (hd : d.Good P) (hr : Regular P w) (ht : t ∈ Icc 0 P)
    {z : PS 3} (hz : z.2 ≠ 0) :
    d.pulse t * d.mass * d.pad z.1 ^ 2 ≤ 4 * d.eta w t z := by
  rw [eta_eq]
  unfold F
  dsimp only [weight]
  by_cases p : d.pulse t = 0
  · simp [p]
  by_cases x : d.pad z.1 = 0
  · simp [x]
  obtain ⟨T, sub, hr⟩ := hr
  have s := rc_strict hr (sub ht) z.1 _ hz
  have c : cone ((w t).a z.1) (d.vel z.1) := by
    obtain ⟨j, hj⟩ := exists_reduce z.1
    have e : d.pad (reduce z.1) = d.pad z.1 := by rw [hj]; exact hd.pc _ _
    have c := h.active t ht _ (norm_reduce_le z.1) p (e.trans_ne x)
    have v : d.vel (z.1 + latt j) = d.vel z.1 := hd.pv _ _
    rwa [hj, rc_per hr (sub ht), v] at c
  rw [mul_left_comm (4:ℝ)]
  refine le_mul_of_one_le_right (wn hd _ _) ?_
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr s))]
  have b := Real.sqrt_le_sqrt (c z.2)
  rw [Real.sqrt_sq_eq_abs, abs_le, add_dotProduct] at b
  unfold branch
  dsimp only
  rarith [b.1]

public lemma Baffle.nonneg (h : d.Baffle P L (fun t => (w t).a) Y)
    (hd : d.Good P) (hr : Regular P w) (ht : t ∈ Icc 0 P)
    {z : PS 3} (hz : z.2 ≠ 0) :
    0 ≤ d.eta w t z :=
  nonneg_of_mul_nonneg_right ((wn hd _ _).trans (h.eta_lower hd hr ht hz)) (by norm_num)

private lemma eta_cont (hd : d.Good P) (hr : Regular P w) {y : ℝ → PS 3}
    (hy : ContinuousOn y (Icc 0 P)) (ny : ∀ t ∈ Icc 0 P, (y t).2 ≠ 0) :
    ContinuousOn (fun t => d.eta w t (y t)) (Icc 0 P) := by
  obtain ⟨T, s, h⟩ := hr
  intro t ht
  exact ((hd.eta_path h).cd (s ht) (ny t ht)).continuousAt.tendsto.comp
    (continuousWithinAt_id.prodMk_nhds (hy t ht))

public lemma Baffle.integral (h : d.Baffle P L (fun t => (w t).a) Y)
    (hd : d.Good P) (hr : Regular P w) (hp : 0 ≤ P)
    {y : ℝ → PS 3} (mem : (fun t => (y t).1) ∈ Y)
    (hy : ContinuousOn y (Icc 0 P)) (ny : ∀ t ∈ Icc 0 P, (y t).2 ≠ 0) :
    L * P ≤ ∫ t in 0..P, d.eta w t (y t) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  rw [← intervalIntegral.integral_const_mul, ← mul_assoc]
  refine (h.strength _ mem).trans (intervalIntegral.integral_mono_on hp ?_ ?_
    (fun t ht => h.eta_lower hd hr ht (ny t ht)))
  · exact ((hd.cp.continuous.continuousOn.mul continuousOn_const).mul
      ((hd.cc.continuous.comp_continuousOn hy.fst).pow 2)).intervalIntegrable_of_Icc hp
  · exact (continuousOn_const.mul (eta_cont hd hr hy ny)).intervalIntegrable_of_Icc hp

end Damp

variable [DecidableEq I]

/-- Scalar modification of transport; commuting factor formula. -/
public lemma ampAlong_sub_scalar (hp : 0 ≤ P)
    {b : ℝ → Matrix I I ℂ} (hb : ContinuousOn b (Icc 0 P))
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 P)) :
    ampAlong (fun t => b t - c t • 1) 0 P =
      Real.exp (-(∫ t in 0..P, c t)) • ampAlong b 0 P := by
  let e (t : ℝ) := c (projIcc 0 P hp t)
  have ce : Continuous e := hc.domRestrict.comp continuous_projIcc
  have eq : EqOn c e (Icc 0 P) := fun t ht => by simp [e, projIcc_of_mem hp ht]
  rw [intervalIntegral.integral_congr (g := e) (by rwa [uIcc_of_le hp])]
  let r (t : ℝ) := Real.exp (-(∫ s in 0..t, e s))
  have i := left_mem_Icc.mpr hp
  refine ampAlong_eq isPreconnected_Icc (hb.sub (hc.smul continuousOn_const))
    (b := fun t => b t - c t • 1) (g := fun t => r t • ampAlong b 0 t) ?_ i ?_ (right_mem_Icc.mpr hp)
  · intro t ht
    have dr : HasDerivAt r (r t * -(c t)) t := by
      rw [eq ht]
      exact (ce.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp
    rw [Matrix.mul_smul, sub_mul, Matrix.smul_mul, one_mul,
      smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul, ← mul_neg]
    exact dr.hasDerivWithinAt.smul (ampAlong_hasDerivWithinAt isPreconnected_Icc hb i ht)
  · simp [r, ampAlong_self]

variable {p : ℝ → PS 3 → ℝ} {l l' : ℝ → PS 3 → Matrix I I ℂ}
variable {z : PS 3} {r L : ℝ}

/-- A period suppression exp(−B) improves rate accordingly. -/
public lemma Rate.suppress (h : Rate P p l r z) {B : ℝ} (b : L * P ≤ B)
    (e : pay P p l' z = Real.exp (-B) • pay P p l z) :
    Rate P p l' (r-L) z := by
  obtain ⟨r', hr, C, hC⟩ := h.bound
  refine ⟨h.nz, h.fixed, r'-L, by rarith [hr], C, fun n => ?_⟩
  rw [e, smul_pow, ← Real.exp_nat_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hb : (n:ℝ) * -B ≤ -(L * n * P) := by
    rarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)]
  refine (mul_le_mul (Real.exp_le_exp.mpr hb) (hC n) (norm_nonneg _)
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  exact (congrArg (fun x => C * Real.exp x) (by rarith)).le

/-- On marked rays, convert a bare rate to a stronger rate for the
fully damped transport. The ray regularity inputs are to be discharged
by standard ray theory in the application. -/
public lemma Damp.Baffle.rate {Y : Set (ℝ → V 3)} {d : Damp} {j : ℝ}
    (h : d.Baffle P L (fun t => (w t).a) Y) (hd : d.Good P)
    (hr : Regular P w) (hp : 0 ≤ P)
    (rr : Rate P (ham w) (rate w j) r z)
    (y : (fun t => (ray (ham w) 0 z t).1) ∈ Y)
    (rayreg : ∀ t ∈ Icc 0 P, (ray (ham w) 0 z t).2 ≠ 0 ∧
      ContinuousAt (ray (ham w) 0 z) t)
    (cont : ContinuousOn (fun t => rate w j t (ray (ham w) 0 z t)) (Icc 0 P)) :
    Rate P (ham w) (d.full w j) (r-L) z := by
  have ny := fun t ht => (rayreg t ht).1
  have hy : ContinuousOn (ray (ham w) 0 z) (Icc 0 P) :=
    fun t ht => (rayreg t ht).2.continuousWithinAt
  apply rr.suppress (h.integral hd hr hp y hy ny)
  unfold pay rayAmp
  exact ampAlong_sub_scalar hp cont (Damp.eta_cont hd hr hy ny)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He
