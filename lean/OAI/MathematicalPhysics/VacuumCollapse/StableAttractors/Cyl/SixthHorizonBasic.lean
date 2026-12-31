module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDynamics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.HJ -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import Mathlib.Analysis.Calculus.FDeriv.Symmetric -- internal
import Mathlib.Analysis.Calculus.MeanValue -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Elementary horizon geometry and dynamics (V B2)

We use the conormal as a momentum on the graph. The normalized lift
is invariant (`IsHorizon.dflow_lift`) by the null surface characteristic
equations. On sections it is Legendrian (`IsHorizon.taut_lift`).
Also includes basic results such as uniqueness of a global attracting
horizon.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Ray Set Filter Topology

variable {s : Side} {g : GField} {h : Horizon} {I : Set ℝ} {k j : ℕ∞} {L : ℝ}

/-! ## Position graph -/

namespace IsHorizon

section
variable (hh : IsHorizon k s g I h) {θ : X 3} {a : ℝ} {x : X 4}
include hh

lemma of_le (hj : j ≤ k) : IsHorizon j s g I h := /-impl-/
  ⟨hh.radial, hh.axis, fun x ha hx => (hh.reg x ha hx).lower hj, hh.range, hh.null⟩

lemma mono {I' : Set ℝ} (hi : I' ⊆ I) : IsHorizon k s g I' h := /-impl-/
  ⟨hh.radial, hh.axis, fun x ha => hh.reg x (hi ha),
    fun x ha => hh.range x (hi ha), fun x ha => hh.null x (hi ha)⟩

lemma change_metric {g' : GField}
    (hg : ∀ x : X 4, x 0 ∈ I → gap h x = 0 → g' x = g x) :
    IsHorizon k s g' I h := /-impl-/ by
  refine ⟨hh.radial, hh.axis, hh.reg, hh.range, ?_⟩
  intro x ha hx
  rw [hg x ha hx]
  exact hh.null x ha hx

lemma reg_gap (ha : x 0 ∈ I) (hx : 0 < rad x) : CAt k (gap h) x := /-impl-/
  (rad_cAt hx).sub (hh.reg x ha hx)

lemma reg_normal (ha : x 0 ∈ I) (hx : 0 < rad x) (hj : j+1 ≤ k) :
    CAt j (normal s h) x := /-impl-/
  (CAt.const s.sign).smul
    (show CAt j (fun y i => pd i (gap h) y) x from
      CAt.pi_iff.mpr fun i => (hh.reg_gap ha hx).pd i hj)

lemma rad_mem (ha : x 0 ∈ I) (hg : gap h x = 0) :
    rad x ∈ Ioo 0.24 0.26 := /-impl-/ by
  rw [show rad x = h x from sub_eq_zero.mp hg]
  exact hh.range x ha

lemma radial_ang (a : ℝ) (θ : X 3) :
    h (X.cons a (ang θ)) = h (X.cons a θ) := /-impl-/
  (hh.radial (X.cons a θ)).symm

lemma radial_smul (a : ℝ) (θ : X 3) {c : ℝ} (hc : 0 < c) :
    h (X.cons a (c • θ)) = h (X.cons a θ) := /-impl-/ by
  rw [← hh.radial_ang, ang_smul hc, hh.radial_ang]

-- begin internal

private lemma height_pos (ha : a ∈ I) (θ : X 3) : 0 < h (X.cons a θ) :=
  lt_trans (by norm_num) (hh.range (X.cons a θ) ha).1

-- end internal

lemma len_pos_eq (ha : a ∈ I) (hn : θ ≠ 0) :
    len (horPos h a θ) = h (X.cons a θ) := /-impl-/ by
  rw [horPos, len_smul, len_ang hn, mul_one, abs_of_pos (hh.height_pos ha θ)]

lemma len_pos_mem (ha : a ∈ I) (hn : θ ≠ 0) :
    len (horPos h a θ) ∈ Ioo 0.24 0.26 := /-impl-/ by
  rw [hh.len_pos_eq ha hn]
  exact hh.range (X.cons a θ) ha

lemma pos_ne (ha : a ∈ I) (hn : θ ≠ 0) : horPos h a θ ≠ 0 := /-impl-/ by
  apply len_pos.mp
  rw [hh.len_pos_eq ha hn]
  exact hh.height_pos ha θ

lemma gap_pos_eq (ha : a ∈ I) (hn : θ ≠ 0) :
    gap h (X.cons a (horPos h a θ)) = 0 := /-impl-/ by
  rw [gap, rad_cons, hh.len_pos_eq ha hn, horPos, hh.radial_smul _ _ (hh.height_pos ha θ),
    hh.radial_ang, sub_self]

lemma pos_ang (a : ℝ) (θ : X 3) : horPos h a (ang θ) = horPos h a θ := /-impl-/ by
  rw [horPos, hh.radial_ang, ang_ang]
  rfl

lemma pos_smul (a : ℝ) (θ : X 3) {c : ℝ} (hc : 0 < c) :
    horPos h a (c • θ) = horPos h a θ := /-impl-/ by
  rw [horPos, hh.radial_smul _ _ hc, ang_smul hc]
  rfl

lemma reg_pos (ha : a ∈ I) (hn : θ ≠ 0) :
    CAt k (fun p => horPos h p.1 p.2) (a, θ) := /-impl-/ by
  have ht := hh.reg (X.cons a θ) ha (by rw [rad_cons]; exact len_pos.mpr hn)
  exact (ht.comp (a, θ) X.contDiff_cons.contDiffAt).smul
    ((contDiffAt_ang hn).comp (a, θ) contDiff_snd.contDiffAt)

section

-- Hypotheses kept for a uniform API on the horizon domain.

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

lemma ang_pos (ha : a ∈ I) (hn : θ ≠ 0) :
    ang (horPos h a θ) = ang θ := /-impl-/ by
  rw [horPos, ang_smul (hh.height_pos ha θ), ang_ang]

lemma pos_eq (ha : x 0 ∈ I) (hg : gap h x = 0) :
    horPos h (x 0) (X.tail x) = X.tail x := /-impl-/ by
  rw [horPos, X.cons_tail, ← show rad x = h x from sub_eq_zero.mp hg, rad, len_smul_ang]

lemma fderiv_gap (hk : 1 ≤ k) (ha : x 0 ∈ I) (hx : 0 < rad x) (v : X 4) :
    fderiv ℝ (gap h) x v = s.sign * (normal s h x ⬝ᵥ v) := /-impl-/ by
  rw [normal, smul_dotProduct, smul_eq_mul, s.sign_cancel,
    dotProduct_comm, fderiv_eq_sum]
  rfl

end

lemma fderiv_gap_rad (hk : 1 ≤ k) (ha : x 0 ∈ I) (hx : 0 < rad x) :
    fderiv ℝ (gap h) x (X.cons 0 (ang (X.tail x))) = 1 := /-impl-/ by
  let θ := ang (X.tail x)
  have hθ : len θ = 1 := len_ang (rad_pos.mp hx)
  let f : ℝ → X 4 := fun t => X.cons (x 0) (t • θ)
  have fr : f (rad x) = x := by
    simp only [f, θ, rad, len_smul_ang, X.cons_tail]
  have fd : HasDerivAt f (X.cons 0 θ) (rad x) := by
    have hmul : HasDerivAt (fun t : ℝ => t • θ) θ (rad x) := by
      simpa only [one_smul] using (hasDerivAt_id' (rad x)).smul_const θ
    exact (X.consEquiv 3).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const (rad x) (x 0)).prodMk hmul)
  have hd : HasFDerivAt (gap h) (fderiv ℝ (gap h) x) (f (rad x)) := by
    rw [fr]
    exact ((hh.reg_gap ha hx).diff hk).hasFDerivAt
  apply (hd.comp_hasDerivAt _ fd).unique
  refine ((hasDerivAt_id' (rad x)).sub_const (h (X.cons (x 0) θ))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  simp only [Function.comp_apply, f, gap, rad_cons, hh.radial_smul _ _ ht,
    len_smul, hθ, abs_of_pos ht, mul_one]

lemma normal_rad (hk : 1 ≤ k) (ha : x 0 ∈ I) (hx : 0 < rad x) :
    X.tail (normal s h x) ⬝ᵥ ang (X.tail x) = s.sign := /-impl-/ by
  have h1 := hh.fderiv_gap_rad hk ha hx
  rw [hh.fderiv_gap hk ha hx, X.dot_tail, X.cons_zero, mul_zero, zero_add, X.tail_cons] at h1
  apply mul_left_cancel₀ s.sign_ne
  rw [h1, s.sign_mul_sign]

lemma normal_ne (hk : 1 ≤ k) (ha : x 0 ∈ I) (hx : 0 < rad x) :
    X.tail (normal s h x) ≠ 0 := /-impl-/ by
  intro he
  have h1 := hh.normal_rad hk ha hx
  rw [he, zero_dotProduct] at h1
  exact s.sign_ne h1.symm

/-! ## Lift -/

lemma ang_lift (ha : a ∈ I) (hn : θ ≠ 0) :
    ang (horLift s h a θ).1 = ang θ := /-impl-/
  hh.ang_pos ha hn

lemma len_lift (ha : a ∈ I) (hn : θ ≠ 0) :
    len (horLift s h a θ).1 ∈ Ioo 0.24 0.26 := /-impl-/
  hh.len_pos_mem ha hn

lemma gap_lift (ha : a ∈ I) (hn : θ ≠ 0) :
    gap h (event a (horLift s h a θ)) = 0 := /-impl-/
  hh.gap_pos_eq ha hn

lemma lift_ang (a : ℝ) (θ : X 3) : horLift s h a (ang θ) = horLift s h a θ := /-impl-/ by
  simp only [horLift, hh.pos_ang]

lemma lift_smul (a : ℝ) (θ : X 3) {c : ℝ} (hc : 0 < c) :
    horLift s h a (c • θ) = horLift s h a θ := /-impl-/ by
  simp only [horLift, hh.pos_smul _ _ hc]

lemma lift_mem (a : ℝ) (hn : θ ≠ 0) : (a, horLift s h a θ) ∈ horSet s h := /-impl-/
  ⟨ang θ, ang_mem hn, (hh.lift_ang a θ).symm⟩

lemma lift_eq {z : Phase 3} (ha : a ∈ I) (hz : (a, z) ∈ horSet s h) :
    horLift s h a z.1 = z := /-impl-/ by
  obtain ⟨θ, hθ, he⟩ := hz
  change z = horLift s h a θ at he
  rw [he, ← hh.lift_ang, hh.ang_lift ha (ne_zero_of_mem_shell hθ), hh.lift_ang]

lemma freq_lift (hk : 1 ≤ k) (ha : a ∈ I) (hn : θ ≠ 0) :
    freq (horLift s h a θ) = 1 := /-impl-/ by
  apply len_ang
  exact hh.normal_ne hk (x := X.cons a (horPos h a θ)) ha
    (len_pos.mpr (hh.pos_ne ha hn))

lemma lift_sign (hk : 1 ≤ k) (ha : a ∈ I) (hn : θ ≠ 0) :
    0 < s.sign * ((horLift s h a θ).2 ⬝ᵥ θ) := /-impl-/ by
  let x := X.cons a (horPos h a θ)
  have hx : 0 < rad x := len_pos.mpr (hh.pos_ne ha hn)
  let n := X.tail (normal s h x)
  have hd : n ⬝ᵥ ang θ = s.sign := by
    rw [← hh.ang_pos ha hn]
    exact hh.normal_rad hk ha hx
  change 0 < s.sign * (ang n ⬝ᵥ θ)
  rw [← len_smul_ang θ, ang, smul_dotProduct, dotProduct_smul, hd, smul_eq_mul, smul_eq_mul,
    mul_left_comm s.sign, mul_left_comm s.sign, s.sign_mul_sign, mul_one]
  exact mul_pos (inv_pos_of_pos (len_pos.mpr (hh.normal_ne hk ha hx))) (len_pos.mpr hn)

-- begin internal

private lemma sq_normal (ha : x 0 ∈ I) (hx : gap h x = 0)
    (ht : Temporal (g x)) :
    (g x).inv.bil (normal s h x) (normal s h x) = 0 := by
  rw [← ht.isMetric.bil_inv_mv]
  exact (hh.null x ha hx).1

-- end internal

/-- Reconstruct full null covector from spatial momentum of `horLift`:
proportional to the horizon normal. -/
lemma cov_lift (hk : 1 ≤ k) (ha : a ∈ I) (hn : θ ≠ 0)
    (hg : GoodAt 0 g (event a (horLift s h a θ))) :
    let z := horLift s h a θ
    let x := event a z
    len (X.tail (normal s h x)) • cov (g x) 0 z.2 = normal s h x := /-impl-/ by
  let x := event a (horLift s h a θ)
  change len (X.tail (normal s h x)) •
    cov (g x) 0 (ang (X.tail (normal s h x))) = normal s h x
  have hx : gap h x = 0 := hh.gap_lift ha hn
  have hsz : 0 < len (X.tail (normal s h x)) :=
    len_pos.mpr (hh.normal_ne hk ha (len_pos.mpr (hh.pos_ne ha hn)))
  rw [← cov_dil _ _ hsz.le, len_smul_ang, mul_zero]
  refine cov_tail hg.temporal ((hh.sq_normal ha hx hg.temporal).trans (neg_zero).symm) ?_
  rw [← dtCov_dot ((g x).inv.mv (normal s h x))]
  exact (hh.null x ha hx).2.le

lemma reg_lift (hj : j+1 ≤ k) (ha : a ∈ I) (hn : θ ≠ 0) :
    CAt j (fun p => horLift s h p.1 p.2) (a, θ) := /-impl-/ by
  have hjk : j ≤ k := le_self_add.trans hj
  have hk : 1 ≤ k := le_add_self.trans hj
  have hp := (hh.reg_pos ha hn).lower hjk
  let f (p : ℝ × X 3) := X.cons p.1 (horPos h p.1 p.2)
  have hf : CAt j f (a, θ) :=
    X.contDiff_cons.contDiffAt.comp _ (contDiff_fst.contDiffAt.prodMk hp)
  have hx : 0 < rad (f (a, θ)) := len_pos.mpr (hh.pos_ne ha hn)
  have hg := (hh.reg_normal ha hx hj).chain hf
  have hg' := X.contDiff_tail.contDiffAt.comp (a, θ) hg
  refine hp.prodMk (CAt.chain (g := ang) ?_ hg')
  exact contDiffAt_ang (hh.normal_ne hk ha hx)

/-- Lift is Legendrian by construction. -/
lemma taut_lift (hk : 2 ≤ k) (ha : a ∈ I) (hn : θ ≠ 0) (v : X 3) :
    taut (horLift s h a θ) (fderiv ℝ (horLift s h a) θ v) = 0 := /-impl-/ by
  let i (x : X 3) := (horLift s h a x).1
  let f (x : X 3) := X.cons a (i x)
  have hl : DifferentiableAt ℝ (horLift s h a) θ :=
    (hh.reg_lift (j := 1) hk ha hn).right.diff1
  have hf : DifferentiableAt ℝ f θ :=
    (X.differentiable_cons _).comp θ ((differentiableAt_const _).prodMk hl.fst)
  have hfe : fderiv ℝ f θ v = X.cons 0 (fderiv ℝ (horLift s h a) θ v).1 := by
    rw [X.fderiv_cons (differentiableAt_const _) hl.fst, fderiv.fst hl, fderiv_fun_const]
    rfl
  have he : (fun x => gap h (f x)) =ᶠ[𝓝 θ] (fun _ => 0) :=
    (eventually_ne_nhds hn).mono fun _ hne => hh.gap_lift ha hne
  have hx : 0 < rad (f θ) := len_pos.mpr (hh.pos_ne ha hn)
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  have e := fderiv_chain ((hh.reg_gap ha hx).diff hk1) hf v
  rw [he.fderiv_eq, fderiv_fun_const, hfe,
    hh.fderiv_gap hk1 ha hx, X.dot_tail, X.cons_zero, mul_zero, zero_add, X.tail_cons] at e
  change ang (X.tail (normal s h (f θ))) ⬝ᵥ _ = 0
  rw [ang, smul_dotProduct, (mul_eq_zero.mp e.symm).resolve_left s.sign_ne, smul_zero]

/-- `d` of the tautological identity: isotropy of lift. -/
lemma omega_lift (hk : 2 ≤ k) (ha : a ∈ I) (hn : θ ≠ 0) (v w : X 3) :
    omega (fderiv ℝ (horLift s h a) θ v) (fderiv ℝ (horLift s h a) θ w) = 0 := /-impl-/ by
  let i := horLift s h a
  let y (x : X 3) := (i x).1
  have hy : CAt 2 y θ := ((hh.reg_pos ha hn).right).lower hk
  have hy' : DifferentiableAt ℝ (fderiv ℝ y) θ :=
    (hy.fderiv_c (l := 1) le_rfl).diff1
  have hi {x : X 3} (hx : x ≠ 0) : DifferentiableAt ℝ i x :=
    (hh.reg_lift (j := 1) hk ha hx).right.diff1
  have y' {x : X 3} (hx : x ≠ 0) (u : X 3) :
      fderiv ℝ y x u = (fderiv ℝ i x u).1 := by
    rw [fderiv.fst (hi hx)]
    rfl
  have eq (v w : X 3) :
      0 = (i θ).2 ⬝ᵥ fderiv ℝ (fderiv ℝ y) θ v w +
        taut (fderiv ℝ i θ v) (fderiv ℝ i θ w) := by
    have he : (fun x => (i x).2 ⬝ᵥ fderiv ℝ y x w) =ᶠ[𝓝 θ] (fun _ => 0) := by
      filter_upwards [eventually_ne_nhds hn] with x hx
      rw [y' hx]
      exact hh.taut_lift hk ha hx w
    have hd := fderiv_dot (hi hn).snd (hy'.clm_apply (differentiableAt_const w)) v
    rw [he.fderiv_eq, fderiv_fun_const, fderiv_eval_const hy', y' hn, fderiv.snd (hi hn)] at hd
    exact hd
  have he := (eq v w).symm.trans (eq w v)
  rw [hy.isSymmSndFDerivAt (by simp) v w] at he
  exact sub_eq_zero.mpr (add_left_cancel he)

lemma diff_ang_lift (hk : 2 ≤ k) (ha : a ∈ I) (hn : θ ≠ 0) (v : X 3) :
    fderiv ℝ ang (horLift s h a θ).1 (fderiv ℝ (horLift s h a) θ v).1 =
      fderiv ℝ ang θ v := /-impl-/ by
  have hi : DifferentiableAt ℝ (horLift s h a) θ :=
    (hh.reg_lift (j := 1) hk ha hn).right.diff1
  have he : (fun x => ang (horLift s h a x).1) =ᶠ[𝓝 θ] ang :=
    (eventually_ne_nhds hn).mono fun _ hx => hh.ang_lift ha hx
  have hne : (horLift s h a θ).1 ≠ 0 := hh.pos_ne ha hn
  have hd := fderiv_chain (a := fun x => (horLift s h a x).1) (differentiableAt_ang hne) hi.fst v
  rw [he.fderiv_eq, fderiv.fst hi] at hd
  exact hd.symm

lemma flow_ang (a b : ℝ) (θ : X 3) :
    horFlow s g h a b (ang θ) = horFlow s g h a b θ := /-impl-/ by
  rw [horFlow, hh.lift_ang]
  rfl

lemma flow_smul (a b : ℝ) (θ : X 3) {c : ℝ} (hc : 0 < c) :
    horFlow s g h a b (c • θ) = horFlow s g h a b θ := /-impl-/ by
  rw [horFlow, hh.lift_smul _ _ hc]
  rfl

lemma flow_self (ha : a ∈ I) (hn : θ ≠ 0) :
    horFlow s g h a a θ = ang θ := /-impl-/ by
  rw [horFlow, dflow_self]
  exact hh.ang_lift ha hn

-- begin internal
/- Apply characteristic propagation as long as the segment is
available and stays away from the axis. -/

private lemma along_normal (hk : 2 ≤ k)
    (hg : ∀ x ∈ tube 1, x 0 ∈ I → GoodAt 2 g x)
    {a b : ℝ} (hi : uIcc a b ⊆ I) (hn : θ ≠ 0)
    (hs : Flows g 0 a b (horLift s h a θ))
    (hpos : ∀ u ∈ uIcc a b, 0 < rad (event u (flow g 0 a u (horLift s h a θ)))) :
    let z := flow g 0 a b (horLift s h a θ)
    gap h (event b z) = 0 ∧
    ∃ d > (0 : ℝ), z.2 = d • X.tail (normal s h (event b z)) := by
  let i := horLift s h a θ
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  let f (x : X 4) := s.sign * gap h x
  have fz (x : X 4) : f x = 0 ↔ gap h x = 0 := by
    simp only [f, mul_eq_zero, s.sign_ne, false_or]
  have fr (x : X 4) (ha : x 0 ∈ I) (hx : 0 < rad x) : CAt 2 f x :=
    (CAt.const _).mul ((hh.reg_gap ha hx).lower hk)
  have fd : Ray.diff f = normal s h := by
    unfold Ray.diff pd
    rw [show f = s.sign • gap h from rfl, fderiv_const_smul_field]
    rfl
  let x := event a i
  have ha : a ∈ I := hi left_mem_uIcc
  have hx : 0 < rad x := len_pos.mpr (hh.pos_ne ha hn)
  have hn0 := len_pos.mpr (hh.normal_ne hk1 ha hx)
  have xt : x ∈ tube 1 := le_trans (hh.len_lift ha hn).2.le (by norm_num)
  have hm : Ray.momentum g 0 a i =
      (len (X.tail (normal s h x)))⁻¹ • normal s h x :=
    (eq_inv_smul_iff₀ hn0.ne').mpr (hh.cov_lift hk1 ha hn ((hg x xt ha).of_le bot_le))
  -- `Flows.normal` propagates `f x = 0` and full conormality up to
  -- positive scale, using that the zero set is null.
  have propagate := hs.normal (f := f)
    (fun u hu => (fr _ (hi hu) (hpos u hu)).continuousAt)
  simp only [fd, fz] at propagate
  refine (propagate ?_ (hh.gap_lift ha hn) (inv_pos.mpr hn0) hm).imp id
    (fun ⟨d, hd, he⟩ => ⟨d, hd, congrArg X.tail he⟩)
  intro u hu _
  refine ⟨fr _ (hi hu) (hpos u hu), ?_, Eventually.of_forall ?_⟩
  · intro he
    apply hh.normal_ne hk1 (hi hu) (hpos u hu)
    rw [he, X.tail_zero]
  · intro w hw wz
    have wt : w ∈ tube 1 := le_trans (hh.rad_mem (hi hw) wz).2.le (by norm_num)
    exact hh.sq_normal (hi hw) wz (hg w wt (hi hw)).temporal

-- end internal

/-- Invariance on any closed interval of the domain. -/
theorem invariant (hk : 2 ≤ k)
    (hg : ∀ x ∈ tube 1, x 0 ∈ I → GoodAt 2 g x)
    {a b : ℝ} (hi : uIcc a b ⊆ I) (hn : θ ≠ 0) :
    Segment g a b (horLift s h a θ) (tube 1) ∧
    dflow g a b (horLift s h a θ) = horLift s h b (horFlow s g h a b θ) ∧
    horFlow s g h a b θ ∈ shell 3 := /-impl-/ by
  let i := horLift s h a θ
  let D := slab (uIcc a b) ∩ {x | 0.2 ≤ rad x}
  have hD : IsCompact D :=
    (slab_compact isCompact_uIcc).inter_right (isClosed_le continuous_const continuous_rad)
  have hDr {x : X 4} (hx : x ∈ D) : 0 < rad x :=
    lt_of_lt_of_le (by norm_num) hx.2
  have ha := hi left_mem_uIcc
  have hb := hi right_mem_uIcc
  have hs : Segment g a b i D := by
    have hz : i.2 ≠ 0 := by
      apply freq_pos.mp
      rw [hh.freq_lift (le_trans (by decide) hk) ha hn]
      exact one_pos
    have hx : event a i ∈ D := by
      have hr := hh.len_lift ha hn
      exact ⟨⟨le_trans hr.2.le (by norm_num), left_mem_uIcc⟩, le_trans (by norm_num) hr.1.le⟩
    -- Continue off the axis: the propagation result keeps us on the
    -- horizon, so there is plenty of radial slack.
    apply continue_compact hD (fun x hx => hg _ hx.1.1 (hi hx.1.2)) hz hx
    intro u hu hs
    have hi' : uIcc a u ⊆ I := (uIcc_subset_uIcc left_mem_uIcc hu).trans hi
    have he := (hh.along_normal hk hg hi' hn hs.flows
      (fun v hv => hDr (hs.stays v hv))).1
    have hr := hh.rad_mem (hi hu) he
    have hc : ContinuousAt (fun v => rad (event v (flow g 0 a v i))) u :=
      continuous_len.continuousAt.comp hs.flows.hasDerivAt.continuousAt.fst
    have he' := hc.eventually (Ioo_mem_nhds hr.1 hr.2)
    filter_upwards [self_mem_nhdsWithin, he'.filter_mono nhdsWithin_le_nhds] with v hv hr
    exact ⟨⟨le_trans hr.2.le (by norm_num), hv⟩, le_trans (by norm_num) hr.1.le⟩
  obtain ⟨he, d, hd, hs'⟩ := hh.along_normal hk hg hi hn hs.flows (fun v hv => hDr (hs.stays v hv))
  let z := flow g 0 a b i
  have hz : z.1 ≠ 0 := rad_pos.mp (hDr hs.mem)
  refine ⟨hs.subset (fun _ hx => hx.1.1), ?_, ang_mem hz⟩
  have hy : horPos h b z.1 = z.1 := hh.pos_eq hb he
  change dir z = horLift s h b (ang z.1)
  rw [hh.lift_ang, horLift, hy]
  apply Prod.ext
  · rfl
  · change ang z.2 = ang (X.tail (normal s h (event b z)))
    rw [hs', ang_smul hd]
end

/-! ## Generator dynamics (global domain) -/

lemma reg_flow_high (hh : IsHorizon k s g univ h)
    (hg : GoodSide k s g) (hk : 2 ≤ k) (hj : j+1 ≤ k)
    (a b : ℝ) {θ : X 3} (hn : θ ≠ 0) :
    CAt j (fun p => horFlow s g h p.1 p.2.1 p.2.2) (a, b, θ) := /-impl-/ by
  let L (p : ℝ × ℝ × X 3) := horLift s h p.1 p.2.2
  have hL : CAt j L (a, b, θ) :=
    (hh.reg_lift hj (mem_univ a) hn).comp (a, b, θ)
      (contDiff_fst.contDiffAt.prodMk contDiff_snd.contDiffAt.snd)
  obtain ⟨hs, _, hm⟩ := hh.invariant hk (fun x hx _ => (hg.good x hx).of_le hk)
    (subset_univ (uIcc a b)) hn
  have hD := hs.flows.dreg_of (k := j)
    (fun u hu => ((hg.good _ (hs.stays u hu)).of_le hj).smooth)
  have hz : (dflow g a b (horLift s h a θ)).1 ≠ 0 := by
    intro he
    have hf := ne_zero_of_mem_shell hm
    exact hf (by rw [horFlow, he, ang_zero])
  have hD' : CAt j (fun p => dflow g p.1 p.2.1 (L p)) (a, b, θ) :=
    hD.comp (f := fun x => (x.1, x.2.1, L x)) (a, b, θ)
      (contDiff_fst.contDiffAt.prodMk (contDiff_snd.contDiffAt.fst.prodMk hL))
  exact (contDiffAt_ang hz).comp (a, b, θ) hD'.fst

section
variable (hh : IsHorizon 2 s g univ h) (hg : GoodSide 2 s g) {θ : X 3}
include hh hg

lemma segment_lift (a b : ℝ) (hn : θ ≠ 0) :
    Segment g a b (horLift s h a θ) (tube 1) := /-impl-/
  (hh.invariant le_rfl (fun x hx _ => hg.good x hx) (subset_univ (uIcc a b)) hn).1

lemma dflow_lift (a b : ℝ) (hn : θ ≠ 0) :
    dflow g a b (horLift s h a θ) = horLift s h b (horFlow s g h a b θ) := /-impl-/
  (hh.invariant le_rfl (fun x hx _ => hg.good x hx) (subset_univ (uIcc a b)) hn).2.1

lemma flow_mem (a b : ℝ) (hn : θ ≠ 0) : horFlow s g h a b θ ∈ shell 3 := /-impl-/
  (hh.invariant le_rfl (fun x hx _ => hg.good x hx) (subset_univ (uIcc a b)) hn).2.2

lemma dflow_mem {a : ℝ} {z : Phase 3} (hz : (a, z) ∈ horSet s h) (b : ℝ) :
    (b, dflow g a b z) ∈ horSet s h := /-impl-/ by
  obtain ⟨θ, hθ, he⟩ := hz
  have hn := ne_zero_of_mem_shell hθ
  change z = horLift s h a θ at he
  rw [he, hh.dflow_lift hg _ _ hn]
  exact ⟨_, hh.flow_mem hg a b hn, rfl⟩

lemma flow_trans (a b c : ℝ) (hn : θ ≠ 0) :
    horFlow s g h b c (horFlow s g h a b θ) = horFlow s g h a c θ := /-impl-/ by
  rw [horFlow, ← hh.dflow_lift hg a b hn,
    (hh.segment_lift hg a b hn).flows.dflow_change (hh.segment_lift hg a c hn).flows]
  rfl

lemma flow_bij (a b : ℝ) : BijOn (horFlow s g h a b) (shell 3) (shell 3) := /-impl-/ by
  have he (a b : ℝ) {θ : X 3} (hn : θ ∈ shell 3) :
      horFlow s g h b a (horFlow s g h a b θ) = θ := by
    rw [hh.flow_trans hg _ _ _ (ne_zero_of_mem_shell hn),
      hh.flow_self (mem_univ _) (ne_zero_of_mem_shell hn), ang_of_mem hn]
  have hf (a b : ℝ) : MapsTo (horFlow s g h a b) (shell 3) (shell 3) :=
    fun _ hn => hh.flow_mem hg a b (ne_zero_of_mem_shell hn)
  exact InvOn.bijOn ⟨@he a b, @he b a⟩ (hf a b) (hf b a)

lemma reg_flow (a b : ℝ) (hn : θ ≠ 0) :
    CAt 1 (fun p => horFlow s g h p.1 p.2.1 p.2.2) (a, b, θ) := /-impl-/
  hh.reg_flow_high hg le_rfl le_rfl a b hn

/-- Linearizing invariance, intertwine angular and full dynamics. -/
lemma diff_dflow_lift (a b : ℝ) (hn : θ ≠ 0) (v : X 3) :
    fderiv ℝ (dflow g a b) (horLift s h a θ) (fderiv ℝ (horLift s h a) θ v) =
      fderiv ℝ (horLift s h b) (horFlow s g h a b θ)
        (fderiv ℝ (horFlow s g h a b) θ v) := /-impl-/ by
  have he : (fun x => dflow g a b (horLift s h a x)) =ᶠ[𝓝 θ]
      (fun x => horLift s h b (horFlow s g h a b x)) :=
    (eventually_ne_nhds hn).mono fun _ hx => hh.dflow_lift hg a b hx
  have hl (a : ℝ) {x : X 3} (hx : x ≠ 0) : DifferentiableAt ℝ (horLift s h a) x :=
    (hh.reg_lift (j := 1) le_rfl (mem_univ _) hx).right.diff1
  have hm := ne_zero_of_mem_shell (hh.flow_mem hg a b hn)
  have hd : DifferentiableAt ℝ (dflow g a b) (horLift s h a θ) :=
    (hh.segment_lift hg a b hn).flows.dreg.right.right.diff1
  have hf : DifferentiableAt ℝ (horFlow s g h a b) θ :=
    (hh.reg_flow hg a b hn).right.right.diff1
  rw [← fderiv_chain hd (hl a hn), he.fderiv_eq]
  exact fderiv_chain (hl b hm) hf v

lemma diff_flow_symm (a b : ℝ) (hn : θ ≠ 0) (v : X 3) :
    fderiv ℝ (horFlow s g h b a) (horFlow s g h a b θ)
      (fderiv ℝ (horFlow s g h a b) θ v) = fderiv ℝ ang θ v := /-impl-/ by
  have he : (fun x => horFlow s g h b a (horFlow s g h a b x)) =ᶠ[𝓝 θ] ang :=
    (eventually_ne_nhds hn).mono fun _ hx =>
      (hh.flow_trans hg a b a hx).trans (hh.flow_self (mem_univ _) hx)
  have hf (a b : ℝ) {x : X 3} (hx : x ≠ 0) : DifferentiableAt ℝ (horFlow s g h a b) x :=
    (hh.reg_flow hg a b hx).right.right.diff1
  have hm := ne_zero_of_mem_shell (hh.flow_mem hg a b hn)
  rw [← fderiv_chain (hf b a hm) (hf a b hn), he.fderiv_eq]

end

end IsHorizon

lemma Periodic.pos (ph : Periodic h L) (a : ℝ) : horPos h (a+L) = horPos h a := /-impl-/ by
  funext θ
  rw [horPos, ph.cons]
  rfl

lemma Periodic.normals (ph : Periodic h L) (s : Side) : Periodic (normal s h) L := /-impl-/ by
  intro x
  have he : (fun y => gap h (y + X.cons L 0)) = gap h := by
    funext y
    rw [gap, ph y, rad, X.tail_add, X.tail_cons, add_zero]
    rfl
  simp only [normal, pd, ← fderiv_comp_add_right, he]

lemma Periodic.lift (ph : Periodic h L) (s : Side) (a : ℝ) :
    horLift s h (a+L) = horLift s h a := /-impl-/ by
  funext θ
  simp only [horLift, ph.pos, (ph.normals s).cons]

lemma Periodic.hor_flow (ph : Periodic h L) (pg : Periodic g L) (s : Side) (a b : ℝ) :
    horFlow s g h (a+L) (b+L) = horFlow s g h a b := /-impl-/ by
  funext θ
  rw [horFlow, ph.lift, pg.dflow]
  rfl

/-! ## Uniqueness -/

namespace Attracts

variable (ha : Attracts s g h) (hh : IsHorizon 2 s g univ h)
include ha hh

/-- Only lifted generators can be trapped (extend arbitrarily far in
the direction opposite to attraction). -/
theorem mem_of_trapped {a : ℝ} {z : Phase 3}
    (ht : ∀ b, 0 ≤ s.sign * (a-b) → Segment g a b z (tube 1)) :
    (a, dir z) ∈ horSet s h := /-impl-/ by
  have hc : IsClosed (horLift s h a '' shell 3) := by
    apply IsCompact.isClosed
    apply (isCompact_shell _).image_of_continuousOn
    intro θ hθ
    exact (hh.reg_lift (j := 1) le_rfl (mem_univ a)
      (ne_zero_of_mem_shell hθ)).right.continuousAt.continuousWithinAt
  have hz : dir z ∈ closure (horLift s h a '' shell 3) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨T, hT, hclose⟩ := ha ε hε
    let b := a - s.sign * (T+1)
    have hb : T < s.sign * (a-b) := by
      rw [show a-b = s.sign * (T+1) by exact sub_sub_cancel _ _, s.sign_cancel]
      exact lt_add_one _
    have hs := ht b (hT.trans hb).le
    obtain ⟨θ, hθ, hd⟩ := hclose b a _ hb hs.dsymm
    rw [hs.flows.dflow_symm] at hd
    exact ⟨_, ⟨θ, hθ, rfl⟩, hd⟩
  obtain ⟨θ, hθ, he⟩ := hc.closure_subset hz
  exact ⟨θ, hθ, he.symm⟩

-- begin internal

private lemma height_eq {h' : Horizon}
    (hh' : IsHorizon 2 s g univ h') {a b : ℝ} (θ : X 3)
    (ht : θ ≠ 0 → ∀ t : ℝ, Segment g a t (horLift s h' b θ) (tube 1)) :
    h' (X.cons b θ) = h (X.cons a θ) := by
  by_cases hn : θ = 0
  · rw [hn, hh'.axis, hh.axis]
  have hz := ha.mem_of_trapped hh (fun t _ => ht hn t)
  obtain ⟨η, hη, he⟩ := hz
  have hy : horPos h' b θ = horPos h a η := congrArg Prod.fst he
  have hy' := congrArg ang hy
  have hη' := ne_zero_of_mem_shell hη
  rw [hh'.ang_pos (mem_univ _) hn, hh.ang_pos (mem_univ _) hη', ang_of_mem hη] at hy'
  rw [← hh'.len_pos_eq (mem_univ _) hn, hy, hh.len_pos_eq (mem_univ _) hη', ← hy', hh.radial_ang]

-- end internal

/-- Under attraction to one horizon there are no other horizons. -/
theorem unique (hg : GoodSide 2 s g)
    {h' : Horizon} (hh' : IsHorizon 2 s g univ h') : h' = h := /-impl-/ by
  funext x
  rw [← X.cons_tail x]
  exact ha.height_eq hh hh' _ (fun hn t => hh'.segment_lift hg _ t hn)

theorem periodic (hg : GoodSide 2 s g) (pg : Periodic g L) : Periodic h L := /-impl-/ by
  intro x
  have he : x + X.cons L 0 = X.cons (x 0 + L) (X.tail x) := by
    apply X.ext_tail
    · simp only [Pi.add_apply, X.cons_zero]
    · simp only [X.tail_add, X.tail_cons, add_zero]
  rw [he, ha.height_eq hh hh (a := x 0) (b := x 0+L), X.cons_tail]
  intro hn t
  rw [← pg.segment]
  exact hh.segment_lift hg _ _ hn

end Attracts

/-! ## Rates -/

lemma bunch_pos (n : ℕ) : 0 < bunch n := /-impl-/ by
  unfold bunch
  positivity

lemma bunch_mono : Monotone bunch := /-impl-/ by
  intro n m hl
  unfold bunch
  exact mul_le_mul_of_nonneg_left (by gcongr) (by norm_num)

lemma HorGrowth.mono {μ μ' : ℝ} (hw : HorGrowth s g h μ) (hl : μ ≤ μ') :
    HorGrowth s g h μ' := /-impl-/ by
  obtain ⟨m, hm, h⟩ := hw
  exact ⟨m, hm.trans_le hl, h⟩

lemma HorGain.mono {r r' : ℝ} (hf : HorGain s g h r) (hl : r' ≤ r) :
    HorGain s g h r' := /-impl-/ by
  obtain ⟨m, hm, h⟩ := hf
  exact ⟨m, lt_of_le_of_lt hl hm, h⟩

lemma Bunched.of_le {n m : ℕ} (hb : Bunched n s g h) (hl : m ≤ n) :
    Bunched m s g h := /-impl-/ by
  obtain ⟨μ, hμ, hw, hf⟩ := hb
  exact ⟨μ, hμ, hw, hf.mono (mul_le_mul_of_nonneg_right (bunch_mono hl) hμ.le)⟩

lemma IsAttractor.of_le {n m : ℕ} (ha : IsAttractor n s g h) (hl : m ≤ n) :
    IsAttractor m s g h := /-impl-/
  ⟨ha.good, ha.horizon, ha.period, ha.attracts, ha.bunched.of_le hl⟩

-- begin internal
/- Two-sided derivative bounds imply their common envelope is at least one. -/

private lemma flow_bound_ge_one (hh : IsHorizon 2 s g univ h) (hg : GoodSide 2 s g)
    {a b M : ℝ} (hf : ∀ θ ∈ shell 3, ‖fderiv ℝ (horFlow s g h a b) θ‖ ≤ M)
    (hb : ∀ θ ∈ shell 3, ‖fderiv ℝ (horFlow s g h b a) θ‖ ≤ M) :
    1 ≤ M := by
  let θ := axis (X 3) 0
  let v := axis (X 3) 1
  have hθ : θ ∈ shell 3 := axis_mem_shell 0
  have hn := ne_zero_of_mem_shell hθ
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (ne_zero_of_mem_shell (axis_mem_shell 1))
  have hd : θ ⬝ᵥ v = 0 := by rw [axis_dot]; rfl
  let w := fderiv ℝ (horFlow s g h a b) θ v
  have hw : ‖w‖ ≤ M * ‖v‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hf _ hθ) hv.le)
  have he : fderiv ℝ (horFlow s g h b a) (horFlow s g h a b θ) w = v := by
    rw [hh.diff_flow_symm hg a b hn v, fderiv_ang_of_mem hθ, tanPart_of_dot hd]
  have hv' : ‖v‖ ≤ M * ‖w‖ := by
    rw [← he]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hb _ (hh.flow_mem hg a b hn)) (norm_nonneg _))
  by_contra! hlt
  have hlt' := hw.trans_lt ((mul_lt_mul_of_pos_right hlt hv).trans_eq (one_mul _))
  exact hlt'.not_ge (hv'.trans (mul_le_of_le_one_left (norm_nonneg _) hlt.le))

-- end internal

/-- Lipschitz on angles. -/
theorem HorGrowth.lip {μ : ℝ} (hw : HorGrowth s g h μ)
    (hh : IsHorizon 2 s g univ h) (hg : GoodSide 2 s g) :
    ∃ C > (0 : ℝ), ∀ (a b : ℝ), ∀ θ ∈ shell 3, ∀ η ∈ shell 3,
      dist (horFlow s g h a b θ) (horFlow s g h a b η) ≤
        C * Real.exp (μ * |b-a|) * dist θ η := /-impl-/ by
  obtain ⟨μ', hlt, C, hC, hb⟩ := hw
  obtain ⟨δ, hδ, hne⟩ := (isCompact_shell 3).exists_cthickening_subset_open
    (isOpen_compl_singleton (X := X 3) (x := 0)) (fun _ hx => ne_zero_of_mem_shell hx)
  obtain ⟨A, hA⟩ := (isCompact_shell 3).cthickening.exists_bound_of_continuousOn
    (f := fderiv ℝ ang)
    (fun x hx => ((contDiffAt_ang (k := 1) (hne hx)).continuousAt_fderiv
      (by simp)).continuousWithinAt)
  let B := max A (2/δ)
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < 2/δ) (le_max_right _ _)
  refine ⟨C*B, mul_pos hC hB, ?_⟩
  intro a b θ hθ η hη
  rw [mul_right_comm C B]
  let M := C * Real.exp (μ * |b-a|)
  have hi : C * Real.exp (μ' * |b-a|) ≤ M :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _))) hC.le
  have hm : 1 ≤ M := le_trans
    (flow_bound_ge_one hh hg (hb a b) (by rw [abs_sub_comm]; exact hb b a)) hi
  let f := horFlow s g h a b
  change dist (f θ) (f η) ≤ M * B * dist θ η
  rcases le_total (dist θ η) δ with hn | hn
  · have hd (x : X 3) (hx : x ≠ 0) : DifferentiableAt ℝ f x :=
      (hh.reg_flow hg a b hx).right.right.diff1
    rw [dist_eq_norm, dist_eq_norm]
    refine (convex_closedBall η δ).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => hd x (hne (Metric.closedBall_subset_cthickening hη δ hx))) ?_
      (Metric.mem_closedBall_self hδ.le) hn
    intro x hx
    have hx' := Metric.closedBall_subset_cthickening hη δ hx
    have hx'' : x ≠ 0 := hne hx'
    have he : (fun y => f (ang y)) = f := funext (hh.flow_ang a b)
    rw [← he, fderiv_fun_comp x (hd _ (ne_zero_of_mem_shell (ang_mem hx'')))
      (differentiableAt_ang hx'')]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((hb a b _ (ang_mem hx'')).trans hi)
        ((hA x hx').trans (le_max_left _ _)) (norm_nonneg _) (le_trans zero_le_one hm))
  · have hf {x : X 3} (hx : x ∈ shell 3) : ‖f x‖ ≤ 1 :=
      norm_le_one_of_mem_shell (hh.flow_mem hg a b (ne_zero_of_mem_shell hx))
    calc
      _ ≤ 1 + 1 := (dist_le_norm_add_norm _ _).trans (add_le_add (hf hθ) (hf hη))
      _ ≤ B * δ := by rw [one_add_one_eq_two]; exact (div_le_iff₀ hδ).mp (le_max_right _ _)
      _ ≤ M * B * dist θ η := mul_le_mul (le_mul_of_one_le_left hB.le hm) hn hδ.le
        (mul_nonneg (le_trans zero_le_one hm) hB.le)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
