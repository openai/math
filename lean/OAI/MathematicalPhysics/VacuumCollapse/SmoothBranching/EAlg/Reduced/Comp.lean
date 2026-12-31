module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Quadratic

/-!
# Computing the local reduced formulas

FEAS closure near regular metrics at level YY. We make no smallness
assumption for the other variables, e.g. the gradient slots; this
uses explicit harmonic-quadratic formulas. "Near" here is
`Ultra.NearStd` to some good metric datum (`Reduced.NearGood`).
This is used to compute with the formulas at each precision,
not to compute the standard part.

Main results (within `EAlg.Reduced`):

* `comp_resid`, `comp_form_rhs`, `comp_C`.
* `comp_encode`, `comp_decode`, `comp_psym`.
* `comp_screen`, `comp_polar`, `comp_tt`; `comp_proj0`, `comp_proj2`, `comp_proj1`.

Use `set_option synthInstance.maxSize 192` if needed for `Coords` on
the full input product.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

open scoped VacuumCollapse.Extensions.Matrix

open PDE.Ein WJ Ultra Feas CPU
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "Pair" => (Fin 2 → V 4)

open Param (YY)

section Near

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- Near a YY-standard point satisfying `P`. -/
def NearWhere (P : E → Prop) (x : Hy E) : Prop :=
  ∃ y : Hy E, Ev (P y) ∧ NearStd YY y x

abbrev NearGood := NearWhere Good

variable {P : E → Prop} {Q : F → Prop} {x : Hy E}

theorem NearWhere.ev (h : NearWhere P x) (ho : IsOpen {x | P x}) :
    Ev (P x) :=
  let ⟨_, h₀, hn⟩ := h
  hn.ev (.const P) (h₀.mono ho.mem_nhds)

theorem NearWhere.prod (h : NearWhere P x) {y : Hy F} (hy : NearWhere Q y) :
    NearWhere (fun z => P z.1 ∧ Q z.2) (x, y) :=
  let ⟨_, h₀, hn⟩ := h
  let ⟨_, hy₀, hyn⟩ := hy
  ⟨_, h₀.and hy₀, hn.prod hyn⟩

theorem NearGood.ev_good {u : Hy G} (h : NearGood u) : Ev (Good u) :=
  h.ev isOpen_good

theorem NearWhere.map (h : NearWhere P x) (f : E → F) (hf : ∀ a, P a → ContinuousAt f a)
    (hq : ∀ a, P a → Q (f a)) :
    NearWhere Q (f x) :=
  let ⟨_, h₀, hn⟩ := h
  ⟨_, h₀.mono (hq _), hn.map (.const f) (h₀.mono (hf _))⟩

variable [Session] [Point]

private theorem budget_le (p : Precision) : Budget.level YY ≤ (plan p).poly :=
  (Budget.level_mono (show YY ≤ SmoothBranching.Param.TicketLvl by decide)).trans (plan p).stage_le_poly

theorem NearWhere.sep (h : NearWhere P x) (f : E → ℝ) (hf : ∀ a, P a → ContinuousAt f a)
    (hne : ∀ a, P a → f a ≠ 0) {p : Precision} :
    1 ≲[(plan p).poly] f x :=
  let ⟨_, h₀, hn⟩ := h.map f hf (Q := (· ≠ 0)) hne
  (hn.order_one h₀).2.mono (budget_le p)

theorem NearWhere.sep_det {n : Type} [Fintype n] [DecidableEq n] (h : NearWhere P x)
    (f : E → Matrix n n ℝ) (hf : ∀ a, P a → ContinuousAt f a)
    (hne : ∀ a, P a → (f a).det ≠ 0) {p : Precision} :
    1 ≲[(plan p).poly] (f x).det :=
  h.sep _ (fun a ha => continuous_id.matrix_det.continuousAt.comp (hf a ha)) hne

end Near

-- Synthesis for `Coords` on full jet products.

set_option synthInstance.maxSize 192

section Algebra

variable {P : Plan} {W : Work} {I J : Type} [Finite I] [Finite J]

theorem comp_transpose {A : Var (Matrix I J ℝ)} (h : Comp P W A) : Comp P W Aᵀ :=
  .matrix_fixed fun i j => h.entry j i

theorem comp_mat {g : Var G} (h : Comp P W g) : Comp P W (mat g) :=
  .matrix_fixed fun i j => h.app (ix i j)

theorem comp_single [DecidableEq I] (j : I) : Comp P W (Pi.single j 1 : Var (I → ℝ)) := by
  apply Comp.pi_fixed
  intro i
  simp only [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem comp_samples [DecidableEq J] {f : Var ((J → ℝ) → I → ℝ)}
    (h : ∀ a : Var (J → ℝ), Comp P W a → Comp P W (f a)) :
    Comp P W (samples f) :=
  .matrix_fixed fun i j => (h _ (comp_single j)).app i

theorem comp_scale : Comp P W scale :=
  comp_single _

theorem comp_matrix_one [DecidableEq I] : Comp P W (1 : Var (Matrix I I ℝ)) := by
  apply Comp.matrix_fixed
  intro i j
  simp only [one_apply]
  split
  · exact .one
  · exact .zero

theorem comp_size {u : Var G} (h : Comp P W u) : Comp P W (size u) :=
  h.app _

theorem comp_two : Comp P W (2 : Var ℝ) := .ofNat

theorem comp_one_half : Comp P W (2⁻¹ : Var ℝ) := by
  have h := Comp.rat (P := P) (W := W) (2⁻¹)
  simpa only [Rat.cast_inv, Rat.cast_ofNat] using h

theorem comp_half {a : Var ℝ} (h : Comp P W a) : Comp P W (a / 2) := by
  simp only [div_eq_mul_inv]
  exact h.mul comp_one_half

theorem comp_ten {m : Var M} (h : Comp P W m) : Comp P W (ten m) := by
  apply Comp.pi_fixed
  intro p
  induction p using ix_induction with
  | _ i j =>
    simp only [ten_ix]
    exact comp_one_half.mul ((h.entry i j).add (h.entry j i))

theorem comp_symmMat {m : Var M} (h : Comp P W m) : Comp P W (symmMat m) := by
  simp only [← mat_ten]
  exact comp_mat (comp_ten h)

theorem comp_dualTen {m : Var M} (h : Comp P W m) : Comp P W (dualTen m) := by
  apply Comp.pi_fixed
  intro p
  induction p using ix_induction with
  | _ i j =>
    simp only [dualTen_ix]
    split
    · exact h.entry i j
    · exact (h.entry i j).add (h.entry j i)

theorem comp_symGauge {ζ : Var X} (h : Comp P W ζ) : Comp P W (symGauge ζ) := by
  unfold symGauge
  exact comp_samples fun _ hv =>
    comp_ten (.matrix_fixed fun i j => (comp_two.mul (h.app i)).mul (hv.app j))

theorem comp_screen {e : Var Pair} (h : Comp P W e) : Comp P W (screen e) := by
  unfold screen
  refine comp_samples fun g hg => .pi_fixed fun i => ?_
  have dot (j k : Fin 2) := Comp.dot (h.app j) ((comp_mat hg).mulVec (h.app k))
  split
  · exact comp_half ((dot 0 0).sub (dot 1 1))
  · exact dot 0 1

theorem comp_polar {g : Var G} {e : Var Pair}
    (hg : Comp P W g) (h : Comp P W e) : Comp P W (polar g e) := by
  simp only [polar]
  have hr := (comp_mat hg).mulVec (h.app 0)
  have hs := (comp_mat hg).mulVec (h.app 1)
  have a := comp_symGauge hr
  have b := comp_symGauge hs
  exact comp_samples fun _ ht =>
    ((comp_half (ht.app 0)).smul ((a.mulVec hr).sub (b.mulVec hs))).add
      ((ht.app 1).smul (b.mulVec hr))

theorem comp_dBody {u : Var G} (h : Comp P W u) : Comp P W (dBody u) :=
  h.sub ((comp_size h).smul comp_scale)

theorem comp_body {u : Var G} (h : Comp P W u) : Comp P W (body u) :=
  (comp_dBody h).add comp_scale

theorem comp_lift {u : Var G} (h : Comp P W u) : Comp P W (lift u) := by
  unfold lift
  exact comp_samples fun _ hk =>
    (comp_dBody hk).add ((comp_two.mul (comp_size hk)).smul (comp_body h))

theorem comp_dvol {g : Var G} (h : Comp P W g) : Comp P W (dvol g) :=
  (comp_mat h).det.abs.sqrt

theorem comp_background {s : Var Settings} (hs : Comp P W s) :
    Comp P W (background s) :=
  .pi_fixed fun j => comp_symmMat (hs.snd.snd.app j)

theorem comp_symGrad {d : Var (Ix → X)} (h : Comp P W d) :
    Comp P W (symGrad d) :=
  comp_symmMat (.matrix_fixed fun i j => (h.app i).app j)

theorem comp_mat_inv {n : Type} [Fintype n] [DecidableEq n] {A : Var (Matrix n n ℝ)}
    (h : Comp P W A) (hs : ∀ [Point], Active W → 1 ≲[P.poly] A.det) : Comp P W A⁻¹ := by
  refine h.mat_inv fun a => (hs a).trans ?_
  apply Budget.of_bound
  exact .of_abs_le (.of_forall (by simp))

/-! ### Metric-dependent calculus -/

/-- Computable metric components with separated determinant. -/
structure Effective (P : Plan) (W : Work) (g : Var G) : Prop where
  comp : Comp P W g
  sep : ∀ [Point], Active W → 1 ≲[P.poly] (mat g).det

namespace Effective

variable {g : Var G} (h : Effective P W g)
include h

theorem nonsing : Here W ((mat g).det ≠ 0) :=
  .of fun a => (h.sep a).nz (.of_forall one_ne_zero)

theorem cov : Comp P W (mat g) :=
  comp_mat h.comp

theorem inv : Comp P W (mat g)⁻¹ :=
  comp_mat_inv h.cov h.sep

theorem volInv : Comp P W (dvol g)⁻¹ := by
  simp only [dvol, ← Real.sqrt_inv, ← abs_inv]
  exact (h.cov.det.inv h.sep).abs.sqrt

theorem trace {k : Var G} (hk : Comp P W k) : Comp P W (tr g k) :=
  Comp.dot (comp_dualTen h.inv) hk

theorem reverse {k : Var G} (hk : Comp P W k) : Comp P W (rev g k) :=
  hk.sub ((comp_half (h.trace hk)).smul h.comp)

theorem raising : Comp P W (raise g) := by
  unfold raise
  exact comp_samples fun _ hk =>
    (comp_dvol h.comp).smul (comp_dualTen ((h.inv.mat_mul (comp_mat hk)).mat_mul h.inv))

theorem dew : Comp P W (dewitt g) := by
  unfold dewitt
  exact comp_samples fun _ hk => comp_one_half.smul (h.raising.mulVec (h.reverse hk))

theorem lor {ζ : Var X} (hζ : Comp P W ζ) : Comp P W (lorenz g ζ) := by
  unfold lorenz
  exact comp_samples fun _ hk => (comp_mat (h.reverse hk)).mulVec (h.inv.mulVec hζ)

/-! Gauge field and derivatives -/

variable {s : Var Settings} {dγ : Var (Ix → M)}

theorem damp (hs : Comp P W s) : Comp P W (damping s (mat g)) := by
  unfold damping
  have hq : Comp P W (Real.sqrt (dvol g))⁻¹ := by
    simp only [← Real.sqrt_inv]
    exact h.volInv.sqrt
  exact hq.smul hs.snd.fst

theorem ctr (hd : Comp P W dγ) : Comp P W (contractGamma (mat g) dγ) := by
  unfold contractGamma
  exact .pi_fixed fun k => .sum_univ _ fun i => .sum_univ _ fun j =>
    (h.inv.entry i j).mul ((hd.app k).entry i j)

theorem base (hs : Comp P W s) : Comp P W (gaugeBase s (mat g)) :=
  hs.fst.sub (h.cov.mulVec ((h.ctr (comp_background hs)).add (h.damp hs)))

theorem principal (hd : Comp P W dγ) : Comp P W (gaugePrincipal (mat g) dγ) := by
  unfold gaugePrincipal
  exact .pi_fixed fun i => .sum_univ _ fun a => .sum_univ _ fun b =>
    (h.inv.entry a b).mul (((hd.app a).entry b i).sub (comp_half ((hd.app i).entry a b)))

theorem gauge_field (hs : Comp P W s) (hd : Comp P W dγ) :
    Comp P W (gauge s (mat g) dγ) :=
  (h.principal hd).add (h.base hs)

theorem connection (hd : Comp P W dγ) : Comp P W (gamma (mat g) dγ) := by
  unfold gamma
  refine .pi_fixed fun a => .matrix_fixed fun i j => ?_
  simp only [of_apply]
  refine .sum_univ _ fun b => comp_half ?_
  exact (h.inv.entry a b).mul ((((hd.app i).entry j b).add ((hd.app j).entry i b)).sub
    ((hd.app b).entry i j))

theorem feed_col (hs : Comp P W s) (k : Ix) :
    Comp P W (feedCol s (mat g) k) := by
  simp only [feedCol]
  have ht := h.damp hs
  exact ((comp_background hs).app k).add (comp_symmMat (.matrix_fixed fun i j =>
    (((h.cov.mulVec ht).app i).mul ((comp_single k).app j)).sub
      (comp_half ((h.cov.entry i j).mul (ht.app k)))))

theorem feedback (hs : Comp P W s) {c : Var X} (hc : Comp P W c) :
    Comp P W (PDE.Ein.feed s (mat g) c) := by
  unfold PDE.Ein.feed
  exact .sum_univ _ fun k => (hc.app k).smul (h.feed_col hs k)

open Reaction

private theorem pairing {m n : Var M} (hm : Comp P W m) (hn : Comp P W n) :
    Comp P W (pair g m n) := by
  unfold pair ip
  exact .sum_univ _ fun i => .sum_univ _ fun j =>
    (((h.inv.mat_mul hm).mat_mul h.inv).entry i j).mul (hn.entry i j)

theorem gbase (hs : Comp P W s) {k : Var G} (hk : Comp P W k) :
    Comp P W (gBase s g k) := by
  have hk' := comp_mat hk
  have hb := comp_background hs
  have ht := h.damp hs
  have hi : Comp P W (4⁻¹ : Var ℝ) := by
    simpa only [Rat.cast_inv, Rat.cast_ofNat] using (Comp.rat (P := P) (W := W) (4⁻¹))
  have hp : Comp P W (fun i => -pair g (mat k) (background s i)) :=
    .pi_fixed fun i => (h.pairing hk' (hb.app i)).neg
  have hr : Comp P W (-tr g k / 4) := by
    simp only [div_eq_mul_inv]
    exact (h.trace hk).neg.mul hi
  exact ((hk'.mulVec ((h.ctr hb).add ht)).add (h.cov.mulVec (hp.add (hr.smul ht)))).neg.congr
    (.of fun a => (h.nonsing.ev a).mono fun ha => (gBase_eq ha _ _).symm)

/-! Harmonic quadratic -/

variable {d : Var (Ix → G)}

omit h in
private theorem comp_field (hd : Comp P W d) : Comp P W (field d) :=
  .pi_fixed fun i => comp_mat (hd.app i)

theorem christoffel (hd : Comp P W d) :
    Comp P W (chr (g, d)) :=
  .matrix_fixed fun i j =>
    (comp_ten ((h.connection (comp_field hd)).app i)).app j

private theorem harmonic (hd : Comp P W d) : Comp P W (harm g d d) := by
  have hf := comp_field hd
  have ht (i : Ix) : Comp P W (turn d i) :=
    .matrix_fixed fun a b => (hf.app a).entry b i
  have hk (i : Ix) : Comp P W (K d i) :=
    (comp_symmMat (ht i)).sub ((comp_half .one).smul (hf.app i))
  have he : Comp P W (exchange g d d) :=
    .matrix_fixed fun i j => (h.pairing (ht i) (ht j)).sub (h.pairing (hk i) (hk j))
  exact comp_two.smul (he.sub
    (comp_mat ((comp_transpose (h.christoffel hd)).mulVec (h.principal hf))))

theorem quadratic (hs : Comp P W s) {ds : Var (Ix → Settings)}
    (hds : Comp P W ds) (hd : Comp P W d) :
    Comp P W (PDE.Ein.P s ds (mat g) (fun i => mat (d i))) := by
  have hb : Comp P W (baseGrad s ds g d) :=
    .pi_fixed fun i => (h.gbase hs (hd.app i)).add (h.base (hds.app i))
  have hf := h.feedback hs (h.gauge_field hs (comp_field hd))
  exact ((h.harmonic hd).sub (comp_two.smul ((comp_symGrad hb).sub hf))).congr
    (.of fun a => (h.nonsing.ev a).mono fun ha => (P_formula ha _ _ _).symm)

end Effective

/-! ### Reduced chart algebra -/

local notation "Z" => Param × Jet1 G

theorem comp_rho {z : Var Z} (h : Comp P W z) : Comp P W (rho z) :=
  .pi_fixed fun i =>
    (h.fst.snd.fst.fst.app i).add (comp_two.mul (comp_size (h.snd.snd.app i)))

theorem comp_state {z : Var Z} (h : Comp P W z) : Comp P W (state z) :=
  let hb := comp_body h.snd.fst
  .prod hb (.pi_fixed fun i =>
    (comp_dBody (h.snd.snd.app i)).add (((comp_rho h).app i).smul hb))

theorem comp_corr {z : Var Z} (h : Comp P W z) : Comp P W (corr z) := by
  have hr := comp_rho h
  have hg := comp_state h
  exact .pi_fixed fun i => .pi_fixed fun j =>
    (((hr.app i).smul (hg.snd.app j)).add ((hr.app j).smul (comp_dBody (h.snd.snd.app i)))).add
      (((h.fst.snd.fst.snd.app i).app j).smul hg.fst)

theorem comp_boxJet {a : Var M} {d : Var (Hess G)}
    (ha : Comp P W a) (hd : Comp P W d) : Comp P W (boxJet a d) := by
  unfold boxJet
  exact .sum_univ _ fun i => .sum_univ _ fun j => (ha.entry i j).smul ((hd.app i).app j)

end Algebra

theorem comp_encode_sep {P : Plan} {W : Work} {m : Var M} (h : Comp P W m)
    (hs : ∀ [Point], Active W → 1 ≲[P.poly] m 1 1) :
    Comp P W (encode m) :=
  let h₁ := h.entry 1 1
  ((h₁.inv hs).smul (comp_dBody (comp_ten h))).add ((comp_half (h₁.log hs)).smul comp_scale)

/-! ## In a CPU session, near regular points -/

variable [Session] {p : Precision} {W : Work}

theorem comp_encode {m : Var M} (h : Comp (plan p) W m)
    (hs : ∀ [Point], Active W → NearWhere (fun A => 0 < A 1 1) m) :
    Comp (plan p) W (encode m) :=
  comp_encode_sep h fun a =>
    (hs a).sep (fun A => A 1 1) (fun _ _ => (continuous_apply_apply _ _).continuousAt)
      (fun _ ha => ha.ne')

section

variable {u : Var G} (hu : Comp (plan p) W u) (h : ∀ [Point], Active W → NearGood u)
include hu h

theorem comp_exp_size :
    Comp (plan p) W (Real.exp (2 * size u)) := by
  refine (comp_two.mul (comp_size hu)).exp fun a => ?_
  obtain ⟨_, _, hn⟩ := h a
  have hc : Continuous fun g => Real.exp (2 * size g) :=
    (continuous_const.mul sizeL.continuous).rexp
  exact (hn.map_const hc).bound.mono (budget_le p)

theorem comp_decode :
    Comp (plan p) W (decode u) :=
  (comp_exp_size hu h).smul (comp_mat (comp_body hu))

theorem effective_body :
    Effective (plan p) W (body u) where
  comp := comp_body hu
  sep a := (h a).sep_det (fun g => mat (body g))
    (fun _ _ => mat.continuous.continuousAt.comp (body_deriv _).continuousAt)
    (fun _ hg => hg.det_ne)

theorem comp_invG :
    Comp (plan p) W (invG u) :=
  (effective_body hu h).inv

theorem comp_den :
    Comp (plan p) W (den u) :=
  ((comp_invG hu h).entry 0 0).neg

theorem comp_psym :
    Comp (plan p) W (psym u) := by
  refine ((comp_den hu h).inv ?_).smul (comp_invG hu h)
  exact fun a => (h a).sep den
    (fun _ hg => (den_cd (n := 0) contDiffAt_id hg).continuousAt)
    (fun _ hg => hg.den_pos.ne')

theorem comp_normE :
    Comp (plan p) W (normE u) :=
  (comp_den hu h).smul ((effective_body hu h).dew.mat_mul (comp_lift hu))

theorem comp_normE_inv :
    Comp (plan p) W (normE u)⁻¹ :=
  comp_mat_inv (comp_normE hu h) fun a => (h a).sep_det normE
    (fun _ hg => (normE_cd (n := 0) contDiffAt_id hg).continuousAt)
    (fun _ hg => hg.normE_det)

theorem comp_lift_inv :
    Comp (plan p) W (lift u)⁻¹ :=
  comp_mat_inv (comp_lift hu) fun a => (h a).sep_det lift
    (fun _ _ => (lift_cd (n := 0) contDiffAt_id).continuousAt)
    (fun _ _ => lift_det _)

end

/-! ### The reduced formula -/

section

variable {z : Var (Param × Jet1 G)} (hz : Comp (plan p) W z)
  (h : ∀ [Point], Active W → NearGood z.2.1)
include hz h

theorem comp_C : Comp (plan p) W (C z) :=
  (effective_body hz.snd.fst h).gauge_field hz.fst.fst.fst
    (Effective.comp_field (comp_state hz).snd)

theorem comp_src : Comp (plan p) W (src z) := by
  have hg := effective_body hz.snd.fst h
  have hp := comp_ten (hg.quadratic hz.fst.fst.fst hz.fst.fst.snd (comp_state hz).snd)
  have hb := comp_boxJet hg.inv (comp_corr hz)
  have hq : Comp (plan p) W (pot z) :=
    hz.fst.snd.snd.snd.mul (comp_exp_size hz.snd.fst h)
  exact hg.dew.mulVec ((hp.sub hb).sub ((comp_two.mul hq).smul hg.comp))

theorem comp_form_rhs : Comp (plan p) W (form.rhs z) :=
  (comp_normE_inv hz.snd.fst h).mulVec ((comp_src hz h).sub hz.fst.snd.snd.fst)

end

theorem comp_resid {z : Var (Param × Jet2 G)} (hz : Comp (plan p) W z)
    (h : ∀ [Point], Active W → NearGood z.2.1.1) : Comp (plan p) W (form.resid z) := by
  have h₁ : Comp (plan p) W (z.1, z.2.1) := .prod hz.fst hz.snd.fst
  have hb := comp_boxJet (comp_psym hz.snd.fst.fst h) hz.snd.snd
  exact (hb.sub (comp_form_rhs h₁ h)).neg

/-! ### Symbols -/

theorem comp_leftInv {A : Var (Mat 10 4)}
    (hA : Comp (plan p) W A)
    (h : ∀ [Point], Active W → NearWhere (fun B => Function.Injective B.mulVec) A) :
    Comp (plan p) W (leftInv A) := by
  have ht := comp_transpose hA
  refine (comp_mat_inv (ht.mat_mul hA) ?_).mat_mul ht
  exact fun a => (h a).sep_det (fun B => Bᵀ * B)
    (fun _ _ => (continuous_id.matrix_transpose.matrix_mul continuous_id).continuousAt)
    (fun _ hb => gram_det hb)

variable {u : Var G}

theorem comp_tt (hu : Comp (plan p) W u)
    (h : ∀ [Point], Active W → NearGood u) :
    Comp (plan p) W (tt u) :=
  let hg := effective_body hu h
  let hl := comp_lift hu
  hg.volInv.smul (((comp_transpose hl).mat_mul hg.dew).mat_mul hl)

variable {ζ : Var X} (hu : Comp (plan p) W u) (hζ : Comp (plan p) W ζ)
  (h : ∀ [Point], Active W → NearGood u)

include hu hζ h

theorem comp_sC : Comp (plan p) W (sC u ζ) :=
  ((effective_body hu h).lor hζ).mat_mul (comp_lift hu)

theorem comp_sJ : Comp (plan p) W (sJ u ζ) :=
  (comp_lift_inv hu h).mat_mul ((comp_symGauge hζ).mat_mul (effective_body hu h).cov)

variable (hn : ∀ [Point], Active W → NearWhere (· ≠ 0) ζ)

include hn

theorem comp_backC : Comp (plan p) W (backC u ζ) := by
  refine comp_transpose (comp_leftInv (comp_transpose (comp_sC hu hζ h)) ?_)
  exact fun a => ((h a).prod (hn a)).map (fun x => (sC x.1 x.2)ᵀ)
    (fun _ hx => continuous_id.matrix_transpose.continuousAt.comp
      (sC_cd (n := 0) contDiffAt_fst contDiffAt_snd hx.1).continuousAt)
    (fun _ hx => sC_transpose_inj hx.1 hx.2)

theorem comp_backJ : Comp (plan p) W (backJ u ζ) := by
  refine comp_leftInv (comp_sJ hu hζ h) ?_
  exact fun a => ((h a).prod (hn a)).map (fun x => sJ x.1 x.2)
    (fun _ _ => (sJ_cd (n := 0) contDiffAt_fst contDiffAt_snd).continuousAt)
    (fun _ hx => sJ_inj hx.1 hx.2)

theorem comp_proj0 : Comp (plan p) W (proj0 u ζ) :=
  (comp_sJ hu hζ h).mat_mul (comp_backJ hu hζ h hn)

theorem comp_proj2 : Comp (plan p) W (proj2 u ζ) :=
  (comp_backC hu hζ h hn).mat_mul (comp_sC hu hζ h)

theorem comp_proj1 : Comp (plan p) W (proj1 u ζ) :=
  (comp_matrix_one.sub (comp_proj0 hu hζ h hn)).sub (comp_proj2 hu hζ h hn)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced
