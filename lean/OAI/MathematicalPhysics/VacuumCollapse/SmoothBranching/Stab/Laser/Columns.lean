module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Expansion columns, including through a variation

Use a smooth family in a real variable b; `coeffD` extracts its Taylor coefficient
including 1/n!. Also `jetCol` for the same with a second variable representing
variation: we take either the background or varied value according to a Bool arg.
With additional parameters the pointwise operation gives `column`.

Includes composition rules stated as recurrences going via the derivative,
rather than explicit formulas with combinatorial coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Columns

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Finset
open scoped ContDiff Topology FastInstances

variable {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def coeffD (n : ℕ) (f : ℝ → E) : E :=
  (n.factorial : ℝ)⁻¹ • iteratedDeriv n f 0

def jetCol (n : ℕ) (f : ℝ × ℝ → E) (j : Bool) : E :=
  match j with
  | false => coeffD n (fun b => f (b, 0))
  | true => coeffD n (fun b => deriv (fun t => f (b, t)) 0)

def column {Y : Type*} (U : (ℝ × ℝ) × Y → E) (j : Bool) (n : ℕ) (x : Y) : E :=
  jetCol n (fun p => U (p, x)) j

section Helpers

private theorem evdiff {x : X} {f : X → E} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (m := 1) (by decide)).eventually (by decide)).mono
    fun _ h => h.differentiableAt (by decide)

private theorem df_cd {x : X} {f : X → E} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  hf.fderiv_right (by simp)

private theorem deriv_cd {x : ℝ} {f : ℝ → E} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (deriv f) x :=
  (df_cd hf).clm_apply contDiffAt_const

private theorem bilinear_cd (B : E →L[ℝ] F →L[ℝ] G)
    {f : X → E} {g : X → F} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => B (f y) (g y)) x :=
  (B.contDiff.contDiffAt.comp x hf).clm_apply hg

private theorem deriv_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ → E} {g : ℝ → F} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun y => B (f y) (g y)) x =
      B (deriv f x) (g x) + B (f x) (deriv g x) :=
  ((B.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).clm_apply hg.hasDerivAt).deriv

end Helpers

/-! ## Single-variable coefficients -/

variable {j : Bool} {n : ℕ}

@[simp] theorem coeffD_zero (f : ℝ → E) : coeffD 0 f = f 0 := by
  simp [coeffD]

theorem coeffD_succ (f : ℝ → E) :
    coeffD (n+1) f = ((n : ℝ)+1)⁻¹ • coeffD n (deriv f) := by
  rw [coeffD, iteratedDeriv_succ', coeffD, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_inv, mul_smul]

private theorem succ_ne (n : ℕ) : (n : ℝ)+1 ≠ 0 := by positivity

theorem coeffD_deriv (f : ℝ → E) :
    coeffD n (deriv f) = ((n : ℝ)+1) • coeffD (n+1) f := by
  rw [coeffD_succ, smul_inv_smul₀ (succ_ne _)]

theorem coeffD_congr {f g : ℝ → E} (h : f =ᶠ[𝓝 0] g) : coeffD n f = coeffD n g := by
  rw [coeffD, coeffD, (h.iteratedDeriv n).eq_of_nhds]

theorem coeffD_const (v : E) : coeffD n (fun _ => v) = if n = 0 then v else 0 := by
  by_cases h : n = 0
  · simp [h]
  · simp [coeffD, iteratedDeriv_const, h]

private theorem le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)

theorem coeffD_add {f g : ℝ → E}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    coeffD n (fun b => f b + g b) = coeffD n f + coeffD n g := by
  rw [coeffD, iteratedDeriv_fun_add (n := n) (hf.of_le (le_infty n)) (hg.of_le (le_infty n)), smul_add]
  rfl

theorem coeffD_clm (L : E →L[ℝ] F) {f : ℝ → E}
    (hf : ContDiffAt ℝ ∞ f 0) :
    coeffD n (fun b => L (f b)) = L (coeffD n f) := by
  change coeffD n (L ∘ f) = _
  rw [coeffD, coeffD, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf (le_infty n), map_smul]
  rfl

private theorem sum_shift (a : ℕ × ℕ → E) :
    (∑ p ∈ antidiagonal n, ((p.1 : ℝ)+1) • a (p.1+1, p.2)) +
    (∑ p ∈ antidiagonal n, ((p.2 : ℝ)+1) • a (p.1, p.2+1))
    = ((n : ℝ)+1) • ∑ p ∈ antidiagonal (n+1), a p := by
  calc
    _ = (∑ p ∈ antidiagonal (n+1), (p.1 : ℝ) • a p) +
        (∑ p ∈ antidiagonal (n+1), (p.2 : ℝ) • a p) := by
      rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
      simp
    _ = _ := by
      rw [← sum_add_distrib, smul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [← add_smul, ← Nat.cast_add, mem_antidiagonal.mp hp, Nat.cast_add, Nat.cast_one]

theorem coeffD_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ → E} {g : ℝ → F}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    coeffD n (fun b => B (f b) (g b)) =
      ∑ p ∈ antidiagonal n, B (coeffD p.1 f) (coeffD p.2 g) := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    have eq : deriv (fun b => B (f b) (g b)) =ᶠ[𝓝 0]
        fun b => B (deriv f b) (g b) + B (f b) (deriv g b) := by
      filter_upwards [evdiff hf, evdiff hg] with b h k using deriv_bilinear B h k
    rw [coeffD_succ, coeffD_congr eq, coeffD_add (bilinear_cd B (deriv_cd hf) hg)
      (bilinear_cd B hf (deriv_cd hg)),
      ih (deriv_cd hf) hg, ih hf (deriv_cd hg)]
    simp only [coeffD_deriv, map_smul, smul_apply]
    rw [sum_shift (fun p => B (coeffD p.1 f) (coeffD p.2 g)), inv_smul_smul₀ (succ_ne _)]

theorem coeffD_apply {L : ℝ → E →L[ℝ] F} {f : ℝ → E}
    (hL : ContDiffAt ℝ ∞ L 0) (hf : ContDiffAt ℝ ∞ f 0) :
    coeffD n (fun b => L b (f b)) =
      ∑ p ∈ antidiagonal n, coeffD p.1 L (coeffD p.2 f) :=
  coeffD_bilinear (.id ℝ _) hL hf

theorem coeffD_comp {f : ℝ → E} {g : E → F}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g (f 0)) :
    coeffD (n+1) (fun b => g (f b)) =
      ((n : ℝ)+1)⁻¹ • ∑ p ∈ antidiagonal n, coeffD p.1 (fun b => fderiv ℝ g (f b))
        (((p.2 : ℝ)+1) • coeffD (p.2+1) f) := by
  have eq : deriv (fun b => g (f b)) =ᶠ[𝓝 0] fun b => fderiv ℝ g (f b) (deriv f b) := by
    filter_upwards [evdiff hf, hf.continuousAt.eventually (evdiff hg)] with b h₁ h₂
    exact (h₂.hasFDerivAt.comp_hasDerivAt b h₁.hasDerivAt).deriv
  rw [coeffD_succ, coeffD_congr eq, coeffD_apply ((df_cd hg).fun_comp _ hf) (deriv_cd hf)]
  simp only [coeffD_deriv]

/-! ## Coefficients with parameters -/

variable {x : X}

section

-- First-order interchanges; used also near the base point.

private theorem slice1 {f : E × X → F} {z : E}
    (hf : DifferentiableAt ℝ f (z,x)) (v : E) :
    fderiv ℝ (fun u => f (u,x)) z v = fderiv ℝ f (z,x) (v,0) :=
  DFunLike.congr_fun (hf.hasFDerivAt.comp (f := fun u => (u,x)) z
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const x z))).fderiv v

private theorem slice2 {f : E × X → F} {z : E}
    (hf : DifferentiableAt ℝ f (z,x)) (w : X) :
    fderiv ℝ (fun y => f (z,y)) x w = fderiv ℝ f (z,x) (0,w) :=
  DFunLike.congr_fun (hf.hasFDerivAt.comp x
    ((hasFDerivAt_const z x).prodMk (hasFDerivAt_id x))).fderiv w

private theorem apply_right {L : X → E →L[ℝ] F}
    (hL : DifferentiableAt ℝ L x) (v : E) (w : X) :
    fderiv ℝ (fun y => L y v) x w = fderiv ℝ L x w v :=
  DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ F v).hasFDerivAt).comp x
    hL.hasFDerivAt).fderiv w

theorem mixed_partial {f : ℝ × X → E} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f (s,x)) (w : X) :
    fderiv ℝ (fun y => deriv (fun t => f (t,y)) s) x w =
    deriv (fun t => fderiv ℝ (fun y => f (t,y)) x w) s := by
  have ev : ∀ᶠ z in 𝓝 (s,x), DifferentiableAt ℝ f z :=
    (hf.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  have e1 : (fun y => deriv (fun t => f (t,y)) s) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f (s,y) (1,0) :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually ev).mono
      fun _ h => slice1 h 1
  have e2 : (fun t => fderiv ℝ (fun y => f (t,y)) x w) =ᶠ[𝓝 s]
      fun t => fderiv ℝ f (t,x) (0,w) :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ev).mono
      fun _ h => slice2 h w
  have df := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have d1 : DifferentiableAt ℝ (fun y => fderiv ℝ f (s,y)) x :=
    df.comp (f := fun y => (s,y)) x ((differentiableAt_const _).prodMk differentiableAt_id)
  have d2 : DifferentiableAt ℝ (fun t => fderiv ℝ f (t,x)) s :=
    df.comp (f := fun t => (t,x)) s (differentiableAt_id.prodMk (differentiableAt_const _))
  rw [e1.fderiv_eq, e2.deriv_eq, ← fderiv_apply_one_eq_deriv,
    apply_right d1, apply_right d2,
    slice1 df, slice2 df]
  exact (hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq ..

end

theorem slice_deriv_cd {f : ℝ × X → E} {s : ℝ}
    (hf : ContDiffAt ℝ ∞ f (s,x)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × X => deriv (fun t => f (t,p.2)) p.1) (s,x) :=
  (ContDiffAt.fderiv (f := fun p : ℝ × X => fun t => f (t,p.2))
    (hf.comp (f := fun q : (ℝ × X) × ℝ => (q.2,q.1.2)) _
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)) contDiffAt_fst (by simp)).clm_apply
      contDiffAt_const

theorem coeffD_cd {f : ℝ × X → E} (hf : ContDiffAt ℝ ∞ f (0,x)) :
    ContDiffAt ℝ ∞ (fun y => coeffD n (fun b => f (b,y))) x := by
  induction n generalizing f with
  | zero =>
    simp only [coeffD_zero]
    exact hf.fun_comp (f := fun y => (0,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  | succ n ih =>
    simp only [coeffD_succ]
    exact contDiffAt_const.smul (ih (slice_deriv_cd hf))

theorem coeffD_fderiv {f : ℝ × X → E} (hf : ContDiffAt ℝ ∞ f (0,x)) (w : X) :
    fderiv ℝ (fun y => coeffD n (fun b => f (b,y))) x w =
    coeffD n (fun b => fderiv ℝ (fun y => f (b,y)) x w) := by
  induction n generalizing f with
  | zero => simp only [coeffD_zero]
  | succ n ih =>
    simp only [coeffD_succ]
    let g : ℝ × X → E := fun p => deriv (fun t => f (t,p.2)) p.1
    have hg : ContDiffAt ℝ ∞ g (0,x) := slice_deriv_cd hf
    change fderiv ℝ (fun y => ((n : ℝ)+1)⁻¹ • coeffD n (fun b => g (b,y))) x w = _
    rw [fderiv_fun_const_smul ((coeffD_cd hg).differentiableAt (by decide)), smul_apply, ih hg]
    refine congrArg _ (coeffD_congr ?_)
    have ev : ∀ᶠ b in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (b,x) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
        ((hf.of_le (by decide)).eventually (by decide))
    exact ev.mono fun _ h => mixed_partial h w

/-! ## Jet coefficients -/

private theorem base_cd {f : ℝ × ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) :
    ContDiffAt ℝ ∞ (fun b => f (b, 0)) 0 :=
  hf.fun_comp (f := fun b => (b, 0)) _ (contDiffAt_id.prodMk contDiffAt_const)

private theorem tangent_cd {f : ℝ × ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) :
    ContDiffAt ℝ ∞ (fun b => deriv (fun t => f (b,t)) 0) 0 :=
  (ContDiffAt.fderiv (f := fun b t => f (b,t)) hf contDiffAt_const (by simp)).clm_apply
    contDiffAt_const

private theorem evtangent {f : ℝ × ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) :
    ∀ᶠ b in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t => f (b,t)) 0 :=
  ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (evdiff hf)).mono fun b h =>
    h.comp (f := fun t => (b,t)) _ ((differentiableAt_const _).prodMk differentiableAt_id)

theorem jetCol_false (f : ℝ × ℝ → E) :
    jetCol n f false = coeffD n (fun b => f (b,0)) := rfl

theorem jetCol_true (f : ℝ × ℝ → E) :
    jetCol n f true = coeffD n (fun b => deriv (fun t => f (b,t)) 0) := rfl

theorem jetCol_zero (f : ℝ × ℝ → E) :
    jetCol 0 f j = if j then deriv (fun t => f (0,t)) 0 else f 0 := by
  cases j
  · rw [jetCol_false, coeffD_zero]; rfl
  · rw [jetCol_true, coeffD_zero]; rfl

theorem jetCol_congr {f g : ℝ × ℝ → E} (h : f =ᶠ[𝓝 0] g) :
    jetCol n f j = jetCol n g j := by
  cases j
  · rw [jetCol_false, jetCol_false]
    exact coeffD_congr ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h)
  rw [jetCol_true, jetCol_true]
  refine coeffD_congr ?_
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (eventually_eventually_nhds.mpr h)] with b hb
  exact EventuallyEq.deriv_eq ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hb)

theorem jetCol_basic (f : ℝ → E) :
    jetCol n (fun p => f p.1) j = if j then 0 else coeffD n f := by
  cases j
  · rfl
  simp [jetCol_true, coeffD_const]

theorem jetCol_const (v : E) :
    jetCol n (fun _ => v) j = if n = 0 ∧ j = false then v else 0 := by
  rw [jetCol_basic (fun _ => v), coeffD_const]
  cases j <;> simp

theorem jetCol_add {f g : ℝ × ℝ → E}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    jetCol n (fun p => f p + g p) j = jetCol n f j + jetCol n g j := by
  cases j
  · exact coeffD_add (base_cd hf) (base_cd hg)
  rw [jetCol_true, jetCol_true, jetCol_true, ← coeffD_add (tangent_cd hf) (tangent_cd hg)]
  refine coeffD_congr ?_
  filter_upwards [evtangent hf, evtangent hg] with _ h k using
    (h.hasDerivAt.add k.hasDerivAt).deriv

theorem jetCol_clm (L : E →L[ℝ] F)
    {f : ℝ × ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) :
    jetCol n (fun p => L (f p)) j = L (jetCol n f j) := by
  cases j
  · exact coeffD_clm L (base_cd hf)
  rw [jetCol_true, jetCol_true, ← coeffD_clm L (tangent_cd hf)]
  refine coeffD_congr ?_
  filter_upwards [evtangent hf] with _ h using (L.hasFDerivAt.comp_hasDerivAt _ h.hasDerivAt).deriv

theorem jetCol_neg {f : ℝ × ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) :
    jetCol n (fun p => -f p) j = -jetCol n f j :=
  jetCol_clm (-ContinuousLinearMap.id ℝ _) hf

theorem jetCol_sub {f g : ℝ × ℝ → E}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    jetCol n (fun p => f p - g p) j = jetCol n f j - jetCol n g j := by
  simp only [sub_eq_add_neg]
  rw [jetCol_add hf hg.neg, jetCol_neg hg]

/-- Tangent rule for a bilinear expression. -/
def tangent {R S T : Type*} [Add T] (B : R → S → T)
    (x : Bool → R) (y : Bool → S) : Bool → T
  | false => B (x false) (y false)
  | true => B (x true) (y false) + B (x false) (y true)

theorem jetCol_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ × ℝ → E} {g : ℝ × ℝ → F}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    jetCol n (fun p => B (f p) (g p)) j =
      ∑ a ∈ antidiagonal n,
        tangent (fun x y => B x y) (jetCol a.1 f) (jetCol a.2 g) j := by
  cases j
  · exact coeffD_bilinear B (base_cd hf) (base_cd hg)
  simp only [jetCol_true, tangent, jetCol_false, sum_add_distrib]
  rw [← coeffD_bilinear B (tangent_cd hf) (base_cd hg),
    ← coeffD_bilinear B (base_cd hf) (tangent_cd hg),
    ← coeffD_add (bilinear_cd B (tangent_cd hf) (base_cd hg))
      (bilinear_cd B (base_cd hf) (tangent_cd hg))]
  refine coeffD_congr ?_
  filter_upwards [evtangent hf, evtangent hg] with _ h k using deriv_bilinear B h k

theorem jetCol_apply {L : ℝ × ℝ → E →L[ℝ] F} {f : ℝ × ℝ → E}
    (hL : ContDiffAt ℝ ∞ L 0) (hf : ContDiffAt ℝ ∞ f 0) :
    jetCol n (fun p => L p (f p)) j =
      ∑ a ∈ antidiagonal n, tangent (fun (h : E →L[ℝ] F) x => h x)
        (jetCol a.1 L) (jetCol a.2 f) j :=
  jetCol_bilinear (.id ℝ _) hL hf

theorem jetCol_deriv {f : ℝ × ℝ → E} (hf : ContDiffAt ℝ ∞ f 0) :
    jetCol n (fun p => deriv (fun b => f (b, p.2)) p.1) j =
      ((n : ℝ)+1) • jetCol (n+1) f j := by
  cases j
  · exact coeffD_deriv (fun b => f (b,0))
  rw [jetCol_true, jetCol_true, ← coeffD_deriv]
  refine coeffD_congr ?_
  have ev : ∀ᶠ b in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (b,0) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      ((hf.of_le (by decide)).eventually (by decide))
  exact ev.mono fun _ h => mixed_partial h 1

theorem jetCol_comp {f : ℝ × ℝ → E} {g : E → F}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g (f 0)) :
    jetCol (n+1) (fun p => g (f p)) j =
      ((n : ℝ)+1)⁻¹ • ∑ a ∈ antidiagonal n,
        ((a.2 : ℝ)+1) • tangent (fun (h : E →L[ℝ] F) x => h x)
          (jetCol a.1 (fun p => fderiv ℝ g (f p))) (jetCol (a.2+1) f) j := by
  have eq : (fun p : ℝ × ℝ => deriv (fun b => g (f (b,p.2))) p.1) =ᶠ[𝓝 0]
      fun p => fderiv ℝ g (f p) (deriv (fun b => f (b,p.2)) p.1) := by
    filter_upwards [evdiff hf, hf.continuousAt.eventually (evdiff hg)] with p h₁ h₂
    have hh : DifferentiableAt ℝ (fun b => f (b,p.2)) p.1 :=
      h₁.comp (f := fun b => (b,p.2)) _ (differentiableAt_id.prodMk (differentiableAt_const _))
    exact (h₂.hasFDerivAt.comp_hasDerivAt _ hh.hasDerivAt).deriv
  rw [← inv_smul_smul₀ (succ_ne n) (jetCol _ _ _), ← jetCol_deriv (hg.fun_comp _ hf),
    jetCol_congr eq,
    jetCol_apply ((df_cd hg).fun_comp _ hf) (slice_deriv_cd hf)]
  cases j <;> simp only [tangent, jetCol_deriv hf, map_smul, smul_add]

theorem jetCol_comp_true {f : ℝ × ℝ → E} {g : E → F}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g (f 0)) :
    jetCol n (fun p => g (f p)) true =
      ∑ a ∈ antidiagonal n,
        jetCol a.1 (fun p => fderiv ℝ g (f p)) false (jetCol a.2 f true) := by
  simp only [jetCol_true, jetCol_false]
  rw [← coeffD_apply (base_cd ((df_cd hg).fun_comp _ hf)) (tangent_cd hf)]
  refine coeffD_congr ?_
  have e : ∀ᶠ b in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (f (b,0)) :=
    (base_cd hf).continuousAt.eventually (evdiff hg)
  filter_upwards [evtangent hf, e] with b h₁ h₂
  exact (h₂.hasFDerivAt.comp_hasDerivAt 0 h₁.hasDerivAt).deriv

/-! ## Columns with parameters -/

private theorem pos_cd {U : (ℝ × ℝ) × X → E} (hU : ContDiffAt ℝ ∞ U (0,x)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × X => U ((q.1,0),q.2)) (0,x) :=
  hU.fun_comp (f := fun q : ℝ × X => ((q.1,0),q.2)) (0,x)
    ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)

private theorem var_cd {U : (ℝ × ℝ) × X → E} (hU : ContDiffAt ℝ ∞ U (0,x)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × X => deriv (fun t => U ((q.1,t),q.2)) 0) (0,x) :=
  (ContDiffAt.fderiv (f := fun (q : ℝ × X) t => U ((q.1,t),q.2))
    (hU.fun_comp (f := fun q : (ℝ × X) × ℝ => ((q.1.1,q.2),q.1.2)) ((0,x),0)
      ((contDiffAt_fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd))
    contDiffAt_const (by simp)).clm_apply contDiffAt_const

theorem column_cd {U : (ℝ × ℝ) × X → E} (hU : ContDiffAt ℝ ∞ U (0,x)) :
    ContDiffAt ℝ ∞ (column U j n) x := by
  cases j
  · exact coeffD_cd (pos_cd hU)
  · exact coeffD_cd (var_cd hU)

theorem column_fderiv {U : (ℝ × ℝ) × X → E} (hU : ContDiffAt ℝ ∞ U (0,x)) (w : X) :
    fderiv ℝ (column U j n) x w =
    column (fun z => fderiv ℝ (fun y => U (z.1,y)) z.2 w) j n x := by
  cases j
  · exact coeffD_fderiv (pos_cd hU) w
  refine (coeffD_fderiv (n := n) (var_cd hU) w).trans (coeffD_congr ?_)
  have e : ∀ᶠ b in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 U ((b,0),x) :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds).eventually
      ((hU.of_le (by decide)).eventually (by decide))
  filter_upwards [e] with b h
  exact mixed_partial
    (h.fun_comp (f := fun q : ℝ × X => ((b,q.1),q.2)) (0,x)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)) w

theorem column_pd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : (ℝ × ℝ) × (ι → ℝ) → E} {x : ι → ℝ} (hU : ContDiffAt ℝ ∞ U (0,x)) (i : ι) :
    pd i (column U j n) x =
    column (fun z => pd i (fun y => U (z.1,y)) z.2) j n x :=
  column_fderiv hU _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Columns
