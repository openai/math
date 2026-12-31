module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.SlabDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmallFix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Common
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation

/-!
# Eikonal extension

First physical slab lemma of EDrop (`extend`). As elsewhere here, `t` as a variable typically denotes a
value of Z (not the t coordinate).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open Extensions
open scoped Dominance Est PD Price VDom

open _root_.Filter Topology _root_.Function Set Ode

/-!
## The slab Hamiltonian in ordinary calculus

Degree one Hamiltonian with time (Z) dependence; momentum coordinates q
rescaled, pᵢ = ωᵢ qᵢ. Contact identity by differentiation along rays.
Then the quadratic eikonal root.
-/

section
lemma const_interval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {f : ℝ → E} (h : ∀ r ∈ uIcc a b, HasDerivAt f 0 r) : f b = f a := by
  rw [← sub_eq_zero, ← intervalIntegral.integral_eq_sub_of_hasDerivAt h intervalIntegrable_const]
  simp

/-- Position x and rescaled momentum q. -/
abbrev State := X 3 × X 3
abbrev Stage := ℝ × State

namespace Ray

abbrev Homogeneous (H : Stage → ℝ) :=
  ∀ (t : ℝ) (x q : X 3) (r : ℝ), r ≠ 0 → H (t, x, r • q) = r * H (t, x, q)

def p (ω : X 3) (q : X 3) : X 3 := fun i => ω i * q i

/-- Hamiltonian field; division by ω converts q to p derivatives in the
first component, and p motion into q motion in the second. -/
def vf (ω : X 3) (H : Stage → ℝ) (z : ℝ) (s : State) : State :=
  (fun i => pd (.inr (.inr i)) H (z, s) / ω i,
   fun i => -pd (.inr (.inl i)) H (z, s) / ω i)

/-- Liouville form p dx. -/
def form (ω : X 3) (s d : State) := ∑ i, ω i * s.2 i * d.1 i

variable {ω : X 3} {H : Stage → ℝ} {s : State} {z t : ℝ}

lemma vf_sm (ω) (h : CAt ⊤ H (z, s)) : CAt ⊤ (uncurry (vf ω H)) (z, s) := by
  change CAt ⊤ (fun u =>
    (fun i => pd (.inr (.inr i)) H u / ω i, fun i => -pd (.inr (.inl i)) H u / ω i)) (z, s)
  simp only [div_eq_mul_inv]
  est

lemma form_deriv {f g : ℝ → State} {f' g' : State}
    (ω : X 3) (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun r => form ω (f r) (g r)) (form ω f' (g t) + form ω (f t) g') t := by
  unfold form
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact ((hasDerivAt_pi.mp hf.snd_val i).const_mul (ω i)).mul (hasDerivAt_pi.mp hg.fst_val i)

lemma bracket (hw : ∀ i, ω i ≠ 0) (d : State) :
    fderiv ℝ H (z, s) (0, d) = form ω d (vf ω H z s) - form ω (vf ω H z s) d := by
  rw [fderiv_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Axes.coord_inl, Axes.coord_inr, map_zero, zero_mul, Finset.sum_const_zero,
    zero_add, Axes.coord_pi, smul_eq_mul]
  unfold form vf
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  field_simp [hw]
  ring

variable (hw : ∀ i, ω i ≠ 0) (hh : Homogeneous H)
include hw hh

lemma euler (hs : DifferentiableAt ℝ H (z, s)) : H (z, s) = form ω s (vf ω H z s) := by
  let path : ℝ → Stage := fun r => (z, s.1, r • s.2)
  have hp : path 1 = (z, s) := by simp [path]
  have hp' : HasDerivAt path (0, 0, s.2) 1 :=
    (hasDerivAt_const ..).prodMk ((hasDerivAt_const ..).prodMk (by
      simpa only [one_smul] using (hasDerivAt_id' (1:ℝ)).smul_const s.2))
  have h₁ := hs.along_path hp' hp
  have h₂ : HasDerivAt (H ∘ path) (H (z, s)) 1 := by
    have : HasDerivAt (fun r => r * H (z, s)) (H (z, s)) 1 := by
      simpa only [one_mul] using (hasDerivAt_id' (1:ℝ)).mul_const (H (z, s))
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with r hr
    exact hh _ _ _ _ hr
  rw [h₂.unique h₁, bracket hw]
  simp [form]

/-- Differentiate `euler` in a state direction d; substitute `bracket` for ∂H. -/
lemma contact (hs : CAt ⊤ H (z, s)) (d : State) :
    form ω (vf ω H z s) d + form ω s (fderiv ℝ (vf ω H z) s d) = 0 := by
  let path : ℝ → State := fun r => s + r • d
  have hp : path 0 = s := by simp [path]
  have hp' : HasDerivAt path d 0 := hasDerivAt_affine ..
  have hzp := (hasDerivAt_const (0:ℝ) z).prodMk hp'
  have hf : CAt ⊤ (vf ω H z) s :=
    (vf_sm ω hs).chain (f := fun d => (z, d)) (by est)
  have hfp : HasDerivAt (vf ω H z ∘ path) (fderiv ℝ (vf ω H z) s d) 0 :=
    (hf.diff le_top).along_path hp' hp
  have he := form_deriv ω hp' hfp
  simp only [comp_apply, hp] at he
  have h₁ : HasDerivAt (H ∘ fun r => (z, path r)) (fderiv ℝ H (z, s) (0, d)) 0 :=
    (hs.diff le_top).along_path hzp (by simp only [hp])
  have heq : H ∘ (fun r => (z, path r)) =ᶠ[𝓝 0] fun r => form ω (path r) (vf ω H z (path r)) := by
    have ha : ∀ᶠ y in 𝓝 (z, path 0), CAt 1 H y := by
      rw [hp]; exact (hs.lower le_top).eventually (by simp)
    filter_upwards [hzp.continuousAt.eventually ha] with _ h
    exact euler hw hh (h.diff le_rfl)
  rw [bracket hw] at h₁
  price only [h₁.unique (he.congr_of_eventuallyEq heq)]

abbrev run (ω : X 3) (H : Stage → ℝ) := flow (vf ω H)

/-- Flow preserves the Liouville form (fixed endpoints in Z):
differentiate along the flow; rate zero by `contact`. -/
lemma invariant (hf : Flows (vf ω H) z t s)
    (hs : ∀ r ∈ uIcc z t, CAt ⊤ H (r, run ω H z r s))
    (d : State) :
    form ω (run ω H z t s) (fderiv ℝ (run ω H z t) s d) = form ω s d := by
  let x := fun r => run ω H z r s
  let v := vf ω H
  let j := fun r => fderiv ℝ (run ω H z r) s d
  have step (r) (hr : r ∈ uIcc z t) : HasDerivAt (fun r => form ω (x r) (j r)) 0 r := by
    have hj : HasDerivAt j (fderiv ℝ (v r) (x r) (j r)) r := by
      have h := (hf.mono hr).hasDerivAt_fderiv (fun u hu => joint_of_contDiffAt
        ((vf_sm ω (hs u (uIcc_subset_uIcc left_mem_uIcc hr hu))).lower le_top))
      simpa only [map_zero, add_zero] using! h.clm_apply (hasDerivAt_const r d)
    rw [← contact hw hh (hs r hr) (j r)]
    exact form_deriv ω (hf.mono hr).hasDerivAt hj
  change form ω (x t) (j t) = _
  rw [const_interval step]
  have hi : run ω H z z = id := funext fun _ => flow_self
  simp only [x, j, hi, id_eq, fderiv_id, ContinuousLinearMap.id_apply]

/-- With variable endpoint in Z, pull `p dx - H dZ` back by the flow. -/
lemma pull {j : X 4 → State} {y : X 4} (hj : CAt ⊤ j y)
    (hf : Flows (vf ω H) z (y 0) (j y))
    (hs : ∀ r ∈ uIcc z (y 0), CAt ⊤ H (r, run ω H z r (j y)))
    (μ : Fin 4) :
    let endpt := fun y => run ω H z (y 0) (j y)
    CAt ⊤ endpt y ∧
    form ω (j y) (pd μ j y) =
      form ω (endpt y) (pd μ endpt y) - axis (X 4) μ 0 * H (y 0, endpt y) := by
  have h : CAt ⊤ (uncurry (run ω H z)) (y 0, j y) :=
    (show CAt ⊤ _ _ from hf.contDiffAt (fun r hr => vf_sm ω (hs r hr))).chain
      (f := fun u => (z, u)) (by est)
  have hp : CAt ⊤ (fun y => (y 0, j y)) y := by est
  refine ⟨h.chain (x := y) (f := fun y => (y 0, j y)) hp, ?_⟩
  have proj : pd μ (fun y => y 0) y = axis (X 4) μ 0 := by pdiff; rfl
  rw [pd_chain₂ (a := fun y : X 4 => y 0) (z := y) (b := j) (run ω H z) (h.diff le_top)
    (by fun_prop) (hj.diff le_top), proj, hf.hasDerivAt.hasFDerivAt.fderiv_apply]
  rw [← invariant hw hh hf hs, euler hw hh ((hs _ right_mem_uIcc).diff le_top)]
  have alg (p d e : State) (c : ℝ) : form ω p e = form ω p (c • d + e) - c * form ω p d := by
    unfold form
    rw [Finset.mul_sum, ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact alg _ _ _ _

/-- Graph of initial spatial differential. -/
def initial (ω : X 3) (g : X 4 → ℝ) (z : ℝ) (x : X 3) : State :=
  (x, fun i => pd i.succ g (X.cons z x) / ω i)

def shoot (ω : X 3) (H : Stage → ℝ) (g : X 4 → ℝ) (z t : ℝ) (x : X 3) : State :=
  run ω H z t (initial ω g z x)

variable {g : X 4 → ℝ} {y : X 4}

omit hw hh in
lemma initial_sm {x} (hg : CAt ⊤ g (X.cons z x)) :
    CAt ⊤ (initial ω g z) x := by
  unfold initial
  simp only [div_eq_mul_inv]
  est

/-- Given a local solution b to the shooting problem (hit prescribed position),
the phase obtained by copying the initial value has the desired gradient. -/
lemma grad_shoot {b : X 4 → X 3}
    (hb : CAt ⊤ b y) (hg : CAt ⊤ g (X.cons z (b y)))
    (hf : Flows (vf ω H) z (y 0) (initial ω g z (b y)))
    (hs : ∀ r ∈ uIcc z (y 0), CAt ⊤ H (r, shoot ω H g z r (b y)))
    (hr : (fun y => (shoot ω H g z (y 0) (b y)).1) =ᶠ[𝓝 y] X.tail) :
    let e := shoot ω H g z (y 0) (b y)
    grad (fun y => g (X.cons z (b y))) y = X.cons (-H (y 0, e)) (p ω e.2) := by
  let j := fun y => initial ω g z (b y)
  let e := fun y => shoot ω H g z (y 0) (b y)
  have hj : CAt ⊤ j y := (initial_sm hg).chain hb
  ext μ
  unfold grad
  obtain ⟨he, hp⟩ := pull hw hh hj hf hs μ
  pdiff
  change CAt ⊤ e y at he
  change _ = form ω (e y) (pd μ e y) - _ at hp
  have dj : (pd μ j y).1 = pd μ b y := by
    have : pd μ (fun x => (j x).1) y = pd μ b y := rfl
    pdiff at this
    exact this
  have de : (pd μ e y).1 = X.tail (axis (X 4) μ) := by
    have := pd_congr μ (show (fun y => (e y).1) =ᶠ[𝓝 y] (fun y => X.tail y) from hr)
    pdiff at this
    exact this
  refine Eq.trans ?_ (hp.trans ?_)
  · rw [Fin.sum_univ_succ]
    simp only [Axes.coord_pi, X.cons_zero, X.cons_succ, smul_eq_mul, zero_mul, zero_add]
    unfold form
    rw [dj]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [j, initial]
    field_simp [hw]
  · unfold form
    rw [de]
    cases μ using Fin.cases <;>
      simp [X.tail, p, e, shoot, j, Ne.symm (Fin.succ_ne_zero _)]

end Ray

namespace Root

def B (a : Tensor2) (v : X 3) := ∑ i, a 0 i.succ * v i
def C (a : Tensor2) (v : X 3) := ∑ i, ∑ j, a i.succ j.succ * v i * v j
def D (a : Tensor2) (v : X 3) := 1 - a 0 0 * C a v * ((B a v)⁻¹)^2

/-- Rationalized root, smooth also at a null slice. -/
def h (a : Tensor2) (v : X 3) : ℝ :=
  C a v * (B a v)⁻¹ * (1 + Real.sqrt (D a v))⁻¹

/-- The slab Hamiltonian: the small root of `A h² − 2B h + C = 0`,
where A is `a 0 0`, B and C are linear and quadratic in p respectively. -/
def ham (ω : X 3) (a : X 4 → Tensor2) (z : Stage) :=
  h (a (X.cons z.1 z.2.1)) (Ray.p ω z.2.2)

lemma homogeneous (ω : X 3) (a : X 4 → Tensor2) : Ray.Homogeneous (ham ω a) := by
  intro t x q r hr
  let A := a (X.cons t x)
  let v := Ray.p ω q
  have hv : Ray.p ω (r • q) = r • v := by ext; simp only [Pi.smul_apply, smul_eq_mul, v, Ray.p]; ring
  change h A (Ray.p ω (r • q)) = r * h A v
  have hB : B A (r • v) = r * B A v := by
    unfold B
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hC : C A (r • v) = r^2 * C A v := by
    unfold C
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hD : D A (r • v) = D A v := by
    unfold D
    rw [hB, hC, mul_inv]
    field_simp
  unfold h
  rw [hv, hD, hB, hC, mul_inv]
  field_simp

lemma algebra {a : Tensor2} {v : X 3} (hb : B a v ≠ 0) (hd : 0 < D a v) :
    a 0 0 * (h a v)^2 - 2 * B a v * h a v + C a v = 0 := by
  unfold h
  let r := Real.sqrt (D a v)
  have hr : 1 + r ≠ 0 := by dsimp [r]; positivity
  have he : r^2 = 1 - a 0 0 * C a v * ((B a v)⁻¹)^2 := Real.sq_sqrt hd.le
  change a 0 0 * (C a v * (B a v)⁻¹ * (1+r)⁻¹)^2 - 2 * B a v *
    (C a v * (B a v)⁻¹ * (1+r)⁻¹) + C a v = 0
  field_simp at he ⊢
  price +ideal only [he]

lemma null {a : X 4 → Tensor2} {v : X 3} {y : X 4} {φ : X 4 → ℝ}
    (hg : grad φ y = X.cons (-h (a y) v) v)
    (hs : ∀ i j, a y i j = a y j i)
    (hb : B (a y) v ≠ 0) (hd : 0 < D (a y) v) :
    defect a φ y = 0 := by
  change (∑ i, ∑ j, a y i j * grad φ y i * grad φ y j) = 0
  rw [hg, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (n := 3), X.cons_zero, X.cons_succ, Finset.sum_add_distrib]
  simp only [hs (Fin.succ _) 0, mul_right_comm _ (-h (a y) v) (v _), ← Finset.sum_mul]
  refine Eq.trans ?_ (algebra hb hd)
  unfold B C
  ring

lemma smooth {a : X 4 → Tensor2} {z : Stage} {ω : X 3}
    (ha : CAt ⊤ a (X.cons z.1 z.2.1))
    (hb : B (a (X.cons z.1 z.2.1)) (Ray.p ω z.2.2) ≠ 0)
    (hd : 0 < D (a (X.cons z.1 z.2.1)) (Ray.p ω z.2.2)) :
    CAt ⊤ (ham ω a) z := by
  have hb' : CAt ⊤ (fun y : Stage => B (a (X.cons y.1 y.2.1)) (Ray.p ω y.2.2)) z := by
    unfold B Ray.p
    est
  have hc' : CAt ⊤ (fun y : Stage => C (a (X.cons y.1 y.2.1)) (Ray.p ω y.2.2)) z := by
    unfold C Ray.p
    est
  have hd' : CAt ⊤ (fun y : Stage => D (a (X.cons y.1 y.2.1)) (Ray.p ω y.2.2)) z := by
    unfold D
    est
  unfold ham h
  est <;> positivity

end Root
end

/-!
## Polarization identity; uniqueness
-/

section
open Gauge
open scoped EstAuto

variable {s : Scales} {a : ℋ (X 4 → Tensor2)} {y : ℋ (X 4)} {φ : ℋ (X 4 → ℝ)}

section
variable {A : X 4 → Tensor2} {f g : X 4 → ℝ} {x : X 4}
  (hs : ∀ μ ν, A x μ ν = A x ν μ)
include hs

lemma defect_sub :
    2 * (defect A f x - defect A g x) =
    ∑ μ, (charVec A f x μ + charVec A g x μ) * (pd μ f x - pd μ g x) := by
  unfold charVec defect
  simp only [mul_sub, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have swap : (∑ μ, ∑ ν, 2 * (A x μ ν * pd ν f x) * pd μ g x) =
      (∑ μ, ∑ ν, 2 * (A x μ ν * pd ν g x) * pd μ f x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hs]; ring
  rw [swap]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

end

/-! Pre-existing eikonal matches, via polarization and slow flows. -/

/-- Normalized average characteristic. If defects agree, phase difference is
constant along it by `defect_sub`. -/
def meanV (a : X 4 → Tensor2) (φ g : X 4 → ℝ) (t : ℝ) (x : X 3) : X 3 :=
  let y := X.cons t x
  fun i => (charVec a φ y i.succ + charVec a g y i.succ) / (charVec a φ y 0 + charVec a g y 0)

variable {g : ℋ (X 4 → ℝ)}

lemma Polar.sum_unit (h : Polar s a φ y) (j : Polar s a g y) :
    ordinary.Dom (1 : ℋ ℝ) (charVec a φ y 0 + charVec a g y 0) := by
  vdom [h.char_near, j.char_near, h.pr.mixed]

lemma meanV_slow {t : ℋ ℝ} {x : ℋ (X 3)}
    (h : Polar s a φ (X.cons t x)) (j : Polar s a g (X.cons t x)) :
    Ev (CAt ⊤ (uncurry (meanV a φ g)) (t, x)) ∧ ordinary.Dom (meanV a φ g t x) s.β := by
  have hu := h.sum_unit j
  have hn : Ev (charVec a φ (X.cons t x) 0 + charVec a g (X.cons t x) 0 ≠ 0) := by
    dominance only [hu]
  constructor
  · evt [h.char_sm, j.char_sm, hn] with hs js hn
    unfold uncurry meanV
    dsimp only
    est
  · apply Dom.pi
    intro i
    dsimp only [meanV]
    dominance! only [h.char_x i, j.char_x i, hu]

lemma hasDerivAt_mean {a : X 4 → Tensor2} {φ g : X 4 → ℝ} {x : ℝ → X 3} {t}
    (h : HasDerivAt x (meanV a φ g t (x t)) t)
    (hs : ∀ μ ν, a (X.cons t (x t)) μ ν = a (X.cons t (x t)) ν μ)
    (hf : CAt ⊤ φ (X.cons t (x t))) (hg : CAt ⊤ g (X.cons t (x t)))
    (hn : defect a φ (X.cons t (x t)) = defect a g (X.cons t (x t)))
    (hu : charVec a φ (X.cons t (x t)) 0 + charVec a g (X.cons t (x t)) 0 ≠ 0) :
    HasDerivAt (fun r => φ (X.cons r (x r)) - g (X.cons r (x r))) 0 t := by
  have hp := (hasDerivAt_id' _).xcons h
  convert! ((hf.diff le_top).hasFDerivAt.comp_hasDerivAt _ hp).sub
    ((hg.diff le_top).hasFDerivAt.comp_hasDerivAt _ hp) using 1
  apply mul_left_cancel₀ hu
  rw [mul_zero, fderiv_eq_sum, fderiv_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]

  refine Eq.trans (Eq.trans ?_ (defect_sub (f := φ) (g := g) hs)) ?_
  · rw [hn, sub_self, mul_zero]
  apply Finset.sum_congr rfl
  intro μ _
  simp only [Axes.coord_pi, smul_eq_mul, ← mul_sub, ← mul_assoc]
  congr 1
  cases μ using Fin.cases
  · simp
  · simp only [X.cons_succ, meanV]; field_simp

def Scales.extra (s : Scales) [Cur] : Set (X 4) :=
  {y | |y 0| < 0.42 ∧ ‖X.tail y‖ < 2.5*s.w}

lemma Scales.open_extra (s : Scales) [Cur] : IsOpen s.extra := Scales.open_rect ..

lemma Scales.wider (s : Scales) [Cur] : s.med ⊆ s.extra ∧ s.extra ⊆ s.big := by
  constructor <;> rintro y ⟨ht, hx⟩ <;> exact ⟨by price!, by price⟩

/-- Compare phases in the box up to time z. Use `meanV` flow starting from
an arbitrary point of `med`; it reaches `extra` at z. -/
lemma pre_unique {z : ℋ ℝ} (cz : Ev (|z| ≤ 0.35))
    (hp : ∀ y : ℋ (X 4), Ev (y ∈ s.extra ∧ y 0 ≤ z) →
      Polar s a φ y ∧ Polar s a g y ∧ Ev (defect a φ y = defect a g y))
    (he : Ev (∀ y ∈ s.extra, y 0 = z → φ y = g y)) :
    Ev (∀ y ∈ s.med, y 0 ≤ z → φ y = g y) := by
  refine Ev.forall_imp.mpr fun y hy => Ev.imp_iff.mpr fun ht => ?_
  have hd : ordinary.Dom (z-y 0) 1 := by
    apply Dom.of_le
    evt [cz, hy]
    price! only [cz, hy.1]
  let v : ℋ (ℝ → X 3 → X 3) := meanV a φ g
  have room (r : ℋ ℝ) (hr : Ev (r ∈ uIcc (y 0) z)) (x : ℋ (X 3))
      (hx : Ev (‖x - X.tail y‖ ≤ 0.2*s.w)) :
      Ev (X.cons r x ∈ s.extra ∧ X.cons r x 0 ≤ z) := by
    evt [cz, hy, ht, hr, hx]
    rw [uIcc_of_le ht] at hr
    simp only [Scales.extra, mem_ofPred_eq, X.cons_zero, X.tail_cons]
    refine ⟨⟨?_, ?_⟩, hr.2⟩
    · price! only [hr.1, hr.2, hy.1, cz]
    · price! only [hx, hy.2, norm_le_norm_sub_add x (X.tail y)]
  have hc : (0 : ℝ) < 0.2 := by norm_num
  obtain ⟨hf, hm⟩ := fly (v := v) hd hc (fun r hr x hx =>
    meanV_slow (hp _ (room r hr x hx)).1 (hp _ (room r hr x hx)).2.1)

  let path : ℋ (ℝ → X 3) := fun r => flow v (y 0) r (X.tail y)
  have ok (r : ℋ ℝ) (hr : Ev (r ∈ uIcc (y 0) z)) :
      Ev (X.cons r (path r) ∈ s.extra ∧ X.cons r (path r) 0 ≤ z) := by
    apply room r hr
    unfold path
    exact (s.fits_room hc (hm r hr)).mono fun h => h.le
  have der : Ev (∀ r ∈ uIcc (y 0) z, HasDerivAt
      (fun t => φ (X.cons t (path t)) - g (X.cons t (path t))) 0 r) := by
    refine Ev.forall_imp.mpr fun r hr => ?_
    obtain ⟨h, j, hn⟩ := hp _ (ok r hr)
    have hu : Ev (charVec a φ (X.cons r (path r)) 0 + charVec a g (X.cons r (path r)) 0 ≠ 0) :=
      by dominance only [h.sum_unit j]
    evt [hf, hr, h.pr.symm, h.sm, j.sm, hn, hu] with hf hr hs hφ hg hn hu
    exact hasDerivAt_mean (hf.mono hr).hasDerivAt hs hφ hg hn hu
  evt [der, he, ok z (.all right_mem_uIcc)] with der he hz
  have h := const_interval der
  have h0 : path (y 0) = X.tail y := flow_self
  rw [he _ hz.1 rfl, sub_self, h0, X.cons_tail] at h
  exact sub_eq_zero.mp h.symm
end

/-!
## Extension by the characteristic flow

Small quadratic root and its estimates on phase space. Slow flow with
rescaled momenta. Solve the shooting equation and use contact conservation.
-/

section
open Gauge
open scoped EstAuto

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Axes E ι]
  {x : ℋ E} {c : ℋ (ι → ℝ)}

lemma fits_state {P : Gauge} {k : ℕ∞} {d : ℋ ℝ} {f : ℋ (E → State)}
    (h : P.Fits k f x c (fun _ => d)) :
    P.Fits k f x c (Sum.elim (fun _ => d) (fun _ => d)) := by
  convert h using 1
  funext _ i; cases i <;> rfl

variable {P : Gauge} {k : ℕ∞} (s : Scales) {q : ℋ (E → X 3)} (hq : P.Sym k q x c 1)
include hq

lemma scale_slot (i : Fin 3) : P.Sym k (fun y => Ray.p s.ω (q y) i) x c (s.ω i) := by
  simpa only [mul_one] using! (Gauge.Sym.const (Dom.refl (a := s.ω i))).mul (hq.apply i)

lemma scale_sym : P.Sym k (fun y => Ray.p s.ω (q y)) x c 1 :=
  .pi fun i => (scale_slot s hq i).mono (.of_ordinary (s.ω_bounds i).2.1)

end

/-! Algebra for both symbol regimes. -/

namespace Root

/-- Safe root formula: B at least ordinary-unit size, D away from zero. -/
structure Gap (A : ℋ Tensor2) (p : ℋ (X 3)) : Prop where
  b : ordinary.Dom (1 : ℋ ℝ) (B A p)
  d : Ev (1/2 < D A p)

lemma Gap.b_ne {A : ℋ Tensor2} {p : ℋ (X 3)} (g : Gap A p) : Ev (B A p ≠ 0) := by
  dominance only [g.b]
lemma Gap.d_pos {A : ℋ Tensor2} {p : ℋ (X 3)} (g : Gap A p) : Ev (0 < D A p) := by
  evt [g.d] with h; price

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Axes E ι] {x : ℋ E} {P : Gauge} {k : ℕ∞}
  {A : ℋ (E → Tensor2)} {p : ℋ (E → X 3)}
  {c : ℋ (ι → ℝ)} {s : ℋ ℝ}

/-- Symbolic rationalized quadratic root.
Use for size β² on spatial-only low symbols; and see `basic`. -/
lemma sym (g : Gap (A x) (p x))
    (ha : ∀ μ ν, P.Sym k (fun y => A y μ ν) x c 1)
    (hp : ∀ i, P.Sym k (fun y => p y i) x c 1)
    (hc : P.Sym k (fun y => C (A y) (p y)) x c s)
    (hs : P.Dom s 1) :
    P.Sym k (fun y => h (A y) (p y)) x c s := by
  have hb : P.Sym k (fun y => B (A y) (p y)) x c 1 := by unfold B; est
  have hi : P.Sym k (fun y => (B (A y) (p y))⁻¹) x c 1 := by est [g.b]; exact g.b_ne
  have hd : P.Sym k (fun y => D (A y) (p y)) x c 1 := by unfold D; est
  have he : P.Sym k (fun y => 1 + √(D (A y) (p y))) x c 1 := by est [g.d, hd.val]; exact g.d_pos
  unfold h
  est
  evt []; positivity

lemma basic (g : Gap (A x) (p x))
    (ha : P.Sym k A x c 1) (hp : P.Sym k p x c 1) :
    P.Sym k (fun y => h (A y) (p y)) x c 1 := by
  refine sym g (fun μ ν => (ha.apply μ).apply ν) hp.apply ?_ .refl
  unfold C
  est

end Root

/-! The slab data. -/

/-- Data of `extend` without the optional preexisting eikonal condition. -/
public structure Extension where
  s : Scales
  a : ℋ (X 4 → Tensor2)
  g : ℋ (X 4 → ℝ)
  z : ℋ ℝ
  ca : ∀ y : ℋ (X 4), Ev (y ∈ s.big) → Principal s a y
  cz : Ev (|z| ≤ 0.35)
  cs : ∀ y : ℋ (X 4), Ev (y ∈ s.big ∧ y 0 = z) → Seed s g y

namespace Extension
variable (d : Extension)

def prices (c b : ℝ) : Unit ⊕ Fin 3 → ℝ := Sum.elim (fun _ => c) (fun _ => b)

section
variable [Cur]
def H : Stage → ℝ := Root.ham d.s.ω d.a
def v : ℝ → State → State := Ray.vf d.s.ω d.H
def init : X 3 → State := Ray.initial d.s.ω d.g d.z
def shoot : ℝ → X 3 → State := Ray.shoot d.s.ω d.H d.g d.z
def motion (p : ℝ × X 3) := d.shoot p.1 p.2 - d.init p.2
def stageCap (n : ℕ) : Unit ⊕ (Fin 3 ⊕ Fin 3) → ℝ :=
  Sum.elim (fun _ => d.s.S) (fun _ => d.s.R^n)
end

lemma symmetric : Ev (∀ y ∈ d.s.big, ∀ μ ν, d.a y μ ν = d.a y ν μ) :=
  Ev.forall_imp.mpr fun y hy => (d.ca y hy).symm

/-- Spatial-slot size for use in Root.C. Symmetry in a neighbourhood
lets us transport symbolic low estimates for the ty slot to yt. -/
lemma weighted {y : ℋ (X 4)} (hy : Ev (y ∈ d.s.big)) (i j : Fin 3) :
    Spatial (fun x => d.a x i.succ j.succ) y (d.s.β^2 / (d.s.ω i * d.s.ω j)) := by
  have a := d.ca y hy
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Spatial, Scales.ω, X.cons_zero, X.cons_succ, one_mul, mul_one, div_one]
  · exact a.tt
  · exact (a.ty _).mono (by dominance only)
  · rename_i i
    refine ((a.ty i).congr ?_).mono (by dominance only)
    evt [d.symmetric, hy] with hs hy
    have hc : ContinuousAt (X.cons (y 0)) (X.tail y) := by fun_prop
    have hn : d.s.big ∈ 𝓝 (X.cons (y 0) (X.tail y)) := by
      rw [X.cons_tail]; exact d.s.open_big.mem_nhds hy
    filter_upwards [hc hn] with x hx
    exact hs _ hx _ _
  · exact (a.spa _ _).mono (by dominance only [d.s.β_mag])

/-- Region of phase space over the box where we'll run the mechanics:
bounded q, with time-dual (dual to t, not Z) infinitesimally close to 1. -/
structure Ready (t : ℋ ℝ) (u : ℋ State) : Prop where
  big : Ev (X.cons t u.1 ∈ d.s.big)
  q : ordinary.Dom u.2 1
  near : ¬ ordinary.Dom (1 : ℋ ℝ) (u.2 0 - 1)

variable {d} {t : ℋ ℝ} {u : ℋ State}

namespace Ready
variable (h : Ready d t u)
include h

lemma pr : Principal d.s d.a (X.cons t u.1) := d.ca _ h.big

omit h in
lemma low_lift {f : ℋ (X 4 → ℝ)} {s : ℋ ℝ}
    (hf : Spatial f (X.cons t u.1) s) :
    ordinary.Sym 2 (fun w : State => f (X.cons t w.1)) u (fun _ => 1) s := by
  simp only [Spatial, X.tail_cons, X.cons_zero] at hf
  exact hf.comp (f := Prod.fst) (fits_state Fits.id).fst

lemma low_p (i) :
    ordinary.Sym 2 (fun w : State => Ray.p d.s.ω w.2 i) u (fun _ => 1) (d.s.ω i) := by
  have hq : ordinary.Sym 2 Prod.snd u (fun _ => 1) 1 :=
    (((fits_state Fits.id).snd.drift (by dominance)).mono (by dominance)).sym h.q
  exact scale_slot d.s hq i

lemma low_C : ordinary.Sym 2 (fun w : State =>
    Root.C (d.a (X.cons t w.1)) (Ray.p d.s.ω w.2)) u (fun _ => 1) (d.s.β^2) := by
  unfold Root.C
  refine Gauge.Sym.sum _ fun i _ => Gauge.Sym.sum _ fun j _ => ?_
  est [low_lift (d.weighted h.big i j), h.low_p]

lemma gap : Root.Gap (d.a (X.cons t u.1)) (Ray.p d.s.ω u.2) := by
  let A : ℋ Tensor2 := d.a (X.cons t u.1)
  let p : ℋ (X 3) := Ray.p d.s.ω u.2
  have hb : ordinary.Dom (1 : ℋ ℝ) (Root.B A p) := by
    have hr : ordinary.Dom (∑ i : Fin 2, A 0 i.succ.succ * p i.succ) d.s.β := by
      refine Dom.sum _ fun i _ => ?_
      simpa only [one_mul, Scales.ω, X.cons_succ] using!
        (h.pr.bound 0 i.succ.succ).mul (h.low_p i.succ).val
    have hm : ordinary.Dom (1 : ℋ ℝ) (A 0 1 * u.2 0) := by
      unfold A
      dominance only [h.pr.mixed, h.near]
    have he : Ev (Root.B A p = A 0 1 * u.2 0 + ∑ i : Fin 2, A 0 i.succ.succ * p i.succ) := by
      evt []
      rw [Root.B, Fin.sum_univ_succ]
      simp [p, Ray.p, Scales.ω]
    dominance only [hr, hm, he, d.s.β_small]
  refine ⟨hb, ?_⟩
  unfold Root.D
  dsimp only [A, p] at hb
  have hlt : Ev (|A 0 0 * Root.C A p * ((Root.B A p)⁻¹)^2| < 1/2) := by
    unfold A p
    dominance only [hb, h.low_C.val, h.pr.bound 0 0, d.s.β_small]
  unfold A p at hlt
  evt [hlt]; price! only [hlt]

lemma sm : Ev (CAt ⊤ d.H (t, u)) := by
  evt [h.pr.sm, h.gap.b_ne, h.gap.d_pos] with hs hb hd
  exact Root.smooth hs hb hd

lemma low : ordinary.Sym 2 (fun w => d.H (t, w)) u (fun _ => 1) (d.s.β^2) :=
  Root.sym (A := fun w : State => d.a (X.cons t w.1)) (p := fun w => Ray.p d.s.ω w.2)
    h.gap (fun μ ν => low_lift (h.pr.spa μ ν))
    (fun i => (h.low_p i).mono (d.s.ω_bounds i).2.1) h.low_C
    (by dominance only [d.s.β_small])

lemma high : d.s.K.g.Sym ⊤ d.H (t, u) (d.stageCap 1) 1 := by
  have hi : d.s.K.g.Fits ⊤ (fun w => w) (t, u) (d.stageCap 1)
      (Sum.elim (fun _ => d.s.S) (fun _ => d.s.R^1)) := Fits.id
  have ha := h.pr.high.comp (f := fun w : Stage => X.cons w.1 w.2.1)
    (cons_fits hi.fst (fits_state hi.snd).fst)
  have hq := (fits_state hi.snd).snd.drift (by dominance only [d.s.huge])
  have hq' : d.s.K.g.Sym ⊤ (fun w => w.2.2) (t, u) (d.stageCap 1) 1 :=
    (hq.mono (by dominance only [d.s.huge])).sym (.of_ordinary h.q)
  exact Root.basic h.gap ha (scale_sym d.s hq')

/-- Hamiltonian velocity is O(β) through one state derivative:
lose at most one β from slot weights. -/
lemma low_v : ordinary.Sym 1 (d.v t) u (fun _ => 1) d.s.β := by
  have hp (i : Fin 3 ⊕ Fin 3) : ordinary.Sym 1 (fun w => pd (.inr i) d.H (t, w)) u
      (fun _ => 1) (d.s.β^2) := by
    have low := h.low.pd (l := 1) i le_rfl
    simp only [mul_one] at low
    apply low.congr
    evt [h.sm] with hs
    have hc : ContinuousAt (fun w => (t, w)) u := by fun_prop
    have he : ∀ᶠ w in 𝓝 (t, u), CAt 1 d.H w := (hs.lower le_top).ev (by simp)
    filter_upwards [hc.eventually he] with w hw
    exact pd_inr i hw.diff1
  have hv (i) : ordinary.Dom (d.s.ω i)⁻¹ d.s.β⁻¹ := by
    dominance only [(d.s.ω_bounds i).1, d.s.β_mag]
  unfold v Ray.vf
  simp only [div_eq_mul_inv]
  est

lemma high_v : d.s.K.g.Sym ⊤ (uncurry d.v) (t, u) (d.stageCap 1) d.s.R := by
  have hp (i : Fin 3 ⊕ Fin 3) : d.s.K.g.Sym ⊤ (pd (.inr i) d.H) (t, u) (d.stageCap 1) d.s.R := by
    refine (h.high.pd (.inr i) le_top).mono ?_
    simp only [stageCap, Sum.elim_inr, one_mul, pow_one]
    exact .refl
  have hv (i) : d.s.K.g.Dom (d.s.ω i)⁻¹ 1 := by dominance only [d.s.ω_bounds i]
  unfold uncurry v Ray.vf
  simp only [div_eq_mul_inv, Prod.mk.eta]
  est

lemma slow : Slow d.s d.s.β d.s.R (d.s.R^1) d.v t u := by
  refine ⟨?_, h.low_v.val, h.low_v.drift.d1_one le_rfl, h.high_v⟩
  evt [h.sm] with hs
  exact Ray.vf_sm _ hs

end Ready

/-! Flow of the graph of initial phase differentials. -/

variable (d) in
/-- Allowed shoot: t is target time (Z), x initial position. -/
structure Strip (t : ℋ ℝ) (x : ℋ (X 3)) : Prop where
  time : Ev (|t| < 0.42)
  pos : Ev (‖x‖ ≤ 3*d.s.w)

namespace Strip
variable {x : ℋ (X 3)} (h : Strip d t x)
include h

lemma seed : Seed d.s d.g (X.cons d.z x) := by
  apply d.cs
  evt [d.cz, h.pos, d.s.tiny.1] with hz hx hw
  simp only [Scales.big, mem_ofPred_eq, X.cons_zero, X.tail_cons]
  price! only [hz, hx, hw]

lemma init_sm : Ev (CAt ⊤ d.init x) := by
  evt [h.seed.sm] with hs
  exact Ray.initial_sm hs

lemma q : ordinary.Dom (d.init x).2 1 := by
  apply Dom.pi
  intro i
  dsimp only [init, Ray.initial]
  dominance! only [h.seed.p i]

lemma near : ¬ ordinary.Dom (1 : ℋ ℝ) ((d.init x).2 0 - 1) := by
  simpa only [init, Ray.initial, Scales.ω, X.cons_zero, div_one] using! h.seed.tau_near

lemma init_pd (j) : ordinary.Dom (pd j d.init x) d.s.w⁻¹ := by
  have h₁ : ordinary.Dom (axis (X 3) j) d.s.w⁻¹ := by
    exact (Dom.const _).trans (by dominance only [d.s.w_small, d.s.w_mag])
  have h₂ : ordinary.Dom (fun i : Fin 3 =>
      pds [j.succ, i.succ] d.g (X.cons d.z x) * (d.s.ω i)⁻¹) d.s.w⁻¹ := by
    apply Dom.pi; intro i
    dominance! only [h.seed.Hess j i]
  apply (h₁.prodMk h₂).congr
  evt [h.seed.sm] with hs
  symm
  unfold init Ray.initial
  simp only [div_eq_mul_inv]
  let q : X 4 → X 3 := fun y i => pd i.succ d.g y * (d.s.ω i)⁻¹
  have hq : CAt ⊤ q (X.cons d.z x) := by unfold q; est
  change pd j (fun x => (x, q (X.cons d.z x))) x = _
  rw [pd_prod j (f := fun x => x) differentiableAt_id ?_, pd_id, pd_slice j (hq.diff le_top)]
  · unfold q
    pdiff
    rfl
  · exact (hq.slice).diff le_top

lemma init_low : ordinary.Drift 1 d.init x (fun _ => d.s.w⁻¹) 1 :=
  .build1 (.of_ev (h.init_sm.mono fun h => h.lower le_top))
    (fun i => by simpa only [one_mul] using h.init_pd i)

lemma init_high : d.s.K.g.Drift ⊤ d.init x (fun _ => d.s.R^4) (d.s.R^4)⁻¹ := by
  have hs : d.s.K.g.Sym ⊤ (fun y => grad d.g (X.cons d.z y)) x (fun _ => d.s.R^1) 1 :=
    h.seed.high.comp (f := X.cons d.z) (cons_fits (.const _) .id)
  have hx : d.s.K.g.Sym ⊤ (fun y => y) x (fun _ => d.s.R^1) 1 := by
    have hx₀ : d.s.K.g.Dom x 1 := by dominance only [h.pos, d.s.w_mag]
    est [d.s.huge]

  have hh : d.s.K.g.Sym ⊤ d.init x (fun _ => d.s.R^1) 1 := by
    have hv (i) : d.s.K.g.Dom (d.s.ω i)⁻¹ 1 := by dominance only [d.s.ω_bounds i]
    change d.s.K.g.Sym ⊤ (fun y => (y, fun i : Fin 3 =>
      grad d.g (X.cons d.z y) i.succ / d.s.ω i)) _ _ _
    simp only [div_eq_mul_inv]
    est
  refine widen hh (fun j => by dominance only [h.init_pd j, d.s.w_mag]) ?_ ?_ ?_
  all_goals dominance only [d.s.huge]

lemma sub {r : ℋ ℝ} (hr : Ev (r ∈ uIcc d.z t)) : Strip d r x := by
  refine ⟨?_, h.pos⟩
  evt [d.cz, h.time, hr] with hz ht hr
  rw [mem_uIcc] at hr
  price

lemma ready (hu : Ev (‖u - d.init x‖ ≤ 0.5*d.s.w)) : Ready d t u := by
  have hq : ordinary.Dom (u.2 - (d.init x).2) d.s.w := by
    have hb : ordinary.Dom (u - d.init x) d.s.w := by dominance only [hu]
    exact hb.clm (.snd ℝ (X 3) (X 3))
  constructor
  · evt [h.pos, h.time, hu, d.s.tiny.1] with hx ht hu hw
    simp only [Scales.big, mem_ofPred_eq, X.cons_zero, X.tail_cons]
    have hb : ‖u.1-x‖ ≤ _ := (norm_fst_le (u-d.init x)).trans hu
    price! only [hx, ht, hb, hw, norm_le_norm_sub_add u.1 x]
  · dominance only [h.q, hq, d.s.w_small]
  · have h0 : ordinary.Dom (u.2 0 - (d.init x).2 0) d.s.w := hq.clm (Axes.coord 0)
    vdom [h0, h.near, d.s.w_small]

/-- Flow from the initial graph; `flight` widens state cost to R⁴. -/
lemma trip : Trip d.s d.s.β (d.s.R^4) d.v d.z t (d.init x) := by
  refine flight ?_ (C := 0.5) (by norm_num)
    (fun r hr u hu => ((h.sub hr).ready hu).slow) ?_ ?_ ?_ ?_ ?_
  · dominance only [h.time, d.cz]
  · dominance only [d.s.β_small]
  all_goals dominance only [d.s.huge]

lemma end_ready : Ready d t (d.shoot t x) := by
  apply h.ready
  exact (d.s.fits_room (by norm_num) h.trip.move).mono fun h => h.le

lemma shoot_sm : Ev (CAt ⊤ (uncurry d.shoot) (t, x)) := by
  evt [h.trip.sm, h.init_sm] with hs hi
  exact hs.chain (x := (t, x)) (f := fun p => (d.z, p.1, d.init p.2)) (by est)

/-- Displacement of the state is O(β) through one derivative:
pay cost one in final time and box costs on the initial position. -/
lemma motion_low : ordinary.Sym 1 d.motion (t, x)
    (prices 1 d.s.w⁻¹) d.s.β :=
  ((h.trip.low h.end_ready.slow.speed).comp (x := (t, x))
    (f := fun p => (p.1, d.init p.2))
    (Fits.id.fst.prodMk (h.init_low.fits_one.comp (f := Prod.snd) Fits.id.snd))).sym h.trip.move

lemma motion_high : d.s.K.g.Drift ⊤ d.motion (t, x)
    (prices d.s.S (d.s.R^4)) (d.s.R^4)⁻¹ := by
  have hi := h.init_high.comp (x := (t, x)) (m := ⊤) (c := prices d.s.S (d.s.R^4))
    (f := Prod.snd) Fits.id.snd
  exact (h.trip.high.comp (x := (t, x)) (f := fun p => (d.z, p.1, d.init p.2))
    ((Fits.const _).prodMk (Fits.id.fst.prodMk hi.fits_inv))).sub hi

end Strip

/-! Solving for initial position as an implicit function. -/

section
variable (d) [Cur]
/-- Fixed-point map: initial position should be target minus motion. -/
def residual (p : X 4 × X 3) := X.tail p.1 - (d.motion (p.1 0, p.2)).1
def back := SmallFix.solve d.residual
def endpoint (y : X 4) := d.shoot (y 0) (d.back y)
/-- The extended phase: value of g at `back`, the chosen solution of
the shooting problem. -/
public def extension (y : X 4) := d.g (X.cons d.z (d.back y))
end

variable {y : ℋ (X 4)}

lemma residual_sm {x : ℋ (X 3)} (h : Strip d (y 0) x) :
    Ev (CAt ⊤ d.residual (y, x)) := by
  evt [h.shoot_sm, h.init_sm] with hs hi
  change CAt ⊤ (fun p => X.tail p.1 - (uncurry d.shoot (p.1 0, p.2) - d.init p.2).1) (y, x)
  est

/-! Estimates at the target and verification of the eikonal equation. -/

/-- Region where the shooting problem is solved. -/
structure Target (d : Extension) (y : ℋ (X 4)) : Prop where
  in_extra : Ev (y ∈ d.s.extra)

namespace Target
variable (h : Target d y)
include h

/-- On the whole search ball, the movement is tiny even compared
to the box. Its derivative gains β/w. -/
lemma good : Ev (SmallFix.Good d.residual y (3*d.s.w)) := by
  refine d.s.tiny.1.and ?_ |>.mono fun ⟨hw, hs⟩ => ⟨by positivity, hs⟩
  refine Ev.forall_imp.mpr fun x hx => ?_
  have s : Strip d (y 0) x :=
    ⟨h.in_extra.mono fun hy => hy.1, by simpa using hx⟩
  have low := s.motion_low.fst
  let f : ℋ (X 3 → X 3) := fun z => d.residual (y, z)
  have hl : ordinary.Drift 1 f x (fun _ => d.s.w⁻¹) d.s.β :=
    (Drift.const _).sub
      ((low.comp (f := fun x => (y 0, x)) ((Fits.const _).prodMk Fits.id)).drift)
  have hd : Ev (‖fderiv ℝ f x‖ < 1/2) := by
    dominance! only [hl.d1 le_rfl, d.s.tiny, d.s.w_small]
  evt [residual_sm s, hd, d.s.fits_room (C := 0.5) (by norm_num) low.val, h.in_extra]
    with hr hd hm hy
  refine ⟨hr.lower le_top, (norm_sub_le _ _).trans_lt ?_, hd⟩
  price! only [hy.2, hm]

lemma strip : Strip d (y 0) (d.back y) :=
  ⟨h.in_extra.mono fun hy => hy.1, h.good.mono fun hg => hg.norm_lt.le⟩

lemma back_sm : Ev (CAt ⊤ d.back y) := by
  evt [h.good, residual_sm h.strip] with hg hs
  exact hg.smooth le_top hs

lemma right : Ev ((fun y => (d.endpoint y).1) =ᶠ[𝓝 y] X.tail) :=
  h.good.mono fun hg => hg.germ.mono fun z he => by
    change d.back z = X.tail z - ((d.endpoint z).1 - d.back z) at he
    simpa using (sub_eq_iff_eq_add.mp he.symm).symm

/-- Transfer through the implicit equation at either set of costs.
Motion drift size must match inverse spatial cost; initial state drift
may be larger, setting the target size for the final state. -/
lemma transfer {P : Gauge} {k : ℕ∞} {c b s : ℋ ℝ}
    (hm : P.Drift k d.motion (y 0, d.back y) (prices c b) b⁻¹)
    (hi : P.Drift k d.init (d.back y) (fun _ => b) s)
    (hn : Ev (b ≠ 0)) (hs : P.Dom b⁻¹ s) :
    P.Drift k d.endpoint y (X.cons c (fun _ => b)) s := by
  let a : ℋ (Fin 4 → ℝ) := X.cons c (fun _ => b)
  have lift : P.Fits k (fun z => z) y a a := .id
  have tail : P.Fits k X.tail y a (fun _ => b) := by
    simpa only [a, X.tail_cons] using lift.xtail
  have zero : P.Fits k (fun z => z 0) y a (fun _ => c) := lift.coord 0
  have hb : P.Fits k d.back y a (fun _ => b) := by
    refine (SmallFix.drift hn h.good (Drift.sub ?_ ?_)).fits_inv
    · exact (tail.comp (x := (y, d.back y)) (f := Prod.fst) Fits.id.fst).drift hn
    · exact hm.fst.comp (x := (y, d.back y)) (f := fun p => (p.1 0, p.2))
        ((zero.comp (x := (y, d.back y)) (f := Prod.fst) Fits.id.fst).prodMk Fits.id.snd)
  have hstep := ((hm.mono hs).comp (f := fun y => (y 0, d.back y))
    (zero.prodMk hb)).add (hi.comp hb)
  simpa only [Function.comp_def, motion, sub_add_cancel] using! hstep

lemma end_low : ordinary.Drift 1 d.endpoint y (X.cons 1 (fun _ => d.s.w⁻¹)) 1 := by
  refine h.transfer (h.strip.motion_low.drift.mono ?_) h.strip.init_low ?_ ?_
  all_goals dominance only [d.s.tiny]

lemma end_high : d.s.K.g.Drift ⊤ d.endpoint y (d.s.cap 4) (d.s.R^4)⁻¹ :=
  h.transfer h.strip.motion_high h.strip.init_high (by dominance only [d.s.huge]) .refl

lemma ready : Ready d (y 0) (d.endpoint y) := h.strip.end_ready

lemma ext_sm : Ev (CAt ⊤ d.extension y) := by
  evt [h.strip.seed.sm, h.back_sm] with hs hb
  unfold extension
  est

/-- Full gradient from the contact identity. -/
lemma gradient : Ev (grad d.extension y =
    X.cons (-d.H (y 0, d.endpoint y)) (Ray.p d.s.ω (d.endpoint y).2)) := by
  have hs : Ev (∀ r ∈ uIcc d.z (y 0), CAt ⊤ d.H (r, d.shoot r (d.back y))) :=
    Ev.forall_imp.mpr fun r hr => (h.strip.sub hr).end_ready.sm
  evt [d.s.ω_ne, h.back_sm, h.strip.seed.sm, h.strip.trip.flows, hs, h.right]
    with hv hb hg hf hs hr
  exact Ray.grad_shoot hv (Root.homogeneous _ _) hb hg hf hs hr

lemma localize {P : ℋ (X 4 → Prop)} (hp : ∀ y : ℋ (X 4), Target d y → Ev (P y)) :
    Ev (∀ᶠ w in 𝓝 y, P w) := by
  have hall : Ev (∀ w ∈ d.s.extra, P w) :=
    Ev.forall_imp.mpr fun w hw => hp w ⟨hw⟩
  evt [hall, h.in_extra] with hall hy
  filter_upwards [d.s.open_extra.mem_nhds hy] with w hw
  exact hall _ hw

lemma spatial (i : Fin 3) : Ev (pd i.succ d.extension y = d.s.ω i * (d.endpoint y).2 i) := by
  evt [h.gradient] with hg
  simpa only [X.cons_succ] using! congrFun hg i.succ

/-- Sharp bounds through one derivative on the spatial phase gradient. -/
lemma gradient_x (i : Fin 3) :
    ordinary.Sym 1 (pd i.succ d.extension) y (X.cons 1 (fun _ => d.s.w⁻¹)) (d.s.ω i) := by
  apply (scale_slot d.s (h.end_low.snd.sym h.ready.q) i).congr
  apply h.localize
  exact fun _ hw => hw.spatial i

lemma mixt (i : Fin 3) : ordinary.Dom (pds [0, i.succ] d.extension y) 1 :=
  ((h.gradient_x i).drift.p1 le_rfl 0).trans (by
    simp only [X.cons_zero, mul_one]; exact (d.s.ω_bounds i).2.1)

lemma Hess (j i : Fin 3) :
    ordinary.Dom (pds [j.succ, i.succ] d.extension y) (d.s.ω i / d.s.w) := by
  simpa only [X.cons_succ, div_eq_mul_inv] using! (h.gradient_x i).drift.p1 le_rfl j.succ

lemma polar : Polar d.s d.a d.extension y := by
  have hb : Ev (y ∈ d.s.big) := h.in_extra.mono fun hy => d.s.wider.2 hy
  refine ⟨⟨h.ext_sm, ?_, ?_, ?_, ?_⟩, d.ca y hb, ?_⟩
  · have he : Ev (pd 1 d.extension y = (d.endpoint y).2 0) := by
      simpa only [Scales.ω, X.cons_zero, one_mul] using! h.spatial 0
    intro hd
    apply h.ready.near
    exact hd.congr_right (by evt [he]; rw [he])
  · intro i
    simpa only [Scales.ω, X.cons_succ] using (h.gradient_x i.succ).val
  · simpa only [Scales.ω, X.cons_zero, one_div] using! h.Hess 0 0
  · intro i j
    have hl := h.Hess j i.succ
    simp only [Scales.ω, X.cons_succ] at hl
    apply hl.congr
    evt [h.ext_sm] with hs; exact pd_comm _ _ (hs.lower le_top)
  · apply h.ready.low.val.neg.congr
    evt [h.gradient] with hg; exact (congrFun hg 0).symm

lemma defect_zero : Ev (defect d.a d.extension y = 0) := by
  evt [h.gradient, h.right, h.polar.pr.symm, h.ready.gap.b_ne, h.ready.gap.d_pos]
    with hg hr hs hb hd
  have hy : X.cons (y 0) (d.endpoint y).1 = y := by
    rw [show (d.endpoint y).1 = X.tail y from hr.eq_of_nhds, X.cons_tail]
  dsimp only [H, Root.ham] at hg
  rw [hy] at hg hb hd
  exact Root.null hg hs hb hd

lemma gradient_sym {P : Gauge} {k : ℕ∞} {c : ℋ (Fin 4 → ℝ)}
    (ha : P.Sym k d.a y c 1) (he : P.Drift k d.endpoint y c 1) :
    P.Sym k (grad d.extension) y c 1 := by
  have ha' : P.Sym k (fun w => d.a (X.cons (w 0) (d.endpoint w).1)) y c 1 := by
    apply ha.congr
    evt [h.right] with hr
    filter_upwards [hr] with w hw
    simp only [hw, X.cons_tail]
  have hp := scale_sym d.s (he.snd.sym (.of_ordinary h.ready.q))
  have hh : P.Sym k (fun w => d.H (w 0, d.endpoint w)) y c 1 := Root.basic h.ready.gap ha' hp
  apply (hh.neg.xcons hp).congr
  apply h.localize
  exact fun _ hw => hw.gradient

lemma high : d.s.K.g.Sym ⊤ (grad d.extension) y (d.s.cap 4) 1 :=
  h.gradient_sym (h.polar.pr.high.cost (d.s.cap_up (by decide)))
    (h.end_high.mono (by dominance only [d.s.huge]))

/-- `zz` stress: for the remaining Z derivative, pay the endpoint
cost plus the coefficient derivative. -/
lemma zz : ordinary.Dom (d.a y 0 0 * pds [0, 0] d.extension y) 1 := by
  let b : ℋ (Fin 4 → ℝ) := X.cons 1 (fun _ => d.s.w⁻¹)
  let c : ℋ (Fin 4 → ℝ) := fun i => |b i| + ‖pd i d.a y‖
  have p := h.polar.pr
  have ha : ordinary.Sym 1 d.a y c 1 :=
    (Drift.build1 (.of_ev (p.sm.mono fun h => h.lower le_top))
      (fun i => by dsimp only [c]; dominance!)).sym (.pi fun μ => .pi (p.bound μ))
  have he := h.gradient_sym ha (h.end_low.cost (fun i => by
    change ordinary.Dom (b i) (|b i| + _); dominance))
  have hb : ordinary.Dom (pds [0, 0] d.extension y)
      (1 * (|1| + ‖pd 0 d.a y‖)) := (he.apply 0).drift.p1 le_rfl 0
  dominance! only [hb, p.stress, p.bound 0 0]

lemma phase : Phase d.s d.a d.extension y := by
  have hz : Ev (defect d.a d.extension =ᶠ[𝓝 y] fun _ => 0) := by
    apply h.localize
    exact fun _ hw => hw.defect_zero
  exact ⟨h.polar.toLow, h.polar.z, h.mixt, h.zz, h.high, Gauge.Sym.zero.congr hz⟩

end Target

variable (d)

public lemma phase (y : ℋ (X 4)) (hy : Ev (y ∈ d.s.med)) : Phase d.s d.a d.extension y :=
  Target.phase ⟨hy.mono fun h => d.s.wider.1 h⟩

lemma trace_extra : Ev (∀ y ∈ d.s.extra, y 0 = d.z → d.extension y = d.g y) := by
  refine Ev.forall_imp.mpr fun y hy => Ev.imp_iff.mpr fun ht => ?_
  have h : Target d y := ⟨hy⟩
  evt [h.right, ht] with hr ht
  have he : (d.endpoint y).1 = X.tail y := hr.eq_of_nhds
  unfold endpoint shoot Ray.shoot Ray.run at he
  rw [ht, flow_self] at he
  change d.back y = X.tail y at he
  unfold extension
  rw [he, ← ht, X.cons_tail]

public lemma trace : Ev (∀ y ∈ d.s.med, y 0 = d.z → d.extension y = d.g y) :=
  d.trace_extra.mono fun h y hy => h y (d.s.wider.1 hy)

public lemma pre (cp : ∀ y : ℋ (X 4), Ev (y ∈ d.s.big ∧ y 0 ≤ d.z) →
      Low d.s d.g y ∧ ordinary.Dom (pd 0 d.g y) (d.s.β ^ 2) ∧ Ev (defect d.a d.g y = 0)) :
    Ev (∀ y ∈ d.s.med, y 0 ≤ d.z → d.extension y = d.g y) := by
  refine pre_unique (a := d.a) d.cz ?_ d.trace_extra
  intro y hy
  have h : Target d y := ⟨hy.mono fun h => h.1⟩
  obtain ⟨hl, hz, he⟩ := cp y (hy.mono fun h => ⟨d.s.wider.2 h.1, h.2⟩)
  refine ⟨h.polar, ⟨hl, h.polar.pr, hz⟩, ?_⟩
  evt [h.defect_zero, he] with h he; rw [h, he]

end Extension
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab
